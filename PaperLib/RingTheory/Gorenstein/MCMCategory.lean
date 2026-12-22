module

public import PaperLib.RingTheory.Gorenstein.MaximalCohenMacaulay

import TauCeti.Algebra.Homology.GorensteinProjective.Presentation
import TauCeti.RingTheory.KrullDimension.Module

/-!
# Syzygy Splitting, Co-embeddings, and the Exact Category of Maximal Cohen–Macaulay Modules

Over a commutative local ring `(R, 𝔪)` (`[Small.{v} R]`), this module develops:
1. **Minimal free cover Schanuel splitting**: `IsLocalRing.minimalFirstSyzygyIncl` and
   `IsLocalRing.exists_ker_linearEquiv_minimalFirstSyzygy_prod_free` decomposing the kernel of any
   surjection `f : F →ₗ[R] M` from a projective (resp. finite projective) module as
   `MinimalFirstSyzygy R M × G` with `G` projective (resp. `Fin k → R`).
2. **Gorenstein co-embedding**: over `TauCeti.IsIwanagaGorenstein R`, every maximal
   Cohen–Macaulay module `M` admits `0 → M → (Fin n → R) → N → 0` with `N` maximal
   Cohen–Macaulay (`Module.IsMaximalCohenMacaulay.exists_injective_into_fin_fun`,
   `Module.IsMaximalCohenMacaulay.exists_shortExact_into_fin_fun`).
3. **Exact category `CM(R)`**: the full subcategory `FGModuleCat.maximalCohenMacaulaySubcategory`
   of `FGModuleCat.{v} R` is closed under retracts (hence isomorphisms), zero objects, binary
   products/biproducts, and extensions, yielding `FGModuleCat.maximalCohenMacaulayExactStructure`
   (`TauCeti.ExactStructure`), free objects `FGModuleCat.freeRankOneObj` and
   `FGModuleCat.freeFinObj`, and conflations into finite free objects.
4. **Associated primes**: `associatedPrimes R M ⊆ minimalPrimes R` for maximal Cohen–Macaulay `M`,
   and `⋃_{M ∈ CM(R)} Ass M = Min R` when `Module.IsCohenMacaulay R R`.
5. **Concrete witnesses** over `ZMod 4` and `ℤ_{(2)}`.

## Main declarations

- `IsLocalRing.minimalFirstSyzygyIncl`, `IsLocalRing.injective_minimalFirstSyzygyIncl`,
  `IsLocalRing.exact_minimalFirstSyzygyIncl_minimalFreeCoverProj`,
  `IsLocalRing.IsMinimalFreeCover.exists_ker_linearEquiv_prod_projective`,
  `IsLocalRing.IsMinimalFreeCover.exists_ker_linearEquiv_prod_fin`,
  `IsLocalRing.exists_ker_linearEquiv_minimalFirstSyzygy_prod_free`.
- `Module.IsMaximalCohenMacaulay.exists_injective_into_fin_fun`,
  `Module.IsMaximalCohenMacaulay.exists_shortExact_into_fin_fun`.
- `FGModuleCat.maximalCohenMacaulaySubcategory`,
  `FGModuleCat.isExtensionClosed_maximalCohenMacaulaySubcategory`,
  `FGModuleCat.maximalCohenMacaulayExactStructure`,
  `FGModuleCat.maximalCohenMacaulayExactStructure_conflation_iff`,
  `FGModuleCat.freeRankOneObj`, `FGModuleCat.freeFinObj`,
  `FGModuleCat.exists_conflation_into_freeFinObj`.
- `Module.IsMaximalCohenMacaulay.associatedPrimes_subset_minimalPrimes`,
  `Module.associatedPrimes_self_eq_minimalPrimes`,
  `Module.associatedPrimes_maximalCohenMacaulay`.
-/

@[expose] public section

section MinimalFreeCoverSplitting

universe u v w z

open TensorProduct

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type v} [AddCommGroup M] [Module R M]

variable (R M) in
/-- Canonical submodule inclusion of `MinimalFirstSyzygy R M` into the domain of
`IsLocalRing.minimalFreeCoverProj R M`. -/
noncomputable def minimalFirstSyzygyIncl [Module.Finite R M] :
    MinimalFirstSyzygy R M →ₗ[R]
      (Fin (Module.finrank (ResidueField R) (ResidueField R ⊗[R] M)) → R) :=
  (LinearMap.ker (minimalFreeCoverProj R M)).subtype

variable (R M) in
/-- Definitional characterization of `IsLocalRing.minimalFirstSyzygyIncl`. -/
theorem minimalFirstSyzygyIncl_def [Module.Finite R M] :
    minimalFirstSyzygyIncl R M = (LinearMap.ker (minimalFreeCoverProj R M)).subtype := rfl

@[simp, grind =]
theorem minimalFirstSyzygyIncl_apply [Module.Finite R M] (x : MinimalFirstSyzygy R M) :
    minimalFirstSyzygyIncl R M x = x.val := rfl

variable (R M) in
/-- The canonical inclusion `IsLocalRing.minimalFirstSyzygyIncl R M` is injective. -/
theorem injective_minimalFirstSyzygyIncl [Module.Finite R M] :
    Function.Injective (minimalFirstSyzygyIncl R M) := Submodule.injective_subtype _

variable (R M) in
/-- Exactness of `0 → MinimalFirstSyzygy R M → R^μ → M → 0` in the middle term. -/
theorem exact_minimalFirstSyzygyIncl_minimalFreeCoverProj [Module.Finite R M] :
    Function.Exact (minimalFirstSyzygyIncl R M) (minimalFreeCoverProj R M) :=
  LinearMap.exact_subtype_ker_map (minimalFreeCoverProj R M)

omit [IsLocalRing R] in
private lemma exists_linearEquiv_fin_of_free
    {G : Type*} [AddCommGroup G] [Module R G] [Module.Finite R G] [Module.Free R G] :
    ∃ k : ℕ, Nonempty (G ≃ₗ[R] (Fin k → R)) := by
  classical
  have : Fintype (Module.Free.ChooseBasisIndex R G) := Fintype.ofFinite _
  exact ⟨Fintype.card _, ⟨((Module.Free.chooseBasis R G).reindex (Fintype.equivFin _)).equivFun⟩⟩

private noncomputable def kerSplitEquiv
    {P : Type z} [AddCommGroup P] [Module R P] {F : Type w} [AddCommGroup F] [Module R F]
    {π : P →ₗ[R] M} {f : F →ₗ[R] M} {h : F →ₗ[R] P} {s : P →ₗ[R] F}
    (hcomp : π ∘ₗ h = f) (hs : h ∘ₗ s = LinearMap.id) :
    ↥(LinearMap.ker f) ≃ₗ[R] ↥(LinearMap.ker π) × ↥(LinearMap.ker h) where
  toFun x := (⟨h x.val, by rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hcomp]; exact x.property⟩,
    ⟨x.val - s (h x.val), by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]⟩)
  map_add' _ _ := by ext <;> simp [sub_add_sub_comm]
  map_smul' _ _ := by ext <;> simp [smul_sub]
  invFun p := ⟨s p.1.val + p.2.val, by
    rw [LinearMap.mem_ker, ← hcomp, LinearMap.comp_apply, map_add, ← LinearMap.comp_apply, hs,
      LinearMap.id_apply, LinearMap.mem_ker.mp p.2.property, add_zero]
    exact p.1.property⟩
  left_inv x := Subtype.ext (add_sub_cancel (s (h x.val)) x.val)
  right_inv p := by
    rcases p with ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    have hsyz : h (s y + z) = y := by
      rw [map_add, ← LinearMap.comp_apply, hs, LinearMap.id_apply, LinearMap.mem_ker.mp hz,
        add_zero]
    ext
    · exact hsyz
    · simp [hsyz]

/-- **Minimal free cover Schanuel splitting (projective complement)**: for any minimal free cover
`π : P →ₗ[R] M` and surjection `f : F →ₗ[R] M` from a projective `R`-module `F`, there exists a
projective submodule `G ≤ F` with `ker f ≃ₗ[R] ker π × G`, finite whenever `F` is finite. -/
theorem IsMinimalFreeCover.exists_ker_linearEquiv_prod_projective
    {P : Type z} [AddCommGroup P] [Module R P]
    {F : Type w} [AddCommGroup F] [Module R F] [Module.Projective R F]
    {π : P →ₗ[R] M} (hπ : IsMinimalFreeCover π) {f : F →ₗ[R] M} (hf : Function.Surjective f) :
    ∃ G : Submodule R F, Module.Projective R G ∧ (Module.Finite R F → Module.Finite R G) ∧
      Nonempty (↥(LinearMap.ker f) ≃ₗ[R] ↥(LinearMap.ker π) × G) := by
  have hcov := hπ.isProjectiveCover
  obtain ⟨h, hcomp, hsurj⟩ := hcov.exists_surjective hf
  have : Module.Projective R P := hcov.projective
  obtain ⟨s, hs⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let proj : F →ₗ[R] ↥(LinearMap.ker h) :=
    { toFun := fun x ↦ ⟨x - s (h x), by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub]) }
  have hsplit : proj.comp (LinearMap.ker h).subtype = LinearMap.id := by
    ext ⟨x, hx⟩; simp [proj, LinearMap.mem_ker.mp hx]
  exact ⟨LinearMap.ker h, Module.Projective.of_split (LinearMap.ker h).subtype proj hsplit,
    fun _ ↦ Module.Finite.of_surjective proj fun z ↦ ⟨z.val, LinearMap.congr_fun hsplit z⟩,
    ⟨kerSplitEquiv hcomp hs⟩⟩

/-- **Minimal free cover Schanuel splitting (finite free complement)**: for any minimal free cover
`π : P →ₗ[R] M` and surjection `f : F →ₗ[R] M` from a finite projective `R`-module `F`, there
exists `k : ℕ` with `LinearMap.ker f ≃ₗ[R] LinearMap.ker π × (Fin k → R)`. -/
theorem IsMinimalFreeCover.exists_ker_linearEquiv_prod_fin
    {P : Type z} [AddCommGroup P] [Module R P]
    {F : Type w} [AddCommGroup F] [Module R F] [Module.Finite R F] [Module.Projective R F]
    {π : P →ₗ[R] M} (hπ : IsMinimalFreeCover π) {f : F →ₗ[R] M} (hf : Function.Surjective f) :
    ∃ k : ℕ, Nonempty (↥(LinearMap.ker f) ≃ₗ[R] ↥(LinearMap.ker π) × (Fin k → R)) := by
  obtain ⟨G, hproj, hfin, ⟨e⟩⟩ := hπ.exists_ker_linearEquiv_prod_projective hf
  have : Module.Finite R G := hfin inferInstance
  have : Module.Projective R G := hproj
  have : Module.Free R G := Module.free_of_projective_of_isLocalRing
  obtain ⟨k, ⟨eG⟩⟩ := exists_linearEquiv_fin_of_free (R := R) (G := G)
  exact ⟨k, ⟨e.trans (LinearEquiv.prodCongr (LinearEquiv.refl R _) eG)⟩⟩

/-- **Syzygy splitting over a commutative local ring**: for any surjection `f : F →ₗ[R] M` from a
finite projective `R`-module `F` onto a finite `R`-module `M`, there exists `k : ℕ` with
`LinearMap.ker f ≃ₗ[R] MinimalFirstSyzygy R M × (Fin k → R)`. -/
theorem exists_ker_linearEquiv_minimalFirstSyzygy_prod_free
    {F : Type w} [AddCommGroup F] [Module R F] [Module.Finite R F] [Module.Projective R F]
    [Module.Finite R M] {f : F →ₗ[R] M} (hf : Function.Surjective f) :
    ∃ k : ℕ, Nonempty (↥(LinearMap.ker f) ≃ₗ[R] MinimalFirstSyzygy R M × (Fin k → R)) :=
  (isMinimalFreeCover_minimalFreeCoverProj R M).exists_ker_linearEquiv_prod_fin hf

end IsLocalRing
end MinimalFreeCoverSplitting

section GorensteinCoembedding

universe v u
open CategoryTheory

namespace Module

private lemma exists_injective_into_fin_fun_self {R : Type u} [CommRing R] [IsLocalRing R]
    [TauCeti.IsIwanagaGorenstein R] {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsMaximalCohenMacaulay R M) :
    ∃ (n : ℕ) (i : M →ₗ[R] (Fin n → R)),
      Function.Injective i ∧ IsMaximalCohenMacaulay R ((Fin n → R) ⧸ LinearMap.range i) := by
  obtain ⟨S, hS, ⟨e⟩, hfin, hproj, hGP⟩ := hM.isGorensteinProjective.exists_projectiveCopresentation
  have : Module.Finite R S.X₂ := hfin
  have : CategoryTheory.Projective S.X₂ := hproj
  have : Module.Projective R S.X₂ := S.X₂.projective_of_module_projective
  have : Module.Free R S.X₂ := Module.free_of_projective_of_isLocalRing
  obtain ⟨n, ⟨eF⟩⟩ := IsLocalRing.exists_linearEquiv_fin_of_free (R := R) (G := S.X₂)
  let i : M →ₗ[R] (Fin n → R) := eF.toLinearMap.comp (S.f.hom.comp e.inv.hom)
  let p : (Fin n → R) →ₗ[R] S.X₃ := S.g.hom.comp eF.symm.toLinearMap
  have hker : LinearMap.ker p = LinearMap.range i := by
    ext x
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := (hex (eF.symm x)).mp hx
      refine ⟨e.hom y, ?_⟩
      change eF (S.f.hom (e.inv.hom (e.hom y))) = x
      have hy' : e.inv.hom (e.hom y) = y := by
        have := congrArg (fun φ : S.X₁ ⟶ S.X₁ ↦ φ.hom y) e.hom_inv_id
        exact this
      rw [hy', hy, eF.apply_symm_apply]
    · rw [← hm]; change S.g.hom (eF.symm (eF (S.f.hom (e.inv.hom m)))) = 0
      rw [eF.symm_apply_apply]; exact (hex _).mpr ⟨e.inv.hom m, rfl⟩
  let eQ : ((Fin n → R) ⧸ LinearMap.range i) ≃ₗ[R] S.X₃ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective p (hS.moduleCat_surjective_g.comp eF.symm.surjective))
  exact ⟨n, i, eF.injective.comp (hS.moduleCat_injective_f.comp e.symm.toLinearEquiv.injective),
    eQ.isMaximalCohenMacaulay_iff.mpr (isMaximalCohenMacaulay_iff_isGorensteinProjective.mpr hGP)⟩

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, every maximal Cohen–Macaulay `R`-module
`M` embeds into a finite free module `Fin n → R` with maximal Cohen–Macaulay cokernel. -/
theorem IsMaximalCohenMacaulay.exists_injective_into_fin_fun
    {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R] [Small.{v} R]
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsMaximalCohenMacaulay R M) :
    ∃ (n : ℕ) (i : M →ₗ[R] (Fin n → R)),
      Function.Injective i ∧ IsMaximalCohenMacaulay R ((Fin n → R) ⧸ LinearMap.range i) := by
  have := hM.finite
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R M
  let eM : ((Fin m → R) ⧸ LinearMap.ker π) ≃ₗ[R] M := LinearMap.quotKerEquivOfSurjective π hπ
  obtain ⟨n, i', hi', hQ'⟩ :=
    exists_injective_into_fin_fun_self (eM.isMaximalCohenMacaulay_iff.mpr hM)
  exact ⟨n, i'.comp eM.symm.toLinearMap, hi'.comp eM.symm.injective,
    (Submodule.quotEquivOfEq _ _
      (LinearMap.range_comp_of_range_eq_top i' eM.symm.range)).isMaximalCohenMacaulay_iff.mpr hQ'⟩

/-- **Gorenstein co-embedding of maximal Cohen–Macaulay modules**: over a commutative
Iwanaga–Gorenstein local ring `R`, every maximal Cohen–Macaulay `R`-module `M` admits a short exact
sequence `0 → M → (Fin n → R) → N → 0` with `N : FGModuleCat.{u} R` maximal Cohen–Macaulay. -/
theorem IsMaximalCohenMacaulay.exists_shortExact_into_fin_fun
    {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R] [Small.{v} R]
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsMaximalCohenMacaulay R M) :
    ∃ (n : ℕ) (N : FGModuleCat.{u} R) (i : M →ₗ[R] (Fin n → R)) (p : (Fin n → R) →ₗ[R] N),
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p ∧
        IsMaximalCohenMacaulay R N := by
  obtain ⟨n, i, hi, hQ⟩ := hM.exists_injective_into_fin_fun
  have : Module.Finite R ((Fin n → R) ⧸ LinearMap.range i) := hQ.finite
  exact ⟨n, FGModuleCat.of R ((Fin n → R) ⧸ LinearMap.range i), i, (LinearMap.range i).mkQ,
    hi, Submodule.mkQ_surjective _, LinearMap.exact_iff.mpr (Submodule.ker_mkQ _), hQ⟩

end Module
end GorensteinCoembedding

section ExactCategoryMCM

universe v u
open CategoryTheory CategoryTheory.Limits TauCeti

namespace FGModuleCat

section GeneralLocal

variable (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R]

/-- The full subcategory `CM(R)` of maximal Cohen–Macaulay modules in `FGModuleCat.{v} R`. -/
def maximalCohenMacaulaySubcategory : ObjectProperty (FGModuleCat.{v} R) :=
  fun M ↦ Module.IsMaximalCohenMacaulay R M

/-- Definitional characterization of `FGModuleCat.maximalCohenMacaulaySubcategory`. -/
theorem maximalCohenMacaulaySubcategory_def :
    maximalCohenMacaulaySubcategory.{v} R =
      fun (M : FGModuleCat.{v} R) ↦ Module.IsMaximalCohenMacaulay R M := rfl

@[simp, grind =]
theorem mem_maximalCohenMacaulaySubcategory_iff (M : FGModuleCat.{v} R) :
    maximalCohenMacaulaySubcategory.{v} R M ↔ Module.IsMaximalCohenMacaulay R M := Iff.rfl

/-- `FGModuleCat.maximalCohenMacaulaySubcategory` is stable under retracts (and hence closed under
isomorphisms). -/
instance instIsStableUnderRetractsMaximalCohenMacaulaySubcategory :
    (maximalCohenMacaulaySubcategory.{v} R).IsStableUnderRetracts where
  of_retract {X Y} r hY :=
    hY.of_leftInverse (f := r.i.hom.hom) (g := r.r.hom.hom) fun x ↦ by
      have h := LinearMap.congr_fun (congrArg (fun φ : X ⟶ X ↦ φ.hom.hom) r.retract) x
      exact h

/-- `FGModuleCat.maximalCohenMacaulaySubcategory` contains a zero object. -/
instance instContainsZeroMaximalCohenMacaulaySubcategory :
    (maximalCohenMacaulaySubcategory.{v} R).ContainsZero where
  exists_zero :=
    ⟨FGModuleCat.of R PUnit.{v + 1},
      (IsZero.iff_id_eq_zero _).mpr (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)),
      Module.isMaximalCohenMacaulay_of_subsingleton⟩

/-- `FGModuleCat.maximalCohenMacaulaySubcategory` is closed under binary products (hence its full
subcategory has binary biproducts). -/
instance instIsClosedUnderBinaryProductsMaximalCohenMacaulaySubcategory :
    (maximalCohenMacaulaySubcategory.{v} R).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦
    ((FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd M N)).isMaximalCohenMacaulay_iff).mpr
      (hM.prod hN)

end GeneralLocal

section FreeObjects

variable (R : Type u) [CommRing R] [Small.{v} R]

/-- Rank-one free object `Shrink.{v} R` in `FGModuleCat.{v} R`. -/
noncomputable def freeRankOneObj : FGModuleCat.{v} R :=
  have : Module.Finite R (Shrink.{v} R) := Module.Finite.equiv (Shrink.linearEquiv R R).symm
  FGModuleCat.of R (Shrink.{v} R)

/-- Underlying type of `FGModuleCat.freeRankOneObj`. -/
theorem freeRankOneObj_def : (freeRankOneObj.{v} R : Type v) = Shrink.{v} R := rfl

/-- Canonical `R`-linear equivalence `freeRankOneObj.{v} R ≃ₗ[R] R`. -/
noncomputable def freeRankOneObjLinearEquiv : freeRankOneObj.{v} R ≃ₗ[R] R :=
  Shrink.linearEquiv R R

@[simp, grind =]
theorem freeRankOneObjLinearEquiv_apply (x : freeRankOneObj.{v} R) :
    freeRankOneObjLinearEquiv.{v} R x = Shrink.linearEquiv R R x := rfl

@[simp, grind =]
theorem freeRankOneObjLinearEquiv_symm_apply (r : R) :
    (freeRankOneObjLinearEquiv.{v} R).symm r = (Shrink.linearEquiv R R).symm r := rfl

/-- Finite free object `Fin n → Shrink.{v} R` in `FGModuleCat.{v} R`. -/
noncomputable def freeFinObj (n : ℕ) : FGModuleCat.{v} R :=
  have : Module.Finite R (Shrink.{v} R) := Module.Finite.equiv (Shrink.linearEquiv R R).symm
  FGModuleCat.of R (Fin n → Shrink.{v} R)

/-- Underlying type of `FGModuleCat.freeFinObj`. -/
theorem freeFinObj_def (n : ℕ) : (freeFinObj.{v} R n : Type v) = (Fin n → Shrink.{v} R) := rfl

/-- Canonical `R`-linear equivalence `freeFinObj.{v} R n ≃ₗ[R] (Fin n → R)`. -/
noncomputable def freeFinObjLinearEquiv (n : ℕ) : freeFinObj.{v} R n ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.piCongrRight fun _ ↦ Shrink.linearEquiv R R

@[simp, grind =]
theorem freeFinObjLinearEquiv_apply (n : ℕ) (x : freeFinObj.{v} R n) (j : Fin n) :
    freeFinObjLinearEquiv.{v} R n x j = Shrink.linearEquiv R R (x j) := rfl

@[simp, grind =]
theorem freeFinObjLinearEquiv_symm_apply (n : ℕ) (f : Fin n → R) (j : Fin n) :
    (freeFinObjLinearEquiv.{v} R n).symm f j = (Shrink.linearEquiv R R).symm (f j) := rfl

variable [IsLocalRing R]

omit [Small.{v} R] in
/-- Over a local ring `R` with `Module.IsCohenMacaulay R R`, `R` lies in `CM(R)`. -/
theorem mem_maximalCohenMacaulaySubcategory_self (hR : Module.IsCohenMacaulay R R) :
    maximalCohenMacaulaySubcategory.{u} R (FGModuleCat.of R R) :=
  Module.isMaximalCohenMacaulay_of_free R hR R

omit [Small.{v} R] in
/-- Over a local ring `R` with `Module.IsCohenMacaulay R R`, `Fin n → R` lies in `CM(R)`. -/
theorem mem_maximalCohenMacaulaySubcategory_fin_fun (hR : Module.IsCohenMacaulay R R) (n : ℕ) :
    maximalCohenMacaulaySubcategory.{u} R (FGModuleCat.of R (Fin n → R)) :=
  Module.isMaximalCohenMacaulay_of_free R hR (Fin n → R)

/-- Over a local ring `R` with `Module.IsCohenMacaulay R R`, `freeRankOneObj.{v} R` lies in
`CM(R)`. -/
theorem mem_maximalCohenMacaulaySubcategory_freeRankOneObj (hR : Module.IsCohenMacaulay R R) :
    maximalCohenMacaulaySubcategory.{v} R (freeRankOneObj.{v} R) :=
  (freeRankOneObjLinearEquiv.{v} R).isMaximalCohenMacaulay_iff.mpr
    (Module.isMaximalCohenMacaulay_of_free R hR R)

/-- Over a local ring `R` with `Module.IsCohenMacaulay R R`, `freeFinObj.{v} R n` lies in
`CM(R)`. -/
theorem mem_maximalCohenMacaulaySubcategory_freeFinObj (hR : Module.IsCohenMacaulay R R) (n : ℕ) :
    maximalCohenMacaulaySubcategory.{v} R (freeFinObj.{v} R n) :=
  (freeFinObjLinearEquiv.{v} R n).isMaximalCohenMacaulay_iff.mpr
    (Module.isMaximalCohenMacaulay_of_free R hR (Fin n → R))

end FreeObjects

section NoetherianExact

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]

/-- Over a Noetherian local ring `R`, `FGModuleCat.maximalCohenMacaulaySubcategory.{v} R` is
extension-closed for the canonical exact structure on `FGModuleCat.{v} R`. -/
theorem isExtensionClosed_maximalCohenMacaulaySubcategory :
    (ExactStructure.abelian (FGModuleCat.{v} R)).IsExtensionClosed
      (maximalCohenMacaulaySubcategory.{v} R) where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS
    have hSM := hS.map_of_exact (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
    exact Module.IsMaximalCohenMacaulay.of_shortExact_mid
      hSM.moduleCat_injective_f hSM.moduleCat_surjective_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSM.exact) h₁ h₃

/-- The canonical Quillen exact structure on the full subcategory `CM(R)` of maximal
Cohen–Macaulay modules over a Noetherian local ring `R`, inherited from `FGModuleCat.{v} R`. -/
noncomputable def maximalCohenMacaulayExactStructure :
    ExactStructure (maximalCohenMacaulaySubcategory.{v} R).FullSubcategory :=
  (ExactStructure.abelian (FGModuleCat.{v} R)).fullSubcategory
    (maximalCohenMacaulaySubcategory.{v} R)
    (isExtensionClosed_maximalCohenMacaulaySubcategory.{v} R)

/-- Definitional characterization of `FGModuleCat.maximalCohenMacaulayExactStructure`. -/
theorem maximalCohenMacaulayExactStructure_def :
    maximalCohenMacaulayExactStructure.{v} R =
      (ExactStructure.abelian (FGModuleCat.{v} R)).fullSubcategory
        (maximalCohenMacaulaySubcategory.{v} R)
        (isExtensionClosed_maximalCohenMacaulaySubcategory.{v} R) := rfl

variable {R}

@[simp, grind =]
theorem maximalCohenMacaulayExactStructure_conflation_iff
    (S : ShortComplex (maximalCohenMacaulaySubcategory.{v} R).FullSubcategory) :
    (maximalCohenMacaulayExactStructure.{v} R).Conflation S ↔
      (S.map (maximalCohenMacaulaySubcategory.{v} R).ι).ShortExact := by
  rw [maximalCohenMacaulayExactStructure_def, ExactStructure.fullSubcategory_conflation_iff,
    ExactStructure.abelian_conflation]

/-- Conflations in `CM(R)` are precisely the short complexes whose underlying sequence in
`ModuleCat.{v} R` is short exact. -/
theorem maximalCohenMacaulayExactStructure_conflation_iff_shortExact_moduleCat
    (S : ShortComplex (maximalCohenMacaulaySubcategory.{v} R).FullSubcategory) :
    (maximalCohenMacaulayExactStructure.{v} R).Conflation S ↔
      (S.map ((maximalCohenMacaulaySubcategory.{v} R).ι ⋙
        forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).ShortExact := by
  let U := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  rw [maximalCohenMacaulayExactStructure_conflation_iff]
  refine ⟨fun hS ↦ by simpa [ShortComplex.map_comp] using hS.map_of_exact U, fun hSM ↦ ?_⟩
  rw [ShortComplex.map_comp] at hSM
  exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_map_iff_of_faithful _ U).mp hSM.exact)
    (U.mono_of_mono_map hSM.mono_f) (U.epi_of_epi_map hSM.epi_g)

/-- Conflations in `CM(R)` are precisely the short exact sequences of underlying linear maps. -/
theorem maximalCohenMacaulayExactStructure_conflation_iff_function_exact
    (S : ShortComplex (maximalCohenMacaulaySubcategory.{v} R).FullSubcategory) :
    (maximalCohenMacaulayExactStructure.{v} R).Conflation S ↔
      Function.Injective S.f.hom.hom.hom ∧ Function.Surjective S.g.hom.hom.hom ∧
        Function.Exact S.f.hom.hom.hom S.g.hom.hom.hom := by
  rw [maximalCohenMacaulayExactStructure_conflation_iff_shortExact_moduleCat]
  exact ⟨fun hSM ↦ ⟨hSM.moduleCat_injective_f, hSM.moduleCat_surjective_g,
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSM.exact⟩,
    fun ⟨hf, hg, hfg⟩ ↦ ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hfg)
      ((ModuleCat.mono_iff_injective _).mpr hf) ((ModuleCat.epi_iff_surjective _).mpr hg)⟩

end NoetherianExact

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, every object `M` of `CM(R)` admits a
conflation `0 → M → freeFinObj.{v} R n → N → 0` in `maximalCohenMacaulayExactStructure.{v} R`. -/
theorem exists_conflation_into_freeFinObj
    {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R] [Small.{v} R]
    (M : (maximalCohenMacaulaySubcategory.{v} R).FullSubcategory) :
    ∃ (n : ℕ) (N : (maximalCohenMacaulaySubcategory.{v} R).FullSubcategory)
      (i : M ⟶ ⟨freeFinObj.{v} R n, mem_maximalCohenMacaulaySubcategory_freeFinObj.{v} R
        (TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := R)) n⟩)
      (p : ⟨freeFinObj.{v} R n, mem_maximalCohenMacaulaySubcategory_freeFinObj.{v} R
        (TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := R)) n⟩ ⟶ N)
      (w : i ≫ p = 0),
      (maximalCohenMacaulayExactStructure.{v} R).Conflation (ShortComplex.mk i p w) := by
  have hCM := TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := R)
  obtain ⟨n, i₀, hi₀, hQ₀⟩ := M.property.exists_injective_into_fin_fun
  let eF := freeFinObjLinearEquiv.{v} R n
  let Q₀ := (Fin n → R) ⧸ LinearMap.range i₀
  have : Small.{v} Q₀ := small_of_surjective (Submodule.mkQ_surjective _)
  let eQ : Shrink.{v} Q₀ ≃ₗ[R] Q₀ := Shrink.linearEquiv R Q₀
  have : Module.Finite R Q₀ := hQ₀.finite
  have : Module.Finite R (Shrink.{v} Q₀) := Module.Finite.equiv eQ.symm
  let N : (maximalCohenMacaulaySubcategory.{v} R).FullSubcategory :=
    ⟨FGModuleCat.of R (Shrink.{v} Q₀), eQ.isMaximalCohenMacaulay_iff.mpr hQ₀⟩
  let Fobj : (maximalCohenMacaulaySubcategory.{v} R).FullSubcategory :=
    ⟨freeFinObj.{v} R n, mem_maximalCohenMacaulaySubcategory_freeFinObj.{v} R hCM n⟩
  let iLin : M.obj →ₗ[R] freeFinObj.{v} R n := eF.symm.toLinearMap.comp i₀
  let pLin : freeFinObj.{v} R n →ₗ[R] N.obj :=
    eQ.symm.toLinearMap.comp ((LinearMap.range i₀).mkQ.comp eF.toLinearMap)
  have hp_exact : Function.Exact iLin pLin := by
    rw [LinearMap.exact_iff]; ext x
    change eQ.symm ((LinearMap.range i₀).mkQ (eF x)) = 0 ↔ x ∈ LinearMap.range iLin
    rw [EmbeddingLike.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, LinearMap.mem_range]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by change eF.symm (i₀ m) = x; rw [hm, eF.symm_apply_apply]⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, by rw [← hm]; exact (eF.apply_symm_apply (i₀ m)).symm⟩⟩
  let i : M ⟶ Fobj := ObjectProperty.homMk (FGModuleCat.ofHom iLin)
  let p : Fobj ⟶ N := ObjectProperty.homMk (FGModuleCat.ofHom pLin)
  have w : i ≫ p = 0 := ObjectProperty.hom_ext _ (FGModuleCat.hom_ext
    (LinearMap.ext fun m ↦ hp_exact.apply_apply_eq_zero m))
  exact ⟨n, N, i, p, w, (maximalCohenMacaulayExactStructure_conflation_iff_function_exact _).mpr
    ⟨eF.symm.injective.comp hi₀,
      eQ.symm.surjective.comp ((Submodule.mkQ_surjective _).comp eF.surjective), hp_exact⟩⟩

end FGModuleCat
end ExactCategoryMCM

section AssociatedPrimesMCM

universe v u

namespace Module

/-- Over any Noetherian local ring `R`, every associated prime of a maximal Cohen–Macaulay
`R`-module `M` is a minimal prime of `R`. -/
theorem IsMaximalCohenMacaulay.associatedPrimes_subset_minimalPrimes
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    {M : Type v} [AddCommGroup M] [Module R M] (hM : IsMaximalCohenMacaulay R M) :
    associatedPrimes R M ⊆ minimalPrimes R := by
  have := hM.finite
  intro p hp
  have hAssoc : IsAssociatedPrime p M := AssociatedPrimes.mem_iff.mp hp
  have : Nontrivial M :=
    not_subsingleton_iff_nontrivial.mp fun _ ↦ not_isAssociatedPrime_of_subsingleton hAssoc
  have hdim_p : ringKrullDim (R ⧸ p) = ringKrullDim R :=
    (hM.isCohenMacaulay.ringKrullDim_quotient_eq_supportDim hAssoc).trans
      hM.supportDim_eq_ringKrullDim
  refine ⟨⟨hAssoc.isPrime, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ by_contra fun hpq ↦ ?_⟩
  have : q.IsPrime := hq
  have hle : ringKrullDim (R ⧸ p) + 1 ≤ ringKrullDim R :=
    (TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_not_ge hqp hpq)).trans
      (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [hdim_p] at hle
  obtain ⟨k, hk⟩ := exists_supportDim_eq_natCast (R := R) (M := M)
  rw [← hM.supportDim_eq_ringKrullDim, hk] at hle
  exact absurd (by exact_mod_cast hle : k + 1 ≤ k) (Nat.not_succ_le_self k)

/-- Over a Noetherian local ring `R` with `Module.IsCohenMacaulay R R`, `Ass R = Min R`. -/
theorem associatedPrimes_self_eq_minimalPrimes
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (hR : IsCohenMacaulay R R) :
    associatedPrimes R R = minimalPrimes R := by
  have hann : annihilator R R = ⊥ := by
    ext r; simp only [mem_annihilator, Submodule.mem_bot]
    exact ⟨fun h ↦ by simpa using h 1, fun h m ↦ by simp [h]⟩
  rw [hR.associatedPrimes_eq_minimalPrimes, hann]

/-- Over a Cohen–Macaulay Noetherian local ring `R`, the union of `associatedPrimes R M` over all
`M ∈ CM(R)` equals `minimalPrimes R`. -/
theorem associatedPrimes_maximalCohenMacaulay
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    (hR : IsCohenMacaulay R R) :
    (⋃ (M : (FGModuleCat.maximalCohenMacaulaySubcategory.{v} R).FullSubcategory),
      associatedPrimes R M.obj) = minimalPrimes R := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset fun M ↦ M.property.associatedPrimes_subset_minimalPrimes) fun p hp ↦ ?_
  refine Set.mem_iUnion.mpr ⟨⟨FGModuleCat.freeRankOneObj.{v} R,
    FGModuleCat.mem_maximalCohenMacaulaySubcategory_freeRankOneObj.{v} R hR⟩, ?_⟩
  rw [LinearEquiv.AssociatedPrimes.eq (FGModuleCat.freeRankOneObjLinearEquiv.{v} R)]
  rwa [associatedPrimes_self_eq_minimalPrimes hR]

end Module
end AssociatedPrimesMCM

section ConcreteWitnesses

open CategoryTheory

namespace FGModuleCat

/-- Positive witness: `ZMod 4 ⧸ (2)` lies in `FGModuleCat.maximalCohenMacaulaySubcategory (ZMod 4)`.
-/
theorem mem_maximalCohenMacaulaySubcategory_zmod4_quot_span_two :
    maximalCohenMacaulaySubcategory.{0} (ZMod 4)
      (FGModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})) :=
  IsLocalRing.isMaximalCohenMacaulay_zmod4_quot_span_two

/-- Negative witness: over `ℤ_{(2)}`, the residue field does not lie in
`FGModuleCat.maximalCohenMacaulaySubcategory`. -/
theorem not_mem_maximalCohenMacaulaySubcategory_quotient_span_two_int :
    ¬ maximalCohenMacaulaySubcategory.{0} (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (FGModuleCat.of (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) :=
  IsLocalRing.not_isMaximalCohenMacaulay_quotient_maximalIdeal_span_two_int

private def mulTwoFromQuot : (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) →ₗ[ZMod 4] ZMod 4 :=
  (Ideal.span {(2 : ZMod 4)}).liftQ (LinearMap.lsmul (ZMod 4) (ZMod 4) (2 : ZMod 4)) fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx; clear hx
    change (2 : ZMod 4) * (2 * c) = 0; revert c; decide

/-- Non-trivial co-embedding witness over `ZMod 4`: there is a non-split conflation
`0 → ZMod 4 ⧸ (2) → ZMod 4 → ZMod 4 ⧸ (2) → 0` in `maximalCohenMacaulayExactStructure (ZMod 4)`. -/
theorem exists_nonsplit_conflation_zmod4_quot_span_two :
    let Q : (maximalCohenMacaulaySubcategory.{0} (ZMod 4)).FullSubcategory :=
      ⟨FGModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}),
        mem_maximalCohenMacaulaySubcategory_zmod4_quot_span_two⟩
    let R0 : (maximalCohenMacaulaySubcategory.{0} (ZMod 4)).FullSubcategory :=
      ⟨FGModuleCat.of (ZMod 4) (ZMod 4),
        mem_maximalCohenMacaulaySubcategory_self (ZMod 4)
          (TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := ZMod 4))⟩
    ∃ (i : Q ⟶ R0) (p : R0 ⟶ Q) (w : i ≫ p = 0),
      (maximalCohenMacaulayExactStructure.{0} (ZMod 4)).Conflation (ShortComplex.mk i p w) ∧
        ¬ Nonempty (ShortComplex.mk i p w).Splitting := by
  let Q : (maximalCohenMacaulaySubcategory.{0} (ZMod 4)).FullSubcategory :=
    ⟨FGModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}),
      mem_maximalCohenMacaulaySubcategory_zmod4_quot_span_two⟩
  let R0 : (maximalCohenMacaulaySubcategory.{0} (ZMod 4)).FullSubcategory :=
    ⟨FGModuleCat.of (ZMod 4) (ZMod 4),
      mem_maximalCohenMacaulaySubcategory_self (ZMod 4)
        (TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := ZMod 4))⟩
  have hi : Function.Injective mulTwoFromQuot := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    have hmul : ∀ z : ZMod 4, 2 * z = 0 → ∃ c : ZMod 4, z = 2 * c := by decide
    obtain ⟨c, hc⟩ := hmul x (show (2 : ZMod 4) * x = 0 from hq)
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.mpr ⟨c, hc⟩
  have hex : Function.Exact mulTwoFromQuot (Ideal.span {(2 : ZMod 4)}).mkQ := by
    rw [LinearMap.exact_iff]; ext x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, LinearMap.mem_range]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨(Ideal.span {(2 : ZMod 4)}).mkQ c, hc.symm⟩,
      fun ⟨q, hq⟩ ↦ by obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q; exact ⟨c, hq.symm⟩⟩
  let i : Q ⟶ R0 := ObjectProperty.homMk (FGModuleCat.ofHom mulTwoFromQuot)
  let p : R0 ⟶ Q := ObjectProperty.homMk (FGModuleCat.ofHom (Ideal.span {(2 : ZMod 4)}).mkQ)
  have w : i ≫ p = 0 := ObjectProperty.hom_ext _ (FGModuleCat.hom_ext
    (LinearMap.ext fun q ↦ hex.apply_apply_eq_zero q))
  refine ⟨i, p, w, (maximalCohenMacaulayExactStructure_conflation_iff_function_exact _).mpr
    ⟨hi, Submodule.mkQ_surjective _, hex⟩, fun ⟨σ⟩ ↦ ?_⟩
  let s : (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) →ₗ[ZMod 4] ZMod 4 := σ.s.hom.hom.hom
  have h1 : (Ideal.span {(2 : ZMod 4)}).mkQ (s ((Ideal.span {(2 : ZMod 4)}).mkQ 1)) =
      (Ideal.span {(2 : ZMod 4)}).mkQ 1 :=
    congrArg (fun φ : Q ⟶ Q ↦ φ.hom.hom.hom ((Ideal.span {(2 : ZMod 4)}).mkQ 1)) σ.s_g
  have hq0 : (2 : ZMod 4) • (Ideal.span {(2 : ZMod 4)}).mkQ 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.subset_span rfl
  have h2 : (2 : ZMod 4) * s ((Ideal.span {(2 : ZMod 4)}).mkQ 1) = 0 := by
    change (2 : ZMod 4) • s ((Ideal.span {(2 : ZMod 4)}).mkQ 1) = 0
    rw [← map_smul, hq0, map_zero]
  have hy : s ((Ideal.span {(2 : ZMod 4)}).mkQ 1) - 1 ∈ Ideal.span {(2 : ZMod 4)} := by
    rw [← Submodule.Quotient.mk_eq_zero]; simpa [Submodule.mkQ_apply, sub_eq_zero] using h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy
  exact (by decide : ∀ y c : ZMod 4, 2 * y = 0 → y - 1 = 2 * c → False) _ c h2 hc

end FGModuleCat

/-- Non-vacuity witness for `IsLocalRing.exists_ker_linearEquiv_minimalFirstSyzygy_prod_free`:
the non-minimal surjection `ZMod 4 × ZMod 4 → ZMod 4 ⧸ (2)` via the first projection has kernel
splitting as `MinimalFirstSyzygy × (Fin k → ZMod 4)`. -/
theorem IsLocalRing.exists_ker_linearEquiv_zmod4_fst_witness :
    ∃ k : ℕ, Nonempty
      (↥(LinearMap.ker ((Ideal.span {(2 : ZMod 4)}).mkQ.comp
        (LinearMap.fst (ZMod 4) (ZMod 4) (ZMod 4)))) ≃ₗ[ZMod 4]
        IsLocalRing.MinimalFirstSyzygy (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) ×
          (Fin k → ZMod 4)) :=
  IsLocalRing.exists_ker_linearEquiv_minimalFirstSyzygy_prod_free
    ((Submodule.mkQ_surjective _).comp LinearMap.fst_surjective)

/-- Concrete witness for `Module.IsMaximalCohenMacaulay.associatedPrimes_subset_minimalPrimes`:
over `ZMod 4`, every associated prime of `ZMod 4 ⧸ (2)` is a minimal prime of `ZMod 4`. -/
theorem Module.associatedPrimes_zmod4_quot_span_two_subset_minimalPrimes :
    associatedPrimes (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) ⊆ minimalPrimes (ZMod 4) :=
  IsLocalRing.isMaximalCohenMacaulay_zmod4_quot_span_two.associatedPrimes_subset_minimalPrimes

end ConcreteWitnesses
