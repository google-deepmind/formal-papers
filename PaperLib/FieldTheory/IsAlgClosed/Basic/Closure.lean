module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import TauCeti.FieldTheory.RealClosure.Complexification

import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import Mathlib.FieldTheory.Isaacs
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Algebraic Closures, Lattice Stability, and Real-Closed Complexification

This module extends `Mathlib.FieldTheory.IsAlgClosed.Basic`, `Mathlib.FieldTheory.IsSepClosed`,
`Mathlib.FieldTheory.PurelyInseparable.PerfectClosure`, and `TauCeti.FieldTheory.RealClosure` with:

1. **Algebraic closures, five-way `IsAlgClosure.tfae`, rigidity, and separable–inseparable
   decomposition**:
   tower laws (`IsAlgClosure.tower_top`, `isAlgClosure_tower_iff`), five-way `IsAlgClosure.tfae`,
   range identification (`IsAlgClosure.fieldRange_algHom_eq_algebraicClosure`), bijectivity and
   equivalence upgrade of homomorphisms between algebraic closures (`IsAlgClosure.algHom_bijective`,
   `IsAlgClosure.algEquivOfAlgHom`, `IsAlgClosure.algHomEquivAlgEquiv`), perfection criteria for
   separable closures (`IsSepClosure.isAlgClosed_iff_perfectField`,
   `SeparableClosure.isAlgClosed_iff_perfectField`), separable–inseparable decomposition
   (`perfectClosure.isAlgClosure`, `perfectClosure.isSepClosure`, `perfectClosure.isGalois`,
   `separableClosure_sup_perfectClosure_eq_top`,
   `separableClosure_sup_perfectClosure_eq_algebraicClosure`), and automorphism restriction
   (`IsAlgClosure.autRestrictSeparableClosureMulEquiv`).
2. **Subfield and intermediate-field lattice stability**:
   root closure (`IsAlgClosed.mem_subfield_of_isRoot_map`,
   `IsAlgClosed.mem_intermediateField_of_isRoot_map`), stability under nonempty infima and nonempty
   directed suprema, minimality of `algebraicClosure F E`
   (`IntermediateField.isLeast_isAlgClosed_algebraicClosure`,
   `IntermediateField.sInf_isAlgClosed_eq_algebraicClosure`), and sharpness of `[Nonempty ι]` on
   `ℚ` (`IsAlgClosed.not_isAlgClosed_iInf_empty_rat`, `IsAlgClosed.not_isAlgClosed_iSup_empty_rat`).
3. **Real-closed complexification bridge**:
   coordinate compatibility for `QuadraticAlgebra.equivComplex`, algebraic closure of real closed
   fields via `QuadraticAlgebra R (-1) 0` (`IsRealClosed.isAlgClosure_quadraticAlgebra`,
   `IsRealClosed.algEquivComplexOfIsAlgClosure`, `IsAlgClosure.real_complex`).

## Main declarations

- `IsAlgClosure.tower_top`, `isAlgClosure_tower_iff`, `IsAlgClosure.tfae`,
  `IsAlgClosure.iff_isAlgebraic_and_forall_splits`,
  `IsAlgClosure.iff_isAlgebraic_and_forall_monic_irreducible_splits`,
  `IsAlgClosure.fieldRange_algHom_eq_algebraicClosure`, `IsAlgClosure.algHom_bijective`,
  `IsAlgClosure.algEquivOfAlgHom`, `IsAlgClosure.algHomEquivAlgEquiv`,
  `IsSepClosure.isAlgClosed_iff_perfectField`, `IsSepClosure.isAlgClosure_iff_perfectField`,
  `SeparableClosure.isAlgClosed_iff_perfectField`, `perfectClosure.isAlgClosure`,
  `perfectClosure.isSepClosure`, `perfectClosure.isGalois`,
  `separableClosure_sup_perfectClosure_eq_top`,
  `separableClosure_sup_perfectClosure_eq_algebraicClosure`,
  `IsAlgClosure.autRestrictSeparableClosureMulEquiv`
- `IsAlgClosed.mem_subfield_of_isRoot_map`, `IsAlgClosed.mem_intermediateField_of_isRoot_map`,
  `IsAlgClosed.subfield_iInf`, `IsAlgClosed.subfield_sInf`, `IsAlgClosed.subfield_inf`,
  `IsAlgClosed.intermediateField_iInf`, `IsAlgClosed.intermediateField_sInf`,
  `IsAlgClosed.intermediateField_inf`, `IsAlgClosed.subfield_iSup_directed`,
  `IsAlgClosed.subfield_sSup_directedOn`, `IsAlgClosed.intermediateField_iSup_directed`,
  `IsAlgClosed.intermediateField_sSup_directedOn`,
  `IntermediateField.isAlgClosed_iff_forall_isAlgebraic_mem`,
  `IntermediateField.algebraicClosure_le_of_isAlgClosed`,
  `IntermediateField.isLeast_isAlgClosed_algebraicClosure`,
  `IntermediateField.sInf_isAlgClosed_eq_algebraicClosure`,
  `IsAlgClosed.not_isAlgClosed_iInf_empty_rat`, `IsAlgClosed.not_isAlgClosed_iSup_empty_rat`
- `QuadraticAlgebra.equivComplex_apply`, `QuadraticAlgebra.equivComplex_symm_apply`,
  `QuadraticAlgebra.re_equivComplex_symm`, `QuadraticAlgebra.im_equivComplex_symm`,
  `QuadraticAlgebra.equivComplex_omega`, `QuadraticAlgebra.equivComplex_symm_I`,
  `IsRealClosed.isAlgClosure_quadraticAlgebra`, `IsRealClosed.algEquivComplexOfIsAlgClosure`,
  `IsRealClosed.nonempty_algEquiv_quadraticAlgebra_of_isAlgClosure`, `IsAlgClosure.real_complex`
-/

@[expose] public section

universe u

open Module Polynomial IntermediateField

/-! ### 1. Algebraic closures, rigidity, separable–inseparable decomposition, and restriction -/

section ClosureDecomposition

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

namespace perfectClosure

/-- An algebraic closure `E` of `F` is also an algebraic closure of the relative perfect closure
`perfectClosure F E`. -/
instance isAlgClosure [IsAlgClosure F E] :
    IsAlgClosure (perfectClosure F E) E :=
  ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) (perfectClosure F E)⟩

/-- An algebraic closure `E` of `F` is a separable closure of the relative perfect closure
`perfectClosure F E`. -/
instance isSepClosure [IsAlgClosure F E] :
    IsSepClosure (perfectClosure F E) E :=
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  inferInstance

/-- Over the relative perfect closure `perfectClosure F E`, any algebraic closure `E` of `F` is a
Galois extension. -/
instance isGalois [IsAlgClosure F E] :
    IsGalois (perfectClosure F E) E :=
  inferInstance

end perfectClosure

/-- Inside an algebraic closure `E / F`, the compositum of the relative separable closure
`separableClosure F E` and the relative perfect closure `perfectClosure F E` equals the whole field
`⊤`. -/
theorem separableClosure_sup_perfectClosure_eq_top [IsAlgClosure F E] :
    separableClosure F E ⊔ perfectClosure F E = ⊤ := by
  set L : IntermediateField F E := separableClosure F E ⊔ perfectClosure F E
  let _ : Algebra (separableClosure F E) L :=
    (IntermediateField.inclusion (le_sup_left : separableClosure F E ≤ L)).toAlgebra
  let _ : Algebra (perfectClosure F E) L :=
    (IntermediateField.inclusion (le_sup_right : perfectClosure F E ≤ L)).toAlgebra
  have : IsScalarTower (separableClosure F E) L E := .of_algebraMap_eq' rfl
  have : IsScalarTower (perfectClosure F E) L E := .of_algebraMap_eq' rfl
  have : IsPurelyInseparable L E :=
    IsPurelyInseparable.tower_top (separableClosure F E) L E
  have : Algebra.IsSeparable L E :=
    Algebra.isSeparable_tower_top_of_isSeparable (perfectClosure F E) L E
  exact top_unique fun x _ ↦ by
    obtain ⟨y, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable L E x
    exact y.property

/-- Inside any algebraically closed extension `E` of `F`, the compositum of the relative separable
closure `separableClosure F E` and the relative perfect closure `perfectClosure F E` equals the
relative algebraic closure `algebraicClosure F E`. -/
theorem separableClosure_sup_perfectClosure_eq_algebraicClosure [IsAlgClosed E] :
    separableClosure F E ⊔ perfectClosure F E = algebraicClosure F E := by
  set A := algebraicClosure F E
  have htop := separableClosure_sup_perfectClosure_eq_top F A
  have hmap := congrArg (IntermediateField.map A.val) htop
  rw [IntermediateField.map_sup] at hmap
  have hAtop : (⊤ : IntermediateField F A).map A.val = A := by
    ext x
    simp [IntermediateField.mem_map]
  have hS : (separableClosure F A).map A.val = separableClosure F E :=
    le_antisymm (separableClosure.map_le_of_algHom A.val) fun x hx ↦
      ⟨⟨x, mem_algebraicClosure_iff'.mpr hx.isIntegral⟩,
        (map_mem_separableClosure_iff A.val).mp hx, rfl⟩
  have hP : (perfectClosure F A).map A.val = perfectClosure F E :=
    le_antisymm (perfectClosure.map_le_of_algHom A.val) fun x hx ↦
      ⟨⟨x, mem_algebraicClosure_iff'.mpr <| IntermediateField.isIntegral_iff.mp <|
        IsPurelyInseparable.isIntegral' F (⟨x, hx⟩ : perfectClosure F E)⟩,
        (map_mem_perfectClosure_iff A.val).mp hx, rfl⟩
  rwa [hS, hP, hAtop] at hmap

end ClosureDecomposition

section TowerAndSeparableClosure

/-- A separable closure `K` of a field `F` is algebraically closed if and only if `F` is perfect. -/
theorem IsSepClosure.isAlgClosed_iff_perfectField (F K : Type*) [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] : IsAlgClosed K ↔ PerfectField F :=
  ⟨fun _ ↦ perfectField_of_isSeparable_of_perfectField_top F K,
    fun _ ↦ (IsSepClosure.isAlgClosure_of_perfectField F K).isAlgClosed⟩

/-- A separable closure `K` of a field `F` is an algebraic closure of `F` if and only if `F` is
perfect. -/
theorem IsSepClosure.isAlgClosure_iff_perfectField (F K : Type*) [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] : IsAlgClosure F K ↔ PerfectField F :=
  ⟨fun h ↦ (IsSepClosure.isAlgClosed_iff_perfectField F K).mp h.isAlgClosed,
    fun _ ↦ IsSepClosure.isAlgClosure_of_perfectField F K⟩

/-- The absolute separable closure of a field `F` is algebraically closed if and only if `F` is
perfect. -/
theorem SeparableClosure.isAlgClosed_iff_perfectField (F : Type*) [Field F] :
    IsAlgClosed (SeparableClosure F) ↔ PerfectField F :=
  IsSepClosure.isAlgClosed_iff_perfectField F (SeparableClosure F)

/-- In any tower of fields `F ⊆ L ⊆ Ω`, `Ω` is an algebraic closure of `F` if and only if `L / F`
is algebraic and `Ω` is an algebraic closure of `L`. -/
theorem isAlgClosure_tower_iff {F L Ω : Type*} [Field F] [Field L] [Field Ω]
    [Algebra F L] [Algebra L Ω] [Algebra F Ω] [IsScalarTower F L Ω] :
    IsAlgClosure F Ω ↔ Algebra.IsAlgebraic F L ∧ IsAlgClosure L Ω :=
  ⟨fun _ ↦ ⟨Algebra.IsAlgebraic.tower_bot F L Ω,
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) L⟩⟩,
    fun ⟨_, _⟩ ↦ IsAlgClosure.ofAlgebraic F L Ω⟩

end TowerAndSeparableClosure

namespace IsAlgClosure

/-- **Tower permanence for algebraic closures**: if `E` is an algebraic closure of `K` and
`K ⊆ L ⊆ E` is a tower of field extensions, then `E` is also an algebraic closure of `L`. -/
theorem tower_top (K L E : Type*) [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    [Algebra L E] [IsScalarTower K L E] [IsAlgClosure K E] : IsAlgClosure L E where
  isAlgClosed := IsAlgClosure.isAlgClosed K
  isAlgebraic := Algebra.IsAlgebraic.tower_top (K := K) L

/-- **Five-way characterization of algebraic closures** (`K Ω : Type u`):
1. `IsAlgClosure K Ω`;
2. `IsAlgClosed Ω ∧ Algebra.IsAlgebraic K Ω`;
3. `Ω / K` is algebraic and every monic irreducible polynomial in `K[X]` splits in `Ω[X]`;
4. `Ω / K` is algebraic and every irreducible polynomial in `K[X]` has a root in `Ω`;
5. `Ω / K` is algebraic and every algebraic extension `E : Type u` of `K` embeds into `Ω` over `K`.
-/
theorem tfae (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] :
    [IsAlgClosure K Ω,
      IsAlgClosed Ω ∧ Algebra.IsAlgebraic K Ω,
      Algebra.IsAlgebraic K Ω ∧
        ∀ p : K[X], p.Monic → Irreducible p → (p.map (algebraMap K Ω)).Splits,
      Algebra.IsAlgebraic K Ω ∧ ∀ p : K[X], Irreducible p → ∃ x : Ω, aeval x p = 0,
      Algebra.IsAlgebraic K Ω ∧
        ∀ (E : Type u) [Field E] [Algebra K E] [Algebra.IsAlgebraic K E],
          Nonempty (E →ₐ[K] Ω)].TFAE := by
  tfae_have 1 ↔ 2 := isAlgClosure_iff K Ω
  tfae_have 2 → 3 := fun ⟨hΩ, halg⟩ ↦ ⟨halg, fun p _ _ ↦ hΩ.splits _⟩
  tfae_have 3 → 1 := fun ⟨halg, hspl⟩ ↦ IsAlgClosure.of_splits hspl
  tfae_have 2 → 4 := fun ⟨_, halg⟩ ↦
    ⟨halg, fun p hp ↦ IsAlgClosed.exists_aeval_eq_zero Ω p (degree_pos_of_irreducible hp).ne'⟩
  tfae_have 4 → 1 := fun ⟨_, hroot⟩ ↦ IsAlgClosure.of_exists_root fun p _ hp ↦ hroot p hp
  tfae_have 2 → 5 := fun ⟨_, halg⟩ ↦ ⟨halg, fun E _ _ _ ↦ ⟨IsAlgClosed.lift⟩⟩
  tfae_have 5 → 2 := by
    rintro ⟨halg, huniv⟩
    obtain ⟨φ⟩ := huniv (AlgebraicClosure K)
    let _ : Algebra (AlgebraicClosure K) Ω := φ.toRingHom.toAlgebra
    have : IsScalarTower K (AlgebraicClosure K) Ω :=
      .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
    have : Algebra.IsAlgebraic (AlgebraicClosure K) Ω :=
      Algebra.IsAlgebraic.tower_top (K := K) (A := Ω) (AlgebraicClosure K)
    have hbij : Function.Bijective φ := IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact ⟨(RingEquiv.ofBijective φ.toRingHom hbij).isAlgClosed, halg⟩
  tfae_finish

/-- A field extension `L / K` is an algebraic closure if and only if it is algebraic and every
polynomial in `K[X]` splits in `L[X]`. -/
theorem iff_isAlgebraic_and_forall_splits (K L : Type*) [Field K] [Field L] [Algebra K L] :
    IsAlgClosure K L ↔
      Algebra.IsAlgebraic K L ∧ ∀ p : K[X], (p.map (algebraMap K L)).Splits :=
  ⟨fun h ↦ ⟨h.isAlgebraic, fun _ ↦ h.isAlgClosed.splits _⟩,
    fun ⟨_, hspl⟩ ↦ IsAlgClosure.of_splits fun p _ _ ↦ hspl p⟩

/-- A field extension `L / K` is an algebraic closure if and only if it is algebraic and every
monic irreducible polynomial in `K[X]` splits in `L[X]`. -/
theorem iff_isAlgebraic_and_forall_monic_irreducible_splits (K L : Type*) [Field K] [Field L]
    [Algebra K L] :
    IsAlgClosure K L ↔
      Algebra.IsAlgebraic K L ∧ ∀ p : K[X], p.Monic → Irreducible p →
        (p.map (algebraMap K L)).Splits :=
  ⟨fun h ↦ ⟨h.isAlgebraic, fun _ _ _ ↦ h.isAlgClosed.splits _⟩,
    fun ⟨_, hspl⟩ ↦ IsAlgClosure.of_splits hspl⟩

/-- Every `K`-algebra embedding `φ : L →ₐ[K] Ω` from an algebraic closure `L` of `K` into any
field extension `Ω` of `K` has image equal to the relative algebraic closure
`algebraicClosure K Ω`. -/
theorem fieldRange_algHom_eq_algebraicClosure {K L Ω : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosure K L] [Field Ω] [Algebra K Ω] (φ : L →ₐ[K] Ω) :
    φ.fieldRange = algebraicClosure K Ω := by
  have hle : φ.fieldRange ≤ algebraicClosure K Ω := by
    rintro _ ⟨x, rfl⟩
    exact mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom φ)
  refine le_antisymm hle fun x hx ↦ ?_
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed φ.fieldRange := (AlgEquiv.ofInjectiveField φ).isAlgClosed
  let _ : Algebra φ.fieldRange (algebraicClosure K Ω) := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower K φ.fieldRange (algebraicClosure K Ω) := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic φ.fieldRange (algebraicClosure K Ω) :=
    Algebra.IsAlgebraic.tower_top (K := K) (A := algebraicClosure K Ω) φ.fieldRange
  obtain ⟨y, hy⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := φ.fieldRange) (K := algebraicClosure K Ω)).2 ⟨x, hx⟩
  have hmem : (y : Ω) = x := congrArg Subtype.val hy
  exact hmem ▸ y.property

section Rigidity

variable {R L M : Type*} [CommRing R] [IsDomain R] [Field L] [Field M]
  [Algebra R L] [Algebra R M] [IsTorsionFree R L] [IsTorsionFree R M]

/-- Every `R`-algebra homomorphism between algebraic closures of an integral domain `R` is
bijective. -/
theorem algHom_bijective [IsAlgClosure R L] [IsAlgClosure R M] (f : L →ₐ[R] M) :
    Function.Bijective f := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed R
  exact (IsAlgClosure.isAlgebraic.algHom_bijective₂ f (IsAlgClosed.lift : M →ₐ[R] L)).1

/-- Upgrade any `R`-algebra homomorphism `f : L →ₐ[R] M` between algebraic closures of an
integral domain `R` to an `R`-algebra equivalence `L ≃ₐ[R] M`. -/
noncomputable def algEquivOfAlgHom [IsAlgClosure R L] [IsAlgClosure R M] (f : L →ₐ[R] M) :
    L ≃ₐ[R] M :=
  AlgEquiv.ofBijective f (algHom_bijective f)

/-- Definitional expansion of `IsAlgClosure.algEquivOfAlgHom` via `AlgEquiv.ofBijective`. -/
theorem algEquivOfAlgHom_def [IsAlgClosure R L] [IsAlgClosure R M] (f : L →ₐ[R] M) :
    algEquivOfAlgHom f = AlgEquiv.ofBijective f (algHom_bijective f) :=
  rfl

/-- Applying `IsAlgClosure.algEquivOfAlgHom f` to `x` equals `f x`. -/
@[simp, grind =]
theorem algEquivOfAlgHom_apply [IsAlgClosure R L] [IsAlgClosure R M] (f : L →ₐ[R] M) (x : L) :
    algEquivOfAlgHom f x = f x :=
  rfl

/-- Coercing `IsAlgClosure.algEquivOfAlgHom f` back to an `R`-algebra homomorphism recovers `f`. -/
@[simp]
theorem toAlgHom_algEquivOfAlgHom [IsAlgClosure R L] [IsAlgClosure R M] (f : L →ₐ[R] M) :
    (algEquivOfAlgHom f : L →ₐ[R] M) = f :=
  rfl

/-- The inverse of `IsAlgClosure.algEquivOfAlgHom f` is a left inverse to `f`. -/
@[simp, grind =]
theorem algEquivOfAlgHom_symm_apply_apply [IsAlgClosure R L] [IsAlgClosure R M]
    (f : L →ₐ[R] M) (x : L) : (algEquivOfAlgHom f).symm (f x) = x :=
  (algEquivOfAlgHom f).symm_apply_apply x

/-- The inverse of `IsAlgClosure.algEquivOfAlgHom f` is a right inverse to `f`. -/
@[simp, grind =]
theorem algEquivOfAlgHom_apply_symm_apply [IsAlgClosure R L] [IsAlgClosure R M]
    (f : L →ₐ[R] M) (y : M) : f ((algEquivOfAlgHom f).symm y) = y :=
  (algEquivOfAlgHom f).apply_symm_apply y

/-- Upgrading algebraic-closure homomorphisms to equivalences respects composition. -/
theorem algEquivOfAlgHom_comp {N : Type*} [Field N] [Algebra R N] [IsTorsionFree R N]
    [IsAlgClosure R L] [IsAlgClosure R M] [IsAlgClosure R N]
    (g : M →ₐ[R] N) (f : L →ₐ[R] M) :
    algEquivOfAlgHom (g.comp f) = (algEquivOfAlgHom f).trans (algEquivOfAlgHom g) :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Canonical equivalence between `R`-algebra homomorphisms and `R`-algebra equivalences between
two algebraic closures of an integral domain `R`. -/
noncomputable def algHomEquivAlgEquiv [IsAlgClosure R L] [IsAlgClosure R M] :
    (L →ₐ[R] M) ≃ (L ≃ₐ[R] M) where
  toFun := algEquivOfAlgHom
  invFun := AlgEquiv.toAlgHom
  left_inv _ := rfl
  right_inv _ := AlgEquiv.ext fun _ ↦ rfl

/-- Forward map of `IsAlgClosure.algHomEquivAlgEquiv` sends `f` to `algEquivOfAlgHom f`. -/
@[simp, grind =]
theorem algHomEquivAlgEquiv_apply [IsAlgClosure R L] [IsAlgClosure R M] (f : L →ₐ[R] M) :
    algHomEquivAlgEquiv f = algEquivOfAlgHom f :=
  rfl

/-- Inverse map of `IsAlgClosure.algHomEquivAlgEquiv` coerces an equivalence `e` to `e.toAlgHom`. -/
@[simp, grind =]
theorem algHomEquivAlgEquiv_symm_apply [IsAlgClosure R L] [IsAlgClosure R M] (e : L ≃ₐ[R] M) :
    algHomEquivAlgEquiv.symm e = e.toAlgHom :=
  rfl

end Rigidity

section AutRestriction

variable (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

/-- Canonical group isomorphism `(Ω ≃ₐ[F] Ω) ≃* (separableClosure F Ω ≃ₐ[F] separableClosure F Ω)`
restricting `F`-algebra automorphisms of an algebraic closure `Ω` of `F` to its relative separable
closure `separableClosure F Ω`. -/
noncomputable def autRestrictSeparableClosureMulEquiv :
    (Ω ≃ₐ[F] Ω) ≃* (separableClosure F Ω ≃ₐ[F] separableClosure F Ω) :=
  MulEquiv.ofBijective (AlgEquiv.restrictNormalHom (separableClosure F Ω))
    ⟨fun σ τ h ↦ AlgEquiv.coe_toAlgHom_injective <|
        IsPurelyInseparable.injective_restrictDomain (separableClosure F Ω) Ω F Ω <|
          AlgHom.ext fun x ↦ by
            have hx := congrArg (fun e : separableClosure F Ω ≃ₐ[F] separableClosure F Ω ↦
              (e x : Ω)) h
            rwa [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply] at hx,
      AlgEquiv.restrictNormalHom_surjective Ω⟩

/-- Underlying monoid homomorphism of `IsAlgClosure.autRestrictSeparableClosureMulEquiv`. -/
theorem autRestrictSeparableClosureMulEquiv_def :
    (autRestrictSeparableClosureMulEquiv F Ω :
      (Ω ≃ₐ[F] Ω) →* (separableClosure F Ω ≃ₐ[F] separableClosure F Ω)) =
      AlgEquiv.restrictNormalHom (separableClosure F Ω) :=
  rfl

/-- Applying `IsAlgClosure.autRestrictSeparableClosureMulEquiv` restricts `σ` via
`AlgEquiv.restrictNormalHom`. -/
theorem autRestrictSeparableClosureMulEquiv_apply (σ : Ω ≃ₐ[F] Ω) :
    autRestrictSeparableClosureMulEquiv F Ω σ =
      AlgEquiv.restrictNormalHom (separableClosure F Ω) σ :=
  rfl

variable {F Ω}

/-- The restricted automorphism `autRestrictSeparableClosureMulEquiv F Ω σ` agrees with `σ` on
every element of `separableClosure F Ω`. -/
@[simp, grind =]
theorem coe_autRestrictSeparableClosureMulEquiv_apply (σ : Ω ≃ₐ[F] Ω)
    (x : separableClosure F Ω) :
    (autRestrictSeparableClosureMulEquiv F Ω σ x : Ω) = σ x :=
  AlgEquiv.restrictNormal_commutes σ (separableClosure F Ω) x

/-- Lifting an automorphism `τ` of `separableClosure F Ω` via
`(autRestrictSeparableClosureMulEquiv F Ω).symm` agrees with `τ` on `separableClosure F Ω`. -/
@[simp, grind =]
theorem autRestrictSeparableClosureMulEquiv_symm_apply_coe
    (τ : separableClosure F Ω ≃ₐ[F] separableClosure F Ω) (x : separableClosure F Ω) :
    ((autRestrictSeparableClosureMulEquiv F Ω).symm τ (x : Ω)) = (τ x : Ω) := by
  conv_rhs => rw [← (autRestrictSeparableClosureMulEquiv F Ω).apply_symm_apply τ]
  exact (coe_autRestrictSeparableClosureMulEquiv_apply _ x).symm

end AutRestriction

end IsAlgClosure

/-! ### 2. Lattice stability under nonempty intersections and directed unions -/

namespace IsAlgClosed

section LatticeStability

private def intermediateFieldToSubfieldEquiv {k K : Type*} [Field k] [Field K] [Algebra k K]
    (L : IntermediateField k K) : L ≃+* L.toSubfield where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma not_isAlgClosed_of_linearOrderedField {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ¬ IsAlgClosed K := fun _ ↦ by
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (-1 : K)
  exact not_lt_of_ge (mul_self_nonneg r) (hr ▸ neg_lt_zero.mpr zero_lt_one)

/-- If `F` is an algebraically closed subfield of `K` and `p : F[X]` is nonzero, then every root
of `p.map F.subtype` in `K` already lies in `F`. -/
theorem mem_subfield_of_isRoot_map {K : Type*} [Field K] (F : Subfield K) [IsAlgClosed F]
    {p : F[X]} (hp : p ≠ 0) {x : K} (hx : (p.map F.subtype).IsRoot x) : x ∈ F := by
  have hxmem : x ∈ (p.map F.subtype).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hp)).mpr hx
  rw [(IsAlgClosed.splits p).roots_map F.subtype] at hxmem
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp hxmem
  exact hr ▸ r.property

/-- If `F` is an algebraically closed intermediate field of `K / k` and `p : F[X]` is nonzero, then
every root of `p.map (algebraMap F K)` in `K` already lies in `F`. -/
theorem mem_intermediateField_of_isRoot_map {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) [IsAlgClosed F] {p : F[X]} (hp : p ≠ 0) {x : K}
    (hx : (p.map (algebraMap F K)).IsRoot x) : x ∈ F := by
  have hxmem : x ∈ (p.map (algebraMap F K)).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hp)).mpr hx
  rw [(IsAlgClosed.splits p).roots_map (algebraMap F K)] at hxmem
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp hxmem
  exact hr ▸ r.property

/-- Any nonempty intersection of algebraically closed subfields of a field `K` is algebraically
closed. -/
theorem subfield_iInf {K ι : Type*} [Field K] [Nonempty ι] (F : ι → Subfield K)
    [∀ i, IsAlgClosed (F i)] : IsAlgClosed (⨅ i, F i : Subfield K) := by
  set E : Subfield K := ⨅ i, F i
  refine IsAlgClosed.of_exists_root E fun p _ hirr ↦ ?_
  let i₀ : ι := Classical.arbitrary ι
  have hle₀ : E ≤ F i₀ := iInf_le F i₀
  have hdeg₀ : (p.map (Subfield.inclusion hle₀)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (Subfield.inclusion hle₀).injective]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (p.map (Subfield.inclusion hle₀)) hdeg₀
  have hy₀K : (p.map E.subtype).IsRoot (y₀ : K) := by
    have hcomp : E.subtype = (F i₀).subtype.comp (Subfield.inclusion hle₀) := rfl
    rw [Polynomial.IsRoot.def, hcomp, ← Polynomial.map_map]
    change ((p.map (Subfield.inclusion hle₀)).map (F i₀).subtype).eval ((F i₀).subtype y₀) = 0
    rw [Polynomial.eval_map_apply, hy₀, map_zero]
  have hmem : (y₀ : K) ∈ E := by
    rw [Subfield.mem_iInf]
    intro i
    have hle : E ≤ F i := iInf_le F i
    have hpi_root : ((p.map (Subfield.inclusion hle)).map (F i).subtype).IsRoot (y₀ : K) := by
      have hcomp : (F i).subtype.comp (Subfield.inclusion hle) = E.subtype := rfl
      rwa [Polynomial.map_map, hcomp]
    exact mem_subfield_of_isRoot_map (F i) (Polynomial.map_ne_zero hirr.ne_zero) hpi_root
  refine ⟨⟨(y₀ : K), hmem⟩, E.subtype.injective ?_⟩
  rw [map_zero, ← Polynomial.eval_map_apply]
  exact hy₀K

/-- Any nonempty set-theoretic intersection of algebraically closed subfields of `K` is
algebraically closed. -/
theorem subfield_sInf {K : Type*} [Field K] {S : Set (Subfield K)} (hS : S.Nonempty)
    (hclosed : ∀ F ∈ S, IsAlgClosed F) : IsAlgClosed (sInf S : Subfield K) := by
  have : Nonempty S := hS.to_subtype
  have : ∀ F : S, IsAlgClosed (F : Subfield K) := fun F ↦ hclosed F.val F.property
  have := subfield_iInf (fun F : S ↦ (F : Subfield K))
  exact (RingEquiv.subfieldCongr (by rw [sInf_eq_iInf, iInf_subtype'])).isAlgClosed

/-- The intersection of two algebraically closed subfields of `K` is algebraically closed. -/
theorem subfield_inf {K : Type*} [Field K] (F G : Subfield K) [IsAlgClosed F] [IsAlgClosed G] :
    IsAlgClosed (F ⊓ G : Subfield K) := by
  let H : Bool → Subfield K := fun b ↦ bif b then F else G
  have : ∀ b : Bool, IsAlgClosed (H b) := fun b ↦ by cases b <;> assumption
  have := subfield_iInf H
  have heq : (⨅ b : Bool, H b) = F ⊓ G :=
    le_antisymm (le_inf (iInf_le H true) (iInf_le H false))
      (le_iInf fun b ↦ by cases b <;> simp [H])
  exact (RingEquiv.subfieldCongr heq).isAlgClosed

/-- Any nonempty intersection of algebraically closed intermediate fields of `K / k` is
algebraically closed. -/
theorem intermediateField_iInf {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Nonempty ι]
    (F : ι → IntermediateField k K) [∀ i, IsAlgClosed (F i)] :
    IsAlgClosed (⨅ i, F i : IntermediateField k K) := by
  have : ∀ i, IsAlgClosed (F i).toSubfield :=
    fun i ↦ (intermediateFieldToSubfieldEquiv (F i)).isAlgClosed
  have := subfield_iInf (fun i ↦ (F i).toSubfield)
  have heq : (⨅ i, (F i).toSubfield : Subfield K) = (⨅ i, F i).toSubfield := by ext x; simp
  exact ((RingEquiv.subfieldCongr heq).trans
    (intermediateFieldToSubfieldEquiv (⨅ i, F i)).symm).isAlgClosed

/-- Any nonempty set-theoretic intersection of algebraically closed intermediate fields of `K / k`
is algebraically closed. -/
theorem intermediateField_sInf {k K : Type*} [Field k] [Field K] [Algebra k K]
    {S : Set (IntermediateField k K)} (hS : S.Nonempty) (hclosed : ∀ F ∈ S, IsAlgClosed F) :
    IsAlgClosed (sInf S : IntermediateField k K) := by
  have : Nonempty S := hS.to_subtype
  have : ∀ F : S, IsAlgClosed (F : IntermediateField k K) := fun F ↦ hclosed F.val F.property
  have := intermediateField_iInf (fun F : S ↦ (F : IntermediateField k K))
  exact (IntermediateField.equivOfEq (by rw [sInf_eq_iInf, iInf_subtype'])).isAlgClosed

/-- The intersection of two algebraically closed intermediate fields of `K / k` is algebraically
closed. -/
theorem intermediateField_inf {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F G : IntermediateField k K) [IsAlgClosed F] [IsAlgClosed G] :
    IsAlgClosed (F ⊓ G : IntermediateField k K) := by
  let H : Bool → IntermediateField k K := fun b ↦ bif b then F else G
  have : ∀ b : Bool, IsAlgClosed (H b) := fun b ↦ by cases b <;> assumption
  have := intermediateField_iInf H
  have heq : (⨅ b : Bool, H b) = F ⊓ G :=
    le_antisymm (le_inf (iInf_le H true) (iInf_le H false))
      (le_iInf fun b ↦ by cases b <;> simp [H])
  exact (IntermediateField.equivOfEq heq).isAlgClosed

private lemma exists_mem_of_finset_mem_iSup_directed {K ι : Type*} [Field K] [Nonempty ι]
    {F : ι → Subfield K} (hdir : Directed (· ≤ ·) F) (s : Finset ℕ) (f : ℕ → K)
    (hf : ∀ n ∈ s, f n ∈ (⨆ i, F i : Subfield K)) :
    ∃ i : ι, ∀ n ∈ s, f n ∈ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s _ ih =>
    obtain ⟨i, hi⟩ := ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn)
    have ha_mem : f a ∈ ((⨆ j, F j : Subfield K) : Set K) := hf a (Finset.mem_insert_self a s)
    rw [Subfield.coe_iSup_of_directed hdir, Set.mem_iUnion] at ha_mem
    obtain ⟨j, hj⟩ := ha_mem
    obtain ⟨k, hik, hjk⟩ := hdir i j
    refine ⟨k, fun n hn ↦ ?_⟩
    rcases Finset.mem_insert.mp hn with rfl | hns
    · exact hjk hj
    · exact hik (hi n hns)

/-- Any nonempty directed union of algebraically closed subfields of a field `K` is algebraically
closed. -/
theorem subfield_iSup_directed {K ι : Type*} [Field K] [Nonempty ι] {F : ι → Subfield K}
    (hdir : Directed (· ≤ ·) F) [∀ i, IsAlgClosed (F i)] :
    IsAlgClosed (⨆ i, F i : Subfield K) := by
  set E : Subfield K := ⨆ i, F i
  refine IsAlgClosed.of_exists_root E fun p _ hirr ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_of_finset_mem_iSup_directed hdir p.support
    (fun n ↦ (p.coeff n : K)) (fun n _ ↦ (p.coeff n).property)
  have hcoeff : ∀ n : ℕ, (p.coeff n : K) ∈ F i := fun n ↦ by
    by_cases hn : n ∈ p.support
    · exact hi n hn
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact (F i).zero_mem
  let q : (F i)[X] := ∑ n ∈ p.support, Polynomial.monomial n ⟨(p.coeff n : K), hcoeff n⟩
  have hle : F i ≤ E := le_iSup F i
  have hq_map : q.map (Subfield.inclusion hle) = p := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [p.as_sum_support]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.map_monomial]
    rfl
  have hq_deg : q.degree ≠ 0 := by
    rw [← Polynomial.degree_map_eq_of_injective (Subfield.inclusion hle).injective, hq_map]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hq_deg
  refine ⟨Subfield.inclusion hle y, ?_⟩
  rw [← hq_map, Polynomial.eval_map_apply]
  simpa [Polynomial.IsRoot.def] using congrArg (Subfield.inclusion hle) hy

/-- Any nonempty directed set-theoretic union of algebraically closed subfields of `K` is
algebraically closed. -/
theorem subfield_sSup_directedOn {K : Type*} [Field K] {S : Set (Subfield K)} (hS : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) (hclosed : ∀ F ∈ S, IsAlgClosed F) :
    IsAlgClosed (sSup S : Subfield K) := by
  have : Nonempty S := hS.to_subtype
  have : ∀ F : S, IsAlgClosed (F : Subfield K) := fun F ↦ hclosed F.val F.property
  have := subfield_iSup_directed hdir.directed_val
  exact (RingEquiv.subfieldCongr (by rw [sSup_eq_iSup, iSup_subtype'])).isAlgClosed

/-- Any nonempty directed union of algebraically closed intermediate fields of `K / k` is
algebraically closed. -/
theorem intermediateField_iSup_directed {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    [Nonempty ι] {F : ι → IntermediateField k K} (hdir : Directed (· ≤ ·) F)
    [∀ i, IsAlgClosed (F i)] : IsAlgClosed (⨆ i, F i : IntermediateField k K) := by
  have : ∀ i, IsAlgClosed (F i).toSubfield :=
    fun i ↦ (intermediateFieldToSubfieldEquiv (F i)).isAlgClosed
  have hdir' : Directed (· ≤ ·) (fun i ↦ (F i).toSubfield) := fun i j ↦ hdir i j
  have := subfield_iSup_directed hdir'
  have heq : (⨆ i, (F i).toSubfield : Subfield K) = (⨆ i, F i).toSubfield :=
    SetLike.coe_injective <| by
      rw [Subfield.coe_iSup_of_directed hdir']
      exact (IntermediateField.coe_iSup_of_directed hdir).symm
  exact ((RingEquiv.subfieldCongr heq).trans
    (intermediateFieldToSubfieldEquiv (⨆ i, F i)).symm).isAlgClosed

/-- Any nonempty directed set-theoretic union of algebraically closed intermediate fields of
`K / k` is algebraically closed. -/
theorem intermediateField_sSup_directedOn {k K : Type*} [Field k] [Field K] [Algebra k K]
    {S : Set (IntermediateField k K)} (hS : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S)
    (hclosed : ∀ F ∈ S, IsAlgClosed F) : IsAlgClosed (sSup S : IntermediateField k K) := by
  have : Nonempty S := hS.to_subtype
  have : ∀ F : S, IsAlgClosed (F : IntermediateField k K) := fun F ↦ hclosed F.val F.property
  have := intermediateField_iSup_directed hdir.directed_val
  exact (IntermediateField.equivOfEq (by rw [sSup_eq_iSup, iSup_subtype'])).isAlgClosed

/-- Sharpness witness for `[Nonempty ι]` in `IsAlgClosed.subfield_iInf`: the empty intersection
of subfields of `ℚ` is `⊤ ≃+* ℚ`, which is not algebraically closed. -/
theorem not_isAlgClosed_iInf_empty_rat :
    ¬ IsAlgClosed (⨅ _ : Empty, (⊥ : Subfield ℚ) : Subfield ℚ) := by
  intro h
  have htop : (⨅ _ : Empty, (⊥ : Subfield ℚ) : Subfield ℚ) = ⊤ := iInf_of_empty _
  have : IsAlgClosed ℚ :=
    ((RingEquiv.subfieldCongr htop).trans Subfield.topEquiv).isAlgClosed
  exact not_isAlgClosed_of_linearOrderedField (K := ℚ) ‹_›

/-- Sharpness witness for `[Nonempty ι]` in `IsAlgClosed.intermediateField_iSup_directed`: the
empty supremum of intermediate fields of `AlgebraicClosure ℚ / ℚ` is `⊥ ≃ₐ[ℚ] ℚ`, which is not
algebraically closed. -/
theorem not_isAlgClosed_iSup_empty_rat :
    ¬ IsAlgClosed
      (⨆ _ : Empty, (⊤ : IntermediateField ℚ (AlgebraicClosure ℚ)) :
        IntermediateField ℚ (AlgebraicClosure ℚ)) := by
  intro h
  have hbot :
      (⨆ _ : Empty, (⊤ : IntermediateField ℚ (AlgebraicClosure ℚ)) :
        IntermediateField ℚ (AlgebraicClosure ℚ)) = ⊥ := iSup_of_empty _
  have : IsAlgClosed ℚ :=
    ((IntermediateField.equivOfEq hbot).trans
      (IntermediateField.botEquiv (F := ℚ) (E := AlgebraicClosure ℚ))).isAlgClosed
  exact not_isAlgClosed_of_linearOrderedField (K := ℚ) ‹_›

end LatticeStability

end IsAlgClosed

namespace IntermediateField

/-- An intermediate field `L` of an algebraically closed extension `Ω / K` is algebraically
closed if and only if every element of `Ω` algebraic over `L` already lies in `L`. -/
theorem isAlgClosed_iff_forall_isAlgebraic_mem {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) :
    IsAlgClosed L ↔ ∀ x : Ω, IsAlgebraic L x → x ∈ L := by
  refine ⟨fun _ x hx ↦ ?_, fun h ↦ IsAlgClosed.of_exists_root L fun p _ hirr ↦ ?_⟩
  · have hdeg : (minpoly L x).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hx.isIntegral)
    obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one L x hdeg
    exact hy ▸ y.property
  · obtain ⟨x, hx⟩ :=
      IsAlgClosed.exists_aeval_eq_zero Ω p (Polynomial.degree_pos_of_irreducible hirr).ne'
    refine ⟨⟨x, h x ⟨p, hirr.ne_zero, hx⟩⟩, (algebraMap L Ω).injective ?_⟩
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.aeval_def]
    exact hx

/-- Every algebraically closed intermediate field `L` of an extension `E / F` contains the relative
algebraic closure `algebraicClosure F E`. -/
theorem algebraicClosure_le_of_isAlgClosed {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) [IsAlgClosed L] :
    algebraicClosure F E ≤ L :=
  fun _ hx ↦ (mem_algebraicClosure_iff'.mp hx).mem_intermediateField_of_minpoly_splits
    (IsAlgClosed.splits _)

/-- Inside an algebraically closed ambient field `E`, `algebraicClosure F E` is the least
algebraically closed intermediate field of `E / F`. -/
theorem isLeast_isAlgClosed_algebraicClosure (F E : Type*) [Field F] [Field E] [Algebra F E]
    [IsAlgClosed E] :
    IsLeast {L : IntermediateField F E | IsAlgClosed L} (algebraicClosure F E) :=
  ⟨(algebraicClosure.isAlgClosure F E).isAlgClosed,
    fun L hL ↦ @algebraicClosure_le_of_isAlgClosed F E _ _ _ L hL⟩

/-- Inside an algebraically closed extension `E / F`, the infimum of all algebraically closed
intermediate fields equals `algebraicClosure F E`. -/
@[simp]
theorem sInf_isAlgClosed_eq_algebraicClosure (F E : Type*) [Field F] [Field E] [Algebra F E]
    [IsAlgClosed E] :
    sInf {L : IntermediateField F E | IsAlgClosed L} = algebraicClosure F E :=
  (isLeast_isAlgClosed_algebraicClosure F E).csInf_eq

end IntermediateField

/-! ### 3. Real-closed complexification bridge -/

namespace QuadraticAlgebra

/-- Explicit forward evaluation formula for `QuadraticAlgebra.equivComplex`. -/
theorem equivComplex_apply (z : QuadraticAlgebra ℝ (-1) 0) :
    equivComplex z = (z.re : ℂ) + (z.im : ℂ) * Complex.I :=
  Complex.ext (by simp) (by simp)

/-- The real part of `QuadraticAlgebra.equivComplex.symm z` equals `z.re`. -/
@[simp, grind =]
theorem re_equivComplex_symm (z : ℂ) : (equivComplex.symm z).re = z.re := by
  simpa using (re_equivComplex (equivComplex.symm z)).symm

/-- The imaginary part of `QuadraticAlgebra.equivComplex.symm z` equals `z.im`. -/
@[simp, grind =]
theorem im_equivComplex_symm (z : ℂ) : (equivComplex.symm z).im = z.im := by
  simpa using (im_equivComplex (equivComplex.symm z)).symm

/-- Explicit inverse evaluation formula for `QuadraticAlgebra.equivComplex.symm`. -/
theorem equivComplex_symm_apply (z : ℂ) : equivComplex.symm z = ⟨z.re, z.im⟩ :=
  QuadraticAlgebra.ext (re_equivComplex_symm z) (im_equivComplex_symm z)

/-- `QuadraticAlgebra.equivComplex` maps `QuadraticAlgebra.omega` to `Complex.I`. -/
@[simp, grind =]
theorem equivComplex_omega : equivComplex (omega : QuadraticAlgebra ℝ (-1) 0) = Complex.I := by
  rw [equivComplex_apply]
  simp

/-- `QuadraticAlgebra.equivComplex.symm` maps `Complex.I` to `QuadraticAlgebra.omega`. -/
@[simp, grind =]
theorem equivComplex_symm_I : equivComplex.symm Complex.I = omega :=
  equivComplex.injective (by simp)

end QuadraticAlgebra

namespace IsRealClosed

open scoped TauCeti.RealClosure

/-- Over any real closed field `R`, the quadratic complexification `QuadraticAlgebra R (-1) 0` is
an algebraic closure of `R`. -/
theorem isAlgClosure_quadraticAlgebra {R : Type*} [Field R] [IsRealClosed R] :
    IsAlgClosure R (QuadraticAlgebra R (-1) 0) :=
  have : FiniteDimensional R (QuadraticAlgebra R (-1) 0) :=
    Module.finite_of_finrank_eq_succ (QuadraticAlgebra.finrank_eq_two (-1 : R) 0)
  { isAlgClosed := inferInstance
    isAlgebraic := .of_finite R _ }

/-- Every algebraic closure `Ω` of `ℝ` is `ℝ`-algebra isomorphic to `ℂ`. -/
noncomputable def algEquivComplexOfIsAlgClosure (Ω : Type*)
    [Field Ω] [Algebra ℝ Ω] [IsAlgClosure ℝ Ω] : Ω ≃ₐ[ℝ] ℂ :=
  have : IsAlgClosure ℝ (QuadraticAlgebra ℝ (-1) 0) := isAlgClosure_quadraticAlgebra
  (IsAlgClosure.equiv ℝ Ω (QuadraticAlgebra ℝ (-1) 0)).trans QuadraticAlgebra.equivComplex

/-- Any algebraic closure `Ω` of a real closed field `R` is `R`-algebra isomorphic to
`QuadraticAlgebra R (-1) 0`. -/
theorem nonempty_algEquiv_quadraticAlgebra_of_isAlgClosure {R Ω : Type*}
    [Field R] [IsRealClosed R] [Field Ω] [Algebra R Ω] [IsAlgClosure R Ω] :
    Nonempty (Ω ≃ₐ[R] QuadraticAlgebra R (-1) 0) :=
  have : IsAlgClosure R (QuadraticAlgebra R (-1) 0) := isAlgClosure_quadraticAlgebra
  ⟨IsAlgClosure.equiv R Ω (QuadraticAlgebra R (-1) 0)⟩

end IsRealClosed

/-- Positive witness for `IsAlgClosure`: `ℂ` is an algebraic closure of `ℝ`, obtained by
transporting `IsRealClosed.isAlgClosure_quadraticAlgebra` along `QuadraticAlgebra.equivComplex`. -/
theorem IsAlgClosure.real_complex : IsAlgClosure ℝ ℂ :=
  have : IsAlgClosure ℝ (QuadraticAlgebra ℝ (-1) 0) := IsRealClosed.isAlgClosure_quadraticAlgebra
  QuadraticAlgebra.equivComplex.isAlgClosure

end
