module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.IndexPeriod
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.FieldTheory.GaloisCohomology.Cyclic

import TauCeti.Algebra.BrauerGroup.Real
import TauCeti.Algebra.CrossedProduct.BaseChange.Algebra
import TauCeti.Algebra.CrossedProduct.Cyclic
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.Algebra.CrossedProduct.Splitting.Class
import TauCeti.RingTheory.Norm.Complex

/-!
# Relative Brauer Groups, Cyclic Norm Isomorphism, and Corestriction--Restriction

This module develops the relative Brauer subgroup `Br(L/K) = ker(Br(K) → Br(L))`, unconditional
coprime scalar-extension invariance of the Schur index without separability hypotheses, the
crossed-product cohomology isomorphism `H²(Gal(L/K), Lˣ) ≃+ Additive Br(L/K)` for finite Galois
extensions, Albert's norm criterion and the cyclic norm quotient isomorphism
`Kˣ / N_{L/K}(Lˣ) ≃* Br(L/K)`, the concrete real-complex witness recovering `[ℍ[ℝ]]`, and algebraic
Brauer corestriction `Br(L) →* Br(K)` satisfying `cores(baseChange x) = x ^ [L : K]`.

## Main declarations

* `TauCeti.subsingleton_brauerGroup_of_isSepClosed` /
  `TauCeti.BrauerGroup.baseChange_eq_one_of_isSepClosed`: triviality of the Brauer group and of
  base change into any separably closed field.
* `TauCeti.BrauerGroup.relativeSubgroup`: the relative Brauer subgroup
  `Br(L/K) = (BrauerGroup.baseChange K L).ker`, with splitting-field characterization, tower
  monotonicity, triviality on `K/K`, fullness over separably and algebraically closed extensions,
  and directed exhaustion across finite Galois subextensions of `SeparableClosure K`.
* `TauCeti.BrauerGroup.coprime_orderOf_iff_coprime_index`,
  `TauCeti.BrauerGroup.index_baseChange_eq_of_coprime`,
  `TauCeti.BrauerGroup.baseChange_eq_one_iff_of_coprime`,
  `TauCeti.Algebra.forall_isUnit_baseChange_of_coprime_deg`: unconditional coprime scalar-extension
  invariance of the Schur index and division-algebra persistence along arbitrary finite extensions.
* `TauCeti.BrauerGroup.crossedProductClass_mem_relativeSubgroup`,
  `TauCeti.BrauerGroup.h2EquivRelativeSubgroup`,
  `TauCeti.BrauerGroup.multiplicativeH2EquivRelativeSubgroup`: canonical group isomorphisms between
  `H²(Gal(L/K), Lˣ)` and `Br(L/K)` for finite Galois extensions `L/K`.
* `TauCeti.BrauerGroup.cyclicBrauerRelHom`, `TauCeti.BrauerGroup.cyclicBrauerHom`,
  `TauCeti.BrauerGroup.cyclicBrauerHom_eq_one_iff`,
  `TauCeti.BrauerGroup.cyclicNormQuotientEquivRelativeSubgroup`: cyclic Brauer homomorphism,
  carry-cocycle characterization, Albert's norm criterion, and norm-quotient isomorphism
  `(Kˣ ⧸ normGroup K L) ≃* relativeSubgroup K L` with element-order preservation.
* `TauCeti.BrauerGroup.cyclicBrauerHom_complex_one`,
  `TauCeti.BrauerGroup.neg_one_notMem_normGroup_real_complex`,
  `TauCeti.BrauerGroup.cyclicBrauerHom_complex_neg_one_eq_quaternion`: active positive and negative
  norm-criterion witnesses for `ℂ/ℝ` at complex conjugation.
* `TauCeti.BrauerGroup.cores`, `TauCeti.BrauerGroup.cores_baseChange`,
  `TauCeti.BrauerGroup.coresOfIsSeparable`, `TauCeti.BrauerGroup.coresOfIsSeparable_baseChange`:
  algebraic Brauer corestriction and restriction--corestriction degree formula.
-/

public section

open scoped TensorProduct Quaternion
open groupCohomology

namespace TauCeti

universe u v

/-! ### Separably closed Brauer triviality -/

/-- Every separably closed field has trivial Brauer group. -/
theorem subsingleton_brauerGroup_of_isSepClosed (K : Type u) [Field K] [IsSepClosed K] :
    Subsingleton (BrauerGroup.{u, v} K) :=
  subsingleton_brauerGroup_of_forall_isSplittingField K fun A ↦
    Algebra.isSplittingField_of_isSepClosed K A K

/-! ### Relative Brauer subgroup and Galois exhaustion -/

namespace BrauerGroup

section RelativeSubgroup

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The **relative Brauer group** `Br(L/K)` of a field extension `L/K` in a common universe,
defined as the kernel `(BrauerGroup.baseChange K L).ker ≤ BrauerGroup K` of scalar extension. -/
def relativeSubgroup : Subgroup (BrauerGroup.{u, u} K) :=
  (baseChange K L).ker

/-- Unfolding equation for `TauCeti.BrauerGroup.relativeSubgroup`. -/
theorem relativeSubgroup_def :
    relativeSubgroup K L = (baseChange K L).ker :=
  (rfl)

/-- Base change of Brauer classes into a separably closed field is the trivial homomorphism. -/
@[simp, grind =]
theorem baseChange_eq_one_of_isSepClosed [IsSepClosed L] :
    baseChange K L = 1 := by
  have := subsingleton_brauerGroup_of_isSepClosed.{u, u} L
  ext x
  exact Subsingleton.elim _ _

/-- Over a separably closed extension `L/K`, the relative Brauer subgroup `Br(L/K)` is all of
`Br(K)`. -/
@[simp, grind =]
theorem relativeSubgroup_eq_top_of_isSepClosed [IsSepClosed L] :
    relativeSubgroup K L = ⊤ := by
  rw [relativeSubgroup_def, baseChange_eq_one_of_isSepClosed, MonoidHom.ker_one]

/-- Over an algebraically closed extension `L/K`, the relative Brauer subgroup `Br(L/K)` is all of
`Br(K)`. -/
theorem relativeSubgroup_eq_top_of_isAlgClosed [IsAlgClosed L] :
    relativeSubgroup K L = ⊤ :=
  relativeSubgroup_eq_top_of_isSepClosed K L

end RelativeSubgroup

section RelativeSubgroupMembership

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- A Brauer class `x : BrauerGroup K` lies in `relativeSubgroup K L` if and only if its base
change to `L` is `1`. -/
@[simp, grind =]
theorem mem_relativeSubgroup_iff {x : BrauerGroup.{u, u} K} :
    x ∈ relativeSubgroup K L ↔ baseChange K L x = 1 :=
  MonoidHom.mem_ker

/-- The Brauer class of `A : CSA K` lies in `relativeSubgroup K L` if and only if `L ⊗[K] A` is
Brauer-trivial over `L`. -/
theorem mk_mem_relativeSubgroup_iff_isBrauerTrivial (A : CSA.{u, u} K) :
    mk A ∈ relativeSubgroup K L ↔ IsBrauerTrivial (CSA.baseChange L A) :=
  mk_mem_ker_baseChange_iff K L A

/-- The Brauer class of a finite-dimensional central simple `K`-algebra `A` lies in
`relativeSubgroup K L` if and only if `L` is a splitting field of `A`. -/
theorem mk_mem_relativeSubgroup_iff_isSplittingField
    {A : Type u} [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    mk (CSA.of K A) ∈ relativeSubgroup K L ↔ Algebra.IsSplittingField K A L :=
  mk_mem_ker_baseChange_iff_isSplittingField K L

/-- Bundled form of `mk_mem_relativeSubgroup_iff_isSplittingField` for `A : CSA K`. -/
theorem mk_csa_mem_relativeSubgroup_iff_isSplittingField (A : CSA.{u, u} K) :
    mk A ∈ relativeSubgroup K L ↔ Algebra.IsSplittingField K A L := by
  have hA : mk A = mk (CSA.of K A) := mk_eq_mk_of_algEquiv (AlgEquiv.refl (R := K) (A₁ := A))
  rw [hA, mk_mem_relativeSubgroup_iff_isSplittingField]

end RelativeSubgroupMembership

section TowerAndSelf

/-- Along any scalar tower of fields `K → L → M`, `Br(L/K) ≤ Br(M/K)`. -/
theorem relativeSubgroup_le_of_tower (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    relativeSubgroup K L ≤ relativeSubgroup K M := by
  intro x hx
  rw [mem_relativeSubgroup_iff] at hx ⊢
  rw [← baseChange_comp K L M, MonoidHom.comp_apply, hx, map_one]

/-- Any `K`-algebra homomorphism `L →ₐ[K] M` between extension fields induces an inclusion
`Br(L/K) ≤ Br(M/K)` of relative Brauer subgroups. -/
theorem relativeSubgroup_le_of_algHom {K L M : Type u} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (f : L →ₐ[K] M) :
    relativeSubgroup K L ≤ relativeSubgroup K M := by
  let _ : Algebra L M := f.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun k ↦ (f.commutes k).symm
  exact relativeSubgroup_le_of_tower K L M

/-- The relative Brauer subgroup `Br(K/K)` of the trivial extension is the trivial subgroup `⊥`. -/
@[simp, grind =]
theorem relativeSubgroup_self (K : Type u) [Field K] :
    relativeSubgroup K K = ⊥ := by
  ext x
  simp

end TowerAndSelf

section CrossedProductSplit

/-- For any finite Galois extension `L/K` and any inhomogeneous `2`-cocycle `c : TwoCocycle K L`,
the crossed-product Brauer class `crossedProductClass c` is split by `L` and therefore belongs to
`relativeSubgroup K L`. -/
theorem crossedProductClass_mem_relativeSubgroup {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (c : TwoCocycle K L) :
    crossedProductClass c ∈ relativeSubgroup K L := by
  rw [mem_relativeSubgroup_iff, baseChange_crossedProductClass (L := L) (E := L) c]
  have hsub : ∀ σ : L ≃ₐ[L] L, σ = 1 := fun σ ↦ AlgEquiv.ext fun x ↦ σ.commutes x
  rw [crossedProductClass_eq_one_iff, TwoCocycle.cohomologous_iff]
  refine ⟨fun _ ↦ (c.restrict L).toFun 1 1, fun σ τ ↦ ?_⟩
  rw [hsub σ, hsub τ, mul_one]
  simp

/-- Directedness of the family of relative Brauer subgroups indexed by finite Galois subextensions
of `SeparableClosure K`: any two finite Galois subextensions `E₁, E₂` lie inside their finite
Galois compositum `E₁ ⊔ E₂` with `Br(E₁/K) ≤ Br((E₁ ⊔ E₂)/K)` and `Br(E₂/K) ≤ Br((E₁ ⊔ E₂)/K)`. -/
theorem exists_galois_superset_relativeSubgroup_le (K : Type u) [Field K]
    (E₁ E₂ : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E₁] [IsGalois K E₁]
    [FiniteDimensional K E₂] [IsGalois K E₂] :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K E)
      (_ : IsGalois K E),
      relativeSubgroup K E₁ ≤ relativeSubgroup K E ∧
        relativeSubgroup K E₂ ≤ relativeSubgroup K E := by
  let E : IntermediateField K (SeparableClosure K) := E₁ ⊔ E₂
  have _ : IsGalois K E := IsGalois.mk
  exact ⟨E, inferInstance, inferInstance,
    relativeSubgroup_le_of_algHom (IntermediateField.inclusion le_sup_left),
    relativeSubgroup_le_of_algHom (IntermediateField.inclusion le_sup_right)⟩

/-- **Galois exhaustion of the Brauer group**: `BrauerGroup K` is the supremum (directed union) of
the relative Brauer subgroups `Br(E/K)` as `E` ranges over finite Galois subextensions of
`SeparableClosure K`. -/
theorem iSup_relativeSubgroup_galois_eq_top (K : Type u) [Field K] :
    (⨆ (E : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K E)
      (_ : IsGalois K E), relativeSubgroup K E) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := exists_galoisCocycle_brauerClass_eq x
  rw [GaloisCocycle.brauerClass_def]
  have hfin : FiniteDimensional K g.extension := inferInstance
  have hgal : IsGalois K g.extension := inferInstance
  exact Subgroup.mem_iSup_of_mem g.extension <| Subgroup.mem_iSup_of_mem hfin <|
    Subgroup.mem_iSup_of_mem hgal (crossedProductClass_mem_relativeSubgroup g.cocycle)

end CrossedProductSplit

/-! ### Unconditional coprime scalar-extension invariance -/

section CoprimeBaseChange

private lemma coprime_iff_of_prime_dvd_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp_iff : ∀ p : ℕ, p.Prime → (p ∣ a ↔ p ∣ b)) (n : ℕ) :
    a.Coprime n ↔ b.Coprime n := by
  have hchar : ∀ {m : ℕ}, 0 < m → (m.Coprime n ↔ ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ∣ n) := by
    intro m hm
    constructor
    · intro hcop p hp hpm hpn
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
    · intro hall
      by_contra hncop
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hncop
      exact hall p hp (hpg.trans (Nat.gcd_dvd_left m n)) (hpg.trans (Nat.gcd_dvd_right m n))
  rw [hchar ha, hchar hb]
  exact forall_congr' fun p ↦ imp_congr_right fun hp ↦ imp_congr_left (hp_iff p hp)

/-- For every Brauer class `x : BrauerGroup K` and every `n : ℕ`, the period `orderOf x` is coprime
to `n` if and only if the Schur index `index x` is coprime to `n`. -/
theorem coprime_orderOf_iff_coprime_index {K : Type u} [Field K] (x : BrauerGroup.{u, u} K)
    (n : ℕ) :
    (_root_.orderOf x).Coprime n ↔ (PaperLib.BrauerGroup.index x).Coprime n :=
  coprime_iff_of_prime_dvd_iff (orderOf_pos x) (PaperLib.BrauerGroup.index_pos x)
    (fun _ hp ↦ (prime_dvd_index_iff_dvd_orderOf hp x).symm) n

/-- **Unconditional coprime scalar-extension invariance of the Schur index**: for any finite field
extension `L/K` (not assumed separable) and any `x : BrauerGroup K` with `index x` coprime to
`[L : K]`, scalar extension to `L` preserves the Schur index. -/
theorem index_baseChange_eq_of_coprime {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : BrauerGroup.{u, u} K}
    (hcop : (PaperLib.BrauerGroup.index x).Coprime (Module.finrank K L)) :
    PaperLib.BrauerGroup.index (baseChange K L x) = PaperLib.BrauerGroup.index x := by
  apply Nat.dvd_antisymm (PaperLib.BrauerGroup.index_baseChange_dvd K L x)
  exact hcop.dvd_of_dvd_mul_left
    (PaperLib.BrauerGroup.index_dvd_finrank_mul_index_baseChange K L x)

/-- Period-coprime form of `index_baseChange_eq_of_coprime`: if `orderOf x` is coprime to `[L : K]`
for a finite (not necessarily separable) extension `L/K`, then
`index (baseChange K L x) = index x`. -/
theorem index_baseChange_eq_of_coprime_orderOf {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : BrauerGroup.{u, u} K}
    (hcop : (_root_.orderOf x).Coprime (Module.finrank K L)) :
    PaperLib.BrauerGroup.index (baseChange K L x) = PaperLib.BrauerGroup.index x :=
  index_baseChange_eq_of_coprime ((coprime_orderOf_iff_coprime_index x _).mp hcop)

/-- Along any finite field extension `L/K` (not assumed separable), a Brauer class `x` whose Schur
index is coprime to `[L : K]` is killed by `baseChange K L` if and only if `x = 1`. -/
theorem baseChange_eq_one_iff_of_coprime {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : BrauerGroup.{u, u} K}
    (hcop : (PaperLib.BrauerGroup.index x).Coprime (Module.finrank K L)) :
    baseChange K L x = 1 ↔ x = 1 := by
  rw [← PaperLib.BrauerGroup.index_eq_one_iff,
    ← PaperLib.BrauerGroup.index_eq_one_iff (x := x), index_baseChange_eq_of_coprime hcop]

/-- Period-coprime form of `baseChange_eq_one_iff_of_coprime`: if `orderOf x` is coprime to
`[L : K]`, then `baseChange K L x = 1 ↔ x = 1`. -/
theorem baseChange_eq_one_iff_of_coprime_orderOf {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : BrauerGroup.{u, u} K}
    (hcop : (_root_.orderOf x).Coprime (Module.finrank K L)) :
    baseChange K L x = 1 ↔ x = 1 :=
  baseChange_eq_one_iff_of_coprime ((coprime_orderOf_iff_coprime_index x _).mp hcop)

end CoprimeBaseChange

end BrauerGroup

namespace Algebra

/-- **Division-algebra persistence under coprime scalar extension**: if `D` is a finite-dimensional
central division `K`-algebra whose degree `deg K D` is coprime to `[L : K]` for a finite (not
necessarily separable) field extension `L/K`, then every nonzero element of `L ⊗[K] D` is a unit. -/
theorem forall_isUnit_baseChange_of_coprime_deg {K L D : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [FiniteDimensional K L] [DivisionRing D] [_root_.Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hcop : (deg K D).Coprime (Module.finrank K L)) :
    ∀ z : L ⊗[K] D, z ≠ 0 → IsUnit z := by
  rw [PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg L (L ⊗[K] D),
    deg_baseChange K L D]
  have hx : PaperLib.BrauerGroup.index (BrauerGroup.mk (CSA.of K D)) = deg K D := by
    rw [PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing]
  have hbc := BrauerGroup.index_baseChange_eq_of_coprime (L := L)
    (x := BrauerGroup.mk (CSA.of K D)) (hx.symm ▸ hcop)
  rwa [BrauerGroup.baseChange_mk, PaperLib.BrauerGroup.index_mk, hx] at hbc

end Algebra

/-! ### Crossed-product cohomology isomorphism for finite Galois extensions -/

namespace TwoCocycle

section Additivity

variable {K L : Type} [CommSemiring K] [CommRing L] [Algebra K L]

/-- The cohomology class of a product of crossed-product `2`-cocycles is the sum of their
cohomology classes. -/
@[simp, grind =]
theorem cohomologyClass_mul (z w : TwoCocycle K L) :
    (z * w).cohomologyClass = z.cohomologyClass + w.cohomologyClass := by
  rw [cohomologyClass_def, cohomologyClass_def, cohomologyClass_def, ← map_add]
  apply congrArg (H2π (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ))
  refine Subtype.ext (funext fun p ↦ ?_)
  have h1 := congrFun (coe_toCocycles₂ (z * w)) p
  have h2 := congrFun (coe_toCocycles₂ z) p
  have h3 := congrFun (coe_toCocycles₂ w) p
  change (⇑(z * w).toCocycles₂) p = (⇑z.toCocycles₂) p + (⇑w.toCocycles₂) p
  rw [h1, h2, h3, toFun_mul]
  rfl

/-- The trivial crossed-product `2`-cocycle represents the zero cohomology class. -/
@[simp, grind =]
theorem cohomologyClass_one :
    (1 : TwoCocycle K L).cohomologyClass = 0 := by
  simpa using (cohomologyClass_mul (1 : TwoCocycle K L) 1).symm

end Additivity

end TwoCocycle

namespace BrauerGroup

section CrossedProductRelativeDefs

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

private noncomputable def quotientCohomologousToRelativeSubgroup :
    Quotient (TwoCocycle.cohomologousSetoid K L) → relativeSubgroup K L :=
  Quotient.lift
    (fun c : TwoCocycle K L ↦ ⟨crossedProductClass c, crossedProductClass_mem_relativeSubgroup c⟩)
    fun _ _ h ↦ Subtype.ext (crossedProductClass_eq_of_cohomologous
      ((TwoCocycle.cohomologousSetoid_apply).mp h))

private noncomputable def h2ToRelativeAddMonoidHom :
    H2 (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) →+ Additive (relativeSubgroup K L) where
  toFun x :=
    Additive.ofMul (quotientCohomologousToRelativeSubgroup K L
      ((TwoCocycle.cohomologyClassEquiv K L).symm x))
  map_zero' := by
    rw [← TwoCocycle.cohomologyClass_one (K := K) (L := L),
      ← TwoCocycle.cohomologyClassEquiv_apply_mk, Equiv.symm_apply_apply]
    change Additive.ofMul
      (⟨crossedProductClass (1 : TwoCocycle K L), _⟩ : relativeSubgroup K L) = 0
    rw [ofMul_eq_zero]
    exact Subtype.ext crossedProductClass_one
  map_add' x y := by
    obtain ⟨z, rfl⟩ := TwoCocycle.exists_cohomologyClass_eq x
    obtain ⟨w, rfl⟩ := TwoCocycle.exists_cohomologyClass_eq y
    rw [← TwoCocycle.cohomologyClass_mul,
      ← TwoCocycle.cohomologyClassEquiv_apply_mk,
      ← TwoCocycle.cohomologyClassEquiv_apply_mk,
      ← TwoCocycle.cohomologyClassEquiv_apply_mk,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← ofMul_mul]
    congr 1
    exact Subtype.ext (crossedProductClass_mul z w)

/-- **Crossed-product cohomology isomorphism** (additive form): for a finite Galois extension `L/K`,
sending `[c] ∈ H²(Gal(L/K), Lˣ)` to the crossed-product Brauer class `[(L, Gal(L/K), c)]` defines a
canonical additive equivalence `H²(Gal(L/K), Lˣ) ≃+ Additive (relativeSubgroup K L)`. -/
noncomputable def h2EquivRelativeSubgroup :
    H2 (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) ≃+ Additive (relativeSubgroup K L) :=
  AddEquiv.ofBijective (h2ToRelativeAddMonoidHom K L)
    ⟨fun x y h ↦ by
      obtain ⟨z, rfl⟩ := TwoCocycle.exists_cohomologyClass_eq x
      obtain ⟨w, rfl⟩ := TwoCocycle.exists_cohomologyClass_eq y
      dsimp only [h2ToRelativeAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
      rw [← TwoCocycle.cohomologyClassEquiv_apply_mk z,
        ← TwoCocycle.cohomologyClassEquiv_apply_mk w,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
      have hval : crossedProductClass z = crossedProductClass w :=
        congrArg Subtype.val (Additive.ofMul.injective h)
      exact (TwoCocycle.cohomologyClass_eq_iff z w).mpr (crossedProductClass_eq_iff.mp hval),
    fun y ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := Additive.ofMul.surjective y
      induction x using BrauerGroup.inductionOn with
      | h A =>
        have hsplit : Algebra.IsSplittingField K A L :=
          (mk_csa_mem_relativeSubgroup_iff_isSplittingField A).mp hx
        obtain ⟨c, hc⟩ := exists_crossedProductClass_eq_of_isSplittingField hsplit
        have hmk : mk (CSA.of K A) = mk A :=
          mk_eq_mk_of_algEquiv (AlgEquiv.refl (R := K) (A₁ := A))
        refine ⟨c.cohomologyClass, ?_⟩
        dsimp only [h2ToRelativeAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← TwoCocycle.cohomologyClassEquiv_apply_mk, Equiv.symm_apply_apply]
        exact congrArg Additive.ofMul (Subtype.ext (hc.trans hmk))⟩

/-- **Crossed-product cohomology isomorphism** (multiplicative form): canonical group isomorphism
`Multiplicative H²(Gal(L/K), Lˣ) ≃* relativeSubgroup K L`. -/
noncomputable def multiplicativeH2EquivRelativeSubgroup :
    Multiplicative (H2 (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ)) ≃* relativeSubgroup K L where
  toFun x := (h2EquivRelativeSubgroup K L (Multiplicative.toAdd x)).toMul
  invFun y := Multiplicative.ofAdd ((h2EquivRelativeSubgroup K L).symm (Additive.ofMul y))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp [toAdd_mul, toMul_add]

/-- Unfolding equation for `TauCeti.BrauerGroup.multiplicativeH2EquivRelativeSubgroup`. -/
theorem multiplicativeH2EquivRelativeSubgroup_def
    (x : Multiplicative (H2 (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ))) :
    multiplicativeH2EquivRelativeSubgroup K L x =
      (h2EquivRelativeSubgroup K L (Multiplicative.toAdd x)).toMul :=
  (rfl)

end CrossedProductRelativeDefs

section CrossedProductRelativeSimp

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- `h2EquivRelativeSubgroup` sends the cohomology class of a `2`-cocycle `c` to the crossed-product
class `crossedProductClass c` in `Additive (relativeSubgroup K L)`. -/
@[simp, grind =]
theorem h2EquivRelativeSubgroup_cohomologyClass (c : TwoCocycle K L) :
    h2EquivRelativeSubgroup K L c.cohomologyClass =
      Additive.ofMul ⟨crossedProductClass c, crossedProductClass_mem_relativeSubgroup c⟩ := by
  simp only [h2EquivRelativeSubgroup, h2ToRelativeAddMonoidHom, AddEquiv.ofBijective_apply,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← TwoCocycle.cohomologyClassEquiv_apply_mk,
    Equiv.symm_apply_apply]
  rfl

/-- Evaluating `multiplicativeH2EquivRelativeSubgroup` on `Multiplicative.ofAdd c.cohomologyClass`
yields `⟨crossedProductClass c, _⟩` in `relativeSubgroup K L`. -/
@[simp, grind =]
theorem multiplicativeH2EquivRelativeSubgroup_ofAdd_cohomologyClass (c : TwoCocycle K L) :
    multiplicativeH2EquivRelativeSubgroup K L (Multiplicative.ofAdd c.cohomologyClass) =
      ⟨crossedProductClass c, crossedProductClass_mem_relativeSubgroup c⟩ := by
  simp [multiplicativeH2EquivRelativeSubgroup_def]

end CrossedProductRelativeSimp

/-! ### Cyclic Brauer homomorphism, Albert's norm criterion, and norm quotient isomorphism -/

section Cyclic

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ : L ≃ₐ[K] L, σ ∈ Subgroup.zpowers g)

/-- **Cyclic Brauer homomorphism** into `relativeSubgroup K L` attached to a generator `g` of the
cyclic Galois group `Gal(L/K)`, sending `a : Kˣ` to the crossed-product Brauer class of the
two-periodicity class `cyclicClass hg (Additive.ofMul a)`. -/
noncomputable def cyclicBrauerRelHom : Kˣ →* relativeSubgroup K L where
  toFun a := (h2EquivRelativeSubgroup K L (cyclicClass hg (Additive.ofMul a))).toMul
  map_one' := by simp
  map_mul' a b := by simp [ofMul_mul, map_add, toMul_add]

/-- Unfolding equation for `TauCeti.BrauerGroup.cyclicBrauerRelHom`. -/
theorem cyclicBrauerRelHom_def (a : Kˣ) :
    cyclicBrauerRelHom hg a =
      (h2EquivRelativeSubgroup K L (cyclicClass hg (Additive.ofMul a))).toMul :=
  (rfl)

/-- **Cyclic Brauer homomorphism** `Δ_{L/K, g} : Kˣ →* BrauerGroup K` attached to a generator `g`
of `Gal(L/K)`. -/
noncomputable def cyclicBrauerHom : Kˣ →* BrauerGroup.{0, 0} K :=
  (relativeSubgroup K L).subtype.comp (cyclicBrauerRelHom hg)

/-- Unfolding equation for `TauCeti.BrauerGroup.cyclicBrauerHom`. -/
theorem cyclicBrauerHom_def (a : Kˣ) :
    cyclicBrauerHom hg a = (cyclicBrauerRelHom hg a : BrauerGroup.{0, 0} K) :=
  (rfl)

/-- Coercing `cyclicBrauerRelHom hg a` to `BrauerGroup K` gives `cyclicBrauerHom hg a`. -/
@[simp, grind =]
theorem coe_cyclicBrauerRelHom (a : Kˣ) :
    (cyclicBrauerRelHom hg a : BrauerGroup.{0, 0} K) = cyclicBrauerHom hg a :=
  (rfl)

/-- Every value of `cyclicBrauerHom hg` belongs to `relativeSubgroup K L`. -/
theorem cyclicBrauerHom_mem_relativeSubgroup (a : Kˣ) :
    cyclicBrauerHom hg a ∈ relativeSubgroup K L :=
  (cyclicBrauerRelHom hg a).property

/-- `cyclicBrauerRelHom hg` is surjective onto `relativeSubgroup K L`. -/
theorem cyclicBrauerRelHom_surjective :
    Function.Surjective (cyclicBrauerRelHom hg) := by
  intro y
  obtain ⟨a, ha⟩ := cyclicClass_surjective hg
    ((h2EquivRelativeSubgroup K L).symm (Additive.ofMul y))
  refine ⟨a.toMul, ?_⟩
  rw [cyclicBrauerRelHom_def, ofMul_toMul, ha, AddEquiv.apply_symm_apply, toMul_ofMul]

/-- The image of `cyclicBrauerHom hg : Kˣ →* BrauerGroup K` is precisely the relative Brauer
subgroup `relativeSubgroup K L`. -/
@[simp, grind =]
theorem range_cyclicBrauerHom :
    (cyclicBrauerHom hg).range = relativeSubgroup K L := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact cyclicBrauerHom_mem_relativeSubgroup hg a
  · intro hx
    obtain ⟨a, ha⟩ := cyclicBrauerRelHom_surjective hg ⟨x, hx⟩
    exact ⟨a, congrArg Subtype.val ha⟩

/-- **Carry-cocycle characterization of `cyclicBrauerHom`**: any `2`-cocycle `c : TwoCocycle K L`
evaluating on `(g ^ i, g ^ j)` (`0 ≤ i, j < [L : K]`) to `a` when `[L : K] ≤ i + j` and `1`
otherwise has crossed-product Brauer class equal to `cyclicBrauerHom hg a`. -/
theorem cyclicBrauerHom_eq_crossedProductClass_of_carry (c : TwoCocycle K L) (a : Kˣ)
    (hc : ∀ i j, i < Module.finrank K L → j < Module.finrank K L →
      c.toFun (g ^ i) (g ^ j) =
        if Module.finrank K L ≤ i + j then Units.map (algebraMap K L : K →* L) a else 1) :
    cyclicBrauerHom hg a = crossedProductClass c := by
  have hord : _root_.orderOf g = Module.finrank K L :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans (IsGalois.card_aut_eq_finrank K L)
  have hcoh : c.cohomologyClass = cyclicClass hg (Additive.ofMul a) := by
    rw [TwoCocycle.cohomologyClass_def]
    refine H2π_eq_cyclicClass hg c.toCocycles₂ a fun i j hi hj ↦ ?_
    rw [hord] at hi hj ⊢
    have hval := congrFun (TwoCocycle.coe_toCocycles₂ c) (g ^ i, g ^ j)
    exact (congrArg Additive.toMul hval).trans (hc i j hi hj)
  rw [← coe_cyclicBrauerRelHom, cyclicBrauerRelHom_def, ← hcoh,
    h2EquivRelativeSubgroup_cohomologyClass, toMul_ofMul]

/-- For every `a : Kˣ`, there exists an explicit carry `2`-cocycle `c : TwoCocycle K L` taking value
`a` for `i + j ≥ [L : K]` and `1` for `i + j < [L : K]` (`0 ≤ i, j < [L : K]`) whose crossed-product
Brauer class equals `cyclicBrauerHom hg a`. -/
theorem exists_carry_crossedProductClass_eq_cyclicBrauerHom (a : Kˣ) :
    ∃ c : TwoCocycle K L,
      crossedProductClass c = cyclicBrauerHom hg a ∧
        ∀ i j, i < Module.finrank K L → j < Module.finrank K L →
          c.toFun (g ^ i) (g ^ j) =
            if Module.finrank K L ≤ i + j then Units.map (algebraMap K L : K →* L) a else 1 := by
  have hord : _root_.orderOf g = Module.finrank K L :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans (IsGalois.card_aut_eq_finrank K L)
  have hc : ∀ i j, i < Module.finrank K L → j < Module.finrank K L →
      (TwoCocycle.cyclic hg a).toFun (g ^ i) (g ^ j) =
        if Module.finrank K L ≤ i + j then Units.map (algebraMap K L : K →* L) a else 1 := by
    intro i j hi hj
    rw [← hord] at hi hj ⊢
    exact TwoCocycle.cyclic_toFun_pow hg a hi hj
  exact ⟨TwoCocycle.cyclic hg a,
    (cyclicBrauerHom_eq_crossedProductClass_of_carry hg _ a hc).symm, hc⟩

/-- **Albert's norm criterion** (relative subgroup form): `cyclicBrauerRelHom hg a = 1` if and only
if `a ∈ normGroup K L`. -/
@[simp, grind =]
theorem cyclicBrauerRelHom_eq_one_iff {a : Kˣ} :
    cyclicBrauerRelHom hg a = 1 ↔ a ∈ normGroup K L := by
  rw [cyclicBrauerRelHom_def, ← ofMul_eq_zero, ofMul_toMul,
    map_eq_zero_iff _ (h2EquivRelativeSubgroup K L).injective, cyclicClass_eq_zero_iff]

/-- **Albert's norm criterion**: for a cyclic Galois extension `L/K` with generator `g` and any
`a : Kˣ`, `cyclicBrauerHom hg a = 1` in `BrauerGroup K` if and only if `a ∈ normGroup K L`. -/
@[simp, grind =]
theorem cyclicBrauerHom_eq_one_iff {a : Kˣ} :
    cyclicBrauerHom hg a = 1 ↔ a ∈ normGroup K L := by
  rw [← coe_cyclicBrauerRelHom, OneMemClass.coe_eq_one, cyclicBrauerRelHom_eq_one_iff]

/-- The kernel of `cyclicBrauerHom hg` is the field norm subgroup `normGroup K L`. -/
@[simp, grind =]
theorem ker_cyclicBrauerHom :
    (cyclicBrauerHom hg).ker = normGroup K L := by
  ext a
  exact MonoidHom.mem_ker.trans (cyclicBrauerHom_eq_one_iff hg)

/-- Two ground-field units `a, b : Kˣ` have the same cyclic Brauer class if and only if `a / b` is a
norm from `Lˣ`. -/
theorem cyclicBrauerHom_eq_iff {a b : Kˣ} :
    cyclicBrauerHom hg a = cyclicBrauerHom hg b ↔ a / b ∈ normGroup K L := by
  rw [← div_eq_one, ← map_div, cyclicBrauerHom_eq_one_iff]

/-- **Cyclic norm quotient isomorphism**: for a cyclic Galois extension `L/K` with generator `g`,
the cyclic Brauer homomorphism descends to a canonical group isomorphism
`(Kˣ ⧸ normGroup K L) ≃* relativeSubgroup K L`. -/
noncomputable def cyclicNormQuotientEquivRelativeSubgroup :
    (Kˣ ⧸ normGroup K L) ≃* relativeSubgroup K L where
  toFun q := (h2EquivRelativeSubgroup K L (cyclicNormQuotientEquiv hg (Additive.ofMul q))).toMul
  invFun y := ((cyclicNormQuotientEquiv hg).symm
    ((h2EquivRelativeSubgroup K L).symm (Additive.ofMul y))).toMul
  left_inv q := by simp
  right_inv y := by simp
  map_mul' q₁ q₂ := by simp [ofMul_mul, map_add, toMul_add]

/-- Unfolding equation for `TauCeti.BrauerGroup.cyclicNormQuotientEquivRelativeSubgroup`. -/
theorem cyclicNormQuotientEquivRelativeSubgroup_def (q : Kˣ ⧸ normGroup K L) :
    cyclicNormQuotientEquivRelativeSubgroup hg q =
      (h2EquivRelativeSubgroup K L (cyclicNormQuotientEquiv hg (Additive.ofMul q))).toMul :=
  (rfl)

/-- `cyclicNormQuotientEquivRelativeSubgroup hg` sends the coset of `a : Kˣ` to
`cyclicBrauerRelHom hg a`. -/
@[simp, grind =]
theorem cyclicNormQuotientEquivRelativeSubgroup_mk (a : Kˣ) :
    cyclicNormQuotientEquivRelativeSubgroup hg (a : Kˣ ⧸ normGroup K L) =
      cyclicBrauerRelHom hg a := by
  rw [cyclicNormQuotientEquivRelativeSubgroup_def, cyclicNormQuotientEquiv_mk,
    cyclicBrauerRelHom_def]

/-- The period `orderOf (cyclicBrauerHom hg a)` in `BrauerGroup K` equals the multiplicative order
of the coset `(a : Kˣ ⧸ normGroup K L)` in the norm quotient group. -/
theorem orderOf_cyclicBrauerHom (a : Kˣ) :
    _root_.orderOf (cyclicBrauerHom hg a) = _root_.orderOf (a : Kˣ ⧸ normGroup K L) := by
  calc _root_.orderOf (cyclicBrauerHom hg a)
      = _root_.orderOf ((relativeSubgroup K L).subtype (cyclicBrauerRelHom hg a)) := rfl
    _ = _root_.orderOf (cyclicBrauerRelHom hg a) :=
        orderOf_injective (relativeSubgroup K L).subtype Subtype.val_injective _
    _ = _root_.orderOf (cyclicNormQuotientEquivRelativeSubgroup hg (a : Kˣ ⧸ normGroup K L)) := by
        rw [cyclicNormQuotientEquivRelativeSubgroup_mk]
    _ = _root_.orderOf (a : Kˣ ⧸ normGroup K L) :=
        MulEquiv.orderOf_eq (cyclicNormQuotientEquivRelativeSubgroup hg) _

/-- For every `a : Kˣ`, the Brauer period `orderOf (cyclicBrauerHom hg a)` divides `[L : K]`. -/
theorem orderOf_cyclicBrauerHom_dvd_finrank (a : Kˣ) :
    _root_.orderOf (cyclicBrauerHom hg a) ∣ Module.finrank K L := by
  rw [orderOf_cyclicBrauerHom, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow,
    QuotientGroup.eq_one_iff]
  exact pow_finrank_mem_normGroup L a

end Cyclic

/-! ### Active real-complex cyclic norm witness (`ℂ/ℝ`) -/

section RealComplexWitness

/-- Complex conjugation `Complex.conjAe` generates `Gal(ℂ/ℝ)` on elements. -/
theorem mem_zpowers_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) :
    σ ∈ Subgroup.zpowers Complex.conjAe := by
  rw [zpowers_conjAe_eq_top]
  exact Subgroup.mem_top σ

/-- `1 : ℝˣ` lies in the complex norm group `normGroup ℝ ℂ`. -/
theorem one_mem_normGroup_real_complex :
    (1 : ℝˣ) ∈ normGroup ℝ ℂ :=
  one_mem _

/-- At `1 : ℝˣ`, the real-complex cyclic Brauer homomorphism evaluates to `1`. -/
@[grind =]
theorem cyclicBrauerHom_complex_one :
    cyclicBrauerHom mem_zpowers_conjAe (1 : ℝˣ) = 1 :=
  map_one _

/-- `-1 : ℝˣ` is not a norm from `ℂˣ`. -/
theorem neg_one_notMem_normGroup_real_complex :
    (-1 : ℝˣ) ∉ normGroup ℝ ℂ := by
  rw [normGroup_real_complex, Units.mem_posSubgroup]
  norm_num

/-- At `-1 : ℝˣ`, the real-complex cyclic Brauer class is nontrivial (`≠ 1`). -/
theorem cyclicBrauerHom_complex_neg_one_ne_one :
    cyclicBrauerHom mem_zpowers_conjAe (-1 : ℝˣ) ≠ 1 := by
  rw [Ne, cyclicBrauerHom_eq_one_iff]
  exact neg_one_notMem_normGroup_real_complex

/-- At `-1 : ℝˣ`, the real-complex cyclic Brauer homomorphism recovers the unique nontrivial real
Brauer class `mk (CSA.of ℝ ℍ[ℝ])` of Hamilton's quaternions. -/
@[grind =]
theorem cyclicBrauerHom_complex_neg_one_eq_quaternion :
    cyclicBrauerHom mem_zpowers_conjAe (-1 : ℝˣ) = mk (CSA.of ℝ ℍ[ℝ]) :=
  (TauCeti.Quaternion.eq_one_or_eq_mk _).resolve_left cyclicBrauerHom_complex_neg_one_ne_one

end RealComplexWitness

/-! ### Algebraic Brauer corestriction and restriction--corestriction formula -/

section Corestriction

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Algebraic Brauer corestriction** `cores K L ι : BrauerGroup L →* BrauerGroup K` along a finite
field extension `L/K` equipped with a `K`-algebra embedding `ι : L →ₐ[K] SeparableClosure K`,
defined by transporting cohomological corestriction `ClassFieldTheory.brCor K L ι` across
`ClassFieldTheory.brauerGroupEquivBr`. -/
noncomputable def cores (ι : L →ₐ[K] SeparableClosure K) :
    BrauerGroup.{u, u} L →* BrauerGroup.{u, u} K where
  toFun y := ((ClassFieldTheory.brauerGroupEquivBr K).symm
    (ClassFieldTheory.brCor K L ι
      (ClassFieldTheory.brauerGroupEquivBr L (Additive.ofMul y)))).toMul
  map_one' := by simp
  map_mul' y₁ y₂ := by simp [ofMul_mul, map_add, toMul_add]

/-- Unfolding equation for `TauCeti.BrauerGroup.cores`. -/
theorem cores_def (ι : L →ₐ[K] SeparableClosure K) (y : BrauerGroup.{u, u} L) :
    cores K L ι y =
      ((ClassFieldTheory.brauerGroupEquivBr K).symm
        (ClassFieldTheory.brCor K L ι
          (ClassFieldTheory.brauerGroupEquivBr L (Additive.ofMul y)))).toMul :=
  (rfl)

/-- `ClassFieldTheory.brauerGroupEquivBr` intertwines `BrauerGroup.cores K L ι` with cohomological
corestriction `ClassFieldTheory.brCor K L ι`. -/
@[simp, grind =]
theorem brauerGroupEquivBr_cores (ι : L →ₐ[K] SeparableClosure K) (y : BrauerGroup.{u, u} L) :
    ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul (cores K L ι y)) =
      ClassFieldTheory.brCor K L ι
        (ClassFieldTheory.brauerGroupEquivBr L (Additive.ofMul y)) := by
  simp [cores_def]

/-- **Restriction--corestriction formula**: for any finite field extension `L/K` equipped with an
embedding `ι : L →ₐ[K] SeparableClosure K` and every `x : BrauerGroup K`,
`cores K L ι (baseChange K L x) = x ^ [L : K]`. -/
@[simp, grind =]
theorem cores_baseChange (ι : L →ₐ[K] SeparableClosure K) (x : BrauerGroup.{u, u} K) :
    cores K L ι (baseChange K L x) = x ^ Module.finrank K L := by
  apply Additive.ofMul.injective
  apply (ClassFieldTheory.brauerGroupEquivBr K).injective
  rw [brauerGroupEquivBr_cores, ClassFieldTheory.brauerGroupEquivBr_baseChange,
    ClassFieldTheory.brBaseChange_eq_brRes K L ι, ClassFieldTheory.brCor_brRes,
    ofMul_pow, map_nsmul]

/-- Canonical algebraic Brauer corestriction `BrauerGroup L →* BrauerGroup K` for a finite
separable extension `L/K`, using `IsSepClosed.lift : L →ₐ[K] SeparableClosure K`. -/
noncomputable def coresOfIsSeparable [Algebra.IsSeparable K L] :
    BrauerGroup.{u, u} L →* BrauerGroup.{u, u} K :=
  cores K L IsSepClosed.lift

/-- Unfolding equation for `TauCeti.BrauerGroup.coresOfIsSeparable`. -/
theorem coresOfIsSeparable_def [Algebra.IsSeparable K L] :
    coresOfIsSeparable K L = cores K L IsSepClosed.lift :=
  (rfl)

/-- **Restriction--corestriction formula for finite separable extensions**:
`coresOfIsSeparable K L (baseChange K L x) = x ^ [L : K]`. -/
@[simp, grind =]
theorem coresOfIsSeparable_baseChange [Algebra.IsSeparable K L] (x : BrauerGroup.{u, u} K) :
    coresOfIsSeparable K L (baseChange K L x) = x ^ Module.finrank K L :=
  cores_baseChange K L IsSepClosed.lift x

end Corestriction

section CorestrictionTorsion

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Every relative Brauer class `x ∈ relativeSubgroup K L` along a finite extension admitting an
embedding `ι : L →ₐ[K] SeparableClosure K` satisfies `x ^ [L : K] = 1`. -/
theorem pow_finrank_eq_one_of_mem_relativeSubgroup_of_algHom (ι : L →ₐ[K] SeparableClosure K)
    {x : BrauerGroup.{u, u} K} (hx : x ∈ relativeSubgroup K L) :
    x ^ Module.finrank K L = 1 := by
  rw [← cores_baseChange K L ι x, mem_relativeSubgroup_iff.mp hx, map_one]

/-- Every relative Brauer class `x ∈ relativeSubgroup K L` along a finite extension admitting an
embedding `ι : L →ₐ[K] SeparableClosure K` has period `orderOf x` dividing `[L : K]`. -/
theorem orderOf_dvd_finrank_of_mem_relativeSubgroup_of_algHom (ι : L →ₐ[K] SeparableClosure K)
    {x : BrauerGroup.{u, u} K} (hx : x ∈ relativeSubgroup K L) :
    _root_.orderOf x ∣ Module.finrank K L :=
  orderOf_dvd_of_pow_eq_one (pow_finrank_eq_one_of_mem_relativeSubgroup_of_algHom ι hx)

/-- Every relative Brauer class `x ∈ relativeSubgroup K L` of a finite separable extension `L/K`
satisfies `x ^ [L : K] = 1`. -/
theorem pow_finrank_eq_one_of_mem_relativeSubgroup [Algebra.IsSeparable K L]
    {x : BrauerGroup.{u, u} K} (hx : x ∈ relativeSubgroup K L) :
    x ^ Module.finrank K L = 1 :=
  pow_finrank_eq_one_of_mem_relativeSubgroup_of_algHom
    (IsSepClosed.lift : L →ₐ[K] SeparableClosure K) hx

/-- Every relative Brauer class `x ∈ relativeSubgroup K L` of a finite separable extension `L/K`
has period `orderOf x` dividing `[L : K]`. -/
theorem orderOf_dvd_finrank_of_mem_relativeSubgroup [Algebra.IsSeparable K L]
    {x : BrauerGroup.{u, u} K} (hx : x ∈ relativeSubgroup K L) :
    _root_.orderOf x ∣ Module.finrank K L :=
  orderOf_dvd_finrank_of_mem_relativeSubgroup_of_algHom
    (IsSepClosed.lift : L →ₐ[K] SeparableClosure K) hx

end CorestrictionTorsion

end BrauerGroup

end TauCeti
