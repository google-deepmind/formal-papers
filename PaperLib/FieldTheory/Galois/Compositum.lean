module

public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.FieldTheory.Galois.FiberProduct
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.IntermediateField.ScalarTower

/-!
# Compositum Galois Restriction and Asymmetric Fiber-Product Isomorphisms

This module extends `TauCeti.FieldTheory.Galois.FiberProduct` and
`TauCeti.FieldTheory.IntermediateField.LinearDisjoint` with permanence laws for relative adjunctions
and composita of normal, separable, Galois, and finite-dimensional intermediate fields, canonical
multiplicative Galois restriction homomorphisms and group isomorphisms, and the asymmetric
fiber-product theorem for `Gal(↥(M ⊔ N)/F)` when `M / F` is normal (not necessarily separable or
finite-dimensional) and `N / F` is finite Galois.

## Main declarations

- `normal_extendScalars`, `isSeparable_extendScalars`, `isGalois_extendScalars`,
  `extendScalars_sup_eq_top`, `extendScalars_inf_eq_bot`,
  `extendScalars_sup_left_eq_adjoin`, `le_restrictScalars_adjoin`: scalar-extension permanence and
  lattice identities for `extendScalars` and `adjoin` (complementing
  `IntermediateField.extendScalars_sup_right_eq_adjoin` and
  `IntermediateField.finiteDimensional_extendScalars`).
- `normal_adjoin_intermediateField`, `isSeparable_adjoin_intermediateField`,
  `isGalois_adjoin_intermediateField`, `finiteDimensional_adjoin_intermediateField`,
  `normal_extendScalars_sup_right`, `normal_extendScalars_sup_left`,
  `isSeparable_extendScalars_sup_right`, `isSeparable_extendScalars_sup_left`,
  `isGalois_extendScalars_sup_right`, `isGalois_extendScalars_sup_left`,
  `finiteDimensional_extendScalars_sup_right`, `finiteDimensional_extendScalars_sup_left`,
  `normal_of_sup_eq_top`, `isSeparable_of_sup_eq_top`, `isGalois_of_sup_eq_top`,
  `finiteDimensional_of_sup_eq_top`, `normal_extendScalars_sup`, `isSeparable_extendScalars_sup`,
  `isGalois_extendScalars_sup`, `finiteDimensional_extendScalars_sup`: permanence of `Normal`,
  `Algebra.IsSeparable`, `IsGalois`, and `FiniteDimensional` under adjunction and composita.
- `restrictRestrictAlgEquivMapEquiv`, `galRestrictInfEquiv`, `adjoinGalRestrictHom`,
  `compositumGalRestrictMulEquiv`, `supGalRestrictMulEquiv`, `restrictExtendScalarsSupLeftInfHom`,
  `galExtendScalarsSupLeftInfEquiv`: canonical Galois restriction homomorphisms and isomorphisms.
- `mem_range_restrictNormalHomSupProd_iff_of_isGalois_right`, `galSupInfSubgroup`,
  `mem_galSupInfSubgroup_iff_restrictNormalHom_eq`, `galSupRestrictInfEquiv`,
  `natCard_galSupInfSubgroup_top_galoisField_two_two`,
  `nontrivial_galSupInfSubgroup_top_galoisField_two_two`,
  `galSupInfSubgroup_top_ne_top_galoisField_two_two`,
  `galSupInfSubgroup_bot_top_eq_top_galoisField_two_two`: asymmetric fiber-product subgroup,
  isomorphism `Gal(↥(M ⊔ N)/F) ≃* ↥(galSupInfSubgroup M N)`, and `GaloisField 2 2` witnesses.
-/

@[expose] public section

namespace IntermediateField

/-! ### Scalar-extension permanence and lattice identities -/

section CompositumScalarExtension

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Viewing `N` over `K ≤ N` via `extendScalars` preserves normality when `N / F` is normal. -/
instance normal_extendScalars {K N : IntermediateField F E} (h : K ≤ N) [Normal F N] :
    Normal K ↥(extendScalars h) := by
  have : Normal F ↥(extendScalars h) := ‹Normal F N›
  exact Normal.tower_top_of_normal F K ↥(extendScalars h)

/-- Viewing `N` over `K ≤ N` via `extendScalars` preserves separability when `N / F` is
separable. -/
instance isSeparable_extendScalars {K N : IntermediateField F E} (h : K ≤ N)
    [Algebra.IsSeparable F N] : Algebra.IsSeparable K ↥(extendScalars h) := by
  have : Algebra.IsSeparable F ↥(extendScalars h) := ‹Algebra.IsSeparable F N›
  exact Algebra.isSeparable_tower_top_of_isSeparable F K ↥(extendScalars h)

/-- Viewing `N` over `K ≤ N` via `extendScalars` preserves the Galois property when `N / F` is
Galois. -/
instance isGalois_extendScalars {K N : IntermediateField F E} (h : K ≤ N) [IsGalois F N] :
    IsGalois K ↥(extendScalars h) := by
  have : IsGalois F ↥(extendScalars h) := ‹IsGalois F N›
  exact IsGalois.tower_top_of_isGalois F K ↥(extendScalars h)

/-- If `K ≤ M`, `K ≤ N`, and `M ⊔ N = ⊤`, then `extendScalars hKM ⊔ extendScalars hKN = ⊤`. -/
lemma extendScalars_sup_eq_top {K M N : IntermediateField F E}
    (hKM : K ≤ M) (hKN : K ≤ N) (hsup : M ⊔ N = ⊤) :
    extendScalars hKM ⊔ extendScalars hKN = ⊤ := by simp [extendScalars_sup, hsup]

/-- For intermediate fields `M, N` of `E / F`, the intersection of their scalar extensions over
`M ⊓ N` is `⊥`. -/
lemma extendScalars_inf_eq_bot {M N : IntermediateField F E} :
    extendScalars (inf_le_left (a := M) (b := N)) ⊓
      extendScalars (inf_le_right (a := M) (b := N)) = ⊥ :=
  (extendScalars_inf inf_le_left inf_le_right).trans (extendScalars_self _)

/-- Viewing `M ⊔ N` over `M` via `extendScalars` coincides with `adjoin M (N : Set E)`. -/
lemma extendScalars_sup_left_eq_adjoin (M N : IntermediateField F E) :
    extendScalars (le_sup_left (a := M) (b := N)) = adjoin M (N : Set E) :=
  restrictScalars_injective F <| by
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, adjoin_self]

/-- Every intermediate field `N` lies in `(adjoin M (N : Set E)).restrictScalars F`. -/
lemma le_restrictScalars_adjoin (N M : IntermediateField F E) :
    N ≤ (adjoin M (N : Set E)).restrictScalars F :=
  fun _ hx ↦ subset_adjoin M (N : Set E) hx

end CompositumScalarExtension

/-! ### Permanence of normality, separability, Galoisness, and finite-dimensionality -/

section CompositumTransfer

open Polynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- If `K / F` is normal, then `adjoin L (K : Set E)` is normal over any intermediate field `L`. -/
theorem normal_adjoin_intermediateField (K L : IntermediateField F E) [Normal F K] :
    Normal L ↥(adjoin L (K : Set E)) := by
  let M : IntermediateField L E := adjoin L (K : Set E)
  let ι : K →ₐ[F] M := inclusion (le_restrictScalars_adjoin K L)
  have hS : ∀ z ∈ (K : Set E), IsIntegral L z ∧ ((minpoly L z).map (algebraMap L M)).Splits := by
    intro z hz
    let y : K := ⟨z, hz⟩
    have hintF : IsIntegral F z := IsIntegral.map K.val (Normal.isIntegral ‹_› y)
    refine ⟨hintF.tower_top, ?_⟩
    have hspM : ((minpoly F z).map (algebraMap F M)).Splits := by
      have hcomp : algebraMap F M = ι.toRingHom.comp (algebraMap F K) := rfl
      rw [← minpoly_eq y, hcomp, ← Polynomial.map_map]
      exact (Normal.splits ‹_› y).map ι.toRingHom
    have hspL : (((minpoly F z).map (algebraMap F L)).map (algebraMap L M)).Splits := by
      rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact Splits.of_dvd hspL (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      exact Polynomial.map_monic_ne_zero (minpoly.monic hintF))
      (Polynomial.map_dvd (algebraMap L M) (minpoly.dvd_map_of_isScalarTower F L z))
  have : Algebra.IsAlgebraic L M := isAlgebraic_adjoin fun z hz ↦ (hS z hz).1
  refine ⟨fun x ↦ ?_⟩
  rw [minpoly_eq x]
  exact splits_of_mem_adjoin L E hS x.property

/-- If `K / F` is separable, then `adjoin L (K : Set E)` is separable over `L`. -/
theorem isSeparable_adjoin_intermediateField (K L : IntermediateField F E)
    [Algebra.IsSeparable F K] : Algebra.IsSeparable L ↥(adjoin L (K : Set E)) := by
  rw [← le_separableClosure_iff L E (adjoin L (K : Set E))]
  exact adjoin_le_iff.mpr ((le_separableClosure F E K).trans
    (separableClosure.le_restrictScalars F L E))

/-- If `K / F` is Galois, then `adjoin L (K : Set E)` is Galois over `L`. -/
theorem isGalois_adjoin_intermediateField (K L : IntermediateField F E) [IsGalois F K] :
    IsGalois L ↥(adjoin L (K : Set E)) :=
  have := normal_adjoin_intermediateField K L; have := isSeparable_adjoin_intermediateField K L; ⟨⟩

/-- If `K / F` is finite-dimensional, then `adjoin L (K : Set E)` is finite-dimensional over `L`. -/
theorem finiteDimensional_adjoin_intermediateField (K L : IntermediateField F E)
    [FiniteDimensional F K] : FiniteDimensional L ↥(adjoin L (K : Set E)) :=
  Module.rank_lt_aleph0_iff.mp
    ((adjoin_rank_le_of_isAlgebraic_right L K).trans_lt (Module.rank_lt_aleph0 F K))

/-- If `K / F` is normal, then the compositum `K ⊔ L` is normal over `L`. -/
theorem normal_extendScalars_sup_right (K L : IntermediateField F E) [Normal F K] :
    Normal L ↥(extendScalars (le_sup_right (a := K) (b := L))) :=
  have := normal_adjoin_intermediateField K L
  Normal.of_algEquiv (equivOfEq (extendScalars_sup_right_eq_adjoin K L).symm)

/-- If `N / F` is normal, then the compositum `M ⊔ N` is normal over `M`. -/
theorem normal_extendScalars_sup_left (M N : IntermediateField F E) [Normal F N] :
    Normal M ↥(extendScalars (le_sup_left (a := M) (b := N))) :=
  have := normal_adjoin_intermediateField N M
  Normal.of_algEquiv (equivOfEq (extendScalars_sup_left_eq_adjoin M N).symm)

/-- If `K / F` is separable, then the compositum `K ⊔ L` is separable over `L`. -/
theorem isSeparable_extendScalars_sup_right (K L : IntermediateField F E)
    [Algebra.IsSeparable F K] :
    Algebra.IsSeparable L ↥(extendScalars (le_sup_right (a := K) (b := L))) :=
  have := isSeparable_adjoin_intermediateField K L
  AlgEquiv.Algebra.isSeparable (equivOfEq (extendScalars_sup_right_eq_adjoin K L).symm)

/-- If `N / F` is separable, then the compositum `M ⊔ N` is separable over `M`. -/
theorem isSeparable_extendScalars_sup_left (M N : IntermediateField F E)
    [Algebra.IsSeparable F N] :
    Algebra.IsSeparable M ↥(extendScalars (le_sup_left (a := M) (b := N))) :=
  have := isSeparable_adjoin_intermediateField N M
  AlgEquiv.Algebra.isSeparable (equivOfEq (extendScalars_sup_left_eq_adjoin M N).symm)

/-- If `K / F` is Galois, then the compositum `K ⊔ L` is Galois over `L`. -/
theorem isGalois_extendScalars_sup_right (K L : IntermediateField F E) [IsGalois F K] :
    IsGalois L ↥(extendScalars (le_sup_right (a := K) (b := L))) :=
  have := normal_extendScalars_sup_right K L; have := isSeparable_extendScalars_sup_right K L; ⟨⟩

/-- If `N / F` is Galois, then the compositum `M ⊔ N` is Galois over `M`. -/
theorem isGalois_extendScalars_sup_left (M N : IntermediateField F E) [IsGalois F N] :
    IsGalois M ↥(extendScalars (le_sup_left (a := M) (b := N))) :=
  have := normal_extendScalars_sup_left M N; have := isSeparable_extendScalars_sup_left M N; ⟨⟩

/-- If `K / F` is finite-dimensional, then `K ⊔ L` is finite-dimensional over `L`. -/
theorem finiteDimensional_extendScalars_sup_right (K L : IntermediateField F E)
    [FiniteDimensional F K] :
    FiniteDimensional L ↥(extendScalars (le_sup_right (a := K) (b := L))) :=
  have := finiteDimensional_adjoin_intermediateField K L
  (equivOfEq (extendScalars_sup_right_eq_adjoin K L).symm).toLinearEquiv.finiteDimensional

/-- If `N / F` is finite-dimensional, then `M ⊔ N` is finite-dimensional over `M`. -/
theorem finiteDimensional_extendScalars_sup_left (M N : IntermediateField F E)
    [FiniteDimensional F N] :
    FiniteDimensional M ↥(extendScalars (le_sup_left (a := M) (b := N))) :=
  have := finiteDimensional_adjoin_intermediateField N M
  (equivOfEq (extendScalars_sup_left_eq_adjoin M N).symm).toLinearEquiv.finiteDimensional

private noncomputable def equivTopOfSupEqTop {K L : IntermediateField F E} (h : K ⊔ L = ⊤) :
    ↥(extendScalars (le_sup_right (a := K) (b := L))) ≃ₐ[L] E :=
  (equivOfEq (restrictScalars_injective F (by
    rw [extendScalars_restrictScalars, h, restrictScalars_top]))).trans topEquiv

/-- If `K ⊔ L = ⊤` and `K / F` is normal, then `E / L` is normal. -/
theorem normal_of_sup_eq_top (K L : IntermediateField F E) [Normal F K] (h : K ⊔ L = ⊤) :
    Normal L E :=
  have := normal_extendScalars_sup_right K L
  Normal.of_algEquiv (equivTopOfSupEqTop h)

/-- If `K ⊔ L = ⊤` and `K / F` is separable, then `E / L` is separable. -/
theorem isSeparable_of_sup_eq_top (K L : IntermediateField F E) [Algebra.IsSeparable F K]
    (h : K ⊔ L = ⊤) : Algebra.IsSeparable L E :=
  have := isSeparable_extendScalars_sup_right K L
  AlgEquiv.Algebra.isSeparable (equivTopOfSupEqTop h)

/-- If `K ⊔ L = ⊤` and `K / F` is Galois, then `E / L` is Galois. -/
theorem isGalois_of_sup_eq_top (K L : IntermediateField F E) [IsGalois F K] (h : K ⊔ L = ⊤) :
    IsGalois L E :=
  have := normal_of_sup_eq_top K L h; have := isSeparable_of_sup_eq_top K L h; ⟨⟩

/-- If `K ⊔ L = ⊤` and `K / F` is finite-dimensional, then `E / L` is finite-dimensional. -/
theorem finiteDimensional_of_sup_eq_top (K L : IntermediateField F E) [FiniteDimensional F K]
    (h : K ⊔ L = ⊤) : FiniteDimensional L E :=
  have := finiteDimensional_extendScalars_sup_right K L
  (equivTopOfSupEqTop h).toLinearEquiv.finiteDimensional

/-- If `M` and `N` are normal over `K ≤ M ⊓ N`, then `M ⊔ N` is normal over `K`. -/
theorem normal_extendScalars_sup {K M N : IntermediateField F E}
    (hKM : K ≤ M) (hKN : K ≤ N) [Normal K ↥(extendScalars hKM)] [Normal K ↥(extendScalars hKN)] :
    Normal K ↥(extendScalars (hKM.trans (le_sup_left (b := N)))) :=
  Normal.of_algEquiv (equivOfEq (extendScalars_sup hKM hKN))

/-- If `M` and `N` are separable over `K ≤ M ⊓ N`, then `M ⊔ N` is separable over `K`. -/
theorem isSeparable_extendScalars_sup {K M N : IntermediateField F E}
    (hKM : K ≤ M) (hKN : K ≤ N) [Algebra.IsSeparable K ↥(extendScalars hKM)]
    [Algebra.IsSeparable K ↥(extendScalars hKN)] :
    Algebra.IsSeparable K ↥(extendScalars (hKM.trans (le_sup_left (b := N)))) :=
  AlgEquiv.Algebra.isSeparable (equivOfEq (extendScalars_sup hKM hKN))

/-- If `M` and `N` are Galois over `K ≤ M ⊓ N`, then `M ⊔ N` is Galois over `K`. -/
theorem isGalois_extendScalars_sup {K M N : IntermediateField F E}
    (hKM : K ≤ M) (hKN : K ≤ N) [IsGalois K ↥(extendScalars hKM)]
    [IsGalois K ↥(extendScalars hKN)] :
    IsGalois K ↥(extendScalars (hKM.trans (le_sup_left (b := N)))) :=
  have := normal_extendScalars_sup hKM hKN; have := isSeparable_extendScalars_sup hKM hKN; ⟨⟩

/-- If `M` and `N` are finite-dimensional over `K ≤ M ⊓ N`, then `M ⊔ N` is finite-dimensional over
`K`. -/
theorem finiteDimensional_extendScalars_sup {K M N : IntermediateField F E}
    (hKM : K ≤ M) (hKN : K ≤ N) [FiniteDimensional K ↥(extendScalars hKM)]
    [FiniteDimensional K ↥(extendScalars hKN)] :
    FiniteDimensional K ↥(extendScalars (hKM.trans (le_sup_left (b := N)))) :=
  (equivOfEq (extendScalars_sup hKM hKN)).toLinearEquiv.finiteDimensional

end CompositumTransfer

/-! ### Compositum Galois restriction homomorphisms and group isomorphisms -/

section CompositumRestrictionEquiv

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

section SupTopEquiv

variable (K L : IntermediateField F E) [IsGalois F K] [FiniteDimensional F K]

/-- Canonical multiplicative isomorphism `Gal(E/L) ≃* Gal(K/F)` induced by restriction of
automorphisms when `K / F` is finite Galois, `K ⊔ L = ⊤`, and `K ⊓ L = ⊥`. -/
noncomputable def restrictRestrictAlgEquivMapEquiv (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥) :
    Gal(E/L) ≃* Gal(K/F) :=
  have : FiniteDimensional L E := finiteDimensional_of_sup_eq_top K L hsup
  have : IsGalois L E := isGalois_of_sup_eq_top K L hsup
  MulEquiv.ofBijective (restrictRestrictAlgEquivMapHom F K L E)
    ⟨restrictRestrictAlgEquivMapHom_injective K L hsup,
      restrictRestrictAlgEquivMapHom_surjective K L hinf⟩

/-- Definitional unfolding of `restrictRestrictAlgEquivMapEquiv`. -/
lemma restrictRestrictAlgEquivMapEquiv_def (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥) :
    restrictRestrictAlgEquivMapEquiv K L hsup hinf =
      have : FiniteDimensional L E := finiteDimensional_of_sup_eq_top K L hsup
      have : IsGalois L E := isGalois_of_sup_eq_top K L hsup
      MulEquiv.ofBijective (restrictRestrictAlgEquivMapHom F K L E)
        ⟨restrictRestrictAlgEquivMapHom_injective K L hsup,
          restrictRestrictAlgEquivMapHom_surjective K L hinf⟩ := rfl

/-- Coercing `restrictRestrictAlgEquivMapEquiv` to a `MonoidHom` recovers
`restrictRestrictAlgEquivMapHom`. -/
@[simp, grind =]
lemma coe_restrictRestrictAlgEquivMapEquiv_toMonoidHom (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥) :
    (restrictRestrictAlgEquivMapEquiv K L hsup hinf : Gal(E/L) →* Gal(K/F)) =
      restrictRestrictAlgEquivMapHom F K L E := rfl

/-- Evaluation of `restrictRestrictAlgEquivMapEquiv K L hsup hinf φ` on `x : K` agrees with
`φ x`. -/
@[simp, grind =]
lemma restrictRestrictAlgEquivMapEquiv_apply (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥)
    (φ : Gal(E/L)) (x : K) :
    (restrictRestrictAlgEquivMapEquiv K L hsup hinf φ x : E) = φ x :=
  restrictRestrictAlgEquivMapHom_apply K L φ x

/-- Evaluation of `(restrictRestrictAlgEquivMapEquiv K L hsup hinf).symm ψ` on `x : K` agrees
with `ψ x`. -/
@[simp, grind =]
lemma restrictRestrictAlgEquivMapEquiv_symm_apply (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥)
    (ψ : Gal(K/F)) (x : K) :
    ((restrictRestrictAlgEquivMapEquiv K L hsup hinf).symm ψ (x : E)) = (ψ x : E) := by
  simpa only [MulEquiv.apply_symm_apply] using
    (restrictRestrictAlgEquivMapEquiv_apply K L hsup hinf
      ((restrictRestrictAlgEquivMapEquiv K L hsup hinf).symm ψ) x).symm

/-- Canonical multiplicative isomorphism `Gal(E/L) ≃* Gal(K / (K ⊓ L))` induced by restriction of
automorphisms when `K / F` is finite Galois and `K ⊔ L = ⊤`. -/
noncomputable def galRestrictInfEquiv (hsup : K ⊔ L = ⊤) :
    Gal(E/L) ≃* Gal(↥(extendScalars (inf_le_left (a := K) (b := L)))/↥(K ⊓ L)) :=
  restrictRestrictAlgEquivMapEquiv
    (extendScalars (inf_le_left (a := K) (b := L)))
    (extendScalars (inf_le_right (a := K) (b := L)))
    (extendScalars_sup_eq_top inf_le_left inf_le_right hsup) extendScalars_inf_eq_bot

/-- Definitional unfolding of `galRestrictInfEquiv`. -/
lemma galRestrictInfEquiv_def (hsup : K ⊔ L = ⊤) :
    galRestrictInfEquiv K L hsup = restrictRestrictAlgEquivMapEquiv
      (extendScalars (inf_le_left (a := K) (b := L)))
      (extendScalars (inf_le_right (a := K) (b := L)))
      (extendScalars_sup_eq_top inf_le_left inf_le_right hsup) extendScalars_inf_eq_bot := rfl

/-- Evaluation of `galRestrictInfEquiv K L hsup φ` on `x` agrees with `φ x`. -/
@[simp, grind =]
lemma galRestrictInfEquiv_apply (hsup : K ⊔ L = ⊤) (φ : Gal(E/L))
    (x : ↥(extendScalars (inf_le_left (a := K) (b := L)))) :
    (galRestrictInfEquiv K L hsup φ x : E) = φ x :=
  restrictRestrictAlgEquivMapHom_apply
    (extendScalars (inf_le_left (a := K) (b := L)))
    (extendScalars (inf_le_right (a := K) (b := L))) φ x

/-- Evaluation of `(galRestrictInfEquiv K L hsup).symm ψ` on `x` agrees with `ψ x`. -/
@[simp, grind =]
lemma galRestrictInfEquiv_symm_apply (hsup : K ⊔ L = ⊤)
    (ψ : Gal(↥(extendScalars (inf_le_left (a := K) (b := L)))/↥(K ⊓ L)))
    (x : ↥(extendScalars (inf_le_left (a := K) (b := L)))) :
    ((galRestrictInfEquiv K L hsup).symm ψ (x : E)) = (ψ x : E) :=
  restrictRestrictAlgEquivMapEquiv_symm_apply
    (extendScalars (inf_le_left (a := K) (b := L)))
    (extendScalars (inf_le_right (a := K) (b := L)))
    (extendScalars_sup_eq_top inf_le_left inf_le_right hsup) extendScalars_inf_eq_bot ψ x

end SupTopEquiv

section AdjoinAndSupEquiv

variable (N M : IntermediateField F E)

/-- Canonical restriction homomorphism `Gal(↥(adjoin M (N : Set E))/↥M) →* Gal(N/F)` when `N / F`
is normal. -/
noncomputable def adjoinGalRestrictHom [Normal F N] :
    Gal(↥(adjoin M (N : Set E))/↥M) →* Gal(N/F) :=
  let : Algebra N ↥(adjoin M (N : Set E)) :=
    (inclusion (le_restrictScalars_adjoin N M)).toRingHom.toAlgebra
  have : IsScalarTower F N ↥(adjoin M (N : Set E)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  (AlgEquiv.restrictNormalHom N).comp
    (MulSemiringAction.toAlgAut Gal(↥(adjoin M (N : Set E))/↥M) F ↥(adjoin M (N : Set E)))

/-- Definitional unfolding of `adjoinGalRestrictHom`. -/
lemma adjoinGalRestrictHom_def [Normal F N] :
    adjoinGalRestrictHom N M =
      let : Algebra N ↥(adjoin M (N : Set E)) :=
        (inclusion (le_restrictScalars_adjoin N M)).toRingHom.toAlgebra
      have : IsScalarTower F N ↥(adjoin M (N : Set E)) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      (AlgEquiv.restrictNormalHom N).comp
        (MulSemiringAction.toAlgAut Gal(↥(adjoin M (N : Set E))/↥M) F ↥(adjoin M (N : Set E))) :=
  rfl

/-- Evaluation of `adjoinGalRestrictHom N M φ` on `x : N` agrees with `φ` in `E`. -/
@[simp, grind =]
lemma adjoinGalRestrictHom_apply [Normal F N]
    (φ : Gal(↥(adjoin M (N : Set E))/↥M)) (x : N) :
    (adjoinGalRestrictHom N M φ x : E) =
      (φ ⟨x.val, subset_adjoin M (N : Set E) x.property⟩ : E) := by
  let : Algebra N ↥(adjoin M (N : Set E)) :=
    (inclusion (le_restrictScalars_adjoin N M)).toRingHom.toAlgebra
  have : IsScalarTower F N ↥(adjoin M (N : Set E)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact congr_arg Subtype.val (AlgEquiv.restrictNormal_commutes
    (MulSemiringAction.toAlgAut Gal(↥(adjoin M (N : Set E))/↥M) F ↥(adjoin M (N : Set E)) φ) N x)

/-- `adjoinGalRestrictHom N M` is injective for any normal `N / F` and any `M / F`. -/
theorem adjoinGalRestrictHom_injective [Normal F N] :
    Function.Injective (adjoinGalRestrictHom N M) := by
  let P := adjoin M (N : Set E)
  refine (injective_iff_map_eq_one _).mpr fun φ hφ ↦ ?_
  let H := Subgroup.closure ({φ} : Set Gal(P/M))
  have hP_le : P ≤ (fixedField H).map P.val := by
    rw [adjoin_le_iff]
    intro z hz
    let zP : P := ⟨z, subset_adjoin M (N : Set E) hz⟩
    have h_stab : H ≤ MulAction.stabilizer Gal(P/M) zP := by
      rw [Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
        MulAction.mem_stabilizer_iff]
      apply Subtype.ext
      rw [AlgEquiv.smul_def, ← adjoinGalRestrictHom_apply N M φ ⟨z, hz⟩, hφ]
      rfl
    exact ⟨zP, (mem_fixedField_iff H zP).mpr fun g hg ↦ h_stab hg, rfl⟩
  ext x
  obtain ⟨y, hy, hyx⟩ := hP_le x.property
  have hyeq : y = x := Subtype.ext hyx
  subst hyeq
  exact congr_arg Subtype.val
    ((mem_fixedField_iff H y).mp hy φ (Subgroup.subset_closure (Set.mem_singleton φ)))

/-- If `N / F` is finite Galois and `N ⊓ M = ⊥`, then `adjoinGalRestrictHom N M` is surjective. -/
theorem adjoinGalRestrictHom_surjective [IsGalois F N] [FiniteDimensional F N] (hNM : N ⊓ M = ⊥) :
    Function.Surjective (adjoinGalRestrictHom N M) := by
  let P := adjoin M (N : Set E)
  have : IsGalois M P := isGalois_adjoin_intermediateField N M
  have : FiniteDimensional M P := finiteDimensional_adjoin_intermediateField N M
  suffices fixedField (adjoinGalRestrictHom N M).range = ⊥ from
    MonoidHom.range_eq_top.mp <|
      fixingSubgroup_fixedField (adjoinGalRestrictHom N M).range ▸ this ▸ fixingSubgroup_bot
  refine eq_bot_iff.mpr fun ⟨x, hx₁⟩ hx₂ ↦ ?_
  have hxP : (⟨x, subset_adjoin M (N : Set E) hx₁⟩ : P) ∈ (⊥ : IntermediateField M P) := by
    refine (IsGalois.mem_bot_iff_fixed _).mpr fun φ ↦ Subtype.ext ?_
    rw [← adjoinGalRestrictHom_apply N M φ ⟨x, hx₁⟩]
    rw [mem_fixedField_iff] at hx₂
    exact congr_arg ((↑) : N → E) <| hx₂ (adjoinGalRestrictHom N M φ) ⟨φ, rfl⟩
  obtain ⟨⟨y, hyM⟩, hyx⟩ := mem_bot.mp hxP
  have hxy : y = x := congr_arg Subtype.val hyx
  subst hxy
  obtain ⟨z, rfl⟩ := mem_bot.mp (hNM ▸ mem_inf.mpr ⟨hx₁, hyM⟩ : y ∈ (⊥ : IntermediateField F E))
  exact mem_bot.mpr ⟨z, rfl⟩

/-- If `N / F` is finite Galois and `N ⊓ M = ⊥`, then `adjoinGalRestrictHom N M` is bijective. -/
theorem adjoinGalRestrictHom_bijective [IsGalois F N] [FiniteDimensional F N] (hNM : N ⊓ M = ⊥) :
    Function.Bijective (adjoinGalRestrictHom N M) :=
  ⟨adjoinGalRestrictHom_injective N M, adjoinGalRestrictHom_surjective N M hNM⟩

/-- Canonical group isomorphism `Gal(↥(adjoin M (N : Set E))/↥M) ≃* Gal(N/F)` when `N / F` is
finite Galois and `N ⊓ M = ⊥`. -/
noncomputable def compositumGalRestrictMulEquiv [IsGalois F N] [FiniteDimensional F N]
    (hNM : N ⊓ M = ⊥) : Gal(↥(adjoin M (N : Set E))/↥M) ≃* Gal(N/F) :=
  MulEquiv.ofBijective (adjoinGalRestrictHom N M) (adjoinGalRestrictHom_bijective N M hNM)

/-- Definitional unfolding of `compositumGalRestrictMulEquiv`. -/
lemma compositumGalRestrictMulEquiv_def [IsGalois F N] [FiniteDimensional F N] (hNM : N ⊓ M = ⊥) :
    compositumGalRestrictMulEquiv N M hNM =
      MulEquiv.ofBijective (adjoinGalRestrictHom N M) (adjoinGalRestrictHom_bijective N M hNM) :=
  rfl

/-- Coercing `compositumGalRestrictMulEquiv` to a `MonoidHom` recovers `adjoinGalRestrictHom`. -/
@[simp, grind =]
lemma coe_compositumGalRestrictMulEquiv_toMonoidHom [IsGalois F N] [FiniteDimensional F N]
    (hNM : N ⊓ M = ⊥) :
    (compositumGalRestrictMulEquiv N M hNM : Gal(↥(adjoin M (N : Set E))/↥M) →* Gal(N/F)) =
      adjoinGalRestrictHom N M := rfl

/-- Evaluation of `compositumGalRestrictMulEquiv N M hNM φ` on `x : N` agrees with `φ` in `E`. -/
@[simp, grind =]
lemma compositumGalRestrictMulEquiv_apply [IsGalois F N] [FiniteDimensional F N]
    (hNM : N ⊓ M = ⊥) (φ : Gal(↥(adjoin M (N : Set E))/↥M)) (x : N) :
    (compositumGalRestrictMulEquiv N M hNM φ x : E) =
      (φ ⟨x.val, subset_adjoin M (N : Set E) x.property⟩ : E) :=
  adjoinGalRestrictHom_apply N M φ x

/-- Evaluation of `(compositumGalRestrictMulEquiv N M hNM).symm ψ` on `x : N` agrees with
`ψ x`. -/
@[simp, grind =]
lemma compositumGalRestrictMulEquiv_symm_apply [IsGalois F N] [FiniteDimensional F N]
    (hNM : N ⊓ M = ⊥) (ψ : Gal(N/F)) (x : N) :
    ((compositumGalRestrictMulEquiv N M hNM).symm ψ ⟨x.val,
      subset_adjoin M (N : Set E) x.property⟩ : E) =
      (ψ x : E) := by
  simpa only [MulEquiv.apply_symm_apply] using
    (compositumGalRestrictMulEquiv_apply N M hNM
      ((compositumGalRestrictMulEquiv N M hNM).symm ψ) x).symm

/-- Canonical group isomorphism `Gal(↥(extendScalars (le_sup_right (a := N) (b := M)))/↥M) ≃*
Gal(N/F)` when `N / F` is finite Galois and `N ⊓ M = ⊥`. -/
noncomputable def supGalRestrictMulEquiv [IsGalois F N] [FiniteDimensional F N]
    (hNM : N ⊓ M = ⊥) : Gal(↥(extendScalars (le_sup_right (a := N) (b := M)))/↥M) ≃* Gal(N/F) :=
  (AlgEquiv.autCongr (equivOfEq (extendScalars_sup_right_eq_adjoin N M))).trans
    (compositumGalRestrictMulEquiv N M hNM)

/-- Definitional unfolding of `supGalRestrictMulEquiv`. -/
lemma supGalRestrictMulEquiv_def [IsGalois F N] [FiniteDimensional F N] (hNM : N ⊓ M = ⊥) :
    supGalRestrictMulEquiv N M hNM =
      (AlgEquiv.autCongr (equivOfEq (extendScalars_sup_right_eq_adjoin N M))).trans
        (compositumGalRestrictMulEquiv N M hNM) := rfl

/-- Evaluation of `supGalRestrictMulEquiv N M hNM φ` on `x : N` agrees with `φ` in `E`. -/
@[simp, grind =]
lemma supGalRestrictMulEquiv_apply [IsGalois F N] [FiniteDimensional F N] (hNM : N ⊓ M = ⊥)
    (φ : Gal(↥(extendScalars (le_sup_right (a := N) (b := M)))/↥M)) (x : N) :
    (supGalRestrictMulEquiv N M hNM φ x : E) =
      (φ ⟨x.val, le_sup_left (a := N) (b := M) x.property⟩ : E) :=
  adjoinGalRestrictHom_apply N M
    (AlgEquiv.autCongr (equivOfEq (extendScalars_sup_right_eq_adjoin N M)) φ) x

/-- Evaluation of `(supGalRestrictMulEquiv N M hNM).symm ψ` on `x : N` agrees with `ψ x`. -/
@[simp, grind =]
lemma supGalRestrictMulEquiv_symm_apply [IsGalois F N] [FiniteDimensional F N] (hNM : N ⊓ M = ⊥)
    (ψ : Gal(N/F)) (x : N) :
    ((supGalRestrictMulEquiv N M hNM).symm ψ ⟨x.val, le_sup_left (a := N) (b :=
      M) x.property⟩ : E) =
      (ψ x : E) := by
  simpa only [MulEquiv.apply_symm_apply] using
    (supGalRestrictMulEquiv_apply N M hNM ((supGalRestrictMulEquiv N M hNM).symm ψ) x).symm

end AdjoinAndSupEquiv

section SupLeftInfEquiv

variable (M N : IntermediateField F E)

/-- Canonical restriction homomorphism from `Gal((M ⊔ N)/M)` to `Gal(N / (M ⊓ N))` when `N / F` is
normal. -/
noncomputable def restrictExtendScalarsSupLeftInfHom [Normal F N] :
    Gal(↥(extendScalars (le_sup_left (a := M) (b := N)))/M) →*
      Gal(↥(extendScalars (inf_le_right (a := M) (b := N)))/↥(M ⊓ N)) :=
  (adjoinGalRestrictHom
    (extendScalars (inf_le_right (a := M) (b := N)))
    (extendScalars (inf_le_left (a := M) (b := N)))).comp
    (AlgEquiv.autCongr (equivOfEq (extendScalars_sup_left_eq_adjoin M N))).toMonoidHom

/-- Definitional unfolding of `restrictExtendScalarsSupLeftInfHom`. -/
lemma restrictExtendScalarsSupLeftInfHom_def [Normal F N] :
    restrictExtendScalarsSupLeftInfHom M N =
      (adjoinGalRestrictHom
        (extendScalars (inf_le_right (a := M) (b := N)))
        (extendScalars (inf_le_left (a := M) (b := N)))).comp
        (AlgEquiv.autCongr (equivOfEq (extendScalars_sup_left_eq_adjoin M N))).toMonoidHom := rfl

/-- Evaluation of `restrictExtendScalarsSupLeftInfHom M N φ` on `x` agrees with `φ` in `E`. -/
@[simp, grind =]
lemma restrictExtendScalarsSupLeftInfHom_apply [Normal F N]
    (φ : Gal(↥(extendScalars (le_sup_left (a := M) (b := N)))/M))
    (x : ↥(extendScalars (inf_le_right (a := M) (b := N)))) :
    (restrictExtendScalarsSupLeftInfHom M N φ x : E) =
      (φ ⟨x.val, le_sup_right (a := M) (b := N) x.property⟩ : E) :=
  adjoinGalRestrictHom_apply
    (extendScalars (inf_le_right (a := M) (b := N)))
    (extendScalars (inf_le_left (a := M) (b := N)))
    ((AlgEquiv.autCongr (equivOfEq (extendScalars_sup_left_eq_adjoin M N))) φ) x

/-- For any normal `N / F` and any `M`, `restrictExtendScalarsSupLeftInfHom M N` is injective. -/
theorem restrictExtendScalarsSupLeftInfHom_injective [Normal F N] :
    Function.Injective (restrictExtendScalarsSupLeftInfHom M N) :=
  (adjoinGalRestrictHom_injective
    (extendScalars (inf_le_right (a := M) (b := N)))
    (extendScalars (inf_le_left (a := M) (b := N)))).comp (MulEquiv.injective _)

/-- When `N / F` is finite Galois, `restrictExtendScalarsSupLeftInfHom M N` is surjective. -/
theorem restrictExtendScalarsSupLeftInfHom_surjective [IsGalois F N] [FiniteDimensional F N] :
    Function.Surjective (restrictExtendScalarsSupLeftInfHom M N) :=
  (adjoinGalRestrictHom_surjective
    (extendScalars (inf_le_right (a := M) (b := N)))
    (extendScalars (inf_le_left (a := M) (b := N)))
    ((inf_comm _ _).trans extendScalars_inf_eq_bot)).comp (MulEquiv.surjective _)

/-- When `N / F` is finite Galois, `restrictExtendScalarsSupLeftInfHom M N` is bijective. -/
theorem restrictExtendScalarsSupLeftInfHom_bijective [IsGalois F N] [FiniteDimensional F N] :
    Function.Bijective (restrictExtendScalarsSupLeftInfHom M N) :=
  ⟨restrictExtendScalarsSupLeftInfHom_injective M N,
    restrictExtendScalarsSupLeftInfHom_surjective M N⟩

/-- Canonical multiplicative isomorphism `Gal((M ⊔ N)/M) ≃* Gal(N / (M ⊓ N))` induced by
restriction of automorphisms when `N / F` is finite Galois. -/
noncomputable def galExtendScalarsSupLeftInfEquiv [IsGalois F N] [FiniteDimensional F N] :
    Gal(↥(extendScalars (le_sup_left (a := M) (b := N)))/M) ≃*
      Gal(↥(extendScalars (inf_le_right (a := M) (b := N)))/↥(M ⊓ N)) :=
  MulEquiv.ofBijective (restrictExtendScalarsSupLeftInfHom M N)
    (restrictExtendScalarsSupLeftInfHom_bijective M N)

/-- Definitional unfolding of `galExtendScalarsSupLeftInfEquiv`. -/
lemma galExtendScalarsSupLeftInfEquiv_def [IsGalois F N] [FiniteDimensional F N] :
    galExtendScalarsSupLeftInfEquiv M N =
      MulEquiv.ofBijective (restrictExtendScalarsSupLeftInfHom M N)
        (restrictExtendScalarsSupLeftInfHom_bijective M N) := rfl

/-- Coercing `galExtendScalarsSupLeftInfEquiv` to a `MonoidHom` recovers
`restrictExtendScalarsSupLeftInfHom`. -/
@[simp, grind =]
lemma coe_galExtendScalarsSupLeftInfEquiv_toMonoidHom [IsGalois F N] [FiniteDimensional F N] :
    (galExtendScalarsSupLeftInfEquiv M N :
      Gal(↥(extendScalars (le_sup_left (a := M) (b := N)))/M) →*
        Gal(↥(extendScalars (inf_le_right (a := M) (b := N)))/↥(M ⊓ N))) =
      restrictExtendScalarsSupLeftInfHom M N := rfl

/-- Evaluation of `galExtendScalarsSupLeftInfEquiv M N φ` on `x` agrees with `φ` in `E`. -/
@[simp, grind =]
lemma galExtendScalarsSupLeftInfEquiv_apply [IsGalois F N] [FiniteDimensional F N]
    (φ : Gal(↥(extendScalars (le_sup_left (a := M) (b := N)))/M))
    (x : ↥(extendScalars (inf_le_right (a := M) (b := N)))) :
    (galExtendScalarsSupLeftInfEquiv M N φ x : E) =
      (φ ⟨x.val, le_sup_right (a := M) (b := N) x.property⟩ : E) :=
  restrictExtendScalarsSupLeftInfHom_apply M N φ x

/-- Evaluation of `(galExtendScalarsSupLeftInfEquiv M N).symm ψ` on `x` agrees with `ψ x`. -/
@[simp, grind =]
lemma galExtendScalarsSupLeftInfEquiv_symm_apply [IsGalois F N] [FiniteDimensional F N]
    (ψ : Gal(↥(extendScalars (inf_le_right (a := M) (b := N)))/↥(M ⊓ N)))
    (x : ↥(extendScalars (inf_le_right (a := M) (b := N)))) :
    ((galExtendScalarsSupLeftInfEquiv M N).symm ψ ⟨x.val, le_sup_right (a := M) (b :=
      N) x.property⟩ : E) =
      (ψ x : E) := by
  simpa only [MulEquiv.apply_symm_apply] using
    (galExtendScalarsSupLeftInfEquiv_apply M N
      ((galExtendScalarsSupLeftInfEquiv M N).symm ψ) x).symm

end SupLeftInfEquiv

end CompositumRestrictionEquiv

/-! ### Asymmetric fiber-product subgroup and isomorphism for composita -/

section CompositumFiberProduct

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (M N : IntermediateField F E)

section NormalBoth

variable [Normal F M] [Normal F N]

/-- Evaluation of the first component of `restrictNormalHomSupProd M N σ` on `x : M` agrees with
`σ`. -/
lemma restrictNormalHomSupProd_fst_apply (σ : Gal(↥(M ⊔ N)/F)) (x : M) :
    ((restrictNormalHomSupProd M N σ).1 x : E) =
      (σ ⟨x.val, le_sup_left (a := M) (b := N) x.property⟩ : E) := by
  let : Algebra M ↥(M ⊔ N) := (inclusion le_sup_left).toAlgebra
  exact congr_arg Subtype.val (AlgEquiv.restrictNormal_commutes σ M x)

/-- Evaluation of the second component of `restrictNormalHomSupProd M N σ` on `x : N` agrees with
`σ`. -/
lemma restrictNormalHomSupProd_snd_apply (σ : Gal(↥(M ⊔ N)/F)) (x : N) :
    ((restrictNormalHomSupProd M N σ).2 x : E) =
      (σ ⟨x.val, le_sup_right (a := M) (b := N) x.property⟩ : E) := by
  let : Algebra N ↥(M ⊔ N) := (inclusion le_sup_right).toAlgebra
  exact congr_arg Subtype.val (AlgEquiv.restrictNormal_commutes σ N x)

/-- Restricting an `M`-automorphism of `M ⊔ N` to `M` via `restrictNormalHomSupProd` gives `1`. -/
@[simp, grind =]
lemma restrictNormalHomSupProd_restrictScalars_fst
    (φ : Gal(↥(extendScalars (le_sup_left (a := M) (b := N)))/M)) :
    (restrictNormalHomSupProd M N (φ.restrictScalars F : Gal(↥(M ⊔ N)/F))).1 = 1 := by
  ext x
  exact (restrictNormalHomSupProd_fst_apply M N (φ.restrictScalars F) x).trans
    (congr_arg Subtype.val (φ.commutes x))

/-- The second component of `restrictNormalHomSupProd` on an `M`-automorphism `φ` agrees with
`restrictExtendScalarsSupLeftInfHom M N φ`. -/
@[simp, grind =]
lemma restrictNormalHomSupProd_restrictScalars_snd_apply
    (φ : Gal(↥(extendScalars (le_sup_left (a := M) (b := N)))/M)) (x : N) :
    ((restrictNormalHomSupProd M N (φ.restrictScalars F : Gal(↥(M ⊔ N)/F))).2 x : E) =
      (restrictExtendScalarsSupLeftInfHom M N φ ⟨x.val, x.property⟩ : E) :=
  (restrictNormalHomSupProd_snd_apply M N (φ.restrictScalars F) x).trans
    (restrictExtendScalarsSupLeftInfHom_apply M N φ ⟨x.val, x.property⟩).symm

end NormalBoth

section AsymmetricFiberProduct

variable [Normal F M] [IsGalois F N] [FiniteDimensional F N]

/-- Asymmetric fiber-product range characterization: when `M / F` is normal (not necessarily
finite-dimensional or separable) and `N / F` is finite Galois, `f ∈ Gal(M/F) × Gal(N/F)` lies in
the range of `restrictNormalHomSupProd M N` if and only if `f.1` and `f.2` agree on `M ⊓ N`.
Compare `IntermediateField.mem_range_restrictNormalHomSupProd_iff` in
`TauCeti.FieldTheory.Galois.FiberProduct` when both `M` and `N` are finite Galois. -/
theorem mem_range_restrictNormalHomSupProd_iff_of_isGalois_right (f : Gal(M/F) × Gal(N/F)) :
    f ∈ (restrictNormalHomSupProd M N).range ↔
      ∀ x : ↥(M ⊓ N), (f.1 ⟨x.val, x.property.1⟩ : E) = (f.2 ⟨x.val, x.property.2⟩ : E) := by
  refine ⟨fun ⟨σ, hσ⟩ x ↦ ?_, fun hf ↦ ?_⟩
  · rw [← hσ, restrictNormalHomSupProd_fst_apply, restrictNormalHomSupProd_snd_apply]
  · obtain ⟨σ₁, hσ₁⟩ := (inclusion (le_sup_left : M ≤ M ⊔ N)).restrictNormalHom_surjective f.1
    have hσ₁_fst : (restrictNormalHomSupProd M N σ₁).1 = f.1 := by
      ext x
      rw [restrictNormalHomSupProd_fst_apply, ← hσ₁]
      exact (congr_arg Subtype.val ((inclusion le_sup_left).restrictNormalHom_commutes σ₁ x)).symm
    let τ₀ : Gal(N/F) := (restrictNormalHomSupProd M N σ₁).2⁻¹ * f.2
    have hτ₀_fix : ∀ a : ↥(M ⊓ N), τ₀ ⟨a.val, a.property.2⟩ = ⟨a.val, a.property.2⟩ := fun a ↦ by
      have hN :
          ((restrictNormalHomSupProd M N σ₁).2 ⟨a.val, a.property.2⟩ : E) =
            (f.2 ⟨a.val, a.property.2⟩ : E) := by
        calc ((restrictNormalHomSupProd M N σ₁).2 ⟨a.val, a.property.2⟩ : E)
            = (σ₁ ⟨a.val, le_sup_right (a := M) (b := N) a.property.2⟩ : E) :=
              restrictNormalHomSupProd_snd_apply M N σ₁ ⟨a.val, a.property.2⟩
          _ = ((restrictNormalHomSupProd M N σ₁).1 ⟨a.val, a.property.1⟩ : E) :=
              (restrictNormalHomSupProd_fst_apply M N σ₁ ⟨a.val, a.property.1⟩).symm
          _ = (f.1 ⟨a.val, a.property.1⟩ : E) := by rw [hσ₁_fst]
          _ = (f.2 ⟨a.val, a.property.2⟩ : E) := hf a
      rw [AlgEquiv.mul_apply, ← Subtype.ext hN]
      exact (restrictNormalHomSupProd M N σ₁).2.symm_apply_apply ⟨a.val, a.property.2⟩
    let τ : Gal(↥(extendScalars (inf_le_right (a := M) (b := N)))/↥(M ⊓ N)) :=
      { τ₀ with
        map_smul' r a := by
          apply Subtype.ext
          have hr : (τ₀ ⟨r.val, r.property.2⟩ : E) = (r : E) := congr_arg Subtype.val (hτ₀_fix r)
          change (τ₀ (⟨r.val, r.property.2⟩ * ⟨a.val, a.property⟩) : E) =
            (r : E) * (τ₀ ⟨a.val, a.property⟩ : E)
          rw [map_mul, MulMemClass.coe_mul, hr] }
    obtain ⟨φ, hφ⟩ := restrictExtendScalarsSupLeftInfHom_surjective M N τ
    let σ₂ : Gal(↥(M ⊔ N)/F) := φ.restrictScalars F
    have h₂ : (restrictNormalHomSupProd M N σ₂).2 = τ₀ := by
      ext x; rw [restrictNormalHomSupProd_restrictScalars_snd_apply, hφ]; rfl
    refine ⟨σ₁ * σ₂, ?_⟩
    rw [map_mul]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_mul, restrictNormalHomSupProd_restrictScalars_fst, mul_one, hσ₁_fst]
    · rw [Prod.snd_mul, h₂]
      exact mul_inv_cancel_left (restrictNormalHomSupProd M N σ₁).2 f.2

/-- The asymmetric fiber-product subgroup of `Gal(M/F) × Gal(N/F)` consisting of pairs of
automorphisms agreeing on `M ⊓ N`, defined when `M / F` is normal and `N / F` is finite Galois. -/
noncomputable def galSupInfSubgroup : Subgroup (Gal(M/F) × Gal(N/F)) :=
  (restrictNormalHomSupProd M N).range.copy
    {f | ∀ x : ↥(M ⊓ N), (f.1 ⟨x.val, x.property.1⟩ : E) = (f.2 ⟨x.val, x.property.2⟩ : E)}
    (Set.ext fun f ↦ (mem_range_restrictNormalHomSupProd_iff_of_isGalois_right M N f).symm)

/-- Definitional unfolding of `galSupInfSubgroup`. -/
lemma galSupInfSubgroup_def :
    galSupInfSubgroup M N = (restrictNormalHomSupProd M N).range.copy
      {f | ∀ x : ↥(M ⊓ N), (f.1 ⟨x.val, x.property.1⟩ : E) = (f.2 ⟨x.val, x.property.2⟩ : E)}
      (Set.ext fun f ↦ (mem_range_restrictNormalHomSupProd_iff_of_isGalois_right M N f).symm) := rfl

/-- Membership in `galSupInfSubgroup M N` is agreement of components on `M ⊓ N`. -/
@[simp, grind =]
lemma mem_galSupInfSubgroup_iff (f : Gal(M/F) × Gal(N/F)) :
    f ∈ galSupInfSubgroup M N ↔
      ∀ x : ↥(M ⊓ N), (f.1 ⟨x.val, x.property.1⟩ : E) = (f.2 ⟨x.val, x.property.2⟩ : E) := Iff.rfl

/-- Characterization of `galSupInfSubgroup M N` in terms of `AlgHom.restrictNormalHom` along the
inclusions of `M ⊓ N` into `M` and `N`. -/
theorem mem_galSupInfSubgroup_iff_restrictNormalHom_eq (f : Gal(M/F) × Gal(N/F)) :
    f ∈ galSupInfSubgroup M N ↔
      (inclusion (inf_le_left : M ⊓ N ≤ M)).restrictNormalHom f.1 =
        (inclusion (inf_le_right : M ⊓ N ≤ N)).restrictNormalHom f.2 := by
  rw [mem_galSupInfSubgroup_iff]
  have key₁ (x : ↥(M ⊓ N)) :
      (((inclusion (inf_le_left : M ⊓ N ≤ M)).restrictNormalHom f.1 x : ↥(M ⊓ N)) : E) =
        (f.1 ⟨x.val, x.property.1⟩ : E) :=
    congr_arg Subtype.val ((inclusion (inf_le_left : M ⊓ N ≤ M)).restrictNormalHom_commutes f.1 x)
  have key₂ (x : ↥(M ⊓ N)) :
      (((inclusion (inf_le_right : M ⊓ N ≤ N)).restrictNormalHom f.2 x : ↥(M ⊓ N)) : E) =
        (f.2 ⟨x.val, x.property.2⟩ : E) :=
    congr_arg Subtype.val ((inclusion (inf_le_right : M ⊓ N ≤ N)).restrictNormalHom_commutes f.2 x)
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · ext x; rw [key₁, key₂, h x]
  · rw [← key₁, ← key₂, h]

/-- The range of `restrictNormalHomSupProd M N` coincides with `galSupInfSubgroup M N`. -/
@[simp, grind =]
theorem range_restrictNormalHomSupProd_eq_galSupInfSubgroup :
    (restrictNormalHomSupProd M N).range = galSupInfSubgroup M N := by
  ext f; exact mem_range_restrictNormalHomSupProd_iff_of_isGalois_right M N f

/-- Canonical multiplicative isomorphism `Gal(↥(M ⊔ N)/F) ≃* ↥(galSupInfSubgroup M N)` when `M / F`
is normal and `N / F` is finite Galois. -/
noncomputable def galSupRestrictInfEquiv : Gal(↥(M ⊔ N)/F) ≃* ↥(galSupInfSubgroup M N) :=
  MulEquiv.ofBijective
    ((restrictNormalHomSupProd M N).codRestrict (galSupInfSubgroup M N) fun σ ↦
      (mem_range_restrictNormalHomSupProd_iff_of_isGalois_right M N _).mp ⟨σ, rfl⟩)
    ⟨(restrictNormalHomSupProd_injective M N).codRestrict _,
      fun ⟨f, hf⟩ ↦ by
        obtain ⟨σ, hσ⟩ := (mem_range_restrictNormalHomSupProd_iff_of_isGalois_right M N f).mpr hf
        exact ⟨σ, Subtype.ext hσ⟩⟩

/-- Definitional unfolding of `galSupRestrictInfEquiv`. -/
lemma galSupRestrictInfEquiv_def :
    galSupRestrictInfEquiv M N = MulEquiv.ofBijective
      ((restrictNormalHomSupProd M N).codRestrict (galSupInfSubgroup M N) fun σ ↦
        (mem_range_restrictNormalHomSupProd_iff_of_isGalois_right M N _).mp ⟨σ, rfl⟩)
      ⟨(restrictNormalHomSupProd_injective M N).codRestrict _, fun ⟨f, hf⟩ ↦ by
        obtain ⟨σ, hσ⟩ := (mem_range_restrictNormalHomSupProd_iff_of_isGalois_right M N f).mpr hf
        exact ⟨σ, Subtype.ext hσ⟩⟩ := rfl

/-- The underlying pair of `galSupRestrictInfEquiv M N σ` is `restrictNormalHomSupProd M N σ`. -/
@[simp, grind =]
lemma galSupRestrictInfEquiv_apply (σ : Gal(↥(M ⊔ N)/F)) :
    (galSupRestrictInfEquiv M N σ : Gal(M/F) × Gal(N/F)) = restrictNormalHomSupProd M N σ := rfl

/-- Evaluation of `(galSupRestrictInfEquiv M N).symm f` on `x : M` agrees with `f.1.1 x`. -/
@[simp, grind =]
lemma galSupRestrictInfEquiv_symm_apply_left (f : ↥(galSupInfSubgroup M N)) (x : M) :
    ((galSupRestrictInfEquiv M N).symm f ⟨x.val, le_sup_left (a := M) (b := N) x.property⟩ : E) =
      (f.val.1 x : E) :=
  (restrictNormalHomSupProd_fst_apply M N _ x).symm.trans <|
    congr_arg (fun g : ↥(galSupInfSubgroup M N) ↦ (g.val.1 x : E))
      ((galSupRestrictInfEquiv M N).apply_symm_apply f)

/-- Evaluation of `(galSupRestrictInfEquiv M N).symm f` on `x : N` agrees with `f.1.2 x`. -/
@[simp, grind =]
lemma galSupRestrictInfEquiv_symm_apply_right (f : ↥(galSupInfSubgroup M N)) (x : N) :
    ((galSupRestrictInfEquiv M N).symm f ⟨x.val, le_sup_right (a := M) (b := N) x.property⟩ : E) =
      (f.val.2 x : E) :=
  (restrictNormalHomSupProd_snd_apply M N _ x).symm.trans <|
    congr_arg (fun g : ↥(galSupInfSubgroup M N) ↦ (g.val.2 x : E))
      ((galSupRestrictInfEquiv M N).apply_symm_apply f)

end AsymmetricFiberProduct

end CompositumFiberProduct

/-! ### Concrete nontrivial witnesses on `GaloisField 2 2` over `ZMod 2` -/

section GaloisFieldWitnesses

private lemma natCard_gal_top_galoisField_two_two :
    Nat.card Gal(↥(⊤ : IntermediateField (ZMod 2) (GaloisField 2 2))/ZMod 2) = 2 := by
  rw [Nat.card_congr (AlgEquiv.autCongr topEquiv).toEquiv, IsGalois.card_aut_eq_finrank,
    GaloisField.finrank 2 (by decide)]

/-- On `GaloisField 2 2 / ZMod 2`, the fiber-product subgroup `galSupInfSubgroup ⊤ ⊤` has
cardinality `2`. -/
theorem natCard_galSupInfSubgroup_top_galoisField_two_two :
    Nat.card ↥(galSupInfSubgroup (⊤ : IntermediateField (ZMod 2) (GaloisField 2 2)) ⊤) = 2 := by
  rw [← Nat.card_congr (galSupRestrictInfEquiv _ _).toEquiv,
    Nat.card_congr (AlgEquiv.autCongr (equivOfEq (sup_idem (a := ⊤)))).toEquiv,
    natCard_gal_top_galoisField_two_two]

/-- Concrete nontriviality witness: on `GaloisField 2 2 / ZMod 2`, the fiber-product subgroup
`galSupInfSubgroup ⊤ ⊤` is nontrivial. -/
theorem nontrivial_galSupInfSubgroup_top_galoisField_two_two :
    Nontrivial ↥(galSupInfSubgroup (⊤ : IntermediateField (ZMod 2) (GaloisField 2 2)) ⊤) := by
  rw [← Finite.one_lt_card_iff_nontrivial, natCard_galSupInfSubgroup_top_galoisField_two_two]
  decide

/-- Negative membership witness: on `GaloisField 2 2 / ZMod 2`, the fiber-product subgroup
`galSupInfSubgroup ⊤ ⊤` is a proper subgroup of `Gal(⊤/𝔽₂) × Gal(⊤/𝔽₂)`, because a nontrivial
automorphism paired with `1` fails to agree on `⊤ ⊓ ⊤ = ⊤`. -/
theorem galSupInfSubgroup_top_ne_top_galoisField_two_two :
    galSupInfSubgroup (⊤ : IntermediateField (ZMod 2) (GaloisField 2 2)) ⊤ ≠ ⊤ := by
  let M : IntermediateField (ZMod 2) (GaloisField 2 2) := ⊤
  have hnt : Nontrivial Gal(↥M/ZMod 2) := by
    rw [← Finite.one_lt_card_iff_nontrivial, natCard_gal_top_galoisField_two_two]
    decide
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(↥M/ZMod 2))
  intro htop
  have hmem : (σ, (1 : Gal(↥M/ZMod 2))) ∈ galSupInfSubgroup M M := htop ▸ Subgroup.mem_top _
  rw [mem_galSupInfSubgroup_iff] at hmem
  refine hσ (AlgEquiv.ext fun x ↦ Subtype.ext ?_)
  exact hmem ⟨x.val, trivial, trivial⟩

/-- Linearly disjoint witness: on `GaloisField 2 2 / ZMod 2`, the fiber-product subgroup
`galSupInfSubgroup ⊥ ⊤` equals the full product group `⊤`. -/
theorem galSupInfSubgroup_bot_top_eq_top_galoisField_two_two :
    galSupInfSubgroup (⊥ : IntermediateField (ZMod 2) (GaloisField 2 2)) ⊤ = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨f₁, f₂⟩ _
  rw [mem_galSupInfSubgroup_iff]
  rintro ⟨x, hxbot, _⟩
  obtain ⟨c, rfl⟩ := mem_bot.mp hxbot
  have h₁ : (f₁ ⟨algebraMap (ZMod 2) (GaloisField 2 2) c, hxbot⟩ : GaloisField 2 2) =
      algebraMap (ZMod 2) (GaloisField 2 2) c :=
    congr_arg Subtype.val (f₁.commutes c)
  have h₂ : (f₂ ⟨algebraMap (ZMod 2) (GaloisField 2 2) c, trivial⟩ : GaloisField 2 2) =
      algebraMap (ZMod 2) (GaloisField 2 2) c :=
    congr_arg Subtype.val (f₂.commutes c)
  exact h₁.trans h₂.symm

end GaloisFieldWitnesses

end IntermediateField
