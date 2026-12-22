module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
public import Mathlib.RingTheory.Ideal.Height
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Coordinate Prime Heights and Cohen–Macaulayness of Shellable Stanley–Reisner Rings

This module establishes the height formula for coordinate prime ideals
`MvPolynomial.coordVarIdeal k S` over a field `k` and proves that the Stanley–Reisner face ring
`K.StanleyReisnerRing k` of any shellable simplicial precomplex or abstract simplicial complex `K`
over a field `k` is a Cohen–Macaulay ring (`TauCeti.Ring.IsCohenMacaulay`), via Mayer–Vietoris
induction on `(d, m)` along a shelling order `F : Fin m → Finset V`.

## Main declarations

* `MvPolynomial.height_coordVarIdeal`, `MvPolynomial.height_coordVarIdeal_finset`
* `PreAbstractSimplicialComplex.IsShellingOrder.isCohenMacaulay_stanleyReisnerRing`
* `PreAbstractSimplicialComplex.IsShellable.isCohenMacaulay_stanleyReisnerRing`
* `AbstractSimplicialComplex.IsShellable.isCohenMacaulay_stanleyReisnerRing`

## References

* Imran Anwar, Mughees Ghayas, Azhar Javed, *Cohen--Macaulayness of
  $\mathrm{Inc}(\mathbb{N})$-Invariant Chains of Edge Ideals*, arXiv:2609.03566 (2026) (source
  licensed under CC0 1.0).
-/

public section

open scoped BigOperators

namespace MvPolynomial

section Heights

variable (k : Type*) [Field k] {V : Type*} [Finite V]

/-- Over a field `k` and finite vertex type `V`, the coordinate prime ideal `coordVarIdeal k S`
has height `S.ncard`. -/
theorem height_coordVarIdeal (S : Set V) : (coordVarIdeal k S).height = S.ncard := by
  classical
  have : IsNoetherianRing (MvPolynomial V k) := MvPolynomial.isNoetherianRing
  have : (coordVarIdeal k S).IsPrime := isPrime_coordVarIdeal k S
  have hadd := Ideal.height_add_ringKrullDim_quotient_of_finiteType k (coordVarIdeal k S)
  have hcompl := PaperLib.MvPolynomial.ringKrullDim_quotient_coordVarIdeal_compl k (Sᶜ : Set V)
  rw [_root_.compl_compl, ringKrullDim_eq_zero_of_field, zero_add] at hcompl
  rw [hcompl, ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at hadd
  have hcard_add : S.ncard + Sᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl S
  have hht_ne : (coordVarIdeal k S).height ≠ ⊤ :=
    (Ideal.height_lt_top (isPrime_coordVarIdeal k S).ne_top).ne
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hht_ne
  rw [← hh] at hadd ⊢
  have hnat : h + Sᶜ.ncard = Nat.card V := by exact_mod_cast hadd
  exact_mod_cast (by omega : h = S.ncard)

/-- Over a field `k` and finite vertex type `V`, the coordinate prime ideal for a `Finset V` has
height equal to its cardinality. -/
theorem height_coordVarIdeal_finset (S : Finset V) :
    (coordVarIdeal k (S : Set V)).height = S.card := by
  rw [height_coordVarIdeal, Set.ncard_coe_finset]

end Heights

end MvPolynomial

namespace PreAbstractSimplicialComplex

section ShellableCM

variable {k : Type*} [Field k]

private lemma faceIdeal_simplex {V : Type*} (S : Finset V) :
    (simplex S).faceIdeal = LowerSet.Iic (S : Set V) := by
  refine SetLike.ext fun T ↦ ?_
  rw [mem_faceIdeal_iff, LowerSet.mem_Iic_iff]
  refine ⟨fun h x hx ↦ ?_, fun h σ hσ hsub ↦ ?_⟩
  · have hmem := h (Finset.singleton_nonempty x)
      (Finset.coe_singleton x ▸ Set.singleton_subset_iff.mpr hx)
    exact (mem_simplex.mp hmem).2 (Finset.mem_singleton_self x)
  · exact mem_simplex.mpr ⟨hσ, fun x hx ↦ h (hsub (Finset.mem_coe.mpr hx))⟩

private lemma faceIdeal_sup_fin {V : Type*} [Finite V] (K₁ K₂ : PreAbstractSimplicialComplex V) :
    (K₁ ⊔ K₂).faceIdeal = K₁.faceIdeal ⊔ K₂.faceIdeal := by
  refine SetLike.ext fun T ↦ ?_
  have hT := Set.toFinite T
  rw [← hT.coe_toFinset, LowerSet.mem_sup_iff, coe_mem_faceIdeal_iff, coe_mem_faceIdeal_iff,
    coe_mem_faceIdeal_iff, mem_sup]
  tauto

private lemma isCohenMacaulay_simplex {V : Type*} [Finite V] (S : Finset V) :
    TauCeti.Ring.IsCohenMacaulay ((simplex S).StanleyReisnerRing k) := by
  change TauCeti.Ring.IsCohenMacaulay
    (MvPolynomial V k ⧸ MvPolynomial.stanleyReisnerIdeal k (simplex S).faceIdeal)
  rw [faceIdeal_simplex, PaperLib.MvPolynomial.stanleyReisnerIdeal_Iic]
  have : TauCeti.Ring.IsCohenMacaulay k :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr Module.isCohenMacaulay_of_krullDimLE_zero
  exact (PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv k
    (S : Set V)).symm.toRingEquiv.isCohenMacaulay

private lemma height_minimalPrimes_ofFacets {V : Type*} [Finite V]
    {d m : ℕ} (hm_pos : 0 < m) (F : Fin m → Finset V) (hcard : ∀ j : Fin m, (F j).card = d + 1)
    {q : Ideal (MvPolynomial V k)} (hq : q ∈ ((ofFacets F).stanleyReisnerIdeal k).minimalPrimes) :
    q.height = (Nat.card V - (d + 1) : ℕ) := by
  classical
  rw [stanleyReisnerIdeal_def, PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal] at hq
  obtain ⟨S, hSfac, rfl⟩ := hq
  rw [LowerSet.mem_facets_iff] at hSfac
  have hSfin := Set.toFinite S
  obtain ⟨v, hvS⟩ : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    let j₀ : Fin m := ⟨0, hm_pos⟩
    have hFj₀ : (F j₀ : Set V) ∈ (ofFacets F).faceIdeal :=
      mem_faceIdeal_iff.mpr fun σ hσ hsub ↦ mem_ofFacets_iff.mpr ⟨hσ, j₀, Finset.coe_subset.mp hsub⟩
    have heq := (LowerSet.isFacet_iff_eq.mp hSfac).2 hFj₀ (Set.empty_subset _)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard j₀]; omega)
    have : v ∈ (∅ : Set V) := heq ▸ hv
    exact this
  have hSmem : hSfin.toFinset ∈ ofFacets F :=
    (LowerSet.isFacet_iff.mp hSfac).1 ⟨v, hSfin.mem_toFinset.mpr hvS⟩ hSfin.coe_toFinset.subset
  obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hSmem
  have hFj : (F j : Set V) ∈ (ofFacets F).faceIdeal :=
    mem_faceIdeal_iff.mpr fun σ hσ hsub ↦ mem_ofFacets_iff.mpr ⟨hσ, j, Finset.coe_subset.mp hsub⟩
  have hSFj : S ⊆ (F j : Set V) := by
    rw [← hSfin.coe_toFinset]
    exact Finset.coe_subset.mpr hj
  have heq : (F j : Set V) = S := (LowerSet.isFacet_iff_eq.mp hSfac).2 hFj hSFj
  rw [← heq, MvPolynomial.height_coordVarIdeal, Set.ncard_compl, Set.ncard_coe_finset, hcard j]

private lemma height_minimalPrimes_pure {V : Type*} [Finite V]
    {K : PreAbstractSimplicialComplex V} {d : ℕ} (hKne : K ≠ ⊥) (hK : K.IsPure d)
    {q : Ideal (MvPolynomial V k)} (hq : q ∈ (K.stanleyReisnerIdeal k).minimalPrimes) :
    q.height = (Nat.card V - (d + 1) : ℕ) := by
  classical
  rw [stanleyReisnerIdeal_def, PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal] at hq
  obtain ⟨S, hSfac, rfl⟩ := hq
  rw [LowerSet.mem_facets_iff] at hSfac
  have hSfin := Set.toFinite S
  obtain ⟨v, hvS⟩ : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Finset V, σ₀ ∈ K := by
      by_contra h
      push Not at h
      exact hKne (SetLike.ext fun σ ↦ ⟨fun hσ ↦ False.elim (h σ hσ), False.elim⟩)
    have hσ₀F : (σ₀ : Set V) ∈ K.faceIdeal := mem_faceIdeal_iff.mpr fun τ hτ hsub ↦
      (K.isRelLowerSet_faces hσ₀).2 (Finset.coe_subset.mp hsub) hτ
    have heq := (LowerSet.isFacet_iff_eq.mp hSfac).2 hσ₀F (Set.empty_subset _)
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ₀).1
    have : v ∈ (∅ : Set V) := heq ▸ hv
    exact this
  have hSmem : hSfin.toFinset ∈ K :=
    (LowerSet.isFacet_iff.mp hSfac).1 ⟨v, hSfin.mem_toFinset.mpr hvS⟩ hSfin.coe_toFinset.subset
  obtain ⟨τ, hτK, hSτ, hτcard⟩ := hK.exists_coface hSmem
  have hτF : (τ : Set V) ∈ K.faceIdeal := mem_faceIdeal_iff.mpr fun σ hσ hsub ↦
    (K.isRelLowerSet_faces hτK).2 (Finset.coe_subset.mp hsub) hσ
  have heq : (τ : Set V) = S := (LowerSet.isFacet_iff_eq.mp hSfac).2 hτF
    (by rw [← hSfin.coe_toFinset]; exact Finset.coe_subset.mpr hSτ)
  rw [← heq, MvPolynomial.height_coordVarIdeal, Set.ncard_compl, Set.ncard_coe_finset, hτcard]

private lemma isShellable_ofFacets_inf_simplex {V : Type*}
    {d m : ℕ} (hd : 1 ≤ d) {F : Fin m → Finset V} (hF : IsShellingOrder d F)
    (j : Fin m) (hj : 0 < j.val) :
    (ofFacetsPrefix F j ⊓ simplex (F j)).IsShellable (d - 1) := by
  classical
  let L := ofFacetsPrefix F j ⊓ simplex (F j)
  have hFcard : ∀ i : Fin m, (F i).card = d + 1 := (isShellingOrder_iff.mp hF).1
  have hatt := (isShellingOrder_iff_prefix_inf hd hFcard).mp hF j hj
  have hRne : (restrictionSet F j).Nonempty := hF.restrictionSet_nonempty hj
  let r := (restrictionSet F j).card
  let e : Fin r ≃ ↥(restrictionSet F j) := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let G : Fin r → Finset V := fun a ↦ (F j).erase (e a).val
  have hGshell : IsShellingOrder (d - 1) G := by
    refine isShellingOrder_iff_finset.mpr ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · have haF : (e a).val ∈ F j := (mem_restrictionSet_iff.mp (e a).property).1
      rw [Finset.card_erase_of_mem haF, hFcard j]
      omega
    · have haF : (e a).val ∈ F j := (mem_restrictionSet_iff.mp (e a).property).1
      have hne : (e a).val ≠ (e b).val := fun h ↦ hab.ne (e.injective (Subtype.ext h))
      refine ⟨a, (e a).val, hab, Finset.mem_erase.mpr ⟨hne, haF⟩, Finset.Subset.rfl, ?_⟩
      ext z
      simp only [G, Finset.mem_inter, Finset.mem_erase]
      tauto
  refine isShellable_iff.mpr ⟨r, G, hGshell, (SetLike.ext fun σ ↦ ?_).symm⟩
  rw [mem_ofFacets_iff, PreAbstractSimplicialComplex.mem_inf, mem_ofFacetsPrefix_iff, mem_simplex]
  constructor
  · rintro ⟨hσne, a, hσa⟩
    obtain ⟨_, i, hij, hier⟩ := mem_restrictionSet_iff_erase_subset.mp (e a).property
    exact ⟨⟨hσne, i, hij, hσa.trans hier⟩,
      ⟨hσne, hσa.trans (Finset.erase_subset (e a).val (F j))⟩⟩
  · rintro ⟨⟨hσne, i0, hi0, hσi0⟩, ⟨_, hσFj⟩⟩
    have hσL : σ ∈ L := PreAbstractSimplicialComplex.mem_inf.mpr
      ⟨mem_ofFacetsPrefix_iff.mpr ⟨hσne, i0, hi0, hσi0⟩, mem_simplex.mpr ⟨hσne, hσFj⟩⟩
    obtain ⟨τ, hτL, hστ, hτcard⟩ := isPure_iff.mp hatt.2.1 σ hσL
    obtain ⟨hτpre, hτsim⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτL
    obtain ⟨_, i, hij, hτi⟩ := mem_ofFacetsPrefix_iff.mp hτpre
    have hτFj : τ ⊆ F j := (mem_simplex.mp hτsim).2
    obtain ⟨x, hxFj, hxτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hτFj, fun heq ↦ by rw [heq, hFcard j] at hτcard; omega⟩)
    have hτeq : τ = (F j).erase x := Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨hτFj, hxτ⟩)
      (by rw [Finset.card_erase_of_mem hxFj, hFcard j]; omega)
    have hxR : x ∈ restrictionSet F j :=
      mem_restrictionSet_iff_erase_subset.mpr ⟨hxFj, i, hij, hτeq ▸ hτi⟩
    refine ⟨hσne, e.symm ⟨x, hxR⟩, ?_⟩
    dsimp only [G]
    rw [show (e (e.symm ⟨x, hxR⟩)).val = x from congrArg Subtype.val (e.apply_symm_apply ⟨x, hxR⟩)]
    exact hστ.trans hτeq.le

private lemma isCohenMacaulay_localizedModule_quotient {R : Type*} [CommRing R] [IsNoetherianRing R]
    (P : Ideal R) [P.IsPrime] (K : Ideal R) (hKP : K ≤ P)
    (hCM : TauCeti.Ring.IsCohenMacaulay (R ⧸ K)) :
    Module.IsCohenMacaulay (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ K)) := by
  let S := Localization.AtPrime P
  let A := R ⧸ K
  let PK : Ideal A := P.map (Ideal.Quotient.mk K)
  have hPK_prime : PK.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hKP
  let B := Localization.AtPrime PK
  have hCM_B : Module.IsCohenMacaulay B B := hCM.isCohenMacaulay_localization PK
  have hcomap : PK.comap (Ideal.Quotient.mk K) = P := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hKP]
  have hmap_unit : ∀ s : P.primeCompl, IsUnit (algebraMap A B (Ideal.Quotient.mk K s.val)) :=
    fun ⟨s, hs⟩ ↦ by
      have hsPK : Ideal.Quotient.mk K s ∈ PK.primeCompl :=
        Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (hcomap ▸ Ideal.mem_comap.mpr hmem)
      exact IsLocalization.map_units B ⟨Ideal.Quotient.mk K s, hsPK⟩
  let phi : S →+* B :=
    IsLocalization.lift (g := (algebraMap A B).comp (Ideal.Quotient.mk K)) hmap_unit
  let : Algebra S B := phi.toAlgebra
  have htower_RSB : IsScalarTower R S B := IsScalarTower.of_algebraMap_smul fun r b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      IsLocalization.lift_eq (g := (algebraMap A B).comp (Ideal.Quotient.mk K)) hmap_unit r,
      RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply R A B r]
  have hphi_surj : Function.Surjective phi := fun b ↦ by
    obtain ⟨⟨y, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective PK.primeCompl b
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
    have htP : t ∈ P.primeCompl :=
      Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (Ideal.mem_map_of_mem _ hmem)
    refine ⟨IsLocalization.mk' S r ⟨t, htP⟩, ?_⟩
    rw [IsLocalization.lift_mk' (g := (algebraMap A B).comp (Ideal.Quotient.mk K)) hmap_unit,
      RingHom.comp_apply]
    rfl
  have hCM_SB : Module.IsCohenMacaulay S B :=
    (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective (R := S) (T := B) (M := B)
      hphi_surj).mpr hCM_B
  let f : A →ₗ[R] B := (IsScalarTower.toAlgHom R A B).toLinearMap
  have hloc : IsLocalizedModule P.primeCompl f := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rw [Module.End.isUnit_iff]
      have hsPK : Ideal.Quotient.mk K s ∈ PK.primeCompl :=
        Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (hcomap ▸ Ideal.mem_comap.mpr hmem)
      obtain ⟨u, hu⟩ := IsLocalization.map_units B ⟨Ideal.Quotient.mk K s, hsPK⟩
      have hu_eq : u.val = algebraMap A B (algebraMap R A s) := by
        rw [hu, Ideal.Quotient.algebraMap_eq]
      refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨u⁻¹.val * b, ?_⟩⟩
      · simp only [Module.algebraMap_end_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R A B s, ← hu_eq] at hab
        calc a = (u⁻¹.val * u.val) * a := by simp
          _ = u⁻¹.val * (u.val * a) := mul_assoc _ _ _
          _ = u⁻¹.val * (u.val * b) := by rw [hab]
          _ = (u⁻¹.val * u.val) * b := (mul_assoc _ _ _).symm
          _ = b := by simp
      · rw [Module.algebraMap_end_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R A B s, ← hu_eq, ← mul_assoc, Units.mul_inv, one_mul]
    · intro b
      obtain ⟨⟨y, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective PK.primeCompl b
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      have htP : t ∈ P.primeCompl :=
        Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (Ideal.mem_map_of_mem _ hmem)
      refine ⟨⟨y, ⟨t, htP⟩⟩, ?_⟩
      change (t : R) • IsLocalization.mk' B y ⟨Ideal.Quotient.mk K t, hs⟩ = algebraMap A B y
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A B t, Ideal.Quotient.algebraMap_eq]
      exact IsLocalization.mk'_spec' B y ⟨Ideal.Quotient.mk K t, hs⟩
    · intro x y hxy
      change algebraMap A B x = algebraMap A B y at hxy
      rw [IsLocalization.eq_iff_exists PK.primeCompl B] at hxy
      obtain ⟨⟨s, hs⟩, hrs⟩ := hxy
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      have htP : t ∈ P.primeCompl :=
        Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (Ideal.mem_map_of_mem _ hmem)
      refine ⟨⟨t, htP⟩, ?_⟩
      change (t : R) • x = (t : R) • y
      rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      exact hrs
  exact (Module.isCohenMacaulay_iff_of_isLocalizedModule P f).mp hCM_SB

private lemma isCohenMacaulay_localization_of_localizedModule {R : Type*} [CommRing R]
    [IsNoetherianRing R] (P K : Ideal R) [P.IsPrime]
    (p : Ideal (R ⧸ K)) [p.IsPrime] (hp : p.comap (Ideal.Quotient.mk K) = P)
    (hCM : Module.IsCohenMacaulay (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ K))) :
    Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  let S := Localization.AtPrime P
  let A := R ⧸ K
  let Ap := Localization.AtPrime p
  let f : A →ₗ[R] Ap := (IsScalarTower.toAlgHom R A Ap).toLinearMap
  have hmap_unit : ∀ s : P.primeCompl, IsUnit (algebraMap A Ap (Ideal.Quotient.mk K s.val)) :=
    fun ⟨s, hs⟩ ↦ by
      have hsp : Ideal.Quotient.mk K s ∈ p.primeCompl :=
        Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs ((Ideal.ext_iff.mp hp s).mp hmem)
      exact IsLocalization.map_units Ap ⟨Ideal.Quotient.mk K s, hsp⟩
  let psi : S →+* Ap :=
    IsLocalization.lift (g := (algebraMap A Ap).comp (Ideal.Quotient.mk K)) hmap_unit
  let : Algebra S Ap := psi.toAlgebra
  have htower : IsScalarTower R S Ap := IsScalarTower.of_algebraMap_smul fun r z ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      IsLocalization.lift_eq (g := (algebraMap A Ap).comp (Ideal.Quotient.mk K)) hmap_unit r,
      RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R A Ap r]
  have hpsi_surj : Function.Surjective psi := fun z ↦ by
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
    have htP : t ∈ P.primeCompl :=
      Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (by rw [← hp] at hmem; exact hmem)
    refine ⟨IsLocalization.mk' S r ⟨t, htP⟩, ?_⟩
    rw [IsLocalization.lift_mk' (g := (algebraMap A Ap).comp (Ideal.Quotient.mk K)) hmap_unit,
      RingHom.comp_apply]
    rfl
  have hloc : IsLocalizedModule P.primeCompl f := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rw [Module.End.isUnit_iff]
      have hsp : Ideal.Quotient.mk K s ∈ p.primeCompl :=
        Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs ((Ideal.ext_iff.mp hp s).mp hmem)
      obtain ⟨u, hu⟩ := IsLocalization.map_units Ap ⟨Ideal.Quotient.mk K s, hsp⟩
      have hu_eq : u.val = algebraMap A Ap (algebraMap R A s) := by
        rw [hu, Ideal.Quotient.algebraMap_eq]
      refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨u⁻¹.val * b, ?_⟩⟩
      · simp only [Module.algebraMap_end_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R A Ap s, ← hu_eq] at hab
        calc a = (u⁻¹.val * u.val) * a := by simp
          _ = u⁻¹.val * (u.val * a) := mul_assoc _ _ _
          _ = u⁻¹.val * (u.val * b) := by rw [hab]
          _ = (u⁻¹.val * u.val) * b := (mul_assoc _ _ _).symm
          _ = b := by simp
      · rw [Module.algebraMap_end_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R A Ap s, ← hu_eq, ← mul_assoc, Units.mul_inv, one_mul]
    · intro z
      obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      have htP : t ∈ P.primeCompl :=
        Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (by rw [← hp] at hmem; exact hmem)
      refine ⟨⟨a, ⟨t, htP⟩⟩, ?_⟩
      change (t : R) • IsLocalization.mk' Ap a ⟨Ideal.Quotient.mk K t, hs⟩ = algebraMap A Ap a
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A Ap t, Ideal.Quotient.algebraMap_eq]
      exact IsLocalization.mk'_spec' Ap a ⟨Ideal.Quotient.mk K t, hs⟩
    · intro x y hxy
      change algebraMap A Ap x = algebraMap A Ap y at hxy
      rw [IsLocalization.eq_iff_exists p.primeCompl Ap] at hxy
      obtain ⟨⟨s, hs⟩, hrs⟩ := hxy
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      have htP : t ∈ P.primeCompl :=
        Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (by rw [← hp] at hmem; exact hmem)
      refine ⟨⟨t, htP⟩, ?_⟩
      change (t : R) • x = (t : R) • y
      rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      exact hrs
  have hCM_SAp : Module.IsCohenMacaulay S Ap :=
    (Module.isCohenMacaulay_iff_of_isLocalizedModule P f).mpr hCM
  exact (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective (R := S) (T := Ap)
    (M := Ap) hpsi_surj).mp hCM_SAp

private lemma subsingleton_localizedModule_quotient_of_not_le {R : Type*} [CommRing R]
    (P K : Ideal R) [P.IsPrime] (hKP : ¬ (K ≤ P)) :
    Subsingleton (LocalizedModule P.primeCompl (R ⧸ K)) := by
  rw [not_le_iff_exists_mem_notMem] at hKP
  obtain ⟨x, hxK, hxP⟩ := hKP
  refine ⟨fun a b ↦ ?_⟩
  induction a using LocalizedModule.induction_on with | h m₁ s₁ =>
  induction b using LocalizedModule.induction_on with | h m₂ s₂ =>
  rw [LocalizedModule.mk_eq]
  refine ⟨⟨x, hxP⟩, ?_⟩
  have hzero : ∀ m : R ⧸ K, (⟨x, hxP⟩ : P.primeCompl) • m = 0 := fun m ↦ by
    induction m using Quotient.inductionOn with | h y =>
    change Ideal.Quotient.mk K (x * y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact K.mul_mem_right y hxK
  rw [smul_comm (⟨x, hxP⟩ : P.primeCompl) s₂ m₁, hzero, smul_zero,
    smul_comm (⟨x, hxP⟩ : P.primeCompl) s₁ m₂, hzero, smul_zero]

private lemma supportDim_localizedModule_quotient_eq {V : Type*} [Finite V]
    (P : Ideal (MvPolynomial V k)) [P.IsPrime] (K : Ideal (MvPolynomial V k))
    (hKP : K ≤ P) (h : ℕ) (hK_ht : ∀ q ∈ K.minimalPrimes, q.height = (h : ℕ∞)) :
    Nontrivial (LocalizedModule P.primeCompl (MvPolynomial V k ⧸ K)) ∧
      h ≤ P.height.toNat ∧
      Module.supportDim (Localization.AtPrime P)
        (LocalizedModule P.primeCompl (MvPolynomial V k ⧸ K)) =
        ((P.height.toNat - h : ℕ) : WithBot ℕ∞) := by
  classical
  let R := MvPolynomial V k
  let S := Localization.AtPrime P
  let M := LocalizedModule P.primeCompl (R ⧸ K)
  have hnt : Nontrivial M := by
    refine ⟨⟨LocalizedModule.mk 1 1, LocalizedModule.mk 0 1, fun heq ↦ ?_⟩⟩
    rw [LocalizedModule.mk_eq] at heq
    obtain ⟨s, hs⟩ := heq
    have hsK : s.val ∈ K := by
      have h0 : (s.val : R) • (1 : R ⧸ K) = 0 := by simpa [Submonoid.smul_def] using hs
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem] at h0
      exact h0
    exact s.property (hKP hsK)
  obtain ⟨q₀, hq₀, hq₀P⟩ := Ideal.exists_minimalPrimes_le hKP
  have hP_ne_top : P.height ≠ ⊤ := (Ideal.height_lt_top ‹P.IsPrime›.ne_top).ne
  have hle_nat : h ≤ P.height.toNat := by
    have h1 : (h : ℕ∞) ≤ P.height := (hK_ht q₀ hq₀) ▸ Ideal.height_mono hq₀P
    rw [← ENat.natCast_toNat hP_ne_top] at h1
    exact_mod_cast h1
  have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
  have hannR : Module.annihilator R (R ⧸ K) = K := by
    ext r
    rw [Module.mem_annihilator]
    refine ⟨fun hr ↦ ?_, fun hr x ↦ ?_⟩
    · have h1 := hr 1
      change Ideal.Quotient.mk K (r * 1) = 0 at h1
      rwa [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1
    · induction x using Quotient.inductionOn with | h y =>
      change Ideal.Quotient.mk K (r * y) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (K.mul_mem_right y hr)
  have hann : Module.annihilator S M = K.map (algebraMap R S) := by
    rw [IsLocalizedModule.annihilator_eq_map P.primeCompl S
      (LocalizedModule.mkLinearMap P.primeCompl (R ⧸ K)), hannR]
  have hsupp : Module.supportDim S M = ringKrullDim (S ⧸ K.map (algebraMap R S)) := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator, hann]
  have : IsRegularRing k := TauCeti.isRegularRing_of_isRegularLocalRing
  have : IsRegularRing R := MvPolynomial.isRegularRing_of_isRegularRing k
  have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization P
  have hCM_S : Module.IsCohenMacaulay S S := TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hdim_S : ringKrullDim S = ((P.height.toNat : ℕ) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S, ← ENat.natCast_toNat hP_ne_top]
    rfl
  refine ⟨hnt, hle_nat, ?_⟩
  rw [hsupp]
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim_quotient]
    refine iSup_le fun c ↦ ?_
    let Q₀ : PrimeSpectrum S := (c 0).val
    have hKQ₀ : K.map (algebraMap R S) ≤ Q₀.asIdeal := (c 0).property
    let q' : Ideal R := Q₀.asIdeal.comap (algebraMap R S)
    have hq'_prime : q'.IsPrime := Q₀.isPrime.comap (algebraMap R S)
    have hKq' : K ≤ q' := Ideal.map_le_iff_le_comap.mp hKQ₀
    obtain ⟨q, hq, hqq'⟩ := Ideal.exists_minimalPrimes_le hKq'
    have hQ₀P : Q₀.asIdeal.comap (algebraMap R S) ≤ P := fun x hx ↦
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mp
        (IsLocalRing.le_maximalIdeal Q₀.isPrime.ne_top hx)
    have hqP : q ≤ P := hqq'.trans hQ₀P
    have hdisj : Disjoint (P.primeCompl : Set R) q :=
      Set.disjoint_left.mpr fun _ hx hxq ↦ hx (hqP hxq)
    have hq_prime : q.IsPrime := hq.isPrime
    have hqQ₀ : q.map (algebraMap R S) ≤ Q₀.asIdeal := Ideal.map_le_iff_le_comap.mpr hqq'
    have hq_ht : (q.map (algebraMap R S)).height = (h : ℕ∞) := by
      have hunder : (q.map (algebraMap R S)).under R = q :=
        IsLocalization.under_map_of_isPrime_disjoint P.primeCompl S inferInstance hdisj
      rw [← IsLocalization.height_under P.primeCompl (q.map (algebraMap R S)), hunder]
      exact hK_ht q hq
    have hQ₀_ht : (h : ℕ∞) ≤ Q₀.asIdeal.height :=
      hq_ht ▸ Ideal.height_mono hqQ₀
    have hchain : ∀ i : ℕ, (hi : i ≤ c.length) →
        Order.height Q₀ + i ≤ Order.height (c ⟨i, Nat.lt_succ_of_le hi⟩).val := by
      intro i
      induction i with
      | zero =>
        intro _
        simp [Q₀]
      | succ i ih =>
        intro hi
        have hlt : (c ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩).val <
            (c ⟨i + 1, Nat.lt_succ_of_le hi⟩).val :=
          c.step ⟨i, hi⟩
        calc Order.height Q₀ + ((i + 1 : ℕ) : ℕ∞)
            = (Order.height Q₀ + (i : ℕ∞)) + 1 := by push_cast; ring
          _ ≤ Order.height (c ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩).val + 1 := by
              gcongr
              exact ih (Nat.le_of_succ_le hi)
          _ ≤ Order.height (c ⟨i + 1, Nat.lt_succ_of_le hi⟩).val :=
              Order.height_add_one_le hlt
    have hlast : ((h : ℕ∞) + c.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum S) := by
      have h1 := hchain c.length le_rfl
      have h2 := Order.height_le_krullDim (c ⟨c.length, Nat.lt_succ_self c.length⟩).val
      rw [Q₀.height_eq_orderHeight] at hQ₀_ht
      exact (WithBot.coe_le_coe.mpr ((add_le_add hQ₀_ht le_rfl).trans h1)).trans h2
    have hkrull : Order.krullDim (PrimeSpectrum S) = ((P.height.toNat : ℕ) : WithBot ℕ∞) :=
      hdim_S
    rw [hkrull] at hlast
    have hlen : c.length ≤ P.height.toNat - h := by
      have hnat : h + c.length ≤ P.height.toNat := by exact_mod_cast hlast
      omega
    exact_mod_cast hlen
  · have hdisj : Disjoint (P.primeCompl : Set R) q₀ :=
      Set.disjoint_left.mpr fun _ hx hxq ↦ hx (hq₀P hxq)
    have hq₀_prime : q₀.IsPrime := hq₀.isPrime
    have hQ₀_prime : (q₀.map (algebraMap R S)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl S q₀ inferInstance hdisj
    have hle_map : K.map (algebraMap R S) ≤ q₀.map (algebraMap R S) := Ideal.map_mono hq₀.le
    have hdim_q₀ : ringKrullDim (S ⧸ q₀.map (algebraMap R S)) =
        ((P.height.toNat - h : ℕ) : WithBot ℕ∞) := by
      have hadd := hCM_S.height_add_ringKrullDim_quotient (q₀.map (algebraMap R S))
      have hunder : (q₀.map (algebraMap R S)).under R = q₀ :=
        IsLocalization.under_map_of_isPrime_disjoint P.primeCompl S inferInstance hdisj
      have hht_q₀ : (q₀.map (algebraMap R S)).height = (h : ℕ∞) := by
        rw [← IsLocalization.height_under P.primeCompl (q₀.map (algebraMap R S)), hunder]
        exact hK_ht q₀ hq₀
      rw [hht_q₀, hdim_S] at hadd
      rcases eq_or_ne (ringKrullDim (S ⧸ q₀.map (algebraMap R S))) ⊥ with hd₀ | hd₀
      · rw [hd₀] at hadd
        simp at hadd
      obtain ⟨d₀, hd₀⟩ := WithBot.ne_bot_iff_exists.mp hd₀
      have hd₀_top : d₀ ≠ ⊤ := by
        rintro rfl
        rw [← hd₀] at hadd
        exact absurd (WithBot.coe_injective hadd.symm) (ENat.natCast_ne_top _)
      obtain ⟨n₀, rfl⟩ := ENat.ne_top_iff_exists.mp hd₀_top
      rw [← hd₀] at hadd ⊢
      have hnat : h + n₀ = P.height.toNat := by exact_mod_cast hadd
      norm_cast
      exact_mod_cast (by omega : n₀ = P.height.toNat - h)
    rw [← hdim_q₀]
    exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle_map)

private def mayerVietorisF {R : Type*} [CommRing R] (I J : Ideal R) :
    R ⧸ (I ⊓ J) →ₗ[R] (R ⧸ I) × (R ⧸ J) where
  toFun x := (Ideal.Quotient.factor inf_le_left x, Ideal.Quotient.factor inf_le_right x)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

private def mayerVietorisG {R : Type*} [CommRing R] (I J : Ideal R) :
    (R ⧸ I) × (R ⧸ J) →ₗ[R] R ⧸ (I ⊔ J) where
  toFun xy := Ideal.Quotient.factor le_sup_left xy.1 - Ideal.Quotient.factor le_sup_right xy.2
  map_add' x y := by simp; ring
  map_smul' r xy := by simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]; ring

private lemma mayerVietorisF_injective {R : Type*} [CommRing R] (I J : Ideal R) :
    Function.Injective (mayerVietorisF I J) := fun x y hxy ↦ by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  have h1 : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := congrArg Prod.fst hxy
  have h2 : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b := congrArg Prod.snd hxy
  rw [Ideal.Quotient.eq] at h1 h2
  exact Ideal.Quotient.eq.mpr ⟨h1, h2⟩

private lemma mayerVietorisG_surjective {R : Type*} [CommRing R] (I J : Ideal R) :
    Function.Surjective (mayerVietorisG I J) := fun z ↦ by
  induction z using Quotient.inductionOn with | h a =>
  refine ⟨(Ideal.Quotient.mk I a, 0), ?_⟩
  change Ideal.Quotient.factor le_sup_left (Ideal.Quotient.mk I a) -
    Ideal.Quotient.factor le_sup_right 0 = Ideal.Quotient.mk (I ⊔ J) a
  rw [Ideal.Quotient.factor_mk, map_zero, sub_zero]

private lemma mayerVietoris_exact {R : Type*} [CommRing R] (I J : Ideal R) :
    Function.Exact (mayerVietorisF I J) (mayerVietorisG I J) := fun xy ↦ by
  rcases xy with ⟨x, y⟩
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  change Ideal.Quotient.mk (I ⊔ J) a - Ideal.Quotient.mk (I ⊔ J) b = 0 ↔
    ∃ z, (Ideal.Quotient.factor inf_le_left z, Ideal.Quotient.factor inf_le_right z) =
      (Ideal.Quotient.mk I a, Ideal.Quotient.mk J b)
  rw [sub_eq_zero, Ideal.Quotient.eq, Submodule.mem_sup]
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨Ideal.Quotient.mk (I ⊓ J) (a - u), ?_⟩,
    fun ⟨z, hz⟩ ↦ ?_⟩
  · ext
    · change Ideal.Quotient.mk I (a - u) = Ideal.Quotient.mk I a
      rw [Ideal.Quotient.eq]
      simpa using hu
    · change Ideal.Quotient.mk J (a - u) = Ideal.Quotient.mk J b
      rw [Ideal.Quotient.eq]
      have hsub : a - u - b = v := by linear_combination -huv
      rw [hsub]
      exact hv
  · induction z using Quotient.inductionOn with | h c =>
    have h1 : Ideal.Quotient.mk I c = Ideal.Quotient.mk I a := congrArg Prod.fst hz
    have h2 : Ideal.Quotient.mk J c = Ideal.Quotient.mk J b := congrArg Prod.snd hz
    exact ⟨a - c, Ideal.Quotient.eq.mp h1.symm, c - b, Ideal.Quotient.eq.mp h2, by ring⟩

private lemma isCohenMacaulay_inf_step {V : Type*} [Finite V]
    (I J : Ideal (MvPolynomial V k))
    (hCM_I : TauCeti.Ring.IsCohenMacaulay (MvPolynomial V k ⧸ I))
    (hCM_J : TauCeti.Ring.IsCohenMacaulay (MvPolynomial V k ⧸ J))
    (hCM_sup : TauCeti.Ring.IsCohenMacaulay (MvPolynomial V k ⧸ (I ⊔ J)))
    (h_base : ℕ)
    (hI_ht : ∀ q ∈ I.minimalPrimes, q.height = (h_base : ℕ∞))
    (hJ_ht : ∀ q ∈ J.minimalPrimes, q.height = (h_base : ℕ∞))
    (hsup_ht : ∀ q ∈ (I ⊔ J).minimalPrimes, q.height = (h_base + 1 : ℕ∞)) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial V k ⧸ (I ⊓ J)) := by
  classical
  let R := MvPolynomial V k
  have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
  rw [TauCeti.Ring.isCohenMacaulay_iff_forall_localization]
  intro p hp
  let P : Ideal R := p.comap (Ideal.Quotient.mk (I ⊓ J))
  have hP_prime : P.IsPrime := hp.comap (Ideal.Quotient.mk (I ⊓ J))
  have hIJP : I ⊓ J ≤ P := fun x hx ↦ by
    change Ideal.Quotient.mk (I ⊓ J) x ∈ p
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hx]
    exact p.zero_mem
  let S := Localization.AtPrime P
  have hS_cm : Module.IsCohenMacaulay S (LocalizedModule P.primeCompl (R ⧸ (I ⊓ J))) := by
    have hinf_ht : ∀ q ∈ (I ⊓ J).minimalPrimes, q.height = (h_base : ℕ∞) := fun q hq ↦ by
      have hq_prime : q.IsPrime := hq.1.1
      rcases hq_prime.mul_le.mp (Ideal.mul_le_inf.trans hq.1.2) with hIq | hJq
      · exact hI_ht q ⟨⟨hq_prime, hIq⟩, fun r hr hrq ↦ hq.2 ⟨hr.1, inf_le_left.trans hr.2⟩ hrq⟩
      · exact hJ_ht q ⟨⟨hq_prime, hJq⟩, fun r hr hrq ↦ hq.2 ⟨hr.1, inf_le_right.trans hr.2⟩ hrq⟩
    obtain ⟨_, _, hsupp⟩ :=
      supportDim_localizedModule_quotient_eq (k := k) P (I ⊓ J) hIJP h_base hinf_ht
    rw [Module.isCohenMacaulay_iff_supportDim_le_depth, hsupp]
    let f0 := LocalizedModule.mkLinearMap P.primeCompl (R ⧸ (I ⊓ J))
    let f1 := LocalizedModule.mkLinearMap P.primeCompl ((R ⧸ I) × (R ⧸ J))
    let f2 := LocalizedModule.mkLinearMap P.primeCompl (R ⧸ (I ⊔ J))
    let lf : LocalizedModule P.primeCompl (R ⧸ (I ⊓ J)) →ₗ[S]
        LocalizedModule P.primeCompl ((R ⧸ I) × (R ⧸ J)) :=
      (IsLocalizedModule.map P.primeCompl f0 f1
        (mayerVietorisF I J)).extendScalarsOfIsLocalization P.primeCompl S
    let lg : LocalizedModule P.primeCompl ((R ⧸ I) × (R ⧸ J)) →ₗ[S]
        LocalizedModule P.primeCompl (R ⧸ (I ⊔ J)) :=
      (IsLocalizedModule.map P.primeCompl f1 f2
        (mayerVietorisG I J)).extendScalarsOfIsLocalization P.primeCompl S
    have hdepth_seq := IsLocalRing.depth_min_snd_trd_add_one_le_fst_of_exact lf lg
      (IsLocalizedModule.map_exact P.primeCompl f0 f1 f2 (mayerVietorisF I J)
        (mayerVietorisG I J) (mayerVietoris_exact I J))
      (IsLocalizedModule.map_injective P.primeCompl f0 f1 (mayerVietorisF I J)
        (mayerVietorisF_injective I J))
      (IsLocalizedModule.map_surjective P.primeCompl f1 f2 (mayerVietorisG I J)
        (mayerVietorisG_surjective I J))
    let g1 := LocalizedModule.mkLinearMap P.primeCompl (R ⧸ I)
    let g2 := LocalizedModule.mkLinearMap P.primeCompl (R ⧸ J)
    let hlocProd : IsLocalizedModule P.primeCompl (g1.prodMap g2) := by
      refine ⟨fun s ↦ ?_, fun y ↦ ?_, fun {x y} hxy ↦ ?_⟩
      · rw [Module.End.isUnit_iff]
        have hu1 := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units g1 s)
        have hu2 := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units g2 s)
        exact ⟨fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ Prod.ext (hu1.1 (congrArg Prod.fst h))
          (hu2.1 (congrArg Prod.snd h)), fun ⟨y₁, y₂⟩ ↦
          ⟨((hu1.2 y₁).choose, (hu2.2 y₂).choose),
            Prod.ext (hu1.2 y₁).choose_spec (hu2.2 y₂).choose_spec⟩⟩
      · obtain ⟨⟨m₁, s₁⟩, h₁⟩ := IsLocalizedModule.surj P.primeCompl g1 y.1
        obtain ⟨⟨m₂, s₂⟩, h₂⟩ := IsLocalizedModule.surj P.primeCompl g2 y.2
        refine ⟨⟨(s₂.val • m₁, s₁.val • m₂), s₁ * s₂⟩, Prod.ext ?_ ?_⟩
        · change (s₁ * s₂) • y.1 = g1 (s₂.val • m₁)
          rw [mul_comm, mul_smul, h₁, map_smul]; rfl
        · change (s₁ * s₂) • y.2 = g2 (s₁.val • m₂)
          rw [mul_smul, h₂, map_smul]; rfl
      · obtain ⟨s₁, hs₁⟩ := IsLocalizedModule.exists_of_eq (S := P.primeCompl) (f := g1)
          (congrArg Prod.fst hxy)
        obtain ⟨s₂, hs₂⟩ := IsLocalizedModule.exists_of_eq (S := P.primeCompl) (f := g2)
          (congrArg Prod.snd hxy)
        change s₁ • x.1 = s₁ • y.1 at hs₁
        change s₂ • x.2 = s₂ • y.2 at hs₂
        refine ⟨s₁ * s₂, Prod.ext ?_ ?_⟩
        · change (s₁ * s₂) • x.1 = (s₁ * s₂) • y.1
          rw [mul_comm, mul_smul, mul_smul, hs₁]
        · change (s₁ * s₂) • x.2 = (s₁ * s₂) • y.2
          rw [mul_smul, mul_smul, hs₂]
    let eProdR : LocalizedModule P.primeCompl ((R ⧸ I) × (R ⧸ J)) ≃ₗ[R]
        LocalizedModule P.primeCompl (R ⧸ I) × LocalizedModule P.primeCompl (R ⧸ J) :=
      IsLocalizedModule.iso P.primeCompl (g1.prodMap g2)
    let eProd : LocalizedModule P.primeCompl ((R ⧸ I) × (R ⧸ J)) ≃ₗ[S]
        LocalizedModule P.primeCompl (R ⧸ I) × LocalizedModule P.primeCompl (R ⧸ J) :=
      { eProdR with
        map_smul' := fun r x ↦ by
          obtain ⟨⟨r₀, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
          have hu1 := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units g1 s)
          have hu2 := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units g2 s)
          have hs : (s.val : R) • eProdR (IsLocalization.mk' S r₀ s • x) =
              (s.val : R) • (IsLocalization.mk' S r₀ s • eProdR x) := by
            rw [← eProdR.map_smul, ← smul_assoc, IsLocalization.smul_mk'_self,
              algebraMap_smul, eProdR.map_smul, ← smul_assoc,
              IsLocalization.smul_mk'_self, algebraMap_smul]
          exact Prod.ext
            (hu1.1 (by simp only [Module.algebraMap_end_apply]; exact congrArg Prod.fst hs))
            (hu2.1 (by simp only [Module.algebraMap_end_apply]; exact congrArg Prod.snd hs)) }
    have hdepth_prod :
        IsLocalRing.depth (ModuleCat.of S (LocalizedModule P.primeCompl ((R ⧸ I) × (R ⧸ J)))) =
          IsLocalRing.depth (ModuleCat.of S (LocalizedModule P.primeCompl (R ⧸ I))) ⊓
          IsLocalRing.depth (ModuleCat.of S (LocalizedModule P.primeCompl (R ⧸ J))) := by
      rw [IsLocalRing.depth_eq_of_linearEquiv eProd, IsLocalRing.depth_prod]
    have hdepth_branch : ∀ K : Ideal R, TauCeti.Ring.IsCohenMacaulay (R ⧸ K) →
        (∀ q ∈ K.minimalPrimes, q.height = (h_base : ℕ∞)) →
        ((P.height.toNat - h_base : ℕ) : ℕ∞) ≤
          IsLocalRing.depth (ModuleCat.of S (LocalizedModule P.primeCompl (R ⧸ K))) := by
      intro K hCM_K hK_ht
      by_cases hKP : K ≤ P
      · obtain ⟨_, _, hsuppK⟩ :=
          supportDim_localizedModule_quotient_eq (k := k) P K hKP h_base hK_ht
        have hd := (isCohenMacaulay_localizedModule_quotient P K hKP hCM_K).depth_eq
        rw [hsuppK] at hd
        exact (WithBot.coe_injective hd).ge
      · rw [(IsLocalRing.depth_eq_top_iff
          (ModuleCat.of S (LocalizedModule P.primeCompl (R ⧸ K)))).mpr
          (subsingleton_localizedModule_quotient_of_not_le P K hKP)]
        exact OrderTop.le_top _
    have hdepth_sup : ((P.height.toNat - h_base : ℕ) : ℕ∞) ≤
        IsLocalRing.depth (ModuleCat.of S (LocalizedModule P.primeCompl (R ⧸ (I ⊔ J)))) + 1 := by
      by_cases hsupP : I ⊔ J ≤ P
      · obtain ⟨_, _, hsuppS⟩ :=
          supportDim_localizedModule_quotient_eq (k := k) P (I ⊔ J) hsupP (h_base + 1) hsup_ht
        have hd := (isCohenMacaulay_localizedModule_quotient P (I ⊔ J) hsupP hCM_sup).depth_eq
        rw [hsuppS] at hd
        have hd_enat : IsLocalRing.depth
            (ModuleCat.of S (LocalizedModule P.primeCompl (R ⧸ (I ⊔ J)))) =
            ((P.height.toNat - (h_base + 1) : ℕ) : ℕ∞) := WithBot.coe_injective hd
        rw [hd_enat]
        have hnat_eq : (P.height.toNat - (h_base + 1)) + 1 = P.height.toNat - h_base := by omega
        exact_mod_cast hnat_eq.ge
      · rw [(IsLocalRing.depth_eq_top_iff
          (ModuleCat.of S (LocalizedModule P.primeCompl (R ⧸ (I ⊔ J))))).mpr
          (subsingleton_localizedModule_quotient_of_not_le P (I ⊔ J) hsupP)]
        exact OrderTop.le_top _
    have hmin_le : ((P.height.toNat - h_base : ℕ) : ℕ∞) ≤
        IsLocalRing.depth (ModuleCat.of S (LocalizedModule P.primeCompl (R ⧸ (I ⊓ J)))) := by
      refine le_trans (le_inf ?_ hdepth_sup) hdepth_seq
      rw [hdepth_prod]
      exact le_inf (hdepth_branch I hCM_I hI_ht) (hdepth_branch J hCM_J hJ_ht)
    exact WithBot.coe_le_coe.mpr hmin_le
  exact isCohenMacaulay_localization_of_localizedModule P (I ⊓ J) p rfl hS_cm

private lemma isCohenMacaulay_ofFacets_finite {V : Type*} [Finite V] :
    ∀ (d m : ℕ) (F : Fin m → Finset V), IsShellingOrder d F →
      TauCeti.Ring.IsCohenMacaulay ((ofFacets F).StanleyReisnerRing k) := by
  classical
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih_d =>
    intro m
    induction m with
    | zero =>
      intro F _
      have heq : ofFacets F = simplex (∅ : Finset V) := by
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_ofFacets_iff, mem_simplex]
        refine ⟨fun ⟨_, j, _⟩ ↦ Fin.elim0 j, fun ⟨hσ, hsub⟩ ↦ ?_⟩
        exact False.elim (hσ.ne_empty (Finset.subset_empty.mp hsub))
      rw [heq]
      exact isCohenMacaulay_simplex (k := k) ∅
    | succ m ih_m =>
      intro F hF
      by_cases hm0 : m = 0
      · subst hm0
        have : Subsingleton (Fin (0 + 1)) :=
          ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
        have heq : ofFacets F = simplex (F 0) := SetLike.ext fun σ ↦ by
          rw [mem_ofFacets_iff, mem_simplex]
          exact ⟨fun ⟨hσ, i, hi⟩ ↦ ⟨hσ, Subsingleton.elim i 0 ▸ hi⟩,
            fun ⟨hσ, h0⟩ ↦ ⟨hσ, 0, h0⟩⟩
        rw [heq]
        exact isCohenMacaulay_simplex (k := k) (F 0)
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hFcard : ∀ i : Fin (m + 1), (F i).card = d + 1 := (isShellingOrder_iff.mp hF).1
        let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        let F' : Fin m → Finset V := fun i ↦ F ⟨i.val, i.isLt.trans last.isLt⟩
        have hF'_shell : IsShellingOrder d F' := by
          refine isShellingOrder_iff_finset.mpr ⟨fun i ↦ hFcard _, fun i j hij ↦ ?_⟩
          obtain ⟨k₀, x, hk₀j, hx, hinter, hker⟩ :=
            (isShellingOrder_iff_finset.mp hF).2 ⟨i.val, i.isLt.trans last.isLt⟩
              ⟨j.val, j.isLt.trans last.isLt⟩ hij
          exact ⟨⟨k₀.val, Nat.lt_trans hk₀j j.isLt⟩, x, hk₀j, hx, hinter, hker⟩
        have hCM_I : TauCeti.Ring.IsCohenMacaulay ((ofFacets F').StanleyReisnerRing k) :=
          ih_m F' hF'_shell
        have hCM_J : TauCeti.Ring.IsCohenMacaulay ((simplex (F last)).StanleyReisnerRing k) :=
          isCohenMacaulay_simplex (k := k) (F last)
        have hdecomp : ofFacets F = ofFacets F' ⊔ simplex (F last) := by
          refine SetLike.ext fun σ ↦ ?_
          rw [mem_sup, mem_ofFacets_iff, mem_ofFacets_iff, mem_simplex]
          constructor
          · rintro ⟨hσne, j, hσj⟩
            by_cases hj : j.val < m
            · exact Or.inl ⟨hσne, ⟨j.val, hj⟩, hσj⟩
            · have hj_eq : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
              exact Or.inr ⟨hσne, hj_eq ▸ hσj⟩
          · rintro (⟨hσne, i, hσi⟩ | ⟨hσne, hσlast⟩)
            · exact ⟨hσne, ⟨i.val, i.isLt.trans last.isLt⟩, hσi⟩
            · exact ⟨hσne, last, hσlast⟩
        have hI_eq : (ofFacets F).stanleyReisnerIdeal k =
            (ofFacets F').stanleyReisnerIdeal k ⊓ (simplex (F last)).stanleyReisnerIdeal k := by
          rw [hdecomp, stanleyReisnerIdeal_def, faceIdeal_sup_fin,
            MvPolynomial.stanleyReisnerIdeal_sup, ← stanleyReisnerIdeal_def,
            ← stanleyReisnerIdeal_def]
        have hpre_eq : ofFacets F' = ofFacetsPrefix F last := by
          refine SetLike.ext fun σ ↦ ?_
          rw [mem_ofFacets_iff, mem_ofFacetsPrefix_iff]
          refine and_congr_right fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, i.isLt.trans last.isLt⟩, i.isLt,
              hi⟩,
            fun ⟨i, hilast, hi⟩ ↦ ⟨⟨i.val, hilast⟩, hi⟩⟩
        let L := ofFacetsPrefix F last ⊓ simplex (F last)
        have hsup_eq : (ofFacets F').stanleyReisnerIdeal k ⊔
            (simplex (F last)).stanleyReisnerIdeal k = L.stanleyReisnerIdeal k := by
          rw [hpre_eq, stanleyReisnerIdeal_def, stanleyReisnerIdeal_def, stanleyReisnerIdeal_def,
            PreAbstractSimplicialComplex.faceIdeal_inf, MvPolynomial.stanleyReisnerIdeal_inf,
            ← stanleyReisnerIdeal_def]
        have hbase_le : d + 1 ≤ Nat.card V := by
          have hle := Set.ncard_le_ncard (Set.subset_univ (F last : Set V))
            (Set.toFinite Set.univ)
          rw [Set.ncard_coe_finset, hFcard last, Set.ncard_univ] at hle
          exact hle
        have hI_ht : ∀ q ∈ ((ofFacets F').stanleyReisnerIdeal k).minimalPrimes,
            q.height = ((Nat.card V - (d + 1) : ℕ) : ℕ∞) :=
          fun q hq ↦ height_minimalPrimes_ofFacets (k := k) hm_pos F'
            (fun i ↦ (isShellingOrder_iff.mp hF'_shell).1 i) hq
        have hJ_ht : ∀ q ∈ ((simplex (F last)).stanleyReisnerIdeal k).minimalPrimes,
            q.height = ((Nat.card V - (d + 1) : ℕ) : ℕ∞) := by
          rw [← ofFacets_singleton (F last)]
          exact fun q hq ↦ height_minimalPrimes_ofFacets (k := k) Nat.one_pos
            (fun _ : Fin 1 ↦ F last) (fun _ ↦ hFcard last) hq
        have hL_data : TauCeti.Ring.IsCohenMacaulay (L.StanleyReisnerRing k) ∧
            ∀ q ∈ ((ofFacets F').stanleyReisnerIdeal k ⊔
              (simplex (F last)).stanleyReisnerIdeal k).minimalPrimes,
              q.height = (((Nat.card V - (d + 1)) + 1 : ℕ) : ℕ∞) := by
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · have hL_empty : L = simplex (∅ : Finset V) := by
              refine SetLike.ext fun σ ↦ ?_
              rw [PreAbstractSimplicialComplex.mem_inf, mem_ofFacetsPrefix_iff, mem_simplex,
                mem_simplex]
              refine ⟨fun ⟨⟨hσne, i, hilast, hσi⟩, ⟨_, hσlast⟩⟩ ↦ ?_, fun ⟨hσne, hsub⟩ ↦
                False.elim (hσne.ne_empty (Finset.subset_empty.mp hsub))⟩
              have h1 : σ = F i := Finset.eq_of_subset_of_card_le hσi
                (by rw [hFcard i]; exact Finset.card_pos.mpr hσne)
              have h2 : σ = F last := Finset.eq_of_subset_of_card_le hσlast
                (by rw [hFcard last]; exact Finset.card_pos.mpr hσne)
              exact False.elim (hilast.ne (hF.injective (h1.symm.trans h2)))
            refine ⟨by rw [hL_empty]; exact isCohenMacaulay_simplex (k := k) ∅, ?_⟩
            rw [hsup_eq, hL_empty, stanleyReisnerIdeal_def, faceIdeal_simplex,
              PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal,
              PaperLib.LowerSet.facets_Iic, Set.image_singleton]
            intro q hq
            rw [Set.mem_singleton_iff] at hq
            subst hq
            rw [MvPolynomial.height_coordVarIdeal, Set.ncard_compl]
            simp only [Finset.coe_empty, Set.ncard_empty, tsub_zero]
            exact_mod_cast (by omega : Nat.card V = (Nat.card V - (0 + 1)) + 1)
          · have hL_shell := isShellable_ofFacets_inf_simplex hd_pos hF last hm_pos
            obtain ⟨rL, G, hGshell, hLeq⟩ := isShellable_iff.mp hL_shell
            refine ⟨?_, ?_⟩
            · change TauCeti.Ring.IsCohenMacaulay
                ((ofFacetsPrefix F last ⊓ simplex (F last)).StanleyReisnerRing k)
              rw [hLeq]
              exact ih_d (d - 1) (Nat.sub_lt hd_pos one_pos) rL G hGshell
            rw [hsup_eq]
            have hL_ne : L ≠ ⊥ := by
              obtain ⟨x, hxR⟩ := hF.restrictionSet_nonempty (show 0 < last.val from hm_pos)
              obtain ⟨hxFj, i, hij, hier⟩ := mem_restrictionSet_iff_erase_subset.mp hxR
              obtain ⟨v, hv⟩ : ((F last).erase x).Nonempty := Finset.card_pos.mp
                (by rw [Finset.card_erase_of_mem hxFj, hFcard last]; omega)
              have hvL : ({v} : Finset V) ∈ L :=
                PreAbstractSimplicialComplex.mem_inf.mpr
                  ⟨mem_ofFacetsPrefix_iff.mpr ⟨Finset.singleton_nonempty v, i, hij,
                    Finset.singleton_subset_iff.mpr (hier hv)⟩,
                   mem_simplex.mpr ⟨Finset.singleton_nonempty v,
                    Finset.singleton_subset_iff.mpr (Finset.erase_subset x (F last) hv)⟩⟩
              intro hbot
              rw [hbot] at hvL
              change ({v} : Finset V) ∈ (∅ : Set (Finset V)) at hvL
              exact hvL
            intro q hq
            have hq_ht := height_minimalPrimes_pure (k := k) hL_ne hL_shell.isPure hq
            have hnat : Nat.card V - ((d - 1) + 1) = (Nat.card V - (d + 1)) + 1 := by omega
            rw [hq_ht, hnat]
        have hCM_I' : TauCeti.Ring.IsCohenMacaulay
            (MvPolynomial V k ⧸ (ofFacets F').stanleyReisnerIdeal k) :=
          (Ideal.quotEquivOfEq (stanleyReisnerIdeal_def (ofFacets F') k).symm).isCohenMacaulay
        have hCM_J' : TauCeti.Ring.IsCohenMacaulay
            (MvPolynomial V k ⧸ (simplex (F last)).stanleyReisnerIdeal k) :=
          (Ideal.quotEquivOfEq (stanleyReisnerIdeal_def (simplex (F last)) k).symm).isCohenMacaulay
        have hCM_sup' : TauCeti.Ring.IsCohenMacaulay
            (MvPolynomial V k ⧸
              ((ofFacets F').stanleyReisnerIdeal k ⊔ (simplex (F last)).stanleyReisnerIdeal k)) :=
          have : TauCeti.Ring.IsCohenMacaulay (L.StanleyReisnerRing k) := hL_data.1
          (Ideal.quotEquivOfEq
            ((stanleyReisnerIdeal_def L k).symm.trans hsup_eq.symm)).isCohenMacaulay
        have hCM_inf : TauCeti.Ring.IsCohenMacaulay
            (MvPolynomial V k ⧸
              ((ofFacets F').stanleyReisnerIdeal k ⊓ (simplex (F last)).stanleyReisnerIdeal k)) :=
          isCohenMacaulay_inf_step (k := k)
            ((ofFacets F').stanleyReisnerIdeal k) ((simplex (F last)).stanleyReisnerIdeal k)
            hCM_I' hCM_J' hCM_sup' (Nat.card V - (d + 1)) hI_ht hJ_ht hL_data.2
        exact (Ideal.quotEquivOfEq
          ((stanleyReisnerIdeal_def (ofFacets F) k).symm.trans hI_eq)).symm.isCohenMacaulay

/-- Every shellable family of facets `F : Fin m → Finset V` of dimension `d` has a Cohen–Macaulay
Stanley–Reisner face ring `(ofFacets F).StanleyReisnerRing k` over any field `k`. -/
theorem IsShellingOrder.isCohenMacaulay_stanleyReisnerRing {V : Type*}
    {d m : ℕ} {F : Fin m → Finset V} (hF : IsShellingOrder d F) :
    TauCeti.Ring.IsCohenMacaulay ((ofFacets F).StanleyReisnerRing k) := by
  classical
  let U : Finset V := Finset.univ.biUnion F
  have hsubU : ∀ j : Fin m, F j ⊆ U := fun j ↦ Finset.subset_biUnion_of_mem F (Finset.mem_univ j)
  let FU : Fin m → Finset ↥U := fun j ↦ (F j).preimage Subtype.val Subtype.val_injective.injOn
  have hFU_map : ∀ j : Fin m, (FU j).image Subtype.val = F j := fun j ↦
    (Finset.image_preimage Subtype.val (F j) Subtype.val_injective.injOn).trans
      (Finset.filter_true_of_mem fun x hx ↦ ⟨⟨x, hsubU j hx⟩, rfl⟩)
  have hFU_shell : IsShellingOrder d FU := by
    refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [← Finset.card_image_of_injective (FU j) Subtype.val_injective, hFU_map j,
        (isShellingOrder_iff.mp hF).1 j]
    · obtain ⟨k₀, x, hk₀j, hx, hinter, hker⟩ := (isShellingOrder_iff_finset.mp hF).2 i j hij
      have hxU : x ∈ U := hsubU j hx
      refine ⟨k₀, ⟨x, hxU⟩, hk₀j, Finset.mem_preimage.mpr hx, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_inter, Finset.mem_preimage, Finset.mem_preimage] at hz ⊢
        exact Finset.mem_inter.mp (hinter (Finset.mem_inter.mpr ⟨hz.1, hz.2⟩))
      · ext z
        have hmem := Finset.ext_iff.mp hker z.val
        simp only [Finset.mem_inter, Finset.mem_erase] at hmem
        simp only [FU, Finset.mem_inter, Finset.mem_erase, Finset.mem_preimage,
          ne_eq, Subtype.ext_iff]
        tauto
  have hCM_U : TauCeti.Ring.IsCohenMacaulay ((ofFacets FU).StanleyReisnerRing k) :=
    isCohenMacaulay_ofFacets_finite (k := k) d m FU hFU_shell
  let fwdPoly : MvPolynomial V k →ₐ[k] MvPolynomial ↥U k :=
    MvPolynomial.aeval fun v ↦ if hv : v ∈ U then MvPolynomial.X ⟨v, hv⟩ else 0
  let bwdPoly : MvPolynomial ↥U k →ₐ[k] MvPolynomial V k :=
    MvPolynomial.rename Subtype.val
  have hcomp_bwd : fwdPoly.comp bwdPoly = AlgHom.id k (MvPolynomial ↥U k) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨v, hv⟩
    simp [fwdPoly, bwdPoly, hv]
  have hsub_ideal : ∀ p : MvPolynomial V k,
      p - bwdPoly (fwdPoly p) ∈ (ofFacets F).stanleyReisnerIdeal k := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : bwdPoly (fwdPoly (MvPolynomial.C c)) = MvPolynomial.C c := by
        simp [fwdPoly, bwdPoly]
      rw [this, sub_self]
      exact Submodule.zero_mem _
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hp hq
    | mul_X p v hp =>
      by_cases hv : v ∈ U
      · have h1 : bwdPoly (fwdPoly (p * MvPolynomial.X v)) =
            bwdPoly (fwdPoly p) * MvPolynomial.X v := by
          simp [fwdPoly, bwdPoly, hv]
        rw [h1, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hp
      · have h1 : fwdPoly (p * MvPolynomial.X v) = 0 := by
          simp [fwdPoly, hv]
        rw [h1, map_zero, sub_zero]
        have hXv : MvPolynomial.X v ∈ (ofFacets F).stanleyReisnerIdeal k := by
          rw [← MvPolynomial.squarefreeMonomial_singleton k v, stanleyReisnerIdeal_def,
            MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, coe_mem_faceIdeal_iff,
            not_or, mem_ofFacets_iff]
          refine ⟨(Finset.singleton_nonempty v).ne_empty, fun ⟨_, j, hj⟩ ↦
            hv (hsubU j (hj (Finset.mem_singleton_self v)))⟩
        exact Ideal.mul_mem_left _ _ hXv
  have hker_fwd : RingHom.ker (Ideal.Quotient.mk ((ofFacets FU).stanleyReisnerIdeal k) |>.comp
      fwdPoly.toRingHom) = (ofFacets F).stanleyReisnerIdeal k := by
    ext p
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hmem
      have hp' : bwdPoly (fwdPoly p) ∈ (ofFacets F).stanleyReisnerIdeal k := by
        rw [mem_stanleyReisnerIdeal_iff] at hmem ⊢
        intro m hm
        change m ∈ (MvPolynomial.rename Subtype.val (fwdPoly p)).support at hm
        rw [MvPolynomial.support_rename_of_injective Subtype.val_injective, Finset.mem_image] at hm
        obtain ⟨m₀, hm₀, rfl⟩ := hm
        obtain ⟨hm₀ne, hm₀F⟩ := hmem m₀ hm₀
        rw [Finsupp.mapDomain_support_of_injective Subtype.val_injective]
        refine ⟨hm₀ne.image Subtype.val, fun hfac ↦ hm₀F ?_⟩
        obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hfac
        refine mem_ofFacets_iff.mpr ⟨hm₀ne, j, fun ⟨x, hxU⟩ hx ↦ Finset.mem_preimage.mpr ?_⟩
        exact hj (Finset.mem_image_of_mem Subtype.val hx)
      simpa using Ideal.add_mem _ (hsub_ideal p) hp'
    · intro hpF
      rw [mem_stanleyReisnerIdeal_iff]
      intro m₀ hm₀
      have hp' : bwdPoly (fwdPoly p) ∈ (ofFacets F).stanleyReisnerIdeal k := by
        simpa using Ideal.sub_mem _ hpF (hsub_ideal p)
      rw [mem_stanleyReisnerIdeal_iff] at hp'
      have hm_supp : m₀.mapDomain Subtype.val ∈ (bwdPoly (fwdPoly p)).support := by
        change m₀.mapDomain Subtype.val ∈ (MvPolynomial.rename Subtype.val (fwdPoly p)).support
        rw [MvPolynomial.support_rename_of_injective Subtype.val_injective, Finset.mem_image]
        exact ⟨m₀, hm₀, rfl⟩
      obtain ⟨hmne, hmF⟩ := hp' _ hm_supp
      have hm₀ne : m₀.support.Nonempty := by
        obtain ⟨x, hx⟩ := hmne
        rw [Finsupp.mapDomain_support_of_injective Subtype.val_injective] at hx
        obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx
        exact ⟨y, hy⟩
      refine ⟨hm₀ne, fun hfac ↦ hmF ?_⟩
      obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hfac
      rw [Finsupp.mapDomain_support_of_injective Subtype.val_injective]
      refine mem_ofFacets_iff.mpr ⟨hm₀ne.image Subtype.val, j, fun x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_preimage.mp (hj hy)
  let e : (MvPolynomial V k ⧸ (ofFacets F).stanleyReisnerIdeal k) ≃+*
      (MvPolynomial ↥U k ⧸ (ofFacets FU).stanleyReisnerIdeal k) :=
    (Ideal.quotEquivOfEq hker_fwd.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f :=
        (Ideal.Quotient.mk ((ofFacets FU).stanleyReisnerIdeal k)).comp fwdPoly.toRingHom)
        (fun y ↦ by
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
          refine ⟨bwdPoly q, ?_⟩
          change Ideal.Quotient.mk _ (fwdPoly (bwdPoly q)) = _
          rw [← AlgHom.comp_apply, hcomp_bwd, AlgHom.id_apply]))
  let e0 : (ofFacets F).StanleyReisnerRing k ≃+*
      (MvPolynomial V k ⧸ (ofFacets F).stanleyReisnerIdeal k) :=
    Ideal.quotEquivOfEq (stanleyReisnerIdeal_def (ofFacets F) k).symm
  let e1 : (MvPolynomial ↥U k ⧸ (ofFacets FU).stanleyReisnerIdeal k) ≃+*
      (ofFacets FU).StanleyReisnerRing k :=
    Ideal.quotEquivOfEq (stanleyReisnerIdeal_def (ofFacets FU) k)
  exact ((e0.trans e).trans e1).symm.isCohenMacaulay

/-- Every shellable simplicial precomplex `K` of dimension `d` has a Cohen–Macaulay
Stanley–Reisner face ring `K.StanleyReisnerRing k` over any field `k`. -/
theorem IsShellable.isCohenMacaulay_stanleyReisnerRing {V : Type*}
    {K : PreAbstractSimplicialComplex V} {d : ℕ} (hK : K.IsShellable d) :
    TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) := by
  obtain ⟨_, F, hF, rfl⟩ := isShellable_iff.mp hK
  exact hF.isCohenMacaulay_stanleyReisnerRing (k := k)

end ShellableCM

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Every shellable abstract simplicial complex `K` of dimension `d` has a Cohen–Macaulay
Stanley–Reisner face ring `K.StanleyReisnerRing k` over any field `k`. -/
theorem IsShellable.isCohenMacaulay_stanleyReisnerRing (k : Type*) [Field k] {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hK : K.IsShellable d) :
    TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) :=
  PreAbstractSimplicialComplex.IsShellable.isCohenMacaulay_stanleyReisnerRing (k := k)
    ((isShellable_def K d).mp hK)

end AbstractSimplicialComplex
