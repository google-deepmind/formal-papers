module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Degree
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic

import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.GaloisGroup
import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.InfinitePlace
import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Real.Basic
import TauCeti.NumberTheory.Multiquadratic.MinusFive.ClassNumber
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealExtension

/-!
# Archimedean Unramifiedness of Normal Closures and Narrow Class Extension

This module establishes the stability of unramifiedness at all infinite places under algebra
equivalences, Galois conjugates, arbitrary composita, and normal closures of field extensions,
together with domain-authentic positive and negative quadratic number-field witnesses over `ℚ`. It
then constructs the narrow ideal-class extension homomorphism `Cl⁺(K) →* Cl⁺(L)` along an arbitrary
extension of algebraic number fields `L/K` and proves its functoriality, compatibility with the
forgetful map `Cl⁺ → Cl`, intertwining with idele-class extension via the narrow ray-class
quotients, and the idelic criterion for narrow capitulation.

## Main declarations

- `NumberField.isUnramifiedAtInfinitePlaces_of_ringEquiv`,
  `NumberField.isUnramifiedAtInfinitePlaces_of_algEquiv`,
  `NumberField.isUnramifiedAtInfinitePlaces_iff_of_algEquiv`,
  `NumberField.isUnramifiedAtInfinitePlaces_map_algHom_iff`,
  `NumberField.isUnramifiedAtInfinitePlaces_map_iff`,
  `NumberField.isUnramifiedAtInfinitePlaces_of_forall_iSup`,
  `NumberField.isUnramifiedAtInfinitePlaces_iSup_iff`,
  `NumberField.isUnramifiedAtInfinitePlaces_sup_iff`: stability of
  `NumberField.IsUnramifiedAtInfinitePlaces` under field and algebra equivalences, field
  embeddings, automorphism conjugates, and arbitrary and binary composita.
- `TauCeti.Multiquadratic.isTotallyReal_candidateGenusFieldBase_iff`,
  `TauCeti.Multiquadratic.isUnramifiedAtInfinitePlaces_candidateGenusFieldBase_iff`,
  `TauCeti.Multiquadratic.nontrivial_aut_candidateGenusFieldBase`,
  `NumberField.exists_nontrivial_gal_isUnramifiedAtInfinitePlaces`,
  `NumberField.exists_nontrivial_gal_not_isUnramifiedAtInfinitePlaces`,
  `NumberField.subsingleton_classGroup_rat`,
  `NumberField.classNumber_candidateGenusFieldBase_neg_five`: sign characterization of
  archimedean unramifiedness on quadratic bases `ℚ(√d)/ℚ` for squarefree `d`, explicit
  `[Nontrivial]` positive (`ℚ(√5)/ℚ`) and negative (`ℚ(√-5)/ℚ`) witnesses, triviality of
  `Cl(𝓞 ℚ)`, and the class-number-`2` computation for `ℚ(√-5)`.
- `NumberField.NarrowClassGroup.narrowPrincipalSubgroup_le_ker_extended`,
  `NumberField.NarrowClassGroup.extendedHom`,
  `NumberField.NarrowClassGroup.extendedHom_def`,
  `NumberField.NarrowClassGroup.extendedHom_mk`,
  `NumberField.NarrowClassGroup.extendedHom_mk0`,
  `NumberField.NarrowClassGroup.toClassGroup_extendedHom`,
  `NumberField.NarrowClassGroup.extendedHom_self`,
  `NumberField.NarrowClassGroup.extendedHom_comp`,
  `NumberField.NarrowClassGroup.extendedHom_comp_apply`,
  `NumberField.NarrowClassGroup.instSubsingletonRat`,
  `NumberField.NarrowClassGroup.extendedHom_rat_eq_one`,
  `NumberField.NarrowClassGroup.extendedHom_self_ne_one`,
  `NumberField.NarrowClassGroup.nontrivial_narrowClassGroup_candidateGenusFieldBase_neg_five`:
  the narrow ideal-class extension homomorphism `Cl⁺(K) →* Cl⁺(L)`, its evaluation and tower APIs,
  triviality over `ℚ`, and non-triviality over `ℚ(√-5)`.
- In `TauCeti.GlobalNumberFields`:
  `ideleExtension_mem_ideleCongrOneSubgroup_narrowModulus`,
  `narrowEquivNarrowClassGroup_rayClassQuotient_ideleClassExtension`,
  `narrowExtendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup`:
  preservation of narrow congruence under idele extension, intertwining of `ideleClassExtension`
  with `NarrowClassGroup.extendedHom`, and the idelic criterion for trivial narrow extension.
-/

public section
noncomputable section

open FractionalIdeal IntermediateField IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

/-! ### Stability of archimedean unramifiedness -/

namespace NumberField

/-- Unramifiedness at all infinite places transports along a commutative square of field
equivalences `(f : K₁ ≃+* K₂, ψ : L ≃+* M)`. -/
theorem isUnramifiedAtInfinitePlaces_of_ringEquiv {K₁ K₂ L M : Type*} [Field K₁] [Field K₂]
    [Field L] [Field M] [Algebra K₁ L] [Algebra K₂ M] [h : IsUnramifiedAtInfinitePlaces K₁ L]
    (f : K₁ ≃+* K₂) (ψ : L ≃+* M)
    (hcomm : (algebraMap K₂ M).comp (f : K₁ →+* K₂) = (ψ : L →+* M).comp (algebraMap K₁ L)) :
    IsUnramifiedAtInfinitePlaces K₂ M where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    rcases InfinitePlace.isUnramified_iff.mp (h.isUnramified (w.comap (ψ : L →+* M))) with hr | hc
    · exact .inl ((InfinitePlace.isReal_comap_iff ψ).mp hr)
    · rw [← InfinitePlace.comap_comp, ← hcomm, InfinitePlace.comap_comp,
        ← InfinitePlace.not_isReal_iff_isComplex] at hc
      exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦
        hc ((InfinitePlace.isReal_comap_iff f).mpr hr))

section InfinitePlaces

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

/-- Unramifiedness at all infinite places transports forward along a `K`-algebra equivalence
`L ≃ₐ[K] M`. -/
theorem isUnramifiedAtInfinitePlaces_of_algEquiv
    [h : IsUnramifiedAtInfinitePlaces K L] (e : L ≃ₐ[K] M) :
    IsUnramifiedAtInfinitePlaces K M :=
  isUnramifiedAtInfinitePlaces_of_ringEquiv (RingEquiv.refl K) e.toRingEquiv
    (RingHom.ext fun x ↦ (e.commutes x).symm)

/-- Two `K`-isomorphic field extensions `L` and `M` are simultaneously unramified at all infinite
places over `K`. -/
theorem isUnramifiedAtInfinitePlaces_iff_of_algEquiv (e : L ≃ₐ[K] M) :
    IsUnramifiedAtInfinitePlaces K L ↔ IsUnramifiedAtInfinitePlaces K M :=
  ⟨fun h ↦ let _ := h; isUnramifiedAtInfinitePlaces_of_algEquiv e,
    fun h ↦ let _ := h; isUnramifiedAtInfinitePlaces_of_algEquiv e.symm⟩

/-- For any `K`-algebra homomorphism `f : M →ₐ[K] N` of fields and intermediate field `E` of `M/K`,
the image intermediate field `E.map f` is unramified at all infinite places over `K` if and only if
`E` is. -/
theorem isUnramifiedAtInfinitePlaces_map_algHom_iff {N : Type*} [Field N] [Algebra K N]
    (f : M →ₐ[K] N) (E : IntermediateField K M) :
    IsUnramifiedAtInfinitePlaces K ↥(E.map f) ↔ IsUnramifiedAtInfinitePlaces K E :=
  (isUnramifiedAtInfinitePlaces_iff_of_algEquiv (IntermediateField.equivMap E f)).symm

/-- For any `K`-automorphism `σ` of `M` and intermediate field `E` of `M/K`, the conjugate
intermediate field `E.map σ.toAlgHom` is unramified at all infinite places over `K` if and only if
`E` is. -/
@[simp]
theorem isUnramifiedAtInfinitePlaces_map_iff (σ : M ≃ₐ[K] M) (E : IntermediateField K M) :
    IsUnramifiedAtInfinitePlaces K ↥(E.map σ.toAlgHom) ↔ IsUnramifiedAtInfinitePlaces K E :=
  isUnramifiedAtInfinitePlaces_map_algHom_iff σ.toAlgHom E

private def realIntermediateField {F : Type*} [Field F] [Algebra K F] (w : InfinitePlace F)
    (hw : (w.comap (algebraMap K F)).IsReal) : IntermediateField K F :=
  (Subfield.comap w.embedding (RingHom.fieldRange Complex.ofRealHom)).toIntermediateField fun x ↦ by
    have h1 := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)
    have h4 : (w.comap (algebraMap K F)).embedding x = w.embedding (algebraMap K F x) := by
      rw [InfinitePlace.comap_embedding_of_isReal (algebraMap K F) hw]; rfl
    exact ⟨(w.embedding (algebraMap K F x)).re,
      Complex.conj_eq_iff_re.mp (h4 ▸ RingHom.congr_fun h1 x)⟩

/-- For any family `E : ι → IntermediateField K M` of intermediate fields of `M/K` (without any
algebraicity or finiteness hypothesis), if every `E i` is unramified at all infinite places over
`K`, then their compositum `⨆ i, E i` is also unramified at all infinite places over `K`. -/
theorem isUnramifiedAtInfinitePlaces_of_forall_iSup {ι : Sort*} (E : ι → IntermediateField K M)
    (h : ∀ i, IsUnramifiedAtInfinitePlaces K (E i)) :
    IsUnramifiedAtInfinitePlaces K ↥(⨆ i, E i) where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    by_cases hv : (w.comap (algebraMap K ↥(⨆ i, E i))).IsReal
    · left
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
      let R : IntermediateField K ↥(⨆ i, E i) := realIntermediateField w hv
      have hle : (⨆ i, E i) ≤ R.map (⨆ i, E i).val := iSup_le fun i x hx ↦ by
        have hxi : x ∈ ⨆ i, E i := le_iSup E i hx
        refine ⟨⟨x, hxi⟩, ?_, rfl⟩
        let incl : E i →ₐ[K] ↥(⨆ i, E i) := IntermediateField.inclusion (le_iSup E i)
        let wi : InfinitePlace (E i) := w.comap (incl : E i →+* ↥(⨆ i, E i))
        have hwi_comap : wi.comap (algebraMap K (E i)) = w.comap (algebraMap K ↥(⨆ i, E i)) := by
          rw [← InfinitePlace.comap_comp, incl.comp_algebraMap]
        have hwi_real : wi.IsReal :=
          (InfinitePlace.isUnramified_iff.mp ((h i).isUnramified wi)).resolve_right fun hc ↦
            InfinitePlace.not_isReal_iff_isComplex.mpr (hwi_comap ▸ hc) hv
        have hpsi : ComplexEmbedding.IsReal (w.embedding.comp (incl : E i →+* ↥(⨆ i, E i))) := by
          rwa [← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
        have hconj := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hpsi) ⟨x, hx⟩
        exact ⟨(w.embedding ⟨x, hxi⟩).re, Complex.conj_eq_iff_re.mp hconj⟩
      ext ⟨y, hy⟩
      obtain ⟨z, ⟨r, hr⟩, hzy⟩ := hle hy
      rw [← (Subtype.ext hzy : z = ⟨y, hy⟩)]
      change starRingEnd ℂ (w.embedding z) = w.embedding z
      rw [← hr]; exact Complex.conj_ofReal r
    · exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp hv)

private theorem isUnramifiedAtInfinitePlaces_of_le [Algebra.IsAlgebraic K M]
    {E₁ E₂ : IntermediateField K M} (h : E₁ ≤ E₂) (h₂ : IsUnramifiedAtInfinitePlaces K E₂) :
    IsUnramifiedAtInfinitePlaces K E₁ := by
  let _ : IsUnramifiedAtInfinitePlaces K E₂ := h₂
  let _ : Algebra E₁ E₂ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K E₁ E₂ := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic E₁ E₂ := Algebra.IsAlgebraic.tower_top (K := K) E₁
  exact IsUnramifiedAtInfinitePlaces.bot K E₁ E₂

/-- In an algebraic field extension `M/K`, the compositum `⨆ i, E i` of an arbitrary family of
intermediate fields is unramified at all infinite places over `K` if and only if each `E i` is
unramified at all infinite places over `K`. -/
@[simp]
theorem isUnramifiedAtInfinitePlaces_iSup_iff [Algebra.IsAlgebraic K M] {ι : Sort*}
    (E : ι → IntermediateField K M) :
    IsUnramifiedAtInfinitePlaces K ↥(⨆ i, E i) ↔ ∀ i, IsUnramifiedAtInfinitePlaces K (E i) :=
  ⟨fun h i ↦ isUnramifiedAtInfinitePlaces_of_le (le_iSup E i) h,
    isUnramifiedAtInfinitePlaces_of_forall_iSup E⟩

/-- In an algebraic field extension `M/K`, the compositum `E₁ ⊔ E₂` of two intermediate fields is
unramified at all infinite places over `K` if and only if both `E₁` and `E₂` are unramified at all
infinite places over `K`. -/
@[simp]
theorem isUnramifiedAtInfinitePlaces_sup_iff [Algebra.IsAlgebraic K M]
    (E₁ E₂ : IntermediateField K M) :
    IsUnramifiedAtInfinitePlaces K ↥(E₁ ⊔ E₂) ↔
      IsUnramifiedAtInfinitePlaces K E₁ ∧ IsUnramifiedAtInfinitePlaces K E₂ := by
  refine ⟨fun h ↦
    ⟨isUnramifiedAtInfinitePlaces_of_le le_sup_left h,
      isUnramifiedAtInfinitePlaces_of_le le_sup_right h⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [sup_eq_iSup]
  exact isUnramifiedAtInfinitePlaces_of_forall_iSup _ fun b ↦ by cases b <;> assumption

end InfinitePlaces

end NumberField

/-! ### Quadratic number-field witnesses for archimedean unramifiedness -/

namespace TauCeti.Multiquadratic

section Witnesses

private theorem squarefree_five : Squarefree (5 : ℤ) :=
  (Int.prime_iff_natAbs_prime.mpr (by decide)).irreducible.squarefree

private theorem squarefree_neg_five : Squarefree (-5 : ℤ) :=
  (Int.prime_iff_natAbs_prime.mpr (by decide)).irreducible.squarefree

private theorem isGalois_candidateGenusFieldBase {d : ℤ} (hd : Squarefree d) :
    IsGalois ℚ (candidateGenusFieldBase hd) :=
  (IsAbelianGalois.tower_bot ℚ (candidateGenusFieldBase hd) (candidateGenusField hd)).toIsGalois

/-- For any squarefree integer `d` that is not a rational square, the embedded quadratic base
`candidateGenusFieldBase hd` has a nontrivial Galois group over `ℚ`. -/
theorem nontrivial_aut_candidateGenusFieldBase {d : ℤ} (hd : Squarefree d)
    (hnsq : ¬ IsSquare (((d : ℤ) : ℚ))) :
    Nontrivial (candidateGenusFieldBase hd ≃ₐ[ℚ] candidateGenusFieldBase hd) := by
  let _ : IsGalois ℚ (candidateGenusFieldBase hd) := isGalois_candidateGenusFieldBase hd
  have hcard : Nat.card (candidateGenusFieldBase hd ≃ₐ[ℚ] candidateGenusFieldBase hd) = 2 := by
    rw [IsGalois.card_aut_eq_finrank ℚ (candidateGenusFieldBase hd),
      finrank_candidateGenusFieldBase hd hnsq]
  exact Finite.one_lt_card_iff_nontrivial.mp (by omega)

/-- For any squarefree integer `d`, the embedded quadratic base `candidateGenusFieldBase hd` is
totally real if and only if `0 < d`. -/
@[simp]
theorem isTotallyReal_candidateGenusFieldBase_iff {d : ℤ} (hd : Squarefree d) :
    IsTotallyReal (candidateGenusFieldBase hd) ↔ 0 < d := by
  refine ⟨fun hreal ↦ ?_, isTotallyReal_candidateGenusFieldBase hd⟩
  have hne : d ≠ 0 := by rintro rfl; exact not_squarefree_zero hd
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let _ : IsTotallyComplex (candidateGenusFieldBase hd) :=
      isTotallyComplex_candidateGenusFieldBase hd hneg
    exact (IsTotallyComplex.not_isTotallyReal hreal).elim
  · exact hpos

/-- For any squarefree integer `d`, the embedded quadratic base `candidateGenusFieldBase hd` is
unramified at all infinite places over `ℚ` if and only if `0 < d`. -/
theorem isUnramifiedAtInfinitePlaces_candidateGenusFieldBase_iff {d : ℤ} (hd : Squarefree d) :
    IsUnramifiedAtInfinitePlaces ℚ (candidateGenusFieldBase hd) ↔ 0 < d := by
  rw [NumberField.isUnramifiedAtInfinitePlaces_iff_isTotallyReal,
    isTotallyReal_candidateGenusFieldBase_iff]

/-- Unconditional positive `[Nontrivial]` witness (realized by `ℚ(√5) ⊆ ℂ`): there exists a finite
Galois intermediate field `E` of `ℂ/ℚ` with nontrivial Galois group `Gal(E/ℚ)` such that `E` is
unramified at all infinite places over `ℚ`. -/
theorem _root_.NumberField.exists_nontrivial_gal_isUnramifiedAtInfinitePlaces :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧
      Nontrivial (E ≃ₐ[ℚ] E) ∧ IsUnramifiedAtInfinitePlaces ℚ E := by
  let hd := squarefree_five
  let B := candidateGenusFieldBase hd
  let e := IntermediateField.liftAlgEquiv B
  let _ : IsGalois ℚ B := isGalois_candidateGenusFieldBase hd
  let _ : Nontrivial (B ≃ₐ[ℚ] B) :=
    nontrivial_aut_candidateGenusFieldBase hd
      (hd.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide))
  have hunram : IsUnramifiedAtInfinitePlaces ℚ B :=
    (isUnramifiedAtInfinitePlaces_candidateGenusFieldBase_iff hd).mpr (by omega)
  exact ⟨IntermediateField.lift B, Module.Finite.equiv e.toLinearEquiv, IsGalois.of_algEquiv e,
    e.symm.autCongr.toEquiv.nontrivial,
    (NumberField.isUnramifiedAtInfinitePlaces_iff_of_algEquiv e).mp hunram⟩

/-- Unconditional negative `[Nontrivial]` witness (realized by `ℚ(√-5) ⊆ ℂ`): there exists a finite
Galois intermediate field `E` of `ℂ/ℚ` with nontrivial Galois group `Gal(E/ℚ)` such that `E` is not
unramified at all infinite places over `ℚ`. -/
theorem _root_.NumberField.exists_nontrivial_gal_not_isUnramifiedAtInfinitePlaces :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧
      Nontrivial (E ≃ₐ[ℚ] E) ∧ ¬ IsUnramifiedAtInfinitePlaces ℚ E := by
  let d : ℤ := -5
  have hd : Squarefree d := squarefree_neg_five
  let B := candidateGenusFieldBase hd
  let e := IntermediateField.liftAlgEquiv B
  let _ : IsGalois ℚ B := isGalois_candidateGenusFieldBase hd
  let _ : Nontrivial (B ≃ₐ[ℚ] B) :=
    nontrivial_aut_candidateGenusFieldBase hd (by norm_num [d])
  have hram : ¬ IsUnramifiedAtInfinitePlaces ℚ B :=
    (isUnramifiedAtInfinitePlaces_candidateGenusFieldBase_iff hd).not.mpr (by omega)
  exact ⟨IntermediateField.lift B, Module.Finite.equiv e.toLinearEquiv, IsGalois.of_algEquiv e,
    e.symm.autCongr.toEquiv.nontrivial,
    fun hE ↦ hram ((NumberField.isUnramifiedAtInfinitePlaces_iff_of_algEquiv e).mpr hE)⟩

end Witnesses

end TauCeti.Multiquadratic

/-! ### Class-group witnesses over `ℚ` and `ℚ(√-5)` -/

namespace NumberField

/-- The ideal class group `Cl(𝓞 ℚ)` of `ℚ` is a subsingleton. -/
theorem subsingleton_classGroup_rat : Subsingleton (ClassGroup (𝓞 ℚ)) :=
  TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp
    (NumberField.classNumber_eq_one_iff.mp Rat.classNumber_eq)

/-- The embedded imaginary quadratic field `ℚ(√-5)` (`candidateGenusFieldBase hd` for
`hd : Squarefree (-5 : ℤ)`) has class number `2`. -/
theorem classNumber_candidateGenusFieldBase_neg_five (hd : Squarefree (-5 : ℤ)) :
    NumberField.classNumber (TauCeti.Multiquadratic.candidateGenusFieldBase hd) = 2 :=
  TauCeti.NumberField.classNumber_eq_two_of_minpoly_eq_X_sq_add_five
    (TauCeti.Multiquadratic.minpoly_candidateGenusFieldBaseGen hd (by norm_num))
    (TauCeti.Multiquadratic.adjoin_candidateGenusFieldBaseGen_eq_top hd)

end NumberField

/-! ### Narrow ideal-class extension homomorphism -/

namespace NumberField.NarrowClassGroup

section ExtendedHom

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem isFractionRing_map_eq_algebraMap (x : K) :
    IsFractionRing.map (K := K) (L := L)
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) x = algebraMap K L x := by
  have h : IsFractionRing.map (K := K) (L := L)
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) = (algebraMap K L : K →+* L) := by
    apply IsLocalization.ringHom_ext (𝓞 K)⁰; ext r
    simp only [RingHom.comp_apply, IsFractionRing.map]
    rw [IsLocalization.map_eq]; exact IsScalarTower.algebraMap_apply (𝓞 K) K L r
  exact RingHom.congr_fun h x

/-- Extending invertible fractional ideals along `K → L` sends `narrowPrincipalSubgroup K` into the
kernel of `NarrowClassGroup.mk` on `L`, since `algebraMap K L` preserves total positivity. -/
theorem narrowPrincipalSubgroup_le_ker_extended :
    narrowPrincipalSubgroup K ≤ MonoidHom.ker
      (mk.comp (Units.map (FractionalIdeal.extendedHom L (𝓞 L) :
        FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (𝓞 L)⁰ L).toMonoidHom)) := by
  intro I hI
  obtain ⟨x, hx, rfl⟩ := mem_narrowPrincipalSubgroup.mp hI
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, mk_eq_one_iff, mem_narrowPrincipalSubgroup]
  refine ⟨Units.map (algebraMap K L).toMonoidHom x, hx.map (algebraMap K L), Units.ext ?_⟩
  rw [coe_toPrincipalIdeal, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    coe_toPrincipalIdeal, FractionalIdeal.extendedHom_spanSingleton,
    isFractionRing_map_eq_algebraMap]

/-- **Narrow ideal-class extension homomorphism** `Cl⁺(K) →* Cl⁺(L)` along a number-field extension
`L/K`, descending fractional-ideal extension from invertible fractional ideals modulo narrowly
principal ideals. -/
def extendedHom : NarrowClassGroup K →* NarrowClassGroup L :=
  lift (mk.comp (Units.map (FractionalIdeal.extendedHom L (𝓞 L) :
    FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (𝓞 L)⁰ L).toMonoidHom))
    (narrowPrincipalSubgroup_le_ker_extended K L)

/-- Defining presentation of `NarrowClassGroup.extendedHom` via `NarrowClassGroup.lift`. -/
theorem extendedHom_def :
    extendedHom K L = lift (mk.comp (Units.map (FractionalIdeal.extendedHom L (𝓞 L) :
      FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (𝓞 L)⁰ L).toMonoidHom))
      (narrowPrincipalSubgroup_le_ker_extended K L) :=
  (rfl)

/-- `NarrowClassGroup.extendedHom` maps the narrow class of `I` to the narrow class of its
extended fractional ideal. -/
@[simp, grind =]
theorem extendedHom_mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    extendedHom K L (mk I) = mk (Units.map (FractionalIdeal.extendedHom L (𝓞 L) :
      FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (𝓞 L)⁰ L).toMonoidHom I) :=
  lift_mk _ _ I

/-- `NarrowClassGroup.extendedHom` maps the narrow class of a nonzero integral ideal `I` to the
narrow class of `ClassGroup.extendedIdeal (𝓞 K) (𝓞 L) I`. -/
@[simp, grind =]
theorem extendedHom_mk0 (I : (Ideal (𝓞 K))⁰) :
    extendedHom K L (mk0 I) = mk0 (ClassGroup.extendedIdeal (𝓞 K) (𝓞 L) I) := by
  rw [← mk_mk0, extendedHom_mk, ← mk_mk0]
  refine congrArg mk (Units.ext ?_)
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map]

/-- Forgetting total positivity intertwines `NarrowClassGroup.extendedHom K L` with
`ClassGroup.extendedHom (𝓞 K) (𝓞 L)`. -/
@[simp, grind =]
theorem toClassGroup_extendedHom (c : NarrowClassGroup K) :
    toClassGroup (extendedHom K L c) = ClassGroup.extendedHom (𝓞 K) (𝓞 L) (toClassGroup c) := by
  induction c using NarrowClassGroup.induction with
  | h I =>
    rw [extendedHom_mk, toClassGroup_mk, toClassGroup_mk,
      ClassGroup.extendedHom_mk_of_isFractionRing (L := L)]

/-- Extending narrow ideal classes along the identity algebra `K → K` is the identity map. -/
@[simp]
theorem extendedHom_self : extendedHom K K = MonoidHom.id (NarrowClassGroup K) := by
  ext c; obtain ⟨I, rfl⟩ := mk0_surjective c
  rw [extendedHom_mk0, MonoidHom.id_apply]
  exact congrArg mk0 (Subtype.ext (Ideal.map_id I.val))

/-- `NarrowClassGroup.extendedHom` composes functorially in a scalar tower `K → L → M` of number
fields. -/
theorem extendedHom_comp (M : Type*) [Field M] [NumberField M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] :
    (extendedHom L M).comp (extendedHom K L) = extendedHom K M := by
  ext c; obtain ⟨I, rfl⟩ := mk0_surjective c
  rw [MonoidHom.comp_apply, extendedHom_mk0, extendedHom_mk0, extendedHom_mk0,
    ClassGroup.extendedIdeal_extendedIdeal]

/-- Pointwise functoriality of `NarrowClassGroup.extendedHom` in a scalar tower `K → L → M`. -/
@[simp, grind =]
theorem extendedHom_comp_apply (M : Type*) [Field M] [NumberField M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (c : NarrowClassGroup K) :
    extendedHom L M (extendedHom K L c) = extendedHom K M c :=
  DFunLike.congr_fun (extendedHom_comp K L M) c

end ExtendedHom

section NarrowWitnesses

/-- The narrow class group `Cl⁺(ℚ)` is trivial: `Cl(ℤ)` is trivial and `-1 ∈ ℤˣ` adjusts signs at
the unique real place of `ℚ`. -/
instance instSubsingletonRat : Subsingleton (NarrowClassGroup ℚ) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices h : ∀ c : NarrowClassGroup ℚ, c = 1 by rw [h a, h b]
  intro c
  have := NumberField.subsingleton_classGroup_rat
  have hc : c ∈ MonoidHom.ker (toClassGroup (K := ℚ)) :=
    MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rw [toClassGroup_ker] at hc
  obtain ⟨x, rfl⟩ := hc
  rcases lt_or_gt_of_ne (Units.ne_zero x) with hx | hx
  · rw [← mkPrincipal_neg]
    exact mkPrincipal_eq_one_of_isTotallyPositive
      (by simpa using isTotallyPositive_ratCast (K := ℚ) (neg_pos.mpr hx))
  · exact mkPrincipal_eq_one_of_isTotallyPositive
      (by simpa using isTotallyPositive_ratCast (K := ℚ) hx)

/-- Narrow ideal-class extension out of `ℚ` into any number field `L` is trivial. -/
@[simp]
theorem extendedHom_rat_eq_one (L : Type*) [Field L] [NumberField L] [Algebra ℚ L] :
    extendedHom ℚ L = 1 := by
  ext c; rw [Subsingleton.elim c 1, map_one, MonoidHom.one_apply]

/-- Over any number field `K` with a nontrivial narrow class group, `extendedHom K K ≠ 1`. -/
theorem extendedHom_self_ne_one (K : Type*) [Field K] [NumberField K]
    [Nontrivial (NarrowClassGroup K)] :
    extendedHom K K ≠ 1 := by
  intro h
  obtain ⟨c, hc⟩ := exists_ne (1 : NarrowClassGroup K)
  have hc1 := DFunLike.congr_fun h c
  rw [extendedHom_self, MonoidHom.id_apply, MonoidHom.one_apply] at hc1
  exact hc hc1

/-- Domain-authentic `[Nontrivial]` witness for `NarrowClassGroup` and `extendedHom`: over
`ℚ(√-5)` (`candidateGenusFieldBase hd` for `hd : Squarefree (-5 : ℤ)`), `Cl⁺` is nontrivial and
`extendedHom` is non-constant (`≠ 1`). -/
theorem nontrivial_narrowClassGroup_candidateGenusFieldBase_neg_five (hd : Squarefree (-5 : ℤ)) :
    Nontrivial (NarrowClassGroup (TauCeti.Multiquadratic.candidateGenusFieldBase hd)) ∧
      extendedHom (TauCeti.Multiquadratic.candidateGenusFieldBase hd)
        (TauCeti.Multiquadratic.candidateGenusFieldBase hd) ≠ 1 := by
  set K := TauCeti.Multiquadratic.candidateGenusFieldBase hd
  let _ : IsTotallyComplex K :=
    TauCeti.Multiquadratic.isTotallyComplex_candidateGenusFieldBase hd (by omega)
  have h2 : NumberField.classNumber K = 2 :=
    NumberField.classNumber_candidateGenusFieldBase_neg_five hd
  rw [NumberField.classNumber, ← Nat.card_eq_fintype_card] at h2
  let _ : Nontrivial (ClassGroup (𝓞 K)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [h2]; decide)
  let _ : Nontrivial (NarrowClassGroup K) := (toClassGroupEquiv (K := K)).toEquiv.nontrivial
  exact ⟨inferInstance, extendedHom_self_ne_one K⟩

end NarrowWitnesses

end NumberField.NarrowClassGroup

/-! ### Idelic compatibility for narrow ideal-class extension -/

namespace TauCeti.GlobalNumberFields

section NarrowExtension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Extending an idele congruent to `1` modulo `narrowModulus K` along `K → L` yields an idele
congruent to `1` modulo `narrowModulus L` (strictly positive at every real place of `L`). -/
theorem ideleExtension_mem_ideleCongrOneSubgroup_narrowModulus
    {x : IdeleGroup (𝓞 K) K} (hx : x ∈ ideleCongrOneSubgroup (narrowModulus K)) :
    ideleExtension K L x ∈ ideleCongrOneSubgroup (narrowModulus L) := by
  obtain ⟨_, hx_inf⟩ := mem_ideleCongrOneSubgroup_iff.mp hx
  refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v hv ↦ ?_, fun w _ ↦ ?_⟩
  · exact (v.prime.not_dvd_one
      (by simpa [narrowModulus_finitePart, ← Ideal.one_eq_top] using hv)).elim
  · let v := w.val.comap (algebraMap K L)
    have hv_real : v.IsReal := w.property.comap (algebraMap K L)
    have hpos := hx_inf ⟨v, hv_real⟩ (mem_narrowModulus_infinitePart _)
    rw [ideleInfiniteCoord_ideleExtension, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
    have hcomm : (InfinitePlace.Completion.extensionEmbeddingOfIsReal w.property).comp
        (AbsoluteValue.Completion.map v.val w.val.val) =
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hv_real := by
      let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val.val
      have := InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal w.val hv_real
      refine RingHom.ext fun z ↦ Complex.ofReal_injective ?_
      rw [RingHom.comp_apply, InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply,
        InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply,
        ← AbsoluteValue.Completion.algebraMap_apply_of_liesOver v.val w.val.val z,
        InfinitePlace.Completion.liesOver_extensionEmbedding_apply]
    have hval := RingHom.congr_fun hcomm (v.ideleInfiniteCoord x : v.Completion)
    rw [RingHom.comp_apply] at hval; rwa [hval]

/-- **Extension of idele classes induces narrow ideal-class extension**: the narrow ray-class
quotients intertwine `ideleClassExtension K L` with `NarrowClassGroup.extendedHom K L`. -/
@[simp, grind =]
theorem narrowEquivNarrowClassGroup_rayClassQuotient_ideleClassExtension
    (c : IdeleClassGroup (𝓞 K) K) :
    narrowEquivNarrowClassGroup (rayClassQuotient (narrowModulus L) (ideleClassExtension K L c)) =
      NarrowClassGroup.extendedHom K L
        (narrowEquivNarrowClassGroup (rayClassQuotient (narrowModulus K) c)) := by
  induction c using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨α, hα⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup (narrowModulus K) x
    have hxeq : (x : IdeleClassGroup (𝓞 K) K) =
        (IdeleGroup.unitEmbedding (𝓞 K) K α * x : IdeleGroup (𝓞 K) K) := by
      rw [mul_comm, QuotientGroup.mk_mul_of_mem x (MonoidHom.mem_range.mpr ⟨α, rfl⟩)]
    rw [hxeq, ideleClassExtension_mk, rayClassQuotient_mk_of_mem hα,
      rayClassQuotient_mk_of_mem (ideleExtension_mem_ideleCongrOneSubgroup_narrowModulus hα),
      narrowEquivNarrowClassGroup_rayClassMk, narrowEquivNarrowClassGroup_rayClassMk,
      NarrowClassGroup.extendedHom_mk]
    dsimp only; rw [toFiniteIdele_ideleExtension]
    exact congrArg NarrowClassGroup.mk
      (FiniteAdeleRing.toFractionalIdeal_unitsMap_finiteAdeleExtension (K := K) (L := L) _)

/-- **Idelic criterion for narrow capitulation**: `NarrowClassGroup.extendedHom K L = 1` if and
only if every extended idele class of `K` lies in `raySubgroup (narrowModulus L)`. -/
theorem narrowExtendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup :
    NarrowClassGroup.extendedHom K L = 1 ↔
      ∀ c : IdeleClassGroup (𝓞 K) K,
        ideleClassExtension K L c ∈ raySubgroup (narrowModulus L) := by
  have hmem (c : IdeleClassGroup (𝓞 K) K) :
      ideleClassExtension K L c ∈ raySubgroup (narrowModulus L) ↔
        NarrowClassGroup.extendedHom K L
          (narrowEquivNarrowClassGroup (rayClassQuotient (narrowModulus K) c)) = 1 := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker,
      ← (narrowEquivNarrowClassGroup (K := L)).map_eq_one_iff,
      narrowEquivNarrowClassGroup_rayClassQuotient_ideleClassExtension]
  simp_rw [hmem]; refine ⟨fun h c ↦ by simp [h], fun h ↦ ?_⟩
  ext a; obtain ⟨c, rfl⟩ := (narrowEquivNarrowClassGroup (K := K)).surjective.comp
    (rayClassQuotient_surjective (narrowModulus K)) a
  exact h c

end NarrowExtension

end TauCeti.GlobalNumberFields
