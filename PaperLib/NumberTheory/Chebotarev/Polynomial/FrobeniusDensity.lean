module

public import PaperLib.NumberTheory.Chebotarev.Polynomial.Defs
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity

import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.NumberField.Frobenius.CycleType

/-!
# Frobenius's Polynomial Density Theorem

For a monic integral polynomial $f \in \mathbb{Z}[X]$ with nonzero discriminant
$\mathrm{disc}(f) \neq 0$, Dedekind's cycle-type theorem identifies the modular factor-degree
multiset of $f \bmod p$ at every prime unramified in the splitting field of $f_{\mathbb{Q}}$ and
not dividing $\mathrm{disc}(f)$ with the full cycle type of arithmetic Frobenius acting on the
roots of $f_{\mathbb{Q}}$. Combining this with the natural-density and Dirichlet-density Chebotarev
theorems yields Frobenius's polynomial density theorem together with its modular complete-splitting,
modular irreducibility, and modular root-density corollaries.

## Main declarations

- `Polynomial.hasNaturalDensity_factorDegreesPrimeSet_of_splits`,
  `Polynomial.hasNaturalDensity_factorDegreesPrimeSet`,
  `Polynomial.hasDirichletDensity_factorDegreesPrimeSet`,
  `Polynomial.dirichletDensity_factorDegreesPrimeSet`,
  `Polynomial.hasNaturalDensity_factorDegreesPrimeSet_splittingField`,
  `Polynomial.hasDirichletDensity_factorDegreesPrimeSet_splittingField`: Frobenius's polynomial
  density theorem in general splitting-extension, complex-root, and splitting-field-root forms.
- `Polynomial.hasNaturalDensity_factorDegreesPrimeSet_replicate_one`,
  `Polynomial.hasDirichletDensity_factorDegreesPrimeSet_replicate_one`: natural and Dirichlet
  density $1 / |G_f|$ of primes modulo which $f$ splits completely into linear factors.
- `Polynomial.hasNaturalDensity_setOf_irreducible_map_zmod`,
  `Polynomial.hasDirichletDensity_setOf_irreducible_map_zmod`,
  `Polynomial.hasNaturalDensity_setOf_irreducible_map_zmod_splittingField`,
  `Polynomial.hasDirichletDensity_setOf_irreducible_map_zmod_splittingField`,
  `Polynomial.hasNaturalDensity_setOf_irreducible_map_zmod_isCycle`,
  `Polynomial.hasDirichletDensity_setOf_irreducible_map_zmod_isCycle`: natural and Dirichlet
  density of primes modulo which $f$ remains irreducible (proportion of $d$-cycles).
- `Polynomial.hasNaturalDensity_modRootPrimeSet_of_splits`,
  `Polynomial.hasNaturalDensity_modRootPrimeSet`,
  `Polynomial.hasDirichletDensity_modRootPrimeSet`,
  `Polynomial.dirichletDensity_modRootPrimeSet`,
  `Polynomial.hasNaturalDensity_modRootPrimeSet_splittingField`,
  `Polynomial.hasDirichletDensity_modRootPrimeSet_splittingField`: natural and Dirichlet density
  of `f.modRootPrimeSet` as the proportion of Galois elements fixing at least one root.

## References

* Andrzej Kukla, Piotr Miska, *On practical sets and $A$-practical numbers*, arXiv:2405.18225
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped NumberField symmDiff
open IsDedekindDomain (HeightOneSpectrum)

namespace Polynomial

/-! ### Frobenius's polynomial density theorem -/

section FrobeniusDensity

attribute [local instance] Gal.splits_ℚ_ℂ

private theorem one_mem_fullCycleType_iff_exists_apply_eq {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : 1 ∈ π.fullCycleType ↔ ∃ x : α, π x = x := by
  rw [← Multiset.count_pos, Equiv.Perm.count_one_fullCycleType_eq_card_filter,
    Finset.card_pos, Finset.filter_nonempty_iff]
  simp

private theorem galActionHom_eq_permCongr_toPermHom {F : Type*} [Field F] (p : F[X])
    (E : Type*) [Field E] [Algebra F E] [Fact ((p.map (algebraMap F E)).Splits)] (σ : p.Gal) :
    Gal.galActionHom p E σ = (Gal.rootsEquivRootsAux p E).permCongr
      (MulAction.toPermHom p.Gal (p.rootSet p.SplittingField) σ) := by ext; rfl

private theorem separable_map_rat_of_discr_ne_zero {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0) :
    (f.map (Int.castRingHom ℚ)).Separable := by
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from Subsingleton.elim _ _]
  exact (hf.discr_ne_zero_iff_separable_map ℚ).mp hdisc

private theorem card_rootSet_map_rat_eq_natDegree {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0)
    (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] :
    Fintype.card ((f.map (Int.castRingHom ℚ)).rootSet E) = f.natDegree := by
  rw [card_rootSet_eq_natDegree (separable_map_rat_of_discr_ne_zero hf hdisc) Fact.out,
    hf.natDegree_map]

private theorem sum_card_carrier_eq_natCard_subtype {G : Type*} [Group G] [Finite G]
    (𝒞 : Finset (ConjClasses G)) (Q : G → Prop)
    (h𝒞 : ∀ g : G, ConjClasses.mk g ∈ 𝒞 ↔ Q g) :
    (∑ C ∈ 𝒞, Nat.card C.carrier) = Nat.card {g : G // Q g} := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hterm : ∀ C : ConjClasses G,
      Nat.card C.carrier = (Finset.univ.filter fun g : G ↦ ConjClasses.mk g = C).card := fun C ↦ by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    exact ConjClasses.card_carrier_mk_eq_card_filter g
  simp_rw [hterm]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h𝒞]

private theorem hasNaturalDensity_of_factorDegrees_pred {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (E : Type*) [Field E] [DecidableEq E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    {S : Set (HeightOneSpectrum (𝓞 ℚ))} (Q_deg : Multiset ℕ → Prop)
    (hS : ∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
      𝔭 ∈ S ↔ Q_deg (f.factorDegrees (Ideal.absNorm 𝔭.asIdeal))) :
    NumberField.Set.HasNaturalDensity S
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          Q_deg (Gal.galActionHom (f.map (Int.castRingHom ℚ)) E σ).fullCycleType} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  classical
  set g := f.map (Int.castRingHom ℚ)
  set M := g.SplittingField
  have : IsGalois ℚ M :=
    IsGalois.of_separable_splitting_field (separable_map_rat_of_discr_ne_zero hf hdisc)
  have : Fact ((g.map (algebraMap ℚ M)).Splits) := ⟨SplittingField.splits g⟩
  let φ : (M ≃ₐ[ℚ] M) →* Equiv.Perm (g.rootSet E) :=
    (Gal.galActionHom g E).comp (Gal.restrict g M)
  have hded : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)), ¬ (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.discr →
      ∀ σ : M ≃ₐ[ℚ] M, 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ M (ConjClasses.mk σ) →
        (φ σ).fullCycleType = f.factorDegrees (Ideal.absNorm 𝔭.asIdeal) := by
    intro 𝔭 hndvd σ h𝔭
    have hsq : Squarefree (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)))) :=
      ((hf.separable_map_zmod_iff_not_dvd_discr _).mpr hndvd).squarefree
    obtain ⟨P, hP⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭
    have : P.val.IsPrime := P.property.1
    have : P.val.LiesOver 𝔭.asIdeal := P.property.2
    have : P.val.LiesOver (Ideal.span {((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℤ)}) :=
      Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 P.val
    have hP_int : _root_.IsArithFrobAt ℤ σ P.val :=
      (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ P.val).mp hP
    dsimp only [φ, MonoidHom.comp_apply]
    rw [Gal.galActionHom_eq_permCongr g M E, Equiv.Perm.fullCycleType_permCongr]
    exact TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees hf hsq P.val
      hP_int
  let 𝒞 : Finset (ConjClasses (M ≃ₐ[ℚ] M)) :=
    Finset.univ.filter fun C ↦ ∃ σ ∈ C.carrier, Q_deg (φ σ).fullCycleType
  let S_disc : Set (HeightOneSpectrum (𝓞 ℚ)) := {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.discr}
  have hS_disc_fin : S_disc.Finite := by
    refine Set.Finite.of_finite_image ((f.discr.natAbs.divisors.finite_toSet).subset ?_)
      (fun 𝔭₁ _ 𝔭₂ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
    rintro _ ⟨𝔭, h𝔭, rfl⟩
    have hdvd : (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.discr := h𝔭
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hdvd
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr
      ⟨Int.ofNat_dvd_left.mp hdvd, Int.natAbs_ne_zero.mpr hdisc⟩)
  have hS_bad_fin : ((NumberField.Chebotarev.ramifiedPrimes ℚ M :
      Set (HeightOneSpectrum (𝓞 ℚ))) ∪ S_disc).Finite :=
    (NumberField.Chebotarev.ramifiedPrimes ℚ M).finite_toSet.union hS_disc_fin
  have hQ_conj : ∀ σ₁ σ₂ : M ≃ₐ[ℚ] M, IsConj σ₁ σ₂ →
      (Q_deg (φ σ₁).fullCycleType ↔ Q_deg (φ σ₂).fullCycleType) := fun _ _ hconj ↦ by
    rw [Equiv.Perm.fullCycleType_eq_of_isConj (φ.map_isConj hconj)]
  have hsymm : (S ∆ (⋃ C ∈ 𝒞, NumberField.Chebotarev.frobeniusPrimeSet ℚ M C)).Finite := by
    refine hS_bad_fin.subset fun 𝔭 h𝔭 ↦ ?_
    by_contra hnotbad
    rw [Set.mem_union, Finset.mem_coe, not_or] at hnotbad
    obtain ⟨hur, hndvd⟩ := hnotbad
    obtain ⟨C, hC, hCuniq⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hur
    obtain ⟨σ₀, rfl⟩ := ConjClasses.exists_rep C
    have hmem_union : (𝔭 ∈ ⋃ D ∈ 𝒞, NumberField.Chebotarev.frobeniusPrimeSet ℚ M D) ↔
        Q_deg (φ σ₀).fullCycleType := by
      simp only [Set.mem_iUnion, 𝒞, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨D, ⟨σ, hσD, hQσ⟩, hD⟩ ↦ ?_,
        fun hQ₀ ↦ ⟨ConjClasses.mk σ₀, ⟨σ₀, ConjClasses.mem_carrier_mk, hQ₀⟩, hC⟩⟩
      have hD_eq : D = ConjClasses.mk σ₀ := hCuniq D hD
      subst hD_eq
      exact (hQ_conj σ σ₀
        (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hσD))).mp hQσ
    have hmem_S : 𝔭 ∈ S ↔ Q_deg (φ σ₀).fullCycleType := by rw [hS 𝔭, ← hded 𝔭 hndvd σ₀ hC]
    rw [Set.mem_symmDiff] at h𝔭
    tauto
  have hdens := (NumberField.Set.hasNaturalDensity_biUnion_finset (s := 𝒞)
    (fun C _ ↦ NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet ℚ M C)
    (fun _ _ _ _ hne ↦ NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne)).of_finite_symmDiff
    hsymm
  let e : (M ≃ₐ[ℚ] M) ≃ g.Gal := Equiv.ofBijective (Gal.restrict g M)
    ⟨Finite.injective_iff_surjective.mpr (Gal.restrict_surjective g M),
      Gal.restrict_surjective g M⟩
  have hcard_sub : Nat.card {σ : M ≃ₐ[ℚ] M // Q_deg (φ σ).fullCycleType} =
      Nat.card {σ : g.Gal // Q_deg (Gal.galActionHom g E σ).fullCycleType} :=
    Nat.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)
  have hsum : (∑ C ∈ 𝒞, (Nat.card C.carrier : ℝ) / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) =
      (Nat.card {σ : g.Gal // Q_deg (Gal.galActionHom g E σ).fullCycleType} : ℝ) /
        (Nat.card g.Gal : ℝ) := by
    rw [← Finset.sum_div, ← Nat.cast_sum,
      sum_card_carrier_eq_natCard_subtype 𝒞 (fun σ ↦ Q_deg (φ σ).fullCycleType) (fun σ ↦ by
        simp only [𝒞, Finset.mem_filter, Finset.mem_univ, true_and,
          ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        exact ⟨fun ⟨x, hx, hQ⟩ ↦ (hQ_conj x σ hx).mp hQ,
          fun hQ ↦ ⟨σ, IsConj.refl σ, hQ⟩⟩),
      Nat.card_congr e, hcard_sub]
  rwa [hsum] at hdens

/-- **Frobenius's polynomial density theorem (natural density, general splitting extension).**
For monic `f : ℤ[X]` with `f.discr ≠ 0`, an extension `E / ℚ` in which `f` splits, and any
`μ : Multiset ℕ`, `f.factorDegreesPrimeSet μ` has natural density equal to the proportion of
elements of `(f.map (Int.castRingHom ℚ)).Gal` acting on `(f.map (Int.castRingHom ℚ)).rootSet E`
with full cycle type `μ`. -/
theorem hasNaturalDensity_factorDegreesPrimeSet_of_splits {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (E : Type*) [Field E] [DecidableEq E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] (μ : Multiset ℕ) :
    NumberField.Set.HasNaturalDensity (f.factorDegreesPrimeSet μ)
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) E σ).fullCycleType = μ} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  hasNaturalDensity_of_factorDegrees_pred hf hdisc E (· = μ) fun _ ↦ mem_factorDegreesPrimeSet_iff

/-- **Frobenius's polynomial density theorem (natural density, complex roots).** -/
theorem hasNaturalDensity_factorDegreesPrimeSet {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0)
    (μ : Multiset ℕ) :
    NumberField.Set.HasNaturalDensity (f.factorDegreesPrimeSet μ)
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = μ} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  hasNaturalDensity_factorDegreesPrimeSet_of_splits hf hdisc ℂ μ

/-- **Frobenius's polynomial density theorem (Dirichlet density, complex roots).** -/
theorem hasDirichletDensity_factorDegreesPrimeSet {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0)
    (μ : Multiset ℕ) :
    NumberField.Set.HasDirichletDensity (f.factorDegreesPrimeSet μ)
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = μ} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_factorDegreesPrimeSet hf hdisc μ)

/-- Evaluation of `NumberField.Set.dirichletDensity (f.factorDegreesPrimeSet μ)` on complex
roots. -/
theorem dirichletDensity_factorDegreesPrimeSet {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0)
    (μ : Multiset ℕ) :
    NumberField.Set.dirichletDensity (f.factorDegreesPrimeSet μ) =
      (Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = μ} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) :=
  (hasDirichletDensity_factorDegreesPrimeSet hf hdisc μ).dirichletDensity_eq

/-- **Frobenius's polynomial density theorem (natural density, splitting-field roots).** -/
theorem hasNaturalDensity_factorDegreesPrimeSet_splittingField {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) [DecidableEq (f.map (Int.castRingHom ℚ)).SplittingField]
    (μ : Multiset ℕ) :
    NumberField.Set.HasNaturalDensity (f.factorDegreesPrimeSet μ)
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (MulAction.toPermHom _ ((f.map (Int.castRingHom ℚ)).rootSet
            (f.map (Int.castRingHom ℚ)).SplittingField) σ).fullCycleType = μ} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  have h := hasNaturalDensity_factorDegreesPrimeSet hf hdisc μ
  have hcard : Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = μ} =
      Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
        (MulAction.toPermHom _ ((f.map (Int.castRingHom ℚ)).rootSet
          (f.map (Int.castRingHom ℚ)).SplittingField) σ).fullCycleType = μ} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [galActionHom_eq_permCongr_toPermHom, Equiv.Perm.fullCycleType_permCongr]
  rwa [hcard] at h

/-- **Frobenius's polynomial density theorem (Dirichlet density, splitting-field roots).** -/
theorem hasDirichletDensity_factorDegreesPrimeSet_splittingField {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) [DecidableEq (f.map (Int.castRingHom ℚ)).SplittingField]
    (μ : Multiset ℕ) :
    NumberField.Set.HasDirichletDensity (f.factorDegreesPrimeSet μ)
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (MulAction.toPermHom _ ((f.map (Int.castRingHom ℚ)).rootSet
            (f.map (Int.castRingHom ℚ)).SplittingField) σ).fullCycleType = μ} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_factorDegreesPrimeSet_splittingField hf hdisc μ)

/-- **Modular complete-splitting density (natural density).** For monic `f : ℤ[X]` with
`f.discr ≠ 0`, the primes modulo which `f` splits into `f.natDegree` linear factors have natural
density `1 / |(f.map (Int.castRingHom ℚ)).Gal|`. -/
theorem hasNaturalDensity_factorDegreesPrimeSet_replicate_one {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) :
    NumberField.Set.HasNaturalDensity (f.factorDegreesPrimeSet (Multiset.replicate f.natDegree 1))
      (1 / (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  classical
  have h := hasNaturalDensity_factorDegreesPrimeSet hf hdisc (Multiset.replicate f.natDegree 1)
  have hiff : ∀ σ : (f.map (Int.castRingHom ℚ)).Gal,
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType =
        Multiset.replicate f.natDegree 1 ↔ σ = 1 := fun σ ↦ by
    rw [← card_rootSet_map_rat_eq_natDegree hf hdisc ℂ, Equiv.Perm.fullCycleType_def,
      Equiv.Perm.parts_partition_eq_replicate_one_iff,
      map_eq_one_iff _ (Gal.galActionHom_injective (f.map (Int.castRingHom ℚ)) ℂ)]
  have : Unique {σ : (f.map (Int.castRingHom ℚ)).Gal //
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType =
        Multiset.replicate f.natDegree 1} :=
    ⟨⟨1, (hiff 1).mpr rfl⟩, fun ⟨σ, hσ⟩ ↦ Subtype.ext ((hiff σ).mp hσ)⟩
  simpa only [Nat.card_unique, Nat.cast_one] using h

/-- **Modular complete-splitting density (Dirichlet density).** -/
theorem hasDirichletDensity_factorDegreesPrimeSet_replicate_one {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) :
    NumberField.Set.HasDirichletDensity
      (f.factorDegreesPrimeSet (Multiset.replicate f.natDegree 1))
      (1 / (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_factorDegreesPrimeSet_replicate_one hf hdisc)

private theorem fullCycleType_eq_singleton_card_iff_exists_forall_sameCycle {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] (π : Equiv.Perm α) :
    π.fullCycleType = {Fintype.card α} ↔ ∃ x : α, ∀ y : α, π.SameCycle x y := by
  simp [Equiv.Perm.fullCycleType_eq_singleton_iff]

private theorem fullCycleType_eq_singleton_card_iff_isCycle {α : Type*} [Fintype α]
    [DecidableEq α] (hcard : 2 ≤ Fintype.card α) (π : Equiv.Perm α) :
    π.fullCycleType = {Fintype.card α} ↔ π.IsCycle ∧ π.supportFinset.card = Fintype.card α := by
  refine ⟨fun h ↦ ?_, fun ⟨hcyc, hsup⟩ ↦ ?_⟩
  · have hfilt := congrArg (Multiset.filter (fun n ↦ 2 ≤ n)) h
    rwa [Equiv.Perm.filter_fullCycleType_eq_cycleType, Multiset.filter_singleton,
      ite_eq_left_iff.mpr fun hc ↦ (hc hcard).elim, Equiv.Perm.cycleType_eq_singleton_iff]
      at hfilt
  · rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition_of_isCycle hcyc, hsup,
      Nat.sub_self, Multiset.replicate_zero, Multiset.cons_zero]

/-- **Modular irreducibility density (natural density, complex roots).** For monic `f : ℤ[X]` of
positive degree with `f.discr ≠ 0`, the primes `𝔭` modulo which `f` remains irreducible have
natural density equal to the proportion of `f.natDegree`-cycles in `(f.map (Int.castRingHom ℚ)).Gal`
acting on the complex roots of `f`. -/
theorem hasNaturalDensity_setOf_irreducible_map_zmod {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hdeg : 0 < f.natDegree) :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Irreducible (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α, ∀ β, (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).SameCycle α β} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  rw [setOf_irreducible_map_zmod_eq_factorDegreesPrimeSet hf]
  classical
  have h := hasNaturalDensity_factorDegreesPrimeSet hf hdisc {f.natDegree}
  have hcard_roots := card_rootSet_map_rat_eq_natDegree hf hdisc ℂ
  have : Nonempty ((f.map (Int.castRingHom ℚ)).rootSet ℂ) :=
    Fintype.card_pos_iff.mp (hcard_roots ▸ hdeg)
  have hcongr : Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = {f.natDegree}} =
      Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
        ∃ α, ∀ β, (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).SameCycle α β} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [← hcard_roots, fullCycleType_eq_singleton_card_iff_exists_forall_sameCycle]
  rwa [hcongr] at h

/-- **Modular irreducibility density (Dirichlet density, complex roots).** -/
theorem hasDirichletDensity_setOf_irreducible_map_zmod {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hdeg : 0 < f.natDegree) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Irreducible (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α, ∀ β, (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).SameCycle α β} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_setOf_irreducible_map_zmod hf hdisc hdeg)

/-- **Modular irreducibility density (natural density, splitting-field roots).** -/
theorem hasNaturalDensity_setOf_irreducible_map_zmod_splittingField {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hdeg : 0 < f.natDegree) :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Irreducible (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α, ∀ β, (MulAction.toPermHom _ ((f.map (Int.castRingHom ℚ)).rootSet
            (f.map (Int.castRingHom ℚ)).SplittingField) σ).SameCycle α β} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  rw [setOf_irreducible_map_zmod_eq_factorDegreesPrimeSet hf]
  classical
  have h := hasNaturalDensity_factorDegreesPrimeSet_splittingField hf hdisc {f.natDegree}
  have hcard_roots : Fintype.card ((f.map (Int.castRingHom ℚ)).rootSet
      (f.map (Int.castRingHom ℚ)).SplittingField) = f.natDegree := by
    rw [Fintype.card_congr (Gal.rootsEquivRootsAux (f.map (Int.castRingHom ℚ)) ℂ),
      card_rootSet_map_rat_eq_natDegree hf hdisc ℂ]
  have : Nonempty ((f.map (Int.castRingHom ℚ)).rootSet
      (f.map (Int.castRingHom ℚ)).SplittingField) := Fintype.card_pos_iff.mp (hcard_roots ▸ hdeg)
  have hcongr : Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
      (MulAction.toPermHom _ ((f.map (Int.castRingHom ℚ)).rootSet
        (f.map (Int.castRingHom ℚ)).SplittingField) σ).fullCycleType = {f.natDegree}} =
      Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
        ∃ α, ∀ β, (MulAction.toPermHom _ ((f.map (Int.castRingHom ℚ)).rootSet
          (f.map (Int.castRingHom ℚ)).SplittingField) σ).SameCycle α β} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [← hcard_roots, fullCycleType_eq_singleton_card_iff_exists_forall_sameCycle]
  rwa [hcongr] at h

/-- **Modular irreducibility density (Dirichlet density, splitting-field roots).** -/
theorem hasDirichletDensity_setOf_irreducible_map_zmod_splittingField {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hdeg : 0 < f.natDegree) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Irreducible (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α, ∀ β, (MulAction.toPermHom _ ((f.map (Int.castRingHom ℚ)).rootSet
            (f.map (Int.castRingHom ℚ)).SplittingField) σ).SameCycle α β} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_setOf_irreducible_map_zmod_splittingField hf hdisc hdeg)

/-- **Modular irreducibility density via `Equiv.Perm.IsCycle` for `2 ≤ f.natDegree`.** -/
theorem hasNaturalDensity_setOf_irreducible_map_zmod_isCycle {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hdeg : 2 ≤ f.natDegree) :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Irreducible (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).IsCycle ∧
            (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).supportFinset.card =
              f.natDegree} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  rw [setOf_irreducible_map_zmod_eq_factorDegreesPrimeSet hf]
  classical
  have h := hasNaturalDensity_factorDegreesPrimeSet hf hdisc {f.natDegree}
  have hcard_roots := card_rootSet_map_rat_eq_natDegree hf hdisc ℂ
  have hcongr : Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = {f.natDegree}} =
      Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
        (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).IsCycle ∧
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).supportFinset.card = f.natDegree} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [← hcard_roots, fullCycleType_eq_singleton_card_iff_isCycle (hcard_roots ▸ hdeg)]
  rwa [hcongr] at h

/-- **Modular irreducibility Dirichlet density via `Equiv.Perm.IsCycle` for `2 ≤ f.natDegree`.** -/
theorem hasDirichletDensity_setOf_irreducible_map_zmod_isCycle {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hdeg : 2 ≤ f.natDegree) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Irreducible (f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).IsCycle ∧
            (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).supportFinset.card =
              f.natDegree} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_setOf_irreducible_map_zmod_isCycle hf hdisc hdeg)

/-- **Modular root density (natural density, general splitting extension).**
For monic `f : ℤ[X]` with `f.discr ≠ 0` and any field extension `E / ℚ` in which `f` splits,
`f.modRootPrimeSet` has natural density equal to the proportion of elements of
`(f.map (Int.castRingHom ℚ)).Gal` fixing at least one root of `f` in `E`. -/
theorem hasNaturalDensity_modRootPrimeSet_of_splits {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] :
    NumberField.Set.HasNaturalDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet E,
            Gal.galActionHom (f.map (Int.castRingHom ℚ)) E σ α = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  classical
  have h := hasNaturalDensity_of_factorDegrees_pred hf hdisc E (1 ∈ ·)
    fun _ ↦ mem_modRootPrimeSet_iff_one_mem_factorDegrees hf
  have hcard : Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
      1 ∈ (Gal.galActionHom (f.map (Int.castRingHom ℚ)) E σ).fullCycleType} =
      Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
        ∃ α : (f.map (Int.castRingHom ℚ)).rootSet E,
          Gal.galActionHom (f.map (Int.castRingHom ℚ)) E σ α = α} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ one_mem_fullCycleType_iff_exists_apply_eq _)
  rwa [hcard] at h

/-- **Modular root density (natural density, complex roots).** -/
theorem hasNaturalDensity_modRootPrimeSet {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0) :
    NumberField.Set.HasNaturalDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
            Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ α = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  hasNaturalDensity_modRootPrimeSet_of_splits hf hdisc ℂ

/-- **Modular root density (Dirichlet density, complex roots).** -/
theorem hasDirichletDensity_modRootPrimeSet {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0) :
    NumberField.Set.HasDirichletDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
            Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ α = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_modRootPrimeSet hf hdisc)

/-- Evaluation of `NumberField.Set.dirichletDensity f.modRootPrimeSet` on complex roots. -/
theorem dirichletDensity_modRootPrimeSet {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0) :
    NumberField.Set.dirichletDensity f.modRootPrimeSet =
      (Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
            Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ α = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) :=
  (hasDirichletDensity_modRootPrimeSet hf hdisc).dirichletDensity_eq

/-- **Modular root density (natural density, splitting-field roots).** -/
theorem hasNaturalDensity_modRootPrimeSet_splittingField {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) :
    NumberField.Set.HasNaturalDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet
            (f.map (Int.castRingHom ℚ)).SplittingField, σ (α : _) = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  classical
  have h := hasNaturalDensity_modRootPrimeSet hf hdisc
  set g := f.map (Int.castRingHom ℚ)
  have hcard : Nat.card {σ : g.Gal // ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ σ α = α} =
      Nat.card {σ : g.Gal // ∃ α : g.rootSet g.SplittingField, σ (α : _) = α} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [← one_mem_fullCycleType_iff_exists_apply_eq, galActionHom_eq_permCongr_toPermHom,
      Equiv.Perm.fullCycleType_permCongr, one_mem_fullCycleType_iff_exists_apply_eq]
    exact exists_congr fun _ ↦ by
      simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Subtype.ext_iff, Gal.coe_smul]
  rwa [hcard] at h

/-- **Modular root density (Dirichlet density, splitting-field roots).** -/
theorem hasDirichletDensity_modRootPrimeSet_splittingField {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) :
    NumberField.Set.HasDirichletDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet
            (f.map (Int.castRingHom ℚ)).SplittingField, σ (α : _) = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_modRootPrimeSet_splittingField hf hdisc)

end FrobeniusDensity

end Polynomial
