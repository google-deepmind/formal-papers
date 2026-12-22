module

public import PaperLib.NumberTheory.Chebotarev.Bauer.ConjugateUnion
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.ResidueDegree

import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely

/-!
# Splitting Prime Sets and the Kronecker–Jordan Degree-One Density Sandwich

This module defines `NumberField.Chebotarev.splitCompletelyPrimeSet` and
`NumberField.Chebotarev.degreeOnePrimeSet` for extensions of number fields, establishes their
tower, Galois, and `K`-algebra equivalence transport properties, and proves the Kronecker–Jordan
degree-one density sandwich together with normality rigidity at the lower density bound and
triviality rigidity at density `1`.

## Main declarations

- `NumberField.Chebotarev.splitCompletelyPrimeSet`,
  `NumberField.Chebotarev.splitCompletelyPrimeSet_def`,
  `NumberField.Chebotarev.mem_splitCompletelyPrimeSet_iff`,
  `NumberField.Chebotarev.degreeOnePrimeSet`, `NumberField.Chebotarev.degreeOnePrimeSet_def`,
  `NumberField.Chebotarev.mem_degreeOnePrimeSet_iff`,
  `NumberField.Chebotarev.splitCompletelyPrimeSet_self`,
  `NumberField.Chebotarev.degreeOnePrimeSet_self`,
  `NumberField.Chebotarev.splitCompletelyPrimeSet_subset_degreeOnePrimeSet`,
  `NumberField.Chebotarev.splitCompletelyPrimeSet_anti_tower`,
  `NumberField.Chebotarev.degreeOnePrimeSet_anti_tower`,
  `NumberField.Chebotarev.splitCompletelyPrimeSet_eq_frobeniusPrimeSet_one`,
  `NumberField.Chebotarev.degreeOnePrimeSet_sdiff_ramifiedPrimes_eq`,
  `NumberField.Chebotarev.symmDiff_degreeOnePrimeSet_splitCompletelyPrimeSet_subset`,
  `NumberField.Chebotarev.finite_symmDiff_degreeOnePrimeSet_splitCompletelyPrimeSet`,
  `NumberField.Chebotarev.degreeOnePrimeSet_congr`,
  `NumberField.Chebotarev.degreeOnePrimeSet_map_algEquiv`: completely split and degree-one base
  prime sets, their tower and Galois comparison properties, and `K`-algebra isomorphism invariance.
- `NumberField.Chebotarev.hasNaturalDensity_degreeOnePrimeSet`,
  `NumberField.Chebotarev.hasDirichletDensity_degreeOnePrimeSet`,
  `NumberField.Chebotarev.inv_finrank_le_density_degreeOnePrimeSet`,
  `NumberField.Chebotarev.density_degreeOnePrimeSet_le_one_sub`,
  `NumberField.Chebotarev.density_degreeOnePrimeSet_eq_inv_finrank_tfae`,
  `NumberField.Chebotarev.hasDirichletDensity_degreeOnePrimeSet_inv_finrank_iff_normal`,
  `NumberField.Chebotarev.hasNaturalDensity_degreeOnePrimeSet_inv_finrank_iff_normal`,
  `NumberField.Chebotarev.density_degreeOnePrimeSet_eq_one_tfae`,
  `NumberField.Chebotarev.hasDirichletDensity_degreeOnePrimeSet_one_iff_eq_bot`,
  `NumberField.Chebotarev.hasNaturalDensity_degreeOnePrimeSet_one_iff_eq_bot`,
  `NumberField.Chebotarev.finite_compl_degreeOnePrimeSet_iff_eq_bot`,
  `NumberField.Chebotarev.hasNaturalDensity_compl_degreeOnePrimeSet_of_one_lt_finrank`,
  `NumberField.Chebotarev.hasDirichletDensity_compl_degreeOnePrimeSet_of_one_lt_finrank`,
  `NumberField.Chebotarev.infinite_compl_degreeOnePrimeSet_of_one_lt_finrank`: Kronecker–Jordan
  density sandwich and endpoint rigidity.

## References

* Christine McMeekin, *On the Asymptotics of a Prime Spin Relation*, arXiv:1807.00892 (2018)
  (source licensed under CC BY 4.0).
-/

public section

open _root_.Ideal IntermediateField IsDedekindDomain
open scoped NumberField symmDiff

namespace NumberField.Chebotarev

/-- The **completely split prime set** $\mathrm{Spl}(E / K)$ of a field extension $E / K$: the set
of height-one primes $\mathfrak{p}$ of $\mathcal{O}_K$ having $[E : K]$ distinct prime ideals of
$\mathcal{O}_E$ lying above them. -/
def splitCompletelyPrimeSet (K E : Type*) [Field K] [Field E] [Algebra K E] :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | (𝔭.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E}

/-- Explicit set-comprehension characterization of `splitCompletelyPrimeSet`. -/
theorem splitCompletelyPrimeSet_def (K E : Type*) [Field K] [Field E] [Algebra K E] :
    splitCompletelyPrimeSet K E =
      {𝔭 | (𝔭.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E} := by
  rw [splitCompletelyPrimeSet]

/-- Membership characterization of `splitCompletelyPrimeSet K E`. -/
@[simp, grind =]
theorem mem_splitCompletelyPrimeSet_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ splitCompletelyPrimeSet K E ↔
      (𝔭.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E :=
  Iff.rfl

/-- The **degree-one base prime set** (or **Bauer prime set**) $\mathrm{Spl}_1(E / K)$ of a field
extension $E / K$: the set of height-one primes $\mathfrak{p}$ of $\mathcal{O}_K$ admitting at
least one height-one prime $\mathfrak{P}$ of $\mathcal{O}_E$ above $\mathfrak{p}$ with relative
inertia degree $f(\mathfrak{P} / \mathfrak{p}) = 1$. -/
def degreeOnePrimeSet (K E : Type*) [Field K] [Field E] [Algebra K E] :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ 𝔓 : HeightOneSpectrum (𝓞 E),
    𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1}

/-- Explicit set-comprehension characterization of `degreeOnePrimeSet`. -/
theorem degreeOnePrimeSet_def (K E : Type*) [Field K] [Field E] [Algebra K E] :
    degreeOnePrimeSet K E = {𝔭 | ∃ 𝔓 : HeightOneSpectrum (𝓞 E),
      𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1} := by
  rw [degreeOnePrimeSet]

/-- Membership characterization of `degreeOnePrimeSet K E`. -/
@[simp, grind =]
theorem mem_degreeOnePrimeSet_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ degreeOnePrimeSet K E ↔ ∃ 𝔓 : HeightOneSpectrum (𝓞 E),
      𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 :=
  Iff.rfl

/-- For a finite Galois extension `L / K` of number fields, `splitCompletelyPrimeSet K L` coincides
with the identity Artin fiber `frobeniusPrimeSet K L 1`. -/
theorem splitCompletelyPrimeSet_eq_frobeniusPrimeSet_one (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    splitCompletelyPrimeSet K L = frobeniusPrimeSet K L 1 :=
  frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank.symm

/-- Every nonzero prime ideal of `𝓞 K` splits completely in the trivial extension `K / K`. -/
@[simp]
theorem splitCompletelyPrimeSet_self (K : Type*) [Field K] [NumberField K] :
    splitCompletelyPrimeSet K K = Set.univ := by
  rw [splitCompletelyPrimeSet_eq_frobeniusPrimeSet_one]
  exact TauCeti.NumberField.Chebotarev.frobeniusPrimeSet_self 1

/-- Every completely split prime ideal of `𝓞 K` in `E` admits a prime above it of inertia degree
`1`. -/
theorem splitCompletelyPrimeSet_subset_degreeOnePrimeSet (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] :
    splitCompletelyPrimeSet K E ⊆ degreeOnePrimeSet K E := by
  intro 𝔭 h𝔭
  rw [mem_splitCompletelyPrimeSet_iff, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E,
    Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
    at h𝔭
  obtain ⟨𝔓, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E) 𝔭
  exact ⟨𝔓, rfl, (h𝔭 𝔓.asIdeal ⟨𝔓.isPrime, ⟨HeightOneSpectrum.under_asIdeal _ 𝔓⟩⟩).2⟩

/-- Every nonzero prime ideal of `𝓞 K` belongs to `degreeOnePrimeSet K K`. -/
@[simp]
theorem degreeOnePrimeSet_self (K : Type*) [Field K] [NumberField K] :
    degreeOnePrimeSet K K = Set.univ :=
  Set.eq_univ_of_univ_subset
    (splitCompletelyPrimeSet_self K ▸ splitCompletelyPrimeSet_subset_degreeOnePrimeSet K K)

/-- Tower antitonicity of `degreeOnePrimeSet`: in any field tower `K ⊆ E₁ ⊆ E₂`,
`degreeOnePrimeSet K E₂ ⊆ degreeOnePrimeSet K E₁`. -/
theorem degreeOnePrimeSet_anti_tower (K E₁ E₂ : Type*) [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] [Algebra E₁ E₂] [IsScalarTower K E₁ E₂] :
    degreeOnePrimeSet K E₂ ⊆ degreeOnePrimeSet K E₁ := by
  rintro 𝔭 ⟨𝔓₂, rfl, hf₂⟩
  refine ⟨𝔓₂.under (𝓞 E₁), HeightOneSpectrum.under_under (𝓞 E₁) 𝔓₂, ?_⟩
  have hmul := _root_.Ideal.inertiaDeg_tower (R := 𝓞 K) (S := 𝓞 E₁)
    (𝔓₂.under (𝓞 E₁)).asIdeal 𝔓₂.asIdeal
  rw [hf₂] at hmul
  exact (mul_eq_one.mp hmul.symm).1

/-- Tower antitonicity of `splitCompletelyPrimeSet`: in a tower `K ⊆ E₁ ⊆ E₂` of number fields,
`splitCompletelyPrimeSet K E₂ ⊆ splitCompletelyPrimeSet K E₁`. -/
theorem splitCompletelyPrimeSet_anti_tower (K E₁ E₂ : Type*) [Field K] [NumberField K]
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    [Algebra K E₁] [Algebra K E₂] [Algebra E₁ E₂] [IsScalarTower K E₁ E₂] :
    splitCompletelyPrimeSet K E₂ ⊆ splitCompletelyPrimeSet K E₁ := by
  intro 𝔭 h𝔭
  rw [mem_splitCompletelyPrimeSet_iff, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E₂) E₂,
    Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
    at h𝔭
  rw [mem_splitCompletelyPrimeSet_iff, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E₁) E₁,
    Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
  intro P₁ ⟨hP₁prime, hP₁over⟩
  have _ : P₁.IsPrime := hP₁prime
  have _ : P₁.LiesOver 𝔭.asIdeal := hP₁over
  obtain ⟨⟨P₂, hP₂prime, hP₂over⟩⟩ := (inferInstance : Nonempty (P₁.primesOver (𝓞 E₂)))
  have _ : P₂.IsPrime := hP₂prime
  have _ : P₂.LiesOver P₁ := hP₂over
  obtain ⟨he₂, hf₂⟩ := h𝔭 P₂ ⟨hP₂prime, _root_.Ideal.LiesOver.trans P₂ P₁ 𝔭.asIdeal⟩
  have he := _root_.Ideal.ramificationIdx_tower (R := 𝓞 K) (S := 𝓞 E₁) P₁ P₂
  have hf := _root_.Ideal.inertiaDeg_tower (R := 𝓞 K) (S := 𝓞 E₁) P₁ P₂
  rw [he₂] at he
  rw [hf₂] at hf
  exact ⟨(mul_eq_one.mp he.symm).1, (mul_eq_one.mp hf.symm).1⟩

/-- For a finite Galois extension `L / K`, removing `ramifiedPrimes K L` from
`degreeOnePrimeSet K L` recovers `splitCompletelyPrimeSet K L` (`frobeniusPrimeSet K L 1`). -/
theorem degreeOnePrimeSet_sdiff_ramifiedPrimes_eq (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    degreeOnePrimeSet K L \ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) =
      splitCompletelyPrimeSet K L := by
  rw [splitCompletelyPrimeSet_eq_frobeniusPrimeSet_one]
  ext 𝔭
  simp only [Set.mem_sdiff, mem_degreeOnePrimeSet_iff, Finset.mem_coe, mem_ramifiedPrimes_iff,
    not_not]
  constructor
  · rintro ⟨⟨𝔓, rfl, hf⟩, hur⟩
    exact (mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one hur 𝔓.asIdeal).mpr hf
  · intro h𝔭
    refine ⟨?_, fun Q _ _ ↦ isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q⟩
    have hsp : 𝔭 ∈ splitCompletelyPrimeSet K L := by
      rwa [splitCompletelyPrimeSet_eq_frobeniusPrimeSet_one]
    exact splitCompletelyPrimeSet_subset_degreeOnePrimeSet K L hsp

/-- In a finite Galois extension `L / K`, `degreeOnePrimeSet K L ∆ splitCompletelyPrimeSet K L` is
contained in `ramifiedPrimes K L`. -/
theorem symmDiff_degreeOnePrimeSet_splitCompletelyPrimeSet_subset (K L : Type*) [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    degreeOnePrimeSet K L ∆ splitCompletelyPrimeSet K L ⊆
      (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) := by
  have hsub := splitCompletelyPrimeSet_subset_degreeOnePrimeSet K L
  have hsdiff := degreeOnePrimeSet_sdiff_ramifiedPrimes_eq K L
  intro 𝔭 h𝔭
  rcases Set.mem_symmDiff.mp h𝔭 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_contra hnr
    exact h2 (hsdiff ▸ ⟨h1, hnr⟩)
  · exact (h2 (hsub h1)).elim

/-- In a finite Galois extension `L / K`, `degreeOnePrimeSet K L` and `splitCompletelyPrimeSet K L`
have finite symmetric difference. -/
theorem finite_symmDiff_degreeOnePrimeSet_splitCompletelyPrimeSet (K L : Type*) [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (degreeOnePrimeSet K L ∆ splitCompletelyPrimeSet K L).Finite :=
  (ramifiedPrimes K L).finite_toSet.subset
    (symmDiff_degreeOnePrimeSet_splitCompletelyPrimeSet_subset K L)

/-! ### Transport along `K`-algebra equivalences -/

private theorem degreeOnePrimeSet_subset_of_algEquiv {K E₁ E₂ : Type*} [Field K] [NumberField K]
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) :
    degreeOnePrimeSet K E₂ ⊆ degreeOnePrimeSet K E₁ := by
  let φ : 𝓞 E₁ ≃ₐ[𝓞 K] 𝓞 E₂ := NumberField.RingOfIntegers.mapAlgEquiv e
  rintro 𝔭 ⟨𝔓₂, h𝔓₂, hf₂⟩
  subst h𝔓₂
  let 𝔓₁ : HeightOneSpectrum (𝓞 E₁) := 𝔓₂.comap φ.toRingEquiv.toRingHom φ.surjective
  have hunder : 𝔓₁.under (𝓞 K) = 𝔓₂.under (𝓞 K) := by
    ext x
    change φ (algebraMap (𝓞 K) (𝓞 E₁) x) ∈ 𝔓₂.asIdeal ↔
      algebraMap (𝓞 K) (𝓞 E₂) x ∈ 𝔓₂.asIdeal
    rw [φ.commutes]
  have _ : (𝔓₂.under (𝓞 K)).asIdeal.IsMaximal := (𝔓₂.under (𝓞 K)).isMaximal
  have _ : 𝔓₁.asIdeal.IsMaximal := 𝔓₁.isMaximal
  have _ : 𝔓₂.asIdeal.IsMaximal := 𝔓₂.isMaximal
  have _ : 𝔓₁.asIdeal.LiesOver (𝔓₂.under (𝓞 K)).asIdeal :=
    ⟨by rw [← HeightOneSpectrum.under_asIdeal, hunder]⟩
  refine ⟨𝔓₁, hunder, ?_⟩
  let p := (𝔓₂.under (𝓞 K)).asIdeal
  let _ : Field (𝓞 K ⧸ p) := _root_.Ideal.Quotient.field p
  rw [_root_.Ideal.inertiaDeg_eq_of_isMaximal p 𝔓₁.asIdeal, ← hf₂,
    _root_.Ideal.inertiaDeg_eq_of_isMaximal p 𝔓₂.asIdeal]
  exact (_root_.Ideal.Quotient.algEquivOfEqComap p (P := 𝔓₁.asIdeal) (Q := 𝔓₂.asIdeal) φ
    rfl).toLinearEquiv.finrank_eq

/-- Isomorphic number-field extensions over `K` have identical degree-one base prime sets. -/
theorem degreeOnePrimeSet_congr {K E₁ E₂ : Type*} [Field K] [NumberField K]
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) :
    degreeOnePrimeSet K E₁ = degreeOnePrimeSet K E₂ :=
  Set.Subset.antisymm (degreeOnePrimeSet_subset_of_algEquiv e.symm)
    (degreeOnePrimeSet_subset_of_algEquiv e)

/-- Conjugating an intermediate field `E` of `M / K` by any `σ : M ≃ₐ[K] M` leaves
`degreeOnePrimeSet` invariant. -/
@[simp]
theorem degreeOnePrimeSet_map_algEquiv {K M : Type*} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] (E : IntermediateField K M) (σ : M ≃ₐ[K] M) :
    degreeOnePrimeSet K ↥(E.map (σ : M →ₐ[K] M)) = degreeOnePrimeSet K E :=
  (degreeOnePrimeSet_congr (E.equivMap (σ : M →ₐ[K] M))).symm

/-! ### Kronecker–Jordan density sandwich and normality rigidity -/

section KroneckerBauer

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

private theorem normal_iff_fixingSubgroup_normal (E : IntermediateField K M) :
    Normal K E ↔ E.fixingSubgroup.Normal := by
  refine ⟨fun hN ↦ ?_, fun hN ↦ ?_⟩
  · let _ : IsGalois K E :=
      { to_isSeparable := Algebra.isSeparable_tower_bot_of_isSeparable K E M, to_normal := hN }
    exact inferInstance
  · have _ : IsGalois K (fixedField E.fixingSubgroup) := inferInstance
    exact Normal.of_algEquiv (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup E))

omit [IsGalois K M] in
private theorem sum_filter_relIndex_eq_one_div_card [Fintype (ConjClasses (M ≃ₐ[K] M))]
    (H : Subgroup (M ≃ₐ[K] M))
    [DecidablePred fun C : ConjClasses (M ≃ₐ[K] M) ↦
      ∃ σ ∈ C.carrier, H.relIndex (Subgroup.zpowers σ) = 1] :
    (∑ C ∈ Finset.univ.filter
      (fun C : ConjClasses (M ≃ₐ[K] M) ↦ ∃ σ ∈ C.carrier, H.relIndex (Subgroup.zpowers σ) = 1),
      (Nat.card C.carrier : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ)) =
    (H.conjUnion.ncard : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ) := by
  classical
  rw [← Finset.sum_div, ← Nat.cast_sum, H.ncard_conjUnion_eq_sum_card_carrier]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.relIndex_eq_one,
    Subgroup.zpowers_le]

/-- For an intermediate field `E` of a finite Galois extension `M / K`, `degreeOnePrimeSet K E` has
natural density `|U_G(Gal(M / E))| / |Gal(M / K)|`. -/
theorem hasNaturalDensity_degreeOnePrimeSet (E : IntermediateField K M) :
    NumberField.Set.HasNaturalDensity (degreeOnePrimeSet K E)
      ((E.fixingSubgroup.conjUnion.ncard : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ)) := by
  classical
  have h := hasNaturalDensity_setOf_exists_inertiaDeg_eq K M E.fixingSubgroup 1
  rw [sum_filter_relIndex_eq_one_div_card, ← degreeOnePrimeSet_def] at h
  have heq : degreeOnePrimeSet K E = degreeOnePrimeSet K ↥(fixedField E.fixingSubgroup) :=
    degreeOnePrimeSet_congr
      (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup E)).symm
  rwa [heq]

/-- For an intermediate field `E` of a finite Galois extension `M / K`, `degreeOnePrimeSet K E` has
Dirichlet density `|U_G(Gal(M / E))| / |Gal(M / K)|`. -/
theorem hasDirichletDensity_degreeOnePrimeSet (E : IntermediateField K M) :
    NumberField.Set.HasDirichletDensity (degreeOnePrimeSet K E)
      ((E.fixingSubgroup.conjUnion.ncard : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity (hasNaturalDensity_degreeOnePrimeSet E)

private theorem card_fixingSubgroup_div_card_gal_eq_inv_finrank (E : IntermediateField K M) :
    (Nat.card E.fixingSubgroup : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ) =
      1 / (Module.finrank K E : ℝ) := by
  let _ : IsScalarTower K E M := E.isScalarTower_mid'
  rw [IsGalois.card_fixingSubgroup_eq_finrank E, IsGalois.card_aut_eq_finrank K M,
    ← Module.finrank_mul_finrank K E M]
  have hE : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hEM : (Module.finrank E M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  push_cast; field_simp

private theorem index_fixingSubgroup_eq_finrank (E : IntermediateField K M) :
    E.fixingSubgroup.index = Module.finrank K E := by
  let _ : IsScalarTower K E M := E.isScalarTower_mid'
  have hm := E.fixingSubgroup.card_mul_index
  rw [IsGalois.card_fixingSubgroup_eq_finrank E, IsGalois.card_aut_eq_finrank K M,
    ← Module.finrank_mul_finrank K E M, mul_comm (Module.finrank K E)] at hm
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hm

/-- **Kronecker–Jordan lower density bound**: `1 / [E : K] ≤ |U_G(H)| / |G|`. -/
theorem inv_finrank_le_density_degreeOnePrimeSet (E : IntermediateField K M) :
    1 / (Module.finrank K E : ℝ) ≤
      (E.fixingSubgroup.conjUnion.ncard : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ) := by
  rw [← card_fixingSubgroup_div_card_gal_eq_inv_finrank E]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast E.fixingSubgroup.natCard_le_ncard_conjUnion

/-- **Kronecker–Jordan upper density bound**: `|U_G(H)| / |G| ≤ 1 - ([E : K] - 1) / [M : K]`. -/
theorem density_degreeOnePrimeSet_le_one_sub (E : IntermediateField K M) :
    (E.fixingSubgroup.conjUnion.ncard : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ) ≤
      1 - ((Module.finrank K E : ℝ) - 1) / (Module.finrank K M : ℝ) := by
  have hG : (0 : ℝ) < Nat.card (M ≃ₐ[K] M) := Nat.cast_pos.mpr Nat.card_pos
  have hadd : (E.fixingSubgroup.conjUnion.ncard : ℝ) + (Module.finrank K E : ℝ) ≤
      (Nat.card (M ≃ₐ[K] M) : ℝ) + 1 := by
    rw [← index_fixingSubgroup_eq_finrank E]
    exact_mod_cast E.fixingSubgroup.ncard_conjUnion_add_index_le
  rw [← IsGalois.card_aut_eq_finrank K M, div_le_iff₀ hG]
  have hGne : (Nat.card (M ≃ₐ[K] M) : ℝ) ≠ 0 := hG.ne'
  calc
    (E.fixingSubgroup.conjUnion.ncard : ℝ) ≤
        (Nat.card (M ≃ₐ[K] M) : ℝ) + 1 - (Module.finrank K E : ℝ) := by linarith
    _ = (1 - ((Module.finrank K E : ℝ) - 1) / (Nat.card (M ≃ₐ[K] M) : ℝ)) *
          (Nat.card (M ≃ₐ[K] M) : ℝ) := by field_simp; ring

/-- **Normality rigidity at the lower density bound (`TFAE`)**: `degreeOnePrimeSet K E` has
Dirichlet or natural density `1 / [E : K]` if and only if `E / K` is normal. -/
theorem density_degreeOnePrimeSet_eq_inv_finrank_tfae (E : IntermediateField K M) :
    List.TFAE [
      NumberField.Set.HasDirichletDensity (degreeOnePrimeSet K E) (1 / (Module.finrank K E : ℝ)),
      NumberField.Set.HasNaturalDensity (degreeOnePrimeSet K E) (1 / (Module.finrank K E : ℝ)),
      Normal K E] := by
  have hnat := hasNaturalDensity_degreeOnePrimeSet E
  have hdir := hasDirichletDensity_degreeOnePrimeSet E
  have hGne : (Nat.card (M ≃ₐ[K] M) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  tfae_have 2 → 1 := NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
  tfae_have 1 → 3 := fun h1 ↦ by
    have heq := hdir.unique h1
    rw [← card_fixingSubgroup_div_card_gal_eq_inv_finrank E, div_left_inj₀ hGne] at heq
    exact (normal_iff_fixingSubgroup_normal E).mpr
      (E.fixingSubgroup.ncard_conjUnion_eq_natCard_iff_normal.mp (by exact_mod_cast heq))
  tfae_have 3 → 2 := fun h3 ↦ by
    have hcard : (E.fixingSubgroup.conjUnion.ncard : ℝ) = Nat.card E.fixingSubgroup := by
      exact_mod_cast E.fixingSubgroup.ncard_conjUnion_eq_natCard_iff_normal.mpr
        ((normal_iff_fixingSubgroup_normal E).mp h3)
    rwa [hcard, card_fixingSubgroup_div_card_gal_eq_inv_finrank E] at hnat
  tfae_finish

/-- `degreeOnePrimeSet K E` has Dirichlet density `1 / [E : K]` if and only if `E / K` is normal. -/
theorem hasDirichletDensity_degreeOnePrimeSet_inv_finrank_iff_normal (E : IntermediateField K M) :
    NumberField.Set.HasDirichletDensity (degreeOnePrimeSet K E) (1 / (Module.finrank K E : ℝ)) ↔
      Normal K E :=
  (density_degreeOnePrimeSet_eq_inv_finrank_tfae E).out 1 3

/-- `degreeOnePrimeSet K E` has natural density `1 / [E : K]` if and only if `E / K` is normal. -/
theorem hasNaturalDensity_degreeOnePrimeSet_inv_finrank_iff_normal (E : IntermediateField K M) :
    NumberField.Set.HasNaturalDensity (degreeOnePrimeSet K E) (1 / (Module.finrank K E : ℝ)) ↔
      Normal K E :=
  (density_degreeOnePrimeSet_eq_inv_finrank_tfae E).out 2 3

/-- **Kronecker upper-bound rigidity (`TFAE`)**: for `E : IntermediateField K M`, the degree-one
base prime set has Dirichlet density `1`, has natural density `1`, or has finite complement if and
only if `E = ⊥` (equivalently `[E : K] = 1`). -/
theorem density_degreeOnePrimeSet_eq_one_tfae (E : IntermediateField K M) :
    List.TFAE [
      NumberField.Set.HasDirichletDensity (degreeOnePrimeSet K E) 1,
      NumberField.Set.HasNaturalDensity (degreeOnePrimeSet K E) 1,
      (degreeOnePrimeSet K E)ᶜ.Finite,
      E = ⊥,
      Module.finrank K E = 1] := by
  have hdir := hasDirichletDensity_degreeOnePrimeSet E
  have hGne : (Nat.card (M ≃ₐ[K] M) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  tfae_have 4 ↔ 5 := IntermediateField.finrank_eq_one_iff.symm
  tfae_have 4 → 3 := by
    rintro rfl
    rw [degreeOnePrimeSet_congr (IntermediateField.botEquiv K M), degreeOnePrimeSet_self,
      Set.compl_univ]
    exact Set.finite_empty
  tfae_have 3 → 2 := fun hfin ↦ by
    simpa using (NumberField.Set.hasNaturalDensity_of_finite hfin).compl
  tfae_have 2 → 1 := NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
  tfae_have 1 → 4 := fun h1 ↦ by
    have heq := (div_eq_one_iff_eq hGne).mp (hdir.unique h1)
    have htop : E.fixingSubgroup = ⊤ :=
      E.fixingSubgroup.ncard_conjUnion_eq_card_group_iff.mp (by exact_mod_cast heq)
    rw [← IsGalois.fixedField_fixingSubgroup E, htop, IsGalois.fixedField_top]
  tfae_finish

/-- `degreeOnePrimeSet K E` has Dirichlet density `1` if and only if `E = ⊥`. -/
theorem hasDirichletDensity_degreeOnePrimeSet_one_iff_eq_bot (E : IntermediateField K M) :
    NumberField.Set.HasDirichletDensity (degreeOnePrimeSet K E) 1 ↔ E = ⊥ :=
  (density_degreeOnePrimeSet_eq_one_tfae E).out 1 4

/-- `degreeOnePrimeSet K E` has natural density `1` if and only if `E = ⊥`. -/
theorem hasNaturalDensity_degreeOnePrimeSet_one_iff_eq_bot (E : IntermediateField K M) :
    NumberField.Set.HasNaturalDensity (degreeOnePrimeSet K E) 1 ↔ E = ⊥ :=
  (density_degreeOnePrimeSet_eq_one_tfae E).out 2 4

/-- `(degreeOnePrimeSet K E)ᶜ` is finite if and only if `E = ⊥`. -/
theorem finite_compl_degreeOnePrimeSet_iff_eq_bot (E : IntermediateField K M) :
    (degreeOnePrimeSet K E)ᶜ.Finite ↔ E = ⊥ :=
  (density_degreeOnePrimeSet_eq_one_tfae E).out 3 4

/-- Whenever `1 < [E : K]`, `(degreeOnePrimeSet K E)ᶜ` has positive natural density at least
`([E : K] - 1) / [M : K] > 0`. -/
theorem hasNaturalDensity_compl_degreeOnePrimeSet_of_one_lt_finrank
    {E : IntermediateField K M} (hE : 1 < Module.finrank K E) :
    ∃ δ : ℝ, ((Module.finrank K E : ℝ) - 1) / (Module.finrank K M : ℝ) ≤ δ ∧ 0 < δ ∧
      NumberField.Set.HasNaturalDensity (degreeOnePrimeSet K E)ᶜ δ := by
  have hub := density_degreeOnePrimeSet_le_one_sub E
  have hE' : (1 : ℝ) < Module.finrank K E := by exact_mod_cast hE
  have hpos : 0 < ((Module.finrank K E : ℝ) - 1) / (Module.finrank K M : ℝ) :=
    div_pos (by linarith) (Nat.cast_pos.mpr Module.finrank_pos)
  exact ⟨1 - (E.fixingSubgroup.conjUnion.ncard : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ),
    by linarith, by linarith, (hasNaturalDensity_degreeOnePrimeSet E).compl⟩

/-- Whenever `1 < [E : K]`, `(degreeOnePrimeSet K E)ᶜ` has positive Dirichlet density at least
`([E : K] - 1) / [M : K] > 0`. -/
theorem hasDirichletDensity_compl_degreeOnePrimeSet_of_one_lt_finrank
    {E : IntermediateField K M} (hE : 1 < Module.finrank K E) :
    ∃ δ : ℝ, ((Module.finrank K E : ℝ) - 1) / (Module.finrank K M : ℝ) ≤ δ ∧ 0 < δ ∧
      NumberField.Set.HasDirichletDensity (degreeOnePrimeSet K E)ᶜ δ := by
  obtain ⟨δ, hle, hpos, hnat⟩ := hasNaturalDensity_compl_degreeOnePrimeSet_of_one_lt_finrank hE
  exact ⟨δ, hle, hpos, NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hnat⟩

/-- Whenever `1 < [E : K]`, infinitely many primes of `𝓞 K` admit no degree-one prime factor in
`𝓞 E`. -/
theorem infinite_compl_degreeOnePrimeSet_of_one_lt_finrank
    {E : IntermediateField K M} (hE : 1 < Module.finrank K E) :
    (degreeOnePrimeSet K E)ᶜ.Infinite := by
  obtain ⟨δ, -, hpos, hnat⟩ := hasNaturalDensity_compl_degreeOnePrimeSet_of_one_lt_finrank hE
  exact hnat.infinite hpos.ne'

end KroneckerBauer

end NumberField.Chebotarev
