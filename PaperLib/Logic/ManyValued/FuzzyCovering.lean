/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ManyValued.CompositionalInference

/-!
# Classical and Fuzzy Coverings, Neighborhoods, and Fuzzy Binary Relations

This module introduces classical set coverings (`FuzzySet.ClassicalCovering`), Deng-style fuzzy
coverings (`FuzzySet.FuzzyCovering`), neighborhood operators and induced coverings, consistent
mappings, and standard fuzzy binary relation classes on unit-interval membership functions over an
arbitrary universe `U`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Classical coverings (`FuzzySet.ClassicalCovering`)**: families `𝒞 ⊆ 𝒫(U)` of nonempty sets
   covering `U`, pointwise neighborhoods `C_x = ⋂₀ {C ∈ 𝒞 | x ∈ C}`, induced coverings
   `Cov(𝒞)`, and Wang-style consistent mappings.
2. **Fuzzy coverings (`FuzzySet.FuzzyCovering`)**: families `𝒞 ⊆ (U → [0, 1])` of non-null fuzzy
   sets satisfying `0 < sup_{C ∈ 𝒞} C(x)` for every `x ∈ U`, embedding of classical coverings via
   `FuzzySet.crispFuzzySet`, neighborhood operators `C_x = inf {C ∈ 𝒞 | 0 < C(x)}`, and induced
   fuzzy coverings `Cov(𝒞)` for finite families.
3. **Fuzzy binary relations**: `α`-reflexive, reflexive, symmetric, $\min$-transitive, similarity,
   and equivalence fuzzy relations `R : U → U → [0, 1]`, together with the induced fuzzy covering
   `FuzzySet.FuzzyCovering.ofAlphaReflexive` (`{R_x | x ∈ U}`) and concrete non-vacuity and
   sharpness examples on `Fin 2` and `Fin 3`.

## Main definitions

- `FuzzySet.ClassicalCovering`, `FuzzySet.ClassicalCovering.neighborhood`,
  `FuzzySet.ClassicalCovering.inducedCovering`, `FuzzySet.ClassicalCovering.IsConsistent`:
  classical coverings, pointwise neighborhoods, induced coverings, and consistent mappings.
- `FuzzySet.FuzzyCovering`, `FuzzySet.ClassicalCovering.toFuzzyCovering`,
  `FuzzySet.FuzzyCovering.neighborhood`, `FuzzySet.FuzzyCovering.inducedCovering`: Deng-style
  fuzzy coverings, crisp embedding, minimal fuzzy neighborhoods, and induced fuzzy coverings.
- `FuzzySet.IsAlphaReflexive`, `FuzzySet.IsFuzzyReflexive`, `FuzzySet.IsFuzzySymmetric`,
  `FuzzySet.IsFuzzyTransitive`, `FuzzySet.IsFuzzySimilarity`, `FuzzySet.IsFuzzyEquivalence`,
  `FuzzySet.FuzzyCovering.ofAlphaReflexive`, `FuzzySet.FuzzyCovering.ofReflexive`: fuzzy binary
  relation classes and relation-induced fuzzy coverings.

## Main results

- `FuzzySet.ClassicalCovering.exists_mem`, `FuzzySet.ClassicalCovering.nonempty_carrier`,
  `FuzzySet.ClassicalCovering.mem_neighborhood_self`,
  `FuzzySet.ClassicalCovering.nonempty_neighborhood`: basic point-covering and neighborhood
  inhabitation properties.
- `FuzzySet.FuzzyCovering.exists_pos`, `FuzzySet.FuzzyCovering.nonempty_carrier`,
  `FuzzySet.FuzzyCovering.neighborhood_apply`, `FuzzySet.FuzzyCovering.le_neighborhood_iff`,
  `FuzzySet.FuzzyCovering.pos_neighborhood_self`,
  `FuzzySet.FuzzyCovering.isNonNull_neighborhood`, `FuzzySet.FuzzyCovering.inducedCovering_finite`,
  `FuzzySet.ClassicalCovering.isCrisp_of_mem_toFuzzyCovering`: pointwise evaluation, strict
  self-positivity and non-nullness for finite coverings, finiteness of induced coverings, and
  crispness of embedded classical coverings.
- `FuzzySet.isFuzzyReflexive_iff_isAlphaReflexive_one`,
  `FuzzySet.IsFuzzyReflexive.isAlphaReflexive`, `FuzzySet.IsFuzzyEquivalence.isFuzzySimilarity`:
  relationships among fuzzy relation classes.
- `FuzzySet.exists_classicalCovering`, `FuzzySet.exists_fuzzyCovering`,
  `FuzzySet.exists_isFuzzyEquivalence`, `FuzzySet.exists_isFuzzySimilarity_not_transitive`:
  non-vacuity and non-transitivity separation on finite universes.

## References

- L. D'eer, C. Cornelis, and L. Godo, *Fuzzy neighborhood operators based on fuzzy coverings*,
  Fuzzy Sets and Systems **299** (2016), 1–26, `doi:10.1016/j.fss.2016.04.003`.
- L. Ma, *Two fuzzy covering rough set models and their generalizations over fuzzy lattices*,
  Fuzzy Sets and Systems **277** (2015), 26–43, `doi:10.1016/j.fss.2015.05.002`.
- L. D'eer and C. Cornelis, *A comprehensive study of fuzzy covering-based rough set models:
  Definitions, properties and interrelationships*, Fuzzy Sets and Systems **336** (2018),
  1–26, `doi:10.1016/j.fss.2017.06.010`.
* L. A. Zadeh (1971, 1973, 1975), Similarity relations and fuzzy orderings / The concept of a
  linguistic variable and compositional rule of inference, Information Sciences / IEEE Trans.
  SMC, missing from CompositionalInference.lean and FuzzyCovering.lean.
* E. H. Ruspini (1969), A new approach to clustering, Information and Control 15(1):22-32,
  missing for IsRuspiniPartition in CompositionalInference.lean.
* P. Magrez and P. Smets (1989), Fuzzy modus ponens: A new model suitable for applications in
  knowledge-based systems, Int. J. Intelligent Systems 4(2):181-200, missing for
  SatisfiesGMP1-SatisfiesGMP4 in CompositionalInference.lean.
* I. B. Turksen and Z. Zhong (1988), An approximate analogical reasoning approach based on
  similarity measures, IEEE Trans. SMC 18(6):1049-1056, missing for IsMatchingFunction and
  turksenModFMP in CompositionalInference.lean.
* Guangming Lang, Qingguo Li, Lankun Guo, *Generalized fuzzy rough sets based on fuzzy
  coverings*, arXiv:1204.0072 (2012) (source licensed under CC BY 3.0).

## Tags

classical covering, fuzzy covering, fuzzy neighborhood, fuzzy similarity relation,
fuzzy equivalence relation
-/

public section

namespace FuzzySet

section ClassicalCoverings

variable {U V : Type*}

/-- A classical covering of a universe `U`: a family `carrier : Set (Set U)` of nonempty subsets
whose union is `Set.univ`. -/
@[ext]
structure ClassicalCovering (U : Type*) where
  /-- Underlying family of subsets of `U`. -/
  carrier : Set (Set U)
  /-- Every member of the covering is nonempty. -/
  nonempty_mem : ∀ C ∈ carrier, C.Nonempty
  /-- Every point of `U` lies in some member of the covering. -/
  sUnion_eq : ⋃₀ carrier = Set.univ

namespace ClassicalCovering

instance instSetLike : SetLike (ClassicalCovering U) (Set U) where
  coe 𝒞 := 𝒞.carrier
  coe_injective 𝒞₁ 𝒞₂ h := by cases 𝒞₁; cases 𝒞₂; congr

/-- Membership in `𝒞` reduces to membership in `𝒞.carrier`. -/
@[simp, grind =] lemma mem_carrier_iff {𝒞 : ClassicalCovering U} {C : Set U} :
    C ∈ 𝒞.carrier ↔ C ∈ 𝒞 := Iff.rfl

/-- Every point `x : U` belongs to at least one member of a classical covering `𝒞`. -/
theorem exists_mem (𝒞 : ClassicalCovering U) (x : U) : ∃ C ∈ 𝒞, x ∈ C :=
  Set.mem_sUnion.mp (𝒞.sUnion_eq ▸ Set.mem_univ x)

/-- On a nonempty universe, any classical covering has a nonempty carrier. -/
theorem nonempty_carrier [Nonempty U] (𝒞 : ClassicalCovering U) : 𝒞.carrier.Nonempty :=
  let ⟨x₀⟩ := ‹Nonempty U›
  let ⟨C, hC, _⟩ := 𝒞.exists_mem x₀
  ⟨C, hC⟩

/-- The classical neighborhood `C_x = ⋂₀ {C ∈ 𝒞 | x ∈ C}` of a point `x : U` with respect to
a classical covering `𝒞`. -/
@[expose] def neighborhood (𝒞 : ClassicalCovering U) (x : U) : Set U :=
  ⋂₀ {C : Set U | C ∈ 𝒞.carrier ∧ x ∈ C}

/-- Definitional unfolding of `ClassicalCovering.neighborhood`. -/
lemma neighborhood_def (𝒞 : ClassicalCovering U) (x : U) :
    𝒞.neighborhood x = ⋂₀ {C : Set U | C ∈ 𝒞.carrier ∧ x ∈ C} := rfl

/-- Membership characterization for `ClassicalCovering.neighborhood`. -/
@[simp, grind =] lemma mem_neighborhood_iff {𝒞 : ClassicalCovering U} {x y : U} :
    y ∈ 𝒞.neighborhood x ↔ ∀ C ∈ 𝒞, x ∈ C → y ∈ C := by
  simp only [neighborhood_def, Set.mem_sInter, Set.mem_ofPred_eq, mem_carrier_iff, and_imp]

/-- Every point `x` lies in its own neighborhood `𝒞.neighborhood x`. -/
lemma mem_neighborhood_self (𝒞 : ClassicalCovering U) (x : U) : x ∈ 𝒞.neighborhood x :=
  mem_neighborhood_iff.mpr fun _ _ hx ↦ hx

/-- Every neighborhood `𝒞.neighborhood x` is nonempty. -/
lemma nonempty_neighborhood (𝒞 : ClassicalCovering U) (x : U) : (𝒞.neighborhood x).Nonempty :=
  ⟨x, 𝒞.mem_neighborhood_self x⟩

/-- The induced classical covering `Cov(𝒞) = {C_x | x ∈ U}` of `𝒞`. -/
@[expose] def inducedCovering (𝒞 : ClassicalCovering U) : ClassicalCovering U where
  carrier := Set.range 𝒞.neighborhood
  nonempty_mem := by rintro _ ⟨x, rfl⟩; exact 𝒞.nonempty_neighborhood x
  sUnion_eq := Set.eq_univ_of_forall fun x ↦
    Set.mem_sUnion.mpr ⟨𝒞.neighborhood x, ⟨x, rfl⟩, 𝒞.mem_neighborhood_self x⟩

/-- Membership characterization for `ClassicalCovering.inducedCovering`. -/
@[simp, grind =] lemma mem_inducedCovering_iff {𝒞 : ClassicalCovering U} {S : Set U} :
    S ∈ 𝒞.inducedCovering ↔ ∃ x : U, 𝒞.neighborhood x = S := Iff.rfl

/-- A map `f : U → V` is consistent with respect to a classical covering `𝒞` if every fiber
`[x]_f = {y | f x = f y}` is contained in the neighborhood `𝒞.neighborhood x`. -/
@[expose] def IsConsistent (f : U → V) (𝒞 : ClassicalCovering U) : Prop :=
  ∀ x y : U, f x = f y → y ∈ 𝒞.neighborhood x

/-- Definitional unfolding of `ClassicalCovering.IsConsistent`. -/
@[simp, grind =] lemma isConsistent_iff {f : U → V} {𝒞 : ClassicalCovering U} :
    IsConsistent f 𝒞 ↔ ∀ x y : U, f x = f y → y ∈ 𝒞.neighborhood x := Iff.rfl

end ClassicalCovering

end ClassicalCoverings

section FuzzyCoverings

variable {U : Type*}

/-- A fuzzy covering of a universe `U`: a family `carrier : Set (U → unitInterval)` of non-null
fuzzy sets such that `0 < sSup ((fun C ↦ C x) '' carrier)` for every `x : U`. -/
@[ext]
structure FuzzyCovering (U : Type*) where
  /-- Underlying family of unit-interval fuzzy sets on `U`. -/
  carrier : Set (U → unitInterval)
  /-- Every member of the fuzzy covering is non-null. -/
  nonNull_mem : ∀ C ∈ carrier, IsNonNullFuzzySet C
  /-- At every point `x : U`, the supremum of membership degrees is strictly positive. -/
  cover_pos : ∀ x : U, 0 < sSup ((fun C : U → unitInterval ↦ C x) '' carrier)

namespace FuzzyCovering

instance instSetLike : SetLike (FuzzyCovering U) (U → unitInterval) where
  coe 𝒞 := 𝒞.carrier
  coe_injective 𝒞₁ 𝒞₂ h := by cases 𝒞₁; cases 𝒞₂; congr

/-- Membership in `𝒞` reduces to membership in `𝒞.carrier`. -/
@[simp, grind =] lemma mem_carrier_iff {𝒞 : FuzzyCovering U} {C : U → unitInterval} :
    C ∈ 𝒞.carrier ↔ C ∈ 𝒞 := Iff.rfl

/-- At every point `x : U`, a fuzzy covering contains a member `C` with `0 < C x`. -/
theorem exists_pos (𝒞 : FuzzyCovering U) (x : U) : ∃ C ∈ 𝒞, 0 < C x := by
  obtain ⟨_, ⟨C, hC, rfl⟩, hv⟩ := lt_sSup_iff.mp (𝒞.cover_pos x)
  exact ⟨C, hC, hv⟩

/-- On a nonempty universe, any fuzzy covering has a nonempty carrier. -/
theorem nonempty_carrier [Nonempty U] (𝒞 : FuzzyCovering U) : 𝒞.carrier.Nonempty :=
  let ⟨x₀⟩ := ‹Nonempty U›
  let ⟨C, hC, _⟩ := 𝒞.exists_pos x₀
  ⟨C, hC⟩

/-- Every member of a fuzzy covering is non-null (`C ≠ ⊥`). -/
lemma isNonNull_of_mem {𝒞 : FuzzyCovering U} {C : U → unitInterval} (hC : C ∈ 𝒞) :
    IsNonNullFuzzySet C := 𝒞.nonNull_mem C hC

/-- The neighborhood `C_x = ⋂ {C ∈ 𝒞 | 0 < C(x)}` of `x : U` with respect to a fuzzy covering
`𝒞`, defined as the pointwise lattice infimum `sInf {C ∈ 𝒞.carrier | 0 < C x}`. -/
@[expose] noncomputable def neighborhood (𝒞 : FuzzyCovering U) (x : U) : U → unitInterval :=
  sInf {C : U → unitInterval | C ∈ 𝒞.carrier ∧ 0 < C x}

/-- Definitional unfolding of `FuzzyCovering.neighborhood`. -/
lemma neighborhood_def (𝒞 : FuzzyCovering U) (x : U) :
    𝒞.neighborhood x = sInf {C : U → unitInterval | C ∈ 𝒞.carrier ∧ 0 < C x} := rfl

/-- Pointwise evaluation of `FuzzyCovering.neighborhood`. -/
@[simp, grind =] lemma neighborhood_apply (𝒞 : FuzzyCovering U) (x y : U) :
    𝒞.neighborhood x y = sInf ((fun C : U → unitInterval ↦ C y) ''
      {C : U → unitInterval | C ∈ 𝒞.carrier ∧ 0 < C x}) := by
  rw [neighborhood_def, sInf_apply, sInf_image']

/-- Every covering member `C ∈ 𝒞` with `0 < C x` bounds `𝒞.neighborhood x` from above. -/
lemma neighborhood_le_of_mem_of_pos {𝒞 : FuzzyCovering U} {C : U → unitInterval}
    (hC : C ∈ 𝒞) {x : U} (hx : 0 < C x) : 𝒞.neighborhood x ≤ C :=
  sInf_le ⟨hC, hx⟩

/-- Universal-property characterization of lower bounds for `𝒞.neighborhood x`. -/
lemma le_neighborhood_iff {𝒞 : FuzzyCovering U} {x : U} {A : U → unitInterval} :
    A ≤ 𝒞.neighborhood x ↔ ∀ C ∈ 𝒞, 0 < C x → A ≤ C := by
  rw [neighborhood_def, le_sInf_iff]
  exact ⟨fun h C hC hx ↦ h C ⟨hC, hx⟩, fun h C ⟨hC, hx⟩ ↦ h C hC hx⟩

/-- For a finite fuzzy covering `𝒞`, the neighborhood `𝒞.neighborhood x` is strictly positive at
`x` (`0 < 𝒞.neighborhood x x`). -/
theorem pos_neighborhood_self (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) (x : U) :
    0 < 𝒞.neighborhood x x := by
  obtain ⟨C₀, hC₀, hx₀⟩ := 𝒞.exists_pos x
  have hS : ({C : U → unitInterval | C ∈ 𝒞.carrier ∧ 0 < C x}).Finite :=
    hfin.subset fun _ h ↦ h.1
  rw [neighborhood_apply, (hS.image _).lt_csInf_iff ⟨C₀ x, C₀, ⟨hC₀, hx₀⟩, rfl⟩]
  rintro _ ⟨_, ⟨_, hCx⟩, rfl⟩
  exact hCx

/-- For a finite fuzzy covering `𝒞`, every neighborhood `𝒞.neighborhood x` is non-null. -/
theorem isNonNull_neighborhood (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) (x : U) :
    IsNonNullFuzzySet (𝒞.neighborhood x) :=
  ⟨x, 𝒞.pos_neighborhood_self hfin x⟩

/-- The induced fuzzy covering `Cov(𝒞) = {C_x | x ∈ U}` associated to a finite fuzzy covering
`𝒞`. -/
@[expose] noncomputable def inducedCovering (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    FuzzyCovering U where
  carrier := Set.range 𝒞.neighborhood
  nonNull_mem := by
    rintro _ ⟨x, rfl⟩
    exact 𝒞.isNonNull_neighborhood hfin x
  cover_pos x := lt_sSup_iff.mpr
    ⟨𝒞.neighborhood x x, ⟨𝒞.neighborhood x, ⟨x, rfl⟩, rfl⟩, 𝒞.pos_neighborhood_self hfin x⟩

/-- Definitional characterization of `inducedCovering`'s carrier. -/
@[simp, grind =] lemma inducedCovering_carrier (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    (𝒞.inducedCovering hfin).carrier = Set.range 𝒞.neighborhood := rfl

/-- Membership characterization for `FuzzyCovering.inducedCovering`. -/
@[simp, grind =] lemma mem_inducedCovering_iff (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite)
    {A : U → unitInterval} : A ∈ 𝒞.inducedCovering hfin ↔ ∃ x : U, 𝒞.neighborhood x = A :=
  Iff.rfl

/-- On a finite universe `U`, the induced fuzzy covering of a finite fuzzy covering is finite. -/
lemma inducedCovering_finite [Finite U] (𝒞 : FuzzyCovering U) (hfin : 𝒞.carrier.Finite) :
    (𝒞.inducedCovering hfin).carrier.Finite :=
  Set.finite_range _

end FuzzyCovering

/-- Embeds a classical covering `𝒞` of `U` as a crisp fuzzy covering `{χ_C | C ∈ 𝒞}`. -/
@[expose] noncomputable def ClassicalCovering.toFuzzyCovering (𝒞 : ClassicalCovering U) :
    FuzzyCovering U where
  carrier := crispFuzzySet '' 𝒞.carrier
  nonNull_mem := by
    rintro _ ⟨C, hC, rfl⟩
    obtain ⟨x, hx⟩ := 𝒞.nonempty_mem C hC
    exact ⟨x, by simp [crispFuzzySet_of_mem hx]⟩
  cover_pos x := by
    obtain ⟨C, hC, hx⟩ := 𝒞.exists_mem x
    exact lt_sSup_iff.mpr ⟨crispFuzzySet C x,
      ⟨crispFuzzySet C, ⟨C, hC, rfl⟩, rfl⟩, by simp [crispFuzzySet_of_mem hx]⟩

/-- Membership characterization for `ClassicalCovering.toFuzzyCovering`. -/
@[simp, grind =] lemma ClassicalCovering.mem_toFuzzyCovering_iff {𝒞 : ClassicalCovering U}
    {A : U → unitInterval} : A ∈ 𝒞.toFuzzyCovering ↔ ∃ C ∈ 𝒞, crispFuzzySet C = A :=
  Iff.rfl

/-- Every member of `𝒞.toFuzzyCovering` is crisp. -/
theorem ClassicalCovering.isCrisp_of_mem_toFuzzyCovering {𝒞 : ClassicalCovering U}
    {A : U → unitInterval} (hA : A ∈ 𝒞.toFuzzyCovering) : IsCrispFuzzySet A := by
  obtain ⟨C, _, rfl⟩ := ClassicalCovering.mem_toFuzzyCovering_iff.mp hA
  exact isCrispFuzzySet_crispFuzzySet C

end FuzzyCoverings

section FuzzyRelations

variable {U : Type*}

/-- A fuzzy binary relation `R : U → U → unitInterval` is `α`-reflexive if `α ≤ R x x` for
every `x : U`. -/
@[expose] def IsAlphaReflexive (R : U → U → unitInterval) (α : unitInterval) : Prop :=
  ∀ x : U, α ≤ R x x

/-- Definitional unfolding of `IsAlphaReflexive`. -/
@[simp, grind =] lemma isAlphaReflexive_iff {R : U → U → unitInterval} {α : unitInterval} :
    IsAlphaReflexive R α ↔ ∀ x : U, α ≤ R x x := Iff.rfl

/-- A fuzzy binary relation `R : U → U → unitInterval` is reflexive if `R x x = 1` for every
`x : U`. -/
@[expose] def IsFuzzyReflexive (R : U → U → unitInterval) : Prop :=
  ∀ x : U, R x x = 1

/-- Definitional unfolding of `IsFuzzyReflexive`. -/
@[simp, grind =] lemma isFuzzyReflexive_iff {R : U → U → unitInterval} :
    IsFuzzyReflexive R ↔ ∀ x : U, R x x = 1 := Iff.rfl

/-- Reflexivity of a fuzzy binary relation coincides with `1`-reflexivity. -/
lemma isFuzzyReflexive_iff_isAlphaReflexive_one {R : U → U → unitInterval} :
    IsFuzzyReflexive R ↔ IsAlphaReflexive R 1 :=
  ⟨fun h x ↦ (h x).ge, fun h x ↦ le_antisymm (unitInterval.le_one _) (h x)⟩

/-- Every reflexive fuzzy binary relation is `α`-reflexive for any `α : unitInterval`. -/
lemma IsFuzzyReflexive.isAlphaReflexive {R : U → U → unitInterval} (hR : IsFuzzyReflexive R)
    (α : unitInterval) : IsAlphaReflexive R α :=
  fun x ↦ (unitInterval.le_one α).trans (hR x).ge

/-- A fuzzy binary relation `R : U → U → unitInterval` is symmetric if `R x y = R y x` for all
`x, y : U`. -/
@[expose] def IsFuzzySymmetric (R : U → U → unitInterval) : Prop :=
  ∀ x y : U, R x y = R y x

/-- Definitional unfolding of `IsFuzzySymmetric`. -/
@[simp, grind =] lemma isFuzzySymmetric_iff {R : U → U → unitInterval} :
    IsFuzzySymmetric R ↔ ∀ x y : U, R x y = R y x := Iff.rfl

/-- A fuzzy binary relation `R : U → U → unitInterval` is ($\min$-)transitive if
`min (R x y) (R y z) ≤ R x z` for all `x, y, z : U`. -/
@[expose] def IsFuzzyTransitive (R : U → U → unitInterval) : Prop :=
  ∀ x y z : U, min (R x y) (R y z) ≤ R x z

/-- Definitional unfolding of `IsFuzzyTransitive`. -/
@[simp, grind =] lemma isFuzzyTransitive_iff {R : U → U → unitInterval} :
    IsFuzzyTransitive R ↔ ∀ x y z : U, min (R x y) (R y z) ≤ R x z := Iff.rfl

/-- A fuzzy binary relation `R` is a fuzzy similarity (tolerance) relation if it is reflexive and
symmetric. -/
@[expose] def IsFuzzySimilarity (R : U → U → unitInterval) : Prop :=
  IsFuzzyReflexive R ∧ IsFuzzySymmetric R

/-- Definitional unfolding of `IsFuzzySimilarity`. -/
@[simp, grind =] lemma isFuzzySimilarity_iff {R : U → U → unitInterval} :
    IsFuzzySimilarity R ↔ IsFuzzyReflexive R ∧ IsFuzzySymmetric R := Iff.rfl

/-- A fuzzy binary relation `R` is a fuzzy equivalence relation if it is reflexive, symmetric, and
$\min$-transitive. -/
@[expose] def IsFuzzyEquivalence (R : U → U → unitInterval) : Prop :=
  IsFuzzyReflexive R ∧ IsFuzzySymmetric R ∧ IsFuzzyTransitive R

/-- Definitional unfolding of `IsFuzzyEquivalence`. -/
@[simp, grind =] lemma isFuzzyEquivalence_iff {R : U → U → unitInterval} :
    IsFuzzyEquivalence R ↔ IsFuzzyReflexive R ∧ IsFuzzySymmetric R ∧ IsFuzzyTransitive R := Iff.rfl

/-- Every fuzzy equivalence relation is a fuzzy similarity relation. -/
lemma IsFuzzyEquivalence.isFuzzySimilarity {R : U → U → unitInterval} (hR : IsFuzzyEquivalence R) :
    IsFuzzySimilarity R := ⟨hR.1, hR.2.1⟩

/-- Every `α`-reflexive fuzzy binary relation with `0 < α` induces a fuzzy covering `{R x | x ∈ U}`
of `U`. -/
@[expose] def FuzzyCovering.ofAlphaReflexive {R : U → U → unitInterval} {α : unitInterval}
    (hα : 0 < α) (hR : IsAlphaReflexive R α) : FuzzyCovering U where
  carrier := Set.range R
  nonNull_mem := by rintro _ ⟨x, rfl⟩; exact ⟨x, hα.trans_le (hR x)⟩
  cover_pos x := lt_sSup_iff.mpr ⟨R x x, ⟨R x, ⟨x, rfl⟩, rfl⟩, hα.trans_le (hR x)⟩

/-- Membership characterization for `FuzzyCovering.ofAlphaReflexive`. -/
@[simp, grind =] lemma FuzzyCovering.mem_ofAlphaReflexive_iff {R : U → U → unitInterval}
    {α : unitInterval} (hα : 0 < α) (hR : IsAlphaReflexive R α) {A : U → unitInterval} :
    A ∈ FuzzyCovering.ofAlphaReflexive hα hR ↔ ∃ x : U, R x = A := Iff.rfl

/-- Every reflexive fuzzy binary relation induces a fuzzy covering `{R x | x ∈ U}` of `U`. -/
@[expose] def FuzzyCovering.ofReflexive {R : U → U → unitInterval} (hR : IsFuzzyReflexive R) :
    FuzzyCovering U :=
  FuzzyCovering.ofAlphaReflexive zero_lt_one (hR.isAlphaReflexive 1)

/-- Membership characterization for `FuzzyCovering.ofReflexive`. -/
@[simp, grind =] lemma FuzzyCovering.mem_ofReflexive_iff {R : U → U → unitInterval}
    (hR : IsFuzzyReflexive R) {A : U → unitInterval} :
    A ∈ FuzzyCovering.ofReflexive hR ↔ ∃ x : U, R x = A := Iff.rfl

/-- Non-vacuity witness for `ClassicalCovering` on `Fin 2`. -/
lemma exists_classicalCovering : ∃ _ : ClassicalCovering (Fin 2), True :=
  ⟨⟨{{0}, {1}}, fun _ hC ↦ by rcases hC with rfl | rfl <;> simp,
    by ext x; fin_cases x <;> simp⟩, trivial⟩

/-- Non-vacuity witness for a non-crisp `FuzzyCovering` on `Fin 2`. -/
lemma exists_fuzzyCovering :
    ∃ 𝒞 : FuzzyCovering (Fin 2), ∃ C ∈ 𝒞, ¬ IsCrispFuzzySet C := by
  let C : Fin 2 → unitInterval := fun _ ↦ halfUnitInterval
  refine ⟨⟨{C}, fun _ h ↦ h ▸ ⟨0, zero_lt_halfUnitInterval⟩, fun x ↦
    lt_sSup_iff.mpr ⟨halfUnitInterval, ⟨C, rfl, rfl⟩, zero_lt_halfUnitInterval⟩⟩,
    C, rfl, fun h ↦ (h 0).elim halfUnitInterval_ne_zero halfUnitInterval_ne_one⟩

/-- Non-vacuity witness for a fuzzy equivalence relation on `Fin 2`. -/
lemma exists_isFuzzyEquivalence :
    ∃ R : Fin 2 → Fin 2 → unitInterval, IsFuzzyEquivalence R := by
  refine ⟨fun i j ↦ if i = j then 1 else halfUnitInterval,
    fun i ↦ by simp,
    fun i j ↦ by simp only [eq_comm],
    fun i j k ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [unitInterval.le_one']

/-- Sharpness witness showing that a fuzzy similarity relation need not be $\min$-transitive. -/
lemma exists_isFuzzySimilarity_not_transitive :
    ∃ R : Fin 3 → Fin 3 → unitInterval, IsFuzzySimilarity R ∧ ¬ IsFuzzyTransitive R := by
  let R : Fin 3 → Fin 3 → unitInterval := fun i j ↦
    if i = j then 1 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else halfUnitInterval
  refine ⟨R, ⟨fun i ↦ by simp [R], fun i j ↦ ?_⟩, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [R]
  · exact zero_lt_halfUnitInterval.not_ge (by simpa [R] using h 0 1 2)

end FuzzyRelations

end FuzzySet
