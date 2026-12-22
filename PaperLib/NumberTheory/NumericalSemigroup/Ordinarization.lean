module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup

/-!
# The Semigroup Tree, Ordinarization Numbers, and Bras-Amorós Conjectures

This module develops the genus stratification of numerical semigroups, ordinary numerical
semigroups `S_g = {0} ∪ [g + 1, ∞)`, effective (right) generators `eg(S)` and effectivity `h(S)`,
finiteness and small-genus classifications of `𝒮_g`, the semigroup tree equivalence
`(Σ S : 𝒮_g, eg(S)) ≃ 𝒮_{g+1}`, Bras-Amorós's ordinarization transform `𝒪(S)` and ordinarization
number `r(S)`, the small-element formula `r(S) = |S ∩ [1, g]|`, the sharp `⌊g / 2⌋` bound with
uniqueness of `⟨2, 2g + 1⟩` for `g ≥ 1`, `g ∉ {3, 5}` (and sharpness witnesses `⟨3, 4⟩` and
`⟨4, 5, 11⟩`), and the open Bras-Amorós Fibonacci, monotonicity, and ordinarization conjectures
with their implications under standard Lean axioms.

## Main declarations

- `AddSubmonoid.numericalSemigroupsOfGenus`, `AddSubmonoid.numericalSemigroupGenusCount`,
  `AddSubmonoid.ordinaryNumericalSemigroup`, `AddSubmonoid.effectiveGenerators`,
  `AddSubmonoid.numericalEffectivity`, `AddSubmonoid.numericalEffectivityCount`: genus stratum
  `𝒮_g`, genus count `N(g)`, ordinary semigroup `S_g`, effective generators `eg(S)`, effectivity
  `h(S)`, and stratified counts `t(g, h)`.
- `AddSubmonoid.finite_numericalSemigroupsOfGenus`,
  `AddSubmonoid.numericalSemigroupGenusCount_le_two_pow`, `AddSubmonoid.semigroupTreeEquiv`,
  `AddSubmonoid.sum_numericalEffectivity_eq_genusCount_succ`: finiteness of `𝒮_g`, `N(g) ≤ 2^{2g}`,
  small-genus classifications, and the semigroup tree bijection `(Σ S : 𝒮_g, eg(S)) ≃ 𝒮_{g+1}`.
- `AddSubmonoid.ordinarizationStep`, `AddSubmonoid.IsOrdinarizationChild`,
  `AddSubmonoid.ordinarizationNumber`, `AddSubmonoid.ordinarizationNumber_eq_ncard`,
  `AddSubmonoid.ordinarizationCount`, `AddSubmonoid.ordinarizationNumber_le_half_genus`,
  `AddSubmonoid.eq_closure_two_odd_of_ordinarizationNumber_eq_half`: ordinarization transform,
  `r(S) = |S ∩ [1, g]|`, `r(S) ≤ ⌊g / 2⌋`, and uniqueness of `⟨2, 2g + 1⟩` away from `g ∈ {3, 5}`.
- `AddSubmonoid.BrasAmorosFibonacciConjecture`, `AddSubmonoid.BrasAmorosMonotoneConjecture`,
  `AddSubmonoid.BrasAmorosOrdinarizationConjecture`,
  `AddSubmonoid.brasAmorosMonotoneConjecture_of_fibonacci`,
  `AddSubmonoid.brasAmorosMonotoneConjecture_of_ordinarization`,
  `AddSubmonoid.brasAmorosMonotoneConjecture_iff_sum_effectivity`: Bras-Amorós conjectures and
  their logical relationships under standard Lean axioms.

## References

* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AddSubmonoid

private lemma ncard_Icc_nat (a b : ℕ) : (Set.Icc a b).ncard = b + 1 - a := by
  rw [← Finset.coe_Icc a b, Set.ncard_coe_finset, Nat.card_Icc]

private lemma ncard_Iio_nat_eq (n : ℕ) : (Set.Iio n).ncard = n := by
  rw [← Finset.coe_range n, Set.ncard_coe_finset, Finset.card_range]

private lemma eq_of_numericalGaps_eq {S₁ S₂ : AddSubmonoid ℕ}
    (h : S₁.numericalGaps = S₂.numericalGaps) : S₁ = S₂ := by
  ext n; simpa only [mem_numericalGaps, not_iff_not] using Set.ext_iff.mp h n

private lemma isNumericalSemigroup_of_finite_numericalGaps {S : AddSubmonoid ℕ}
    (h : S.numericalGaps.Finite) : S.IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def]
  rwa [show (S : Set ℕ)ᶜ = S.numericalGaps from by
    ext n; simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_numericalGaps]]

private lemma sum_fiberwise_ncard {bound : ℕ} {P : Set (AddSubmonoid ℕ)} (hP : P.Finite)
    (f : AddSubmonoid ℕ → ℕ) (hbound : ∀ S ∈ P, f S < bound) :
    ∑ k ∈ Finset.range bound, {S ∈ P | f S = k}.ncard = P.ncard := by
  classical
  have hcard : ∀ k, {S ∈ P | f S = k}.ncard = (hP.toFinset.filter (fun S ↦ f S = k)).card := by
    intro k; rw [Set.ncard_eq_toFinset_card _ (hP.subset (Set.sep_subset _ _))]
    congr 1; ext S; simp only [Set.Finite.mem_toFinset, Set.mem_sep_iff, Finset.mem_filter]
  simp_rw [hcard, Set.ncard_eq_toFinset_card _ hP]
  exact (Finset.card_eq_sum_card_fiberwise fun S hS ↦
    Finset.mem_range.mpr (hbound S (hP.mem_toFinset.mp hS))).symm

section GenusStratificationAndOrdinary

/-- The set `𝒮_g` of all numerical semigroups `S ≤ ℕ` of genus `g`. -/
def numericalSemigroupsOfGenus (g : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | S.IsNumericalSemigroup ∧ S.numericalGenus = g}

/-- Definitional unfolding of `AddSubmonoid.numericalSemigroupsOfGenus`. -/
theorem numericalSemigroupsOfGenus_def (g : ℕ) :
    numericalSemigroupsOfGenus g = {S | S.IsNumericalSemigroup ∧ S.numericalGenus = g} := rfl

/-- Membership characterization for `numericalSemigroupsOfGenus g`. -/
@[simp, grind =] theorem mem_numericalSemigroupsOfGenus_iff {g : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ numericalSemigroupsOfGenus g ↔ S.IsNumericalSemigroup ∧ S.numericalGenus = g := Iff.rfl

/-- The number `N(g) = |𝒮_g|` of numerical semigroups of genus `g`. -/
noncomputable def numericalSemigroupGenusCount (g : ℕ) : ℕ := (numericalSemigroupsOfGenus g).ncard

/-- Definitional unfolding of `AddSubmonoid.numericalSemigroupGenusCount`. -/
theorem numericalSemigroupGenusCount_def (g : ℕ) :
    numericalSemigroupGenusCount g = (numericalSemigroupsOfGenus g).ncard := rfl

/-- The ordinary numerical semigroup `S_g = {0} ∪ {n : ℕ | g + 1 ≤ n}` of genus `g`. -/
def ordinaryNumericalSemigroup (g : ℕ) : AddSubmonoid ℕ where
  carrier := {0} ∪ {n : ℕ | g + 1 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at ha hb ⊢; omega

/-- Membership in `ordinaryNumericalSemigroup g` holds iff `n = 0` or `g + 1 ≤ n`. -/
@[simp, grind =] theorem mem_ordinaryNumericalSemigroup_iff {g n : ℕ} :
    n ∈ ordinaryNumericalSemigroup g ↔ n = 0 ∨ g + 1 ≤ n := Iff.rfl

/-- `ordinaryNumericalSemigroup 0` is `⊤`. -/
@[simp] theorem ordinaryNumericalSemigroup_zero : ordinaryNumericalSemigroup 0 = ⊤ := by
  ext n; simp only [mem_ordinaryNumericalSemigroup_iff, mem_top, iff_true]; omega

/-- For every `g : ℕ`, `ordinaryNumericalSemigroup g` is a numerical semigroup. -/
theorem isNumericalSemigroup_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨g + 1, fun _ hn ↦ mem_ordinaryNumericalSemigroup_iff.mpr (Or.inr hn)⟩

/-- The gap set of `ordinaryNumericalSemigroup g` is `[1, g]`. -/
theorem numericalGaps_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).numericalGaps = Set.Icc 1 g := by
  ext n; simp only [mem_numericalGaps, mem_ordinaryNumericalSemigroup_iff, Set.mem_Icc]; omega

/-- The genus of `ordinaryNumericalSemigroup g` is `g`. -/
@[simp] theorem numericalGenus_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).numericalGenus = g := by
  rw [numericalGenus_def, numericalGaps_ordinaryNumericalSemigroup, ncard_Icc_nat]; omega

/-- For every `g : ℕ`, `ordinaryNumericalSemigroup g` belongs to `numericalSemigroupsOfGenus g`. -/
theorem ordinaryNumericalSemigroup_mem_numericalSemigroupsOfGenus (g : ℕ) :
    ordinaryNumericalSemigroup g ∈ numericalSemigroupsOfGenus g :=
  ⟨isNumericalSemigroup_ordinaryNumericalSemigroup g, numericalGenus_ordinaryNumericalSemigroup g⟩

/-- For `1 ≤ g`, the Frobenius number of `ordinaryNumericalSemigroup g` is `g`. -/
theorem numericalFrobenius_ordinaryNumericalSemigroup_of_pos {g : ℕ} (hg : 1 ≤ g) :
    (ordinaryNumericalSemigroup g).numericalFrobenius = (g : ℤ) := by
  rw [numericalFrobenius_eq_natCast_iff]; simp only [mem_ordinaryNumericalSemigroup_iff]
  exact ⟨by omega, fun _ hk ↦ Or.inr (by omega)⟩

/-- The conductor of `ordinaryNumericalSemigroup g` is `0` for `g = 0` and `g + 1` otherwise. -/
@[simp] theorem numericalConductor_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).numericalConductor = if g = 0 then 0 else g + 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · simp only [hg, ↓reduceIte]
    have hF := numericalFrobenius_ordinaryNumericalSemigroup_of_pos (Nat.pos_of_ne_zero hg)
    have h1 := numericalFrobenius_add_one (ordinaryNumericalSemigroup g); rw [hF] at h1; omega

/-- The multiplicity of `ordinaryNumericalSemigroup g` is `g + 1`. -/
@[simp] theorem numericalMultiplicity_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).numericalMultiplicity = g + 1 := by
  have hS := isNumericalSemigroup_ordinaryNumericalSemigroup g
  refine le_antisymm
    (numericalMultiplicity_le (mem_ordinaryNumericalSemigroup_iff.mpr (Or.inr le_rfl)) (by omega))
    ?_
  have hm := mem_ordinaryNumericalSemigroup_iff.mp (numericalMultiplicity_mem hS)
  have hpos := numericalMultiplicity_pos hS; omega

private lemma minimalGenerators_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).minimalGenerators = Set.Icc (g + 1) (2 * g + 1) := by
  ext s; simp only [mem_minimalGenerators_iff, isMinimalGenerator_iff,
    mem_ordinaryNumericalSemigroup_iff, Set.mem_Icc]
  refine ⟨fun ⟨_, _, hnd⟩ ↦ ⟨by omega, ?_⟩, fun ⟨hge, _⟩ ↦ ⟨Or.inr hge, by omega, ?_⟩⟩
  · by_contra
    exact hnd (g + 1) (Or.inr le_rfl) (s - (g + 1)) (Or.inr (by omega)) (by omega) (by omega)
      (by omega)
  · intro a ha b hb _ _; rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega

/-- The set `eg(S) = {s ∈ 𝒢(S) | F(S) < s}` of effective (right) minimal generators of `S`. -/
def effectiveGenerators (S : AddSubmonoid ℕ) : Set ℕ :=
  {s ∈ S.minimalGenerators | S.numericalFrobenius < (s : ℤ)}

/-- Definitional unfolding of `AddSubmonoid.effectiveGenerators`. -/
theorem effectiveGenerators_def (S : AddSubmonoid ℕ) :
    S.effectiveGenerators = {s ∈ S.minimalGenerators | S.numericalFrobenius < (s : ℤ)} := rfl

/-- Membership characterization for `S.effectiveGenerators`. -/
@[simp, grind =] theorem mem_effectiveGenerators_iff {S : AddSubmonoid ℕ} {s : ℕ} :
    s ∈ S.effectiveGenerators ↔ s ∈ S.minimalGenerators ∧ S.numericalFrobenius < (s : ℤ) := Iff.rfl

/-- Every effective generator of `S` is a minimal generator of `S`. -/
theorem effectiveGenerators_subset_minimalGenerators (S : AddSubmonoid ℕ) :
    S.effectiveGenerators ⊆ S.minimalGenerators := fun _ hs ↦ hs.1

/-- For every `S : AddSubmonoid ℕ`, `S.effectiveGenerators` is finite. -/
theorem finite_effectiveGenerators (S : AddSubmonoid ℕ) : S.effectiveGenerators.Finite :=
  S.finite_minimalGenerators.subset S.effectiveGenerators_subset_minimalGenerators

/-- `⊤` has effective generating set `{1}`. -/
@[simp] theorem effectiveGenerators_top : (⊤ : AddSubmonoid ℕ).effectiveGenerators = {1} := by
  ext s; simp only [mem_effectiveGenerators_iff, minimalGenerators_top, Set.mem_singleton_iff,
    numericalFrobenius_top]; omega

/-- The effective generating set of `ordinaryNumericalSemigroup g` is `[g + 1, 2g + 1]`. -/
theorem effectiveGenerators_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).effectiveGenerators = Set.Icc (g + 1) (2 * g + 1) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · ext s; rw [mem_effectiveGenerators_iff, minimalGenerators_ordinaryNumericalSemigroup,
      numericalFrobenius_ordinaryNumericalSemigroup_of_pos (Nat.pos_of_ne_zero hg), Set.mem_Icc]
    omega

/-- The effectivity `h(S) = |eg(S)|` of an additive submonoid `S ≤ ℕ`. -/
noncomputable def numericalEffectivity (S : AddSubmonoid ℕ) : ℕ := S.effectiveGenerators.ncard

/-- Definitional unfolding of `AddSubmonoid.numericalEffectivity`. -/
theorem numericalEffectivity_def (S : AddSubmonoid ℕ) :
    S.numericalEffectivity = S.effectiveGenerators.ncard := rfl

/-- `⊤` has effectivity `1`. -/
@[simp] theorem numericalEffectivity_top : (⊤ : AddSubmonoid ℕ).numericalEffectivity = 1 := by
  rw [numericalEffectivity_def, effectiveGenerators_top, Set.ncard_singleton]

/-- The effectivity of `ordinaryNumericalSemigroup g` is `g + 1`. -/
@[simp] theorem numericalEffectivity_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).numericalEffectivity = g + 1 := by
  rw [numericalEffectivity_def, effectiveGenerators_ordinaryNumericalSemigroup, ncard_Icc_nat]
  omega

/-- The number `t(g, h) = |{S ∈ 𝒮_g | h(S) = h}|` of numerical semigroups of genus `g` and
effectivity `h`. -/
noncomputable def numericalEffectivityCount (g h : ℕ) : ℕ :=
  {S ∈ numericalSemigroupsOfGenus g | S.numericalEffectivity = h}.ncard

/-- Definitional unfolding of `AddSubmonoid.numericalEffectivityCount`. -/
theorem numericalEffectivityCount_def (g h : ℕ) :
    numericalEffectivityCount g h =
      {S ∈ numericalSemigroupsOfGenus g | S.numericalEffectivity = h}.ncard := rfl

end GenusStratificationAndOrdinary

section SemigroupTreeAndFiniteness

/-- Every gap of a numerical semigroup `S ∈ 𝒮_g` is strictly less than `2g`. -/
theorem numericalGaps_subset_Iio_two_mul {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) : S.numericalGaps ⊆ Set.Iio (2 * g) := by
  intro n hn
  have hlt := Set.mem_Iio.mp (numericalGaps_subset_Iio_numericalConductor hS.1 hn)
  have hle := numericalConductor_le_two_mul_numericalGenus S
  have hg := hS.2; exact Set.mem_Iio.mpr (by omega)

/-- For every `g : ℕ`, `numericalSemigroupsOfGenus g` is finite. -/
theorem finite_numericalSemigroupsOfGenus (g : ℕ) : (numericalSemigroupsOfGenus g).Finite := by
  refine Set.Finite.of_finite_image
    ((Set.finite_lt_nat (2 * g)).powerset.subset ?_) fun _ _ _ _ ↦ eq_of_numericalGaps_eq
  rintro _ ⟨S, hS, rfl⟩; exact numericalGaps_subset_Iio_two_mul hS

/-- For every `g : ℕ`, `1 ≤ numericalSemigroupGenusCount g`. -/
theorem one_le_numericalSemigroupGenusCount (g : ℕ) : 1 ≤ numericalSemigroupGenusCount g :=
  (Set.ncard_pos (finite_numericalSemigroupsOfGenus g)).mpr
    ⟨ordinaryNumericalSemigroup g, ordinaryNumericalSemigroup_mem_numericalSemigroupsOfGenus g⟩

/-- Exponential upper bound `N(g) ≤ 2^{2g}` on the number of numerical semigroups of genus `g`. -/
theorem numericalSemigroupGenusCount_le_two_pow (g : ℕ) :
    numericalSemigroupGenusCount g ≤ 2 ^ (2 * g) := by
  classical
  let f : AddSubmonoid ℕ → Finset ℕ := fun S ↦ (Finset.range (2 * g)).filter (· ∉ S)
  have hmaps : Set.MapsTo f (numericalSemigroupsOfGenus g)
      ((Finset.range (2 * g)).powerset : Set (Finset ℕ)) :=
    fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have hinj : Set.InjOn f (numericalSemigroupsOfGenus g) := by
    intro S₁ hS₁ S₂ hS₂ hEq; ext n
    by_cases hn : n < 2 * g
    · simpa only [f, Finset.mem_filter, Finset.mem_range, hn, true_and, not_iff_not] using
        Finset.ext_iff.mp hEq n
    · exact iff_of_true
        (by by_contra hnot; exact hn (numericalGaps_subset_Iio_two_mul hS₁
          ((mem_numericalGaps _).mpr hnot)))
        (by by_contra hnot; exact hn (numericalGaps_subset_Iio_two_mul hS₂
          ((mem_numericalGaps _).mpr hnot)))
  calc numericalSemigroupGenusCount g
      ≤ ((Finset.range (2 * g)).powerset : Set (Finset ℕ)).ncard :=
        Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
    _ = 2 ^ (2 * g) := by rw [Set.ncard_coe_finset, Finset.card_powerset, Finset.card_range]

/-- The unique numerical semigroup of genus `0` is `⊤`. -/
theorem numericalSemigroupsOfGenus_zero : numericalSemigroupsOfGenus 0 = {⊤} := by
  ext S; simp only [mem_numericalSemigroupsOfGenus_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hS, hg⟩ ↦ (numericalGenus_eq_zero_iff hS).mp hg,
    fun hEq ↦ hEq ▸ ⟨isNumericalSemigroup_top, numericalGenus_top⟩⟩

/-- The unique numerical semigroup of genus `1` is `ordinaryNumericalSemigroup 1`. -/
theorem numericalSemigroupsOfGenus_one :
    numericalSemigroupsOfGenus 1 = {ordinaryNumericalSemigroup 1} := by
  ext S; rw [Set.mem_singleton_iff]
  refine ⟨fun hS ↦ eq_of_numericalGaps_eq ?_,
    fun hEq ↦ hEq ▸ ordinaryNumericalSemigroup_mem_numericalSemigroupsOfGenus 1⟩
  have hsub : S.numericalGaps ⊆ {1} := fun n hn ↦ by
    have hlt : n < 2 := numericalGaps_subset_Iio_two_mul hS hn
    have hn0 : n ≠ 0 := fun h0 ↦ ((mem_numericalGaps _).mp hn) (h0 ▸ S.zero_mem)
    rw [Set.mem_singleton_iff]; omega
  rw [Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_singleton, ← numericalGenus_def, hS.2])
    (Set.finite_singleton 1), numericalGaps_ordinaryNumericalSemigroup]
  ext n; simp only [Set.mem_singleton_iff, Set.mem_Icc]; omega

/-- The numerical semigroups of genus `2` are `ordinaryNumericalSemigroup 2` and `⟨2, 5⟩`. -/
theorem numericalSemigroupsOfGenus_two :
    numericalSemigroupsOfGenus 2 = {ordinaryNumericalSemigroup 2, closure {2, 5}} := by
  have h25_eq : ({2, 5} : Set ℕ) = {2, 2 * 2 + 1} := rfl
  ext S; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hS ↦ ?_, ?_⟩
  · have h1not : 1 ∉ S := fun h1 ↦ by
      have htop : S = ⊤ := top_unique fun n _ ↦ by simpa using S.nsmul_mem h1 n
      have hg := hS.2; rw [htop, numericalGenus_top] at hg; omega
    by_cases h2 : 2 ∈ S
    · right; apply eq_of_numericalGaps_eq
      have hsub : S.numericalGaps ⊆ ({1, 3} : Set ℕ) := fun n hn ↦ by
        have hlt : n < 4 := numericalGaps_subset_Iio_two_mul hS hn
        have hn0 : n ≠ 0 := fun h0 ↦ ((mem_numericalGaps _).mp hn) (h0 ▸ S.zero_mem)
        have hn2 : n ≠ 2 := fun hEq ↦ ((mem_numericalGaps _).mp hn) (hEq ▸ h2)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      rw [Set.eq_of_subset_of_ncard_le hsub
        (by rw [show ({1, 3} : Set ℕ).ncard = 2 by norm_num, ← numericalGenus_def, hS.2])
        ((Set.finite_singleton 3).insert 1), h25_eq, numericalGaps_closure_two_odd]
      ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Iio]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨0, by omega, h1.symm⟩) (fun h3 ↦ ⟨1, by omega, h3.symm⟩),
        fun ⟨_, _, _⟩ ↦ by omega⟩
    · left; apply eq_of_numericalGaps_eq
      have hsub : ({1, 2} : Set ℕ) ⊆ S.numericalGaps := by
        rintro n (rfl | rfl)
        · exact (mem_numericalGaps _).mpr h1not
        · exact (mem_numericalGaps _).mpr h2
      rw [← Set.eq_of_subset_of_ncard_le hsub
        (by rw [show ({1, 2} : Set ℕ).ncard = 2 by norm_num, ← numericalGenus_def, hS.2])
        hS.1.finite_numericalGaps, numericalGaps_ordinaryNumericalSemigroup]
      ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]; omega
  · rintro (rfl | rfl)
    · exact ordinaryNumericalSemigroup_mem_numericalSemigroupsOfGenus 2
    · rw [h25_eq]; exact ⟨isNumericalSemigroup_closure_two_odd 2, numericalGenus_closure_two_odd 2⟩

/-- `N(0) = 1`. -/
@[simp] theorem numericalSemigroupGenusCount_zero : numericalSemigroupGenusCount 0 = 1 := by
  rw [numericalSemigroupGenusCount_def, numericalSemigroupsOfGenus_zero, Set.ncard_singleton]

/-- `N(1) = 1`. -/
@[simp] theorem numericalSemigroupGenusCount_one : numericalSemigroupGenusCount 1 = 1 := by
  rw [numericalSemigroupGenusCount_def, numericalSemigroupsOfGenus_one, Set.ncard_singleton]

/-- `N(2) = 2`. -/
@[simp] theorem numericalSemigroupGenusCount_two : numericalSemigroupGenusCount 2 = 2 := by
  rw [numericalSemigroupGenusCount_def, numericalSemigroupsOfGenus_two]
  refine Set.ncard_pair fun hEq ↦ ?_
  have h2 : (2 : ℕ) ∈ closure ({2, 5} : Set ℕ) := subset_closure (by simp)
  rw [← hEq, mem_ordinaryNumericalSemigroup_iff] at h2; omega

/-- For `S ∈ 𝒮_g`, `S = S_g` iff `S` is disjoint from `[1, g]`. -/
theorem eq_ordinaryNumericalSemigroup_iff_disjoint {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) :
    S = ordinaryNumericalSemigroup g ↔ Disjoint (S : Set ℕ) (Set.Icc 1 g) := by
  refine ⟨?_, fun hdisj ↦ eq_of_numericalGaps_eq ?_⟩
  · rintro rfl; rw [Set.disjoint_left]; intro n hn hIcc
    rw [SetLike.mem_coe, mem_ordinaryNumericalSemigroup_iff] at hn
    rw [Set.mem_Icc] at hIcc; omega
  · have hsub : Set.Icc 1 g ⊆ S.numericalGaps :=
      fun _ hn ↦ (mem_numericalGaps _).mpr (Set.disjoint_right.mp hdisj hn)
    rw [← Set.eq_of_subset_of_ncard_le hsub
      (by rw [ncard_Icc_nat, ← numericalGenus_def, hS.2]; omega) hS.1.finite_numericalGaps,
      numericalGaps_ordinaryNumericalSemigroup]

/-- For `S ∈ 𝒮_g`, `S = S_g` iff `g + 1 ≤ S.numericalMultiplicity`. -/
theorem eq_ordinaryNumericalSemigroup_iff_multiplicity_ge {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) :
    S = ordinaryNumericalSemigroup g ↔ g + 1 ≤ S.numericalMultiplicity := by
  rw [eq_ordinaryNumericalSemigroup_iff_disjoint hS]
  refine ⟨fun hdisj ↦ ?_, fun hge ↦ Set.disjoint_left.mpr fun n hnS hIcc ↦ ?_⟩
  · have hnot : S.numericalMultiplicity ∉ Set.Icc 1 g :=
      Set.disjoint_left.mp hdisj (numericalMultiplicity_mem hS.1)
    have hpos := numericalMultiplicity_pos hS.1; rw [Set.mem_Icc] at hnot; omega
  · rw [Set.mem_Icc] at hIcc; have := numericalMultiplicity_le hnS (by omega); omega

/-- Any non-ordinary `S ∈ 𝒮_g` (`S ≠ S_g`) satisfies `S ≠ ⊤`, `m(S) ≤ g`, and `g < F(S)`. -/
theorem ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (hne : S ≠ ordinaryNumericalSemigroup g) :
    S ≠ ⊤ ∧ S.numericalMultiplicity ≤ g ∧ (g : ℤ) < S.numericalFrobenius := by
  have hm_lt := (eq_ordinaryNumericalSemigroup_iff_multiplicity_ge hS).not.mp hne
  have hm_pos := numericalMultiplicity_pos hS.1
  have hne_top : S ≠ ⊤ := fun hEq ↦ by
    have hg0 := hS.2; rw [hEq, numericalGenus_top] at hg0; omega
  refine ⟨hne_top, by omega, ?_⟩
  by_contra hF
  have hsub : S.numericalGaps ⊆ Set.Icc 1 g := fun n hn ↦ by
    have hn_not := (mem_numericalGaps _).mp hn
    have hn0 : n ≠ 0 := fun h0 ↦ hn_not (h0 ▸ S.zero_mem)
    exact ⟨by omega, by by_contra hgt; exact hn_not (mem_of_numericalFrobenius_lt hS.1 (by omega))⟩
  have hEq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [ncard_Icc_nat, ← numericalGenus_def, hS.2]; omega) (Set.finite_Icc 1 g)
  exact hne (eq_of_numericalGaps_eq (hEq.trans (numericalGaps_ordinaryNumericalSemigroup g).symm))

/-- Every `S ∈ numericalSemigroupsOfGenus g` satisfies `S.numericalMultiplicity ≤ g + 1`. -/
theorem numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) : S.numericalMultiplicity ≤ g + 1 := by
  have hmpos := numericalMultiplicity_pos hS.1
  have hsub : Set.Icc 1 (S.numericalMultiplicity - 1) ⊆ S.numericalGaps := fun n hn ↦ by
    rw [Set.mem_Icc] at hn
    exact (mem_numericalGaps _).mpr fun hnS ↦
      absurd (numericalMultiplicity_le hnS (by omega)) (by omega)
  have hcard := Set.ncard_le_ncard hsub hS.1.finite_numericalGaps
  rw [ncard_Icc_nat, ← numericalGenus_def, hS.2] at hcard; omega

/-- Every `S ∈ numericalSemigroupsOfGenus g` satisfies `S.minimalGenerators.ncard ≤ g + 1`. -/
theorem ncard_minimalGenerators_le_of_mem_numericalSemigroupsOfGenus {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) : S.minimalGenerators.ncard ≤ g + 1 :=
  (ncard_minimalGenerators_le_numericalMultiplicity hS.1).trans
    (numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hS)

/-- Every `S ∈ numericalSemigroupsOfGenus g` satisfies `S.numericalEffectivity ≤ g + 1`. -/
theorem numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) : S.numericalEffectivity ≤ g + 1 :=
  (Set.ncard_le_ncard (effectiveGenerators_subset_minimalGenerators S)
    S.finite_minimalGenerators).trans
    (ncard_minimalGenerators_le_of_mem_numericalSemigroupsOfGenus hS)

/-- For `g + 1 < h`, `numericalEffectivityCount g h = 0`. -/
theorem numericalEffectivityCount_eq_zero_of_gt {g h : ℕ} (hh : g + 1 < h) :
    numericalEffectivityCount g h = 0 := by
  rw [numericalEffectivityCount_def, show {S ∈ numericalSemigroupsOfGenus g |
      S.numericalEffectivity = h} = ∅ from by
    ext S; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hS; have := numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus hS; omega]
  exact Set.ncard_empty _

/-- Adjoining `F(T)` to a proper numerical semigroup `T` produces `T ∪ {F(T)}` (else `T`). -/
def adjoinFrobenius (T : AddSubmonoid ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n ∈ T ∨ (T.IsNumericalSemigroup ∧ T ≠ ⊤ ∧ n = T.numericalFrobenius.toNat)}
  zero_mem' := Or.inl T.zero_mem
  add_mem' := by
    intro a b ha hb; simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa only [zero_add] using hb
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa only [add_zero] using ha
      · rcases ha with haT | ⟨hT, hne, rfl⟩
        · rcases hb with hbT | ⟨hT, hne, rfl⟩
          · exact Or.inl (T.add_mem haT hbT)
          · have := numericalFrobenius_nonneg hT hne
            exact Or.inl (mem_of_numericalFrobenius_lt hT (by omega))
        · have := numericalFrobenius_nonneg hT hne
          exact Or.inl (mem_of_numericalFrobenius_lt hT (by omega))

/-- Membership characterization for `AddSubmonoid.adjoinFrobenius`. -/
@[simp, grind =] theorem mem_adjoinFrobenius_iff {T : AddSubmonoid ℕ} {n : ℕ} :
    n ∈ adjoinFrobenius T ↔
      n ∈ T ∨ (T.IsNumericalSemigroup ∧ T ≠ ⊤ ∧ n = T.numericalFrobenius.toNat) := Iff.rfl

/-- When `T` is a proper numerical semigroup, `(adjoinFrobenius T : Set ℕ) = T ∪ {F(T)}`. -/
theorem coe_adjoinFrobenius_of_ne_top {T : AddSubmonoid ℕ} (hT : T.IsNumericalSemigroup)
    (hne : T ≠ ⊤) : (adjoinFrobenius T : Set ℕ) = (T : Set ℕ) ∪ {T.numericalFrobenius.toNat} := by
  ext n; simp only [SetLike.mem_coe, mem_adjoinFrobenius_iff, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp_right fun ⟨_, _, hEq⟩ ↦ hEq, fun h ↦ h.imp_right fun hEq ↦ ⟨hT, hne, hEq⟩⟩

/-- Removing `s ∈ S.minimalGenerators` produces the submonoid `S \ {s}` (else `S`). -/
def eraseMinimalGenerator (S : AddSubmonoid ℕ) (s : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n ∈ S ∧ (s ∈ S.minimalGenerators → n ≠ s)}
  zero_mem' := ⟨S.zero_mem, fun hs h0 ↦ S.zero_notMem_minimalGenerators (h0 ▸ hs)⟩
  add_mem' := by
    rintro a b ⟨haS, ha⟩ ⟨hbS, hb⟩; refine ⟨S.add_mem haS hbS, fun hs hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact hb hs (by simpa only [zero_add] using hab)
    · rcases eq_or_ne b 0 with rfl | hb0
      · exact ha hs (by simpa only [add_zero] using hab)
      · exact ((isMinimalGenerator_iff S s).mp ((S.mem_minimalGenerators_iff).mp hs)).2.2
          a haS b hbS (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0) hab.symm

/-- Membership characterization for `AddSubmonoid.eraseMinimalGenerator`. -/
@[simp, grind =] theorem mem_eraseMinimalGenerator_iff {S : AddSubmonoid ℕ} {s n : ℕ} :
    n ∈ eraseMinimalGenerator S s ↔ n ∈ S ∧ (s ∈ S.minimalGenerators → n ≠ s) := Iff.rfl

/-- When `s ∈ S.minimalGenerators`, `(eraseMinimalGenerator S s : Set ℕ) = (S : Set ℕ) \ {s}`. -/
theorem coe_eraseMinimalGenerator_of_mem {S : AddSubmonoid ℕ} {s : ℕ}
    (hs : s ∈ S.minimalGenerators) : (eraseMinimalGenerator S s : Set ℕ) = (S : Set ℕ) \ {s} := by
  ext n; simp only [SetLike.mem_coe, mem_eraseMinimalGenerator_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, hs, forall_const]

/-- Adjoining `F(T)` to `T ∈ 𝒮_{g+1}` produces `S ∈ 𝒮_g` with `F(T) ∈ eg(S)`. -/
theorem adjoinFrobenius_mem_and_toNat_mem_effectiveGenerators {g : ℕ} {T : AddSubmonoid ℕ}
    (hT : T ∈ numericalSemigroupsOfGenus (g + 1)) :
    adjoinFrobenius T ∈ numericalSemigroupsOfGenus g ∧
      T.numericalFrobenius.toNat ∈ (adjoinFrobenius T).effectiveGenerators := by
  have hne : T ≠ ⊤ := fun hEq ↦ by have hg := hT.2; rw [hEq, numericalGenus_top] at hg; omega
  have hnn : 0 ≤ T.numericalFrobenius := numericalFrobenius_nonneg hT.1 hne
  have hF_not : T.numericalFrobenius.toNat ∉ T := numericalFrobenius_toNat_notMem hT.1 hne
  have hF_pos : 0 < T.numericalFrobenius.toNat :=
    Nat.pos_of_ne_zero fun h0 ↦ hF_not (h0 ▸ T.zero_mem)
  have hgaps : (adjoinFrobenius T).numericalGaps =
      T.numericalGaps \ {T.numericalFrobenius.toNat} := by
    ext n; simp only [mem_numericalGaps, mem_adjoinFrobenius_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, not_or]
    exact and_congr_right fun _ ↦ ⟨fun h hEq ↦ h ⟨hT.1, hne, hEq⟩, fun h ⟨_, _, hEq⟩ ↦ h hEq⟩
  have hS_num := isNumericalSemigroup_of_finite_numericalGaps
    (hgaps ▸ hT.1.finite_numericalGaps.sdiff)
  have hS_gen : (adjoinFrobenius T).numericalGenus = g := by
    rw [numericalGenus_def, hgaps,
      Set.ncard_sdiff_singleton_of_mem ((mem_numericalGaps _).mpr hF_not),
      ← numericalGenus_def, hT.2]; omega
  refine ⟨⟨hS_num, hS_gen⟩, ?_⟩
  rw [mem_effectiveGenerators_iff, mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨⟨mem_adjoinFrobenius_iff.mpr (Or.inr ⟨hT.1, hne, rfl⟩), hF_pos, ?_⟩, ?_⟩
  · intro a ha b hb _ _ hsum
    have haT : a ∈ T := (mem_adjoinFrobenius_iff.mp ha).resolve_right fun ⟨_, _, hEq⟩ ↦ by omega
    have hbT : b ∈ T := (mem_adjoinFrobenius_iff.mp hb).resolve_right fun ⟨_, _, hEq⟩ ↦ by omega
    exact hF_not (hsum.symm ▸ T.add_mem haT hbT)
  · have hcond : (adjoinFrobenius T).numericalConductor ≤ T.numericalFrobenius.toNat := by
      rw [numericalConductor_le_iff hS_num]; intro n hn; rw [mem_adjoinFrobenius_iff]
      rcases eq_or_lt_of_le hn with rfl | hlt
      · exact Or.inr ⟨hT.1, hne, rfl⟩
      · exact Or.inl (mem_of_numericalFrobenius_lt hT.1 (by omega))
    have h1 := numericalFrobenius_add_one (adjoinFrobenius T); omega

/-- Removing `s ∈ eg(S)` from `S ∈ 𝒮_g` produces `S \ {s} ∈ 𝒮_{g+1}` with Frobenius number `s`. -/
theorem eraseMinimalGenerator_mem_and_numericalFrobenius_eq {g s : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (hs : s ∈ S.effectiveGenerators) :
    eraseMinimalGenerator S s ∈ numericalSemigroupsOfGenus (g + 1) ∧
      (eraseMinimalGenerator S s).numericalFrobenius = (s : ℤ) := by
  have hs_min : s ∈ S.minimalGenerators := hs.1
  have hs_mem : s ∈ S := minimalGenerators_subset S hs_min
  have hs_gt : S.numericalFrobenius < (s : ℤ) := hs.2
  have hgaps : (eraseMinimalGenerator S s).numericalGaps = insert s S.numericalGaps := by
    ext n; simp only [mem_numericalGaps, mem_eraseMinimalGenerator_iff, hs_min, forall_const,
      Set.mem_insert_iff]
    by_cases hns : n = s
    · subst hns; simp [hs_mem]
    · simp [hns]
  have hT_num := isNumericalSemigroup_of_finite_numericalGaps
    (hgaps ▸ hS.1.finite_numericalGaps.insert s)
  have hT_gen : (eraseMinimalGenerator S s).numericalGenus = g + 1 := by
    rw [numericalGenus_def, hgaps,
      Set.ncard_insert_of_notMem (fun hn ↦ ((mem_numericalGaps _).mp hn) hs_mem)
        hS.1.finite_numericalGaps, ← numericalGenus_def, hS.2]
  refine ⟨⟨hT_num, hT_gen⟩, (numericalFrobenius_eq_natCast_iff _ s).mpr ⟨by simp [hs_min], ?_⟩⟩
  intro k hk; exact mem_eraseMinimalGenerator_iff.mpr
    ⟨mem_of_numericalFrobenius_lt hS.1 (by omega), fun _ ↦ by omega⟩

private lemma eraseMinimalGenerator_adjoinFrobenius {g : ℕ} {T : AddSubmonoid ℕ}
    (hT : T ∈ numericalSemigroupsOfGenus (g + 1)) :
    eraseMinimalGenerator (adjoinFrobenius T) T.numericalFrobenius.toNat = T := by
  have hstep := adjoinFrobenius_mem_and_toNat_mem_effectiveGenerators hT
  have hne : T ≠ ⊤ := fun hEq ↦ by have hg := hT.2; rw [hEq, numericalGenus_top] at hg; omega
  have hF_not : T.numericalFrobenius.toNat ∉ T := numericalFrobenius_toNat_notMem hT.1 hne
  apply SetLike.ext'
  rw [coe_eraseMinimalGenerator_of_mem hstep.2.1, coe_adjoinFrobenius_of_ne_top hT.1 hne]
  ext n; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, SetLike.mem_coe]
  exact ⟨fun ⟨hn, hneF⟩ ↦ hn.resolve_right hneF,
    fun hnT ↦ ⟨Or.inl hnT, fun hEq ↦ hF_not (hEq ▸ hnT)⟩⟩

private lemma adjoinFrobenius_eraseMinimalGenerator {g s : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (hs : s ∈ S.effectiveGenerators) :
    adjoinFrobenius (eraseMinimalGenerator S s) = S := by
  have hstep := eraseMinimalGenerator_mem_and_numericalFrobenius_eq hS hs
  have hne : eraseMinimalGenerator S s ≠ ⊤ := fun hEq ↦ by
    have hg := hstep.1.2; rw [hEq, numericalGenus_top] at hg; omega
  apply SetLike.ext'
  rw [coe_adjoinFrobenius_of_ne_top hstep.1.1 hne, coe_eraseMinimalGenerator_of_mem hs.1, hstep.2,
    Int.toNat_natCast]
  exact Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr (minimalGenerators_subset S hs.1))

/-- The **semigroup tree bijection** `(S, s) ↦ S \ {s}` identifying `(Σ S : 𝒮_g, eg(S))` with
`𝒮_{g+1}`, with inverse `T ↦ (T ∪ {F(T)}, F(T))`. -/
noncomputable def semigroupTreeEquiv (g : ℕ) :
    (Σ S : numericalSemigroupsOfGenus g, S.val.effectiveGenerators) ≃
      numericalSemigroupsOfGenus (g + 1) where
  toFun p := ⟨eraseMinimalGenerator p.1.val p.2.val,
    (eraseMinimalGenerator_mem_and_numericalFrobenius_eq p.1.property p.2.property).1⟩
  invFun T := ⟨⟨adjoinFrobenius T.val,
      (adjoinFrobenius_mem_and_toNat_mem_effectiveGenerators T.property).1⟩,
    ⟨T.val.numericalFrobenius.toNat,
      (adjoinFrobenius_mem_and_toNat_mem_effectiveGenerators T.property).2⟩⟩
  left_inv := by
    rintro ⟨⟨S, hS⟩, ⟨s, hs⟩⟩
    have hstep := eraseMinimalGenerator_mem_and_numericalFrobenius_eq hS hs
    have hS_eq := adjoinFrobenius_eraseMinimalGenerator hS hs
    have hs_eq : (eraseMinimalGenerator S s).numericalFrobenius.toNat = s := by
      rw [hstep.2, Int.toNat_natCast]
    refine Sigma.ext (Subtype.ext hS_eq) ((Subtype.heq_iff_coe_eq ?_).mpr hs_eq)
    intro x
    change x ∈ (eraseMinimalGenerator S s).adjoinFrobenius.effectiveGenerators ↔
      x ∈ S.effectiveGenerators
    rw [hS_eq]
  right_inv := by rintro ⟨T, hT⟩; exact Subtype.ext (eraseMinimalGenerator_adjoinFrobenius hT)

/-- Forward evaluation of `AddSubmonoid.semigroupTreeEquiv`. -/
@[simp, grind =] theorem semigroupTreeEquiv_apply (g : ℕ)
    (p : Σ S : numericalSemigroupsOfGenus g, S.val.effectiveGenerators) :
    (semigroupTreeEquiv g p : AddSubmonoid ℕ) = eraseMinimalGenerator p.1.val p.2.val := rfl

/-- Inverse evaluation of `AddSubmonoid.semigroupTreeEquiv`. -/
@[simp, grind =] theorem semigroupTreeEquiv_symm_apply (g : ℕ)
    (T : numericalSemigroupsOfGenus (g + 1)) :
    (semigroupTreeEquiv g).symm T =
      ⟨⟨adjoinFrobenius T.val,
          (adjoinFrobenius_mem_and_toNat_mem_effectiveGenerators T.property).1⟩,
        ⟨T.val.numericalFrobenius.toNat,
          (adjoinFrobenius_mem_and_toNat_mem_effectiveGenerators T.property).2⟩⟩ := rfl

/-- Summing effectivities over `S ∈ 𝒮_g` counts `𝒮_{g+1}` (`∑_{S ∈ 𝒮_g} h(S) = N(g + 1)`). -/
theorem sum_numericalEffectivity_eq_genusCount_succ (g : ℕ) :
    ∑ S ∈ (finite_numericalSemigroupsOfGenus g).toFinset, S.numericalEffectivity =
      numericalSemigroupGenusCount (g + 1) := by
  classical
  have heff : ∀ S : AddSubmonoid ℕ,
      S.numericalEffectivity = (finite_effectiveGenerators S).toFinset.card := fun S ↦ by
    rw [numericalEffectivity_def, Set.ncard_eq_toFinset_card _ (finite_effectiveGenerators S)]
  simp_rw [heff]
  rw [← Finset.card_sigma, numericalSemigroupGenusCount_def,
    Set.ncard_eq_toFinset_card _ (finite_numericalSemigroupsOfGenus (g + 1))]
  refine Finset.card_bij (fun p _ ↦ eraseMinimalGenerator p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
    exact (finite_numericalSemigroupsOfGenus (g + 1)).mem_toFinset.mpr
      (eraseMinimalGenerator_mem_and_numericalFrobenius_eq hp.1 hp.2).1
  · intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp₁ hp₂
    have hfst : p₁.1 = p₂.1 := by
      rw [← adjoinFrobenius_eraseMinimalGenerator hp₁.1 hp₁.2,
        ← adjoinFrobenius_eraseMinimalGenerator hp₂.1 hp₂.2, hEq]
    have hFc : ((p₁.2 : ℕ) : ℤ) = (p₂.2 : ℤ) := by
      rw [← (eraseMinimalGenerator_mem_and_numericalFrobenius_eq hp₁.1 hp₁.2).2,
        ← (eraseMinimalGenerator_mem_and_numericalFrobenius_eq hp₂.1 hp₂.2).2, hEq]
    exact Sigma.ext hfst (heq_of_eq (Nat.cast_injective hFc))
  · intro T hT
    have hTm := (finite_numericalSemigroupsOfGenus (g + 1)).mem_toFinset.mp hT
    refine ⟨⟨adjoinFrobenius T, T.numericalFrobenius.toNat⟩, ?_,
      eraseMinimalGenerator_adjoinFrobenius hTm⟩
    rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact adjoinFrobenius_mem_and_toNat_mem_effectiveGenerators hTm

/-- Partitioning `𝒮_g` by effectivity `h ∈ [0, g + 1]` sums to `N(g)`. -/
theorem sum_numericalEffectivityCount (g : ℕ) :
    ∑ h ∈ Finset.range (g + 2), numericalEffectivityCount g h =
      numericalSemigroupGenusCount g :=
  sum_fiberwise_ncard (finite_numericalSemigroupsOfGenus g) numericalEffectivity
    fun _ hS ↦ Nat.lt_succ_of_le (numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus hS)

/-- Weighted effectivity sum identity `∑_{h=0}^{g+1} h t(g, h) = N(g + 1)`. -/
theorem sum_mul_numericalEffectivityCount (g : ℕ) :
    ∑ h ∈ Finset.range (g + 2), h * numericalEffectivityCount g h =
      numericalSemigroupGenusCount (g + 1) := by
  classical
  rw [← sum_numericalEffectivity_eq_genusCount_succ]
  set Fg := (finite_numericalSemigroupsOfGenus g).toFinset
  have hmaps : ∀ S ∈ Fg, S.numericalEffectivity ∈ Finset.range (g + 2) := fun S hS ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus
        ((finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hS)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hsum : ∑ S ∈ Fg with S.numericalEffectivity = h, S.numericalEffectivity =
      (Fg.filter (fun S ↦ S.numericalEffectivity = h)).card * h := by
    calc ∑ S ∈ Fg with S.numericalEffectivity = h, S.numericalEffectivity
        = ∑ S ∈ Fg with S.numericalEffectivity = h, h :=
          Finset.sum_congr rfl fun S hS ↦ (Finset.mem_filter.mp hS).2
      _ = (Fg.filter (fun S ↦ S.numericalEffectivity = h)).card * h := by
          rw [Finset.sum_const, smul_eq_mul]
  have hcard : numericalEffectivityCount g h =
      (Fg.filter (fun S ↦ S.numericalEffectivity = h)).card := by
    rw [numericalEffectivityCount_def,
      Set.ncard_eq_toFinset_card _ ((finite_numericalSemigroupsOfGenus g).subset
        (Set.sep_subset _ _))]
    congr 1; ext S; simp only [Set.Finite.mem_toFinset, Set.mem_sep_iff, Finset.mem_filter, Fg]
  rw [hsum, hcard, mul_comm]

end SemigroupTreeAndFiniteness

section OrdinarizationTransform

/-- Bras-Amorós's **ordinarization step** `𝒪(S)`: `(S \ {m(S)}) ∪ {F(S)}` for non-ordinary
numerical semigroups `S ≠ S_{g(S)}`, and `S` otherwise. -/
noncomputable def ordinarizationStep (S : AddSubmonoid ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ |
    (n ∈ S ∧ ((S.IsNumericalSemigroup ∧ S ≠ ordinaryNumericalSemigroup S.numericalGenus) →
      n ≠ S.numericalMultiplicity)) ∨
    ((S.IsNumericalSemigroup ∧ S ≠ ordinaryNumericalSemigroup S.numericalGenus) ∧
      n = S.numericalFrobenius.toNat)}
  zero_mem' := Or.inl ⟨S.zero_mem, fun ⟨hS, _⟩ ↦ (numericalMultiplicity_pos hS).ne⟩
  add_mem' := by
    intro a b ha hb; simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases hP : S.IsNumericalSemigroup ∧ S ≠ ordinaryNumericalSemigroup S.numericalGenus
    · rw [eq_true hP] at ha hb ⊢
      simp only [forall_const, true_and] at ha hb ⊢
      have hinfo := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hP.1, rfl⟩ hP.2
      have hm_pos := numericalMultiplicity_pos hP.1
      have hnn := numericalFrobenius_nonneg hP.1 hinfo.1
      rcases eq_or_ne a 0 with rfl | ha0
      · simpa only [zero_add] using hb
      · rcases eq_or_ne b 0 with rfl | hb0
        · simpa only [add_zero] using ha
        · have hgt : ∀ x : ℕ, x ≠ 0 →
              ((x ∈ S ∧ x ≠ S.numericalMultiplicity) ∨ x = S.numericalFrobenius.toNat) →
              S.numericalMultiplicity < x := by
            rintro x hx0 (⟨hxS, _⟩ | rfl)
            · have := numericalMultiplicity_le hxS (Nat.pos_of_ne_zero hx0); omega
            · omega
          have ha_gt := hgt a ha0 ha; have hb_gt := hgt b hb0 hb
          have habS : a + b ∈ S := by
            rcases ha with ⟨haS, _⟩ | rfl <;> rcases hb with ⟨hbS, _⟩ | rfl
            · exact S.add_mem haS hbS
            all_goals exact mem_of_numericalFrobenius_lt hP.1 (by omega)
          exact Or.inl ⟨habS, by omega⟩
    · rw [eq_false hP] at ha hb ⊢
      simp only [IsEmpty.forall_iff, and_true, false_and, or_false] at ha hb ⊢
      exact S.add_mem ha hb

/-- For non-ordinary `S`, `(S.ordinarizationStep : Set ℕ) = (S \ {m(S)}) ∪ {F(S)}`. -/
theorem coe_ordinarizationStep_of_ne {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ordinaryNumericalSemigroup S.numericalGenus) :
    (S.ordinarizationStep : Set ℕ) =
      ((S : Set ℕ) \ {S.numericalMultiplicity}) ∪ {S.numericalFrobenius.toNat} := by
  have hP : S.IsNumericalSemigroup ∧ S ≠ ordinaryNumericalSemigroup S.numericalGenus := ⟨hS, hne⟩
  ext n; change ((n ∈ S ∧ (_ → _)) ∨ (_ ∧ _)) ↔ _; rw [eq_true hP]
  simp only [forall_const, true_and, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
    SetLike.mem_coe]

private lemma ordinarizationStep_of_not {S : AddSubmonoid ℕ}
    (h : ¬ (S.IsNumericalSemigroup ∧ S ≠ ordinaryNumericalSemigroup S.numericalGenus)) :
    S.ordinarizationStep = S := by
  ext n; change ((n ∈ S ∧ (_ → _)) ∨ (_ ∧ _)) ↔ _; rw [eq_false h]
  simp only [IsEmpty.forall_iff, and_true, false_and, or_false]

/-- `ordinaryNumericalSemigroup g` is a fixed point of `ordinarizationStep`. -/
@[simp] theorem ordinarizationStep_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).ordinarizationStep = ordinaryNumericalSemigroup g :=
  ordinarizationStep_of_not fun ⟨_, hne⟩ ↦
    hne (by rw [numericalGenus_ordinaryNumericalSemigroup])

private lemma numericalGaps_ordinarizationStep_of_ne {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ordinaryNumericalSemigroup S.numericalGenus) :
    S.ordinarizationStep.numericalGaps =
      insert S.numericalMultiplicity (S.numericalGaps \ {S.numericalFrobenius.toNat}) := by
  have hinfo := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hS, rfl⟩ hne
  have hnn := numericalFrobenius_nonneg hS hinfo.1
  have hm_ne_F : S.numericalMultiplicity ≠ S.numericalFrobenius.toNat := by omega
  have hmS : S.numericalMultiplicity ∈ S := numericalMultiplicity_mem hS
  ext n; have hcoe := Set.ext_iff.mp (coe_ordinarizationStep_of_ne hS hne) n
  simp only [SetLike.mem_coe, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hcoe
  simp only [mem_numericalGaps, hcoe, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hnm : n = S.numericalMultiplicity
  · subst hnm; simp [hm_ne_F]
  · by_cases hnF : n = S.numericalFrobenius.toNat
    · subst hnF; simp [hm_ne_F.symm]
    · simp [hnm, hnF]

/-- `ordinarizationStep` preserves `IsNumericalSemigroup`. -/
theorem isNumericalSemigroup_ordinarizationStep {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.ordinarizationStep.IsNumericalSemigroup := by
  by_cases hne : S = ordinaryNumericalSemigroup S.numericalGenus
  · rwa [ordinarizationStep_of_not fun ⟨_, h⟩ ↦ h hne]
  · exact isNumericalSemigroup_of_finite_numericalGaps
      (numericalGaps_ordinarizationStep_of_ne hS hne ▸ hS.finite_numericalGaps.sdiff.insert _)

/-- `ordinarizationStep` preserves `numericalGenus`. -/
@[simp] theorem numericalGenus_ordinarizationStep (S : AddSubmonoid ℕ) :
    S.ordinarizationStep.numericalGenus = S.numericalGenus := by
  by_cases hP : S.IsNumericalSemigroup ∧ S ≠ ordinaryNumericalSemigroup S.numericalGenus
  · obtain ⟨hS, hne⟩ := hP
    have hinfo := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hS, rfl⟩ hne
    have hF_not := numericalFrobenius_toNat_notMem hS hinfo.1
    have hm_not : S.numericalMultiplicity ∉ S.numericalGaps \ {S.numericalFrobenius.toNat} :=
      fun ⟨hgap, _⟩ ↦ ((mem_numericalGaps _).mp hgap) (numericalMultiplicity_mem hS)
    have hpos : 1 ≤ S.numericalGaps.ncard := (Set.ncard_pos hS.finite_numericalGaps).mpr
      ⟨S.numericalFrobenius.toNat, (mem_numericalGaps _).mpr hF_not⟩
    simp_rw [numericalGenus_def]
    rw [numericalGaps_ordinarizationStep_of_ne hS hne,
      Set.ncard_insert_of_notMem hm_not hS.finite_numericalGaps.sdiff,
      Set.ncard_sdiff_singleton_of_mem ((mem_numericalGaps _).mpr hF_not)]; omega
  · rw [ordinarizationStep_of_not hP]

/-- For non-ordinary `S`, `m(S) < m(𝒪(S))`. -/
theorem numericalMultiplicity_lt_ordinarizationStep {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ordinaryNumericalSemigroup S.numericalGenus) :
    S.numericalMultiplicity < S.ordinarizationStep.numericalMultiplicity := by
  have hS' := isNumericalSemigroup_ordinarizationStep hS
  have hinfo := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hS, rfl⟩ hne
  have hnn := numericalFrobenius_nonneg hS hinfo.1
  have hm' : S.ordinarizationStep.numericalMultiplicity ∈ (S.ordinarizationStep : Set ℕ) :=
    numericalMultiplicity_mem hS'
  rw [coe_ordinarizationStep_of_ne hS hne, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
    SetLike.mem_coe] at hm'
  rcases hm' with ⟨hm'S, _⟩ | hm'F
  · have := numericalMultiplicity_le hm'S (numericalMultiplicity_pos hS'); omega
  · rw [hm'F]; omega

/-- For non-ordinary `S`, `F(𝒪(S)) < F(S)`. -/
theorem numericalFrobenius_ordinarizationStep_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ordinaryNumericalSemigroup S.numericalGenus) :
    S.ordinarizationStep.numericalFrobenius < S.numericalFrobenius := by
  have hS' := isNumericalSemigroup_ordinarizationStep hS
  have hinfo := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hS, rfl⟩ hne
  have hnn := numericalFrobenius_nonneg hS hinfo.1
  have hcond : S.ordinarizationStep.numericalConductor ≤ S.numericalFrobenius.toNat := by
    rw [numericalConductor_le_iff hS']; intro n hn; change n ∈ (S.ordinarizationStep : Set ℕ)
    rw [coe_ordinarizationStep_of_ne hS hne, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      SetLike.mem_coe]
    exact (eq_or_lt_of_le hn).elim (fun hEq ↦ Or.inr hEq.symm)
      fun _ ↦ Or.inl ⟨mem_of_numericalFrobenius_lt hS (by omega), by omega⟩
  have h1 := numericalFrobenius_add_one S.ordinarizationStep; omega

/-- For non-ordinary `S`, `𝒪(S) ∩ [1, g(S)] = (S ∩ [1, g(S)]) \ {m(S)}`. -/
theorem inter_Icc_ordinarizationStep {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ordinaryNumericalSemigroup S.numericalGenus) :
    (S.ordinarizationStep : Set ℕ) ∩ Set.Icc 1 S.numericalGenus =
      ((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus) \ {S.numericalMultiplicity} := by
  have hinfo := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hS, rfl⟩ hne
  have hnn := numericalFrobenius_nonneg hS hinfo.1
  rw [coe_ordinarizationStep_of_ne hS hne]; ext n
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
    SetLike.mem_coe, Set.mem_Icc]
  exact ⟨fun ⟨h, h1, hg⟩ ↦ h.elim (fun ⟨hnS, hnm⟩ ↦ ⟨⟨hnS, h1, hg⟩, hnm⟩) (fun _ ↦ by omega),
    fun ⟨⟨hnS, h1, hg⟩, hnm⟩ ↦ ⟨Or.inl ⟨hnS, hnm⟩, h1, hg⟩⟩

/-- `S'` is a child of `S` in the ordinarization tree `𝒯_g`. -/
def IsOrdinarizationChild (S S' : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ S'.IsNumericalSemigroup ∧ S'.numericalGenus = S.numericalGenus ∧
    S' ≠ ordinaryNumericalSemigroup S.numericalGenus ∧ S'.ordinarizationStep = S

/-- Definitional characterization of `AddSubmonoid.IsOrdinarizationChild`. -/
theorem isOrdinarizationChild_def (S S' : AddSubmonoid ℕ) :
    IsOrdinarizationChild S S' ↔
      S.IsNumericalSemigroup ∧ S'.IsNumericalSemigroup ∧ S'.numericalGenus = S.numericalGenus ∧
        S' ≠ ordinaryNumericalSemigroup S.numericalGenus ∧ S'.ordinarizationStep = S := Iff.rfl

/-- For `S, S' ∈ 𝒮_g`, `IsOrdinarizationChild S S'` iff `S' ≠ S_g` and
`((S' ∪ {F(S')}) \ {m(S')}) = S`. -/
theorem isOrdinarizationChild_iff_coe {g : ℕ} {S S' : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (hS' : S' ∈ numericalSemigroupsOfGenus g) :
    IsOrdinarizationChild S S' ↔
      S' ≠ ordinaryNumericalSemigroup g ∧
        ((S' : Set ℕ) ∪ {S'.numericalFrobenius.toNat}) \ {S'.numericalMultiplicity} =
          (S : Set ℕ) := by
  rw [isOrdinarizationChild_def]
  have hgEq : S'.numericalGenus = S.numericalGenus := by rw [hS'.2, hS.2]
  simp only [hS.1, hS'.1, hgEq, hS.2, true_and]
  refine and_congr_right fun hne ↦ ?_
  have hne' : S' ≠ ordinaryNumericalSemigroup S'.numericalGenus := by rwa [hS'.2]
  have hinfo := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary hS' hne
  have hnn := numericalFrobenius_nonneg hS'.1 hinfo.1
  have hF_ne_m : S'.numericalFrobenius.toNat ≠ S'.numericalMultiplicity := by omega
  rw [← SetLike.coe_set_eq, coe_ordinarizationStep_of_ne hS'.1 hne']
  suffices ((S' : Set ℕ) \ {S'.numericalMultiplicity}) ∪ {S'.numericalFrobenius.toNat} =
      ((S' : Set ℕ) ∪ {S'.numericalFrobenius.toNat}) \ {S'.numericalMultiplicity} by rw [this]
  ext n; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe]
  exact ⟨fun h ↦ h.elim (fun ⟨hn, hnm⟩ ↦ ⟨Or.inl hn, hnm⟩) (fun hEq ↦ ⟨Or.inr hEq, hEq ▸ hF_ne_m⟩),
    fun ⟨h, hnm⟩ ↦ h.elim (fun hn ↦ Or.inl ⟨hn, hnm⟩) Or.inr⟩

private lemma iterate_ordinarizationStep_eq_and_ne :
    ∀ (n : ℕ) {S : AddSubmonoid ℕ}, S.IsNumericalSemigroup →
      ((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus).ncard = n →
      ordinarizationStep^[n] S = ordinaryNumericalSemigroup S.numericalGenus ∧
        ∀ j < n, ordinarizationStep^[j] S ≠ ordinaryNumericalSemigroup S.numericalGenus
  | 0, S, hS, hcard => by
    have hfin : ((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus).Finite :=
      (Set.finite_Icc 1 S.numericalGenus).subset Set.inter_subset_right
    have hdisj := Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero hfin).mp hcard)
    exact ⟨(eq_ordinaryNumericalSemigroup_iff_disjoint ⟨hS, rfl⟩).mpr hdisj,
      fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | n + 1, S, hS, hcard => by
    have hne : S ≠ ordinaryNumericalSemigroup S.numericalGenus := fun hEq ↦ by
      have hdisj := (eq_ordinaryNumericalSemigroup_iff_disjoint ⟨hS, rfl⟩).mp hEq
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.ncard_empty] at hcard; omega
    have hinfo := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hS, rfl⟩ hne
    have hm_mem : S.numericalMultiplicity ∈ (S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus :=
      ⟨numericalMultiplicity_mem hS, numericalMultiplicity_pos hS, hinfo.2.1⟩
    have hcard' :
        ((S.ordinarizationStep : Set ℕ) ∩ Set.Icc 1 S.ordinarizationStep.numericalGenus).ncard =
          n := by
      rw [numericalGenus_ordinarizationStep, inter_Icc_ordinarizationStep hS hne,
        Set.ncard_sdiff_singleton_of_mem hm_mem, hcard]; omega
    have ih := iterate_ordinarizationStep_eq_and_ne n
      (isNumericalSemigroup_ordinarizationStep hS) hcard'
    rw [numericalGenus_ordinarizationStep] at ih
    refine ⟨by simpa only [Function.iterate_succ_apply] using ih.1, fun j hj ↦ ?_⟩
    rcases j with _ | j
    · exact hne
    · simpa only [Function.iterate_succ_apply] using ih.2 j (Nat.lt_of_succ_lt_succ hj)

/-- Iterating `ordinarizationStep` on any numerical semigroup `S` reaches `S_{g(S)}`. -/
theorem exists_iterate_ordinarizationStep_eq {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ∃ k : ℕ, ordinarizationStep^[k] S = ordinaryNumericalSemigroup S.numericalGenus :=
  ⟨((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus).ncard,
    (iterate_ordinarizationStep_eq_and_ne _ hS rfl).1⟩

/-- The **ordinarization number** `r(S)` of `S`, defined via `Nat.find` when `S` is a numerical
semigroup and `0` otherwise. -/
noncomputable def ordinarizationNumber (S : AddSubmonoid ℕ) : ℕ := by
  classical
  exact if hS : S.IsNumericalSemigroup then Nat.find (exists_iterate_ordinarizationStep_eq hS)
    else 0

/-- Definitional characterization of `AddSubmonoid.ordinarizationNumber`. -/
theorem ordinarizationNumber_def (S : AddSubmonoid ℕ) :
    S.ordinarizationNumber =
      @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
        (fun hS ↦ @Nat.find _ (Classical.decPred _) (exists_iterate_ordinarizationStep_eq hS))
        (fun _ ↦ 0) := rfl

private lemma ordinarizationNumber_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.ordinarizationNumber =
      @Nat.find _ (Classical.decPred _) (exists_iterate_ordinarizationStep_eq hS) := by
  rw [ordinarizationNumber_def]; simp only [hS, ↓reduceDIte]

/-- Iterating `ordinarizationStep` `S.ordinarizationNumber` times reaches `S_{g(S)}`. -/
theorem ordinarizationStep_iterate_ordinarizationNumber {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ordinarizationStep^[S.ordinarizationNumber] S =
      ordinaryNumericalSemigroup S.numericalGenus := by
  classical
  rw [ordinarizationNumber_of_isNumericalSemigroup hS]
  exact Nat.find_spec (exists_iterate_ordinarizationStep_eq hS)

private lemma iterate_ordinarizationStep_ordinaryNumericalSemigroup (k g : ℕ) :
    ordinarizationStep^[k] (ordinaryNumericalSemigroup g) = ordinaryNumericalSemigroup g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ordinarizationStep_ordinaryNumericalSemigroup]

/-- For a numerical semigroup `S`, `r(S) ≤ k ↔ ordinarizationStep^[k] S = S_{g(S)}`. -/
theorem ordinarizationNumber_le_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {k : ℕ} :
    S.ordinarizationNumber ≤ k ↔
      ordinarizationStep^[k] S = ordinaryNumericalSemigroup S.numericalGenus := by
  classical
  refine ⟨fun hle ↦ ?_, fun hk ↦ ?_⟩
  · rw [show k = (k - S.ordinarizationNumber) + S.ordinarizationNumber by omega,
      Function.iterate_add_apply, ordinarizationStep_iterate_ordinarizationNumber hS,
      iterate_ordinarizationStep_ordinaryNumericalSemigroup]
  · rw [ordinarizationNumber_of_isNumericalSemigroup hS]; exact Nat.find_le hk

/-- Every ordinary numerical semigroup has ordinarization number `0`. -/
@[simp] theorem ordinarizationNumber_ordinaryNumericalSemigroup (g : ℕ) :
    (ordinaryNumericalSemigroup g).ordinarizationNumber = 0 := by
  simpa only [Nat.le_zero] using
    (ordinarizationNumber_le_iff (isNumericalSemigroup_ordinaryNumericalSemigroup g) (k := 0)).mpr
      (by simp)

/-- `⊤` has ordinarization number `0`. -/
@[simp] theorem ordinarizationNumber_top : (⊤ : AddSubmonoid ℕ).ordinarizationNumber = 0 := by
  rw [← ordinaryNumericalSemigroup_zero, ordinarizationNumber_ordinaryNumericalSemigroup]

/-- A numerical semigroup `S` has `r(S) = 0` iff `S = S_{g(S)}`. -/
theorem ordinarizationNumber_eq_zero_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.ordinarizationNumber = 0 ↔ S = ordinaryNumericalSemigroup S.numericalGenus := by
  rw [← Nat.le_zero, ordinarizationNumber_le_iff hS, Function.iterate_zero_apply]

/-- **Bras-Amorós small-element formula**: `r(S) = |S ∩ [1, g(S)]|`. -/
theorem ordinarizationNumber_eq_ncard {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.ordinarizationNumber = ((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus).ncard := by
  classical
  rw [ordinarizationNumber_of_isNumericalSemigroup hS]
  exact (Nat.find_eq_iff (exists_iterate_ordinarizationStep_eq hS)).mpr
    (iterate_ordinarizationStep_eq_and_ne _ hS rfl)

/-- The number `n_{g, r} = |{S ∈ 𝒮_g | r(S) = r}|` of numerical semigroups of genus `g` and
ordinarization number `r`. -/
noncomputable def ordinarizationCount (g r : ℕ) : ℕ :=
  {S ∈ numericalSemigroupsOfGenus g | S.ordinarizationNumber = r}.ncard

/-- Definitional unfolding of `AddSubmonoid.ordinarizationCount`. -/
theorem ordinarizationCount_def (g r : ℕ) :
    ordinarizationCount g r =
      {S ∈ numericalSemigroupsOfGenus g | S.ordinarizationNumber = r}.ncard := rfl

end OrdinarizationTransform

section HalfGenusBoundAndUniqueness

private lemma ncard_gaps_inter_Ici_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    (S.numericalGaps ∩ Set.Ici (S.numericalGenus + 1)).ncard =
      ((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus).ncard := by
  classical
  have hfinI := Set.finite_Icc 1 S.numericalGenus
  have hsum₁ := Set.ncard_union_eq
    (Set.disjoint_left.mpr fun _ hnA hnG ↦ ((mem_numericalGaps _).mp hnG.1) hnA.1 :
      Disjoint ((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus)
        (S.numericalGaps ∩ Set.Icc 1 S.numericalGenus))
    (hfinI.subset Set.inter_subset_right) (hfinI.subset Set.inter_subset_right)
  rw [show ((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus) ∪
      (S.numericalGaps ∩ Set.Icc 1 S.numericalGenus) = Set.Icc 1 S.numericalGenus from by
    ext n; simp only [Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe, mem_numericalGaps]
    exact ⟨fun h ↦ h.elim And.right And.right,
      fun hn ↦ if hm : n ∈ S then Or.inl ⟨hm, hn⟩ else Or.inr ⟨hm, hn⟩⟩, ncard_Icc_nat] at hsum₁
  have hsum₂ := Set.ncard_union_eq
    (Set.disjoint_left.mpr fun _ hn₁ hn₂ ↦ by
      have h1 := hn₁.2; have h2 := hn₂.2; rw [Set.mem_Icc] at h1; rw [Set.mem_Ici] at h2; omega :
      Disjoint (S.numericalGaps ∩ Set.Icc 1 S.numericalGenus)
        (S.numericalGaps ∩ Set.Ici (S.numericalGenus + 1)))
    (hfinI.subset Set.inter_subset_right) (hS.finite_numericalGaps.subset Set.inter_subset_left)
  rw [show (S.numericalGaps ∩ Set.Icc 1 S.numericalGenus) ∪
      (S.numericalGaps ∩ Set.Ici (S.numericalGenus + 1)) = S.numericalGaps from by
    ext n; simp only [Set.mem_union, Set.mem_inter_iff, mem_numericalGaps, Set.mem_Icc, Set.mem_Ici]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hn ↦ ?_⟩
    have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ S.zero_mem)
    exact if hle : n ≤ S.numericalGenus then Or.inl ⟨hn, by omega, hle⟩
      else Or.inr ⟨hn, by omega⟩, ← numericalGenus_def] at hsum₂
  omega

private lemma sInf_gaps_above_genus_reflection {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g)
    (hr_pos : 1 ≤ ((S : Set ℕ) ∩ Set.Icc 1 g).ncard)
    {b : ℕ} (hb_def : b = sInf (S.numericalGaps ∩ Set.Ici (g + 1))) :
    b ∈ S.numericalGaps ∩ Set.Ici (g + 1) ∧
      g + 1 ≤ b ∧
      2 * ((S : Set ℕ) ∩ Set.Icc 1 g).ncard + (b - 1) ≤ 2 * g ∧
      (Set.Icc 1 (b - 1) \ (((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) ∪
        (fun x : ℕ ↦ b - x) '' ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)))).ncard =
          2 * g - 2 * ((S : Set ℕ) ∩ Set.Icc 1 g).ncard - (b - 1) := by
  have hB_fin : (S.numericalGaps ∩ Set.Ici (g + 1)).Finite :=
    hS.1.finite_numericalGaps.subset Set.inter_subset_left
  have hB_card : (S.numericalGaps ∩ Set.Ici (g + 1)).ncard = ((S : Set ℕ) ∩ Set.Icc 1 g).ncard := by
    simpa only [hS.2] using ncard_gaps_inter_Ici_eq hS.1
  have hb_mem : b ∈ S.numericalGaps ∩ Set.Ici (g + 1) :=
    hb_def ▸ Nat.sInf_mem ((Set.ncard_pos hB_fin).mp (by omega))
  have hb_not : b ∉ S := (mem_numericalGaps _).mp hb_mem.1
  have hb_ge : g + 1 ≤ b := hb_mem.2
  have hg_pos : 1 ≤ g := by
    obtain ⟨x, _, hx⟩ := (Set.ncard_pos ((Set.finite_Icc 1 g).subset Set.inter_subset_right)).mp
      hr_pos
    exact (Set.mem_Icc.mp hx).1.trans (Set.mem_Icc.mp hx).2
  have htail : Set.Icc (g + 1) (b - 1) ⊆ (S : Set ℕ) := fun n hn ↦ by
    rw [Set.mem_Icc] at hn; by_contra hnS
    have hle : b ≤ n := hb_def ▸ Nat.sInf_le ⟨(mem_numericalGaps _).mpr hnS, hn.1⟩; omega
  have hS₁_split : (S : Set ℕ) ∩ Set.Icc 1 (b - 1) =
      ((S : Set ℕ) ∩ Set.Icc 1 g) ∪ Set.Icc (g + 1) (b - 1) := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Icc, SetLike.mem_coe]
    refine ⟨fun ⟨hnS, h1, hb1⟩ ↦
      if hle : n ≤ g then Or.inl ⟨hnS, h1, hle⟩ else Or.inr ⟨by omega, hb1⟩, ?_⟩
    rintro (⟨hnS, h1, _⟩ | ⟨hge, hb1⟩)
    · exact ⟨hnS, h1, by omega⟩
    · exact ⟨htail ⟨hge, hb1⟩, by omega, hb1⟩
  have hS₁_disj : Disjoint ((S : Set ℕ) ∩ Set.Icc 1 g) (Set.Icc (g + 1) (b - 1)) :=
    Set.disjoint_left.mpr fun _ hn1 hn2 ↦ by
      have h1 := hn1.2; rw [Set.mem_Icc] at h1 hn2; omega
  have hS₁_card : ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)).ncard =
      ((S : Set ℕ) ∩ Set.Icc 1 g).ncard + (b - 1 - g) := by
    rw [hS₁_split, Set.ncard_union_eq hS₁_disj
      ((Set.finite_Icc 1 g).subset Set.inter_subset_right) (Set.finite_Icc _ _), ncard_Icc_nat]
    omega
  have hinj : Set.InjOn (fun x : ℕ ↦ b - x) ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) := by
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy; rw [Set.mem_Icc] at hx hy; dsimp only at hxy; omega
  have hR₁_card := hinj.ncard_image
  have hR₁_sub : (fun x : ℕ ↦ b - x) '' ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) ⊆
      Set.Icc 1 (b - 1) \ ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) := by
    rintro _ ⟨x, ⟨hxS, hxI⟩, rfl⟩; rw [Set.mem_Icc] at hxI; dsimp only
    exact ⟨⟨by omega, by omega⟩, fun ⟨hbxS, _⟩ ↦
      hb_not ((show x + (b - x) = b by omega) ▸ S.add_mem hxS hbxS)⟩
  have hdisj := Set.disjoint_left.mpr fun _ hx hy ↦ (hR₁_sub hy).2 hx
  have hunion_sub : ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) ∪
      (fun x : ℕ ↦ b - x) '' ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) ⊆ Set.Icc 1 (b - 1) :=
    Set.union_subset Set.inter_subset_right (hR₁_sub.trans Set.sdiff_subset)
  have hfin_I : (Set.Icc 1 (b - 1)).Finite := Set.finite_Icc 1 (b - 1)
  have hunion_card := Set.ncard_union_eq hdisj (hfin_I.subset Set.inter_subset_right)
    ((hfin_I.subset hunion_sub).subset Set.subset_union_right)
  have hpart := Set.ncard_union_eq Set.disjoint_sdiff_left
    (hfin_I.subset Set.sdiff_subset) (hfin_I.subset hunion_sub)
  rw [Set.sdiff_union_of_subset hunion_sub, ncard_Icc_nat] at hpart
  exact ⟨hb_mem, hb_ge, by omega, by omega⟩

/-- **Bras-Amorós upper bound**: `S.ordinarizationNumber ≤ S.numericalGenus / 2`. -/
theorem ordinarizationNumber_le_half_genus {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.ordinarizationNumber ≤ S.numericalGenus / 2 := by
  rw [ordinarizationNumber_eq_ncard hS]
  rcases Nat.eq_zero_or_pos ((S : Set ℕ) ∩ Set.Icc 1 S.numericalGenus).ncard with h0 | hpos
  · omega
  · obtain ⟨_, hb_ge, h2r, _⟩ := sInf_gaps_above_genus_reflection ⟨hS, rfl⟩ hpos rfl; omega

/-- `n_{g, 0} = 1` for every `g : ℕ`. -/
@[simp] theorem ordinarizationCount_zero_right (g : ℕ) : ordinarizationCount g 0 = 1 := by
  rw [ordinarizationCount_def, show {S ∈ numericalSemigroupsOfGenus g |
      S.ordinarizationNumber = 0} = {ordinaryNumericalSemigroup g} from by
    ext S; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hS, hr0⟩ ↦ ?_, fun hEq ↦ hEq ▸
      ⟨ordinaryNumericalSemigroup_mem_numericalSemigroupsOfGenus g,
        ordinarizationNumber_ordinaryNumericalSemigroup g⟩⟩
    have hEqS := (ordinarizationNumber_eq_zero_iff hS.1).mp hr0; rwa [hS.2] at hEqS,
    Set.ncard_singleton]

/-- For `g / 2 < r`, `ordinarizationCount g r = 0`. -/
theorem ordinarizationCount_eq_zero_of_gt {g r : ℕ} (hr : g / 2 < r) :
    ordinarizationCount g r = 0 := by
  rw [ordinarizationCount_def, show {S ∈ numericalSemigroupsOfGenus g |
      S.ordinarizationNumber = r} = ∅ from by
    ext S; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hS; have hle := ordinarizationNumber_le_half_genus hS.1; rw [hS.2] at hle; omega]
  exact Set.ncard_empty _

/-- Partitioning `𝒮_g` by ordinarization number `r ∈ [0, ⌊g / 2⌋]` sums to `N(g)`. -/
theorem sum_ordinarizationCount (g : ℕ) :
    ∑ r ∈ Finset.range (g / 2 + 1), ordinarizationCount g r =
      numericalSemigroupGenusCount g :=
  sum_fiberwise_ncard (finite_numericalSemigroupsOfGenus g) ordinarizationNumber fun S hS ↦ by
    have hle := ordinarizationNumber_le_half_genus hS.1; rw [hS.2] at hle; omega

/-- For every `g : ℕ`, `⟨2, 2g + 1⟩` attains `r(⟨2, 2g + 1⟩) = ⌊g / 2⌋`. -/
theorem ordinarizationNumber_closure_two_odd (g : ℕ) :
    (closure ({2, 2 * g + 1} : Set ℕ)).ordinarizationNumber = g / 2 := by
  rw [ordinarizationNumber_eq_ncard (isNumericalSemigroup_closure_two_odd g),
    numericalGenus_closure_two_odd,
    show (closure ({2, 2 * g + 1} : Set ℕ) : Set ℕ) ∩ Set.Icc 1 g =
      (fun k : ℕ ↦ 2 * (k + 1)) '' Set.Iio (g / 2) from by
      ext n; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_closure_two_odd, Set.mem_Icc,
        Set.mem_image, Set.mem_Iio]
      refine ⟨?_, fun ⟨k, _, _⟩ ↦ ⟨Or.inl ⟨k + 1, by omega⟩, by omega, by omega⟩⟩
      rintro ⟨⟨m, rfl⟩ | hge, h1, hg⟩
      · exact ⟨m - 1, by omega, by omega⟩
      · omega,
    Set.ncard_image_of_injective _ (fun a b (h : 2 * (a + 1) = 2 * (b + 1)) ↦ by omega),
    ncard_Iio_nat_eq]

private lemma mem_of_sub_mem_below_multiplicity {S : AddSubmonoid ℕ} {b m : ℕ}
    (hmS : m ∈ S) (hmpos : 0 < m) (hsub : ∀ j ∈ Set.Icc 1 (m - 1), b - j ∈ S)
    (hmb : m ≤ b) {n : ℕ} (hbn : b ≤ n) (hmod : n % m ≠ b % m) : n ∈ S := by
  set i := (n - b) % m
  have hi_lt : i < m := Nat.mod_lt _ hmpos
  have hi_ne : i ≠ 0 := fun hi0 ↦ by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hi0
    rw [show n = b + m * q by omega, Nat.add_mul_mod_self_left] at hmod; exact hmod rfl
  have hbmi : b - (m - i) ∈ S := hsub (m - i) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hbi_mem : b + i ∈ S := (show b + i = (b - (m - i)) + m by omega) ▸ S.add_mem hbmi hmS
  have hdiv : m * ((n - b) / m) + i = n - b := Nat.div_add_mod (n - b) m
  have hcomm : ((n - b) / m) * m = m * ((n - b) / m) := mul_comm _ _
  rw [show n = (b + i) + ((n - b) / m) * m by omega, ← smul_eq_mul]
  exact S.add_mem hbi_mem (S.nsmul_mem hmS _)

private lemma two_mem_of_ordinarizationNumber_eq_half {g : ℕ} {S : AddSubmonoid ℕ}
    (hg2 : 1 < g) (hg3 : g ≠ 3) (hg5 : g ≠ 5) (hS : S ∈ numericalSemigroupsOfGenus g)
    (hr : S.ordinarizationNumber = g / 2) : 2 ∈ S := by
  by_contra h2S
  have hr_card : ((S : Set ℕ) ∩ Set.Icc 1 g).ncard = g / 2 := by
    have hc := ordinarizationNumber_eq_ncard hS.1; rw [hS.2] at hc; omega
  have hr_pos : 1 ≤ ((S : Set ℕ) ∩ Set.Icc 1 g).ncard := by omega
  have h1not : 1 ∉ S := fun h1S ↦ by
    have htop : S = ⊤ := top_unique fun n _ ↦ by simpa using S.nsmul_mem h1S n
    have hg0 := hS.2; rw [htop, numericalGenus_top] at hg0; omega
  set m := S.numericalMultiplicity
  have hmS : m ∈ S := numericalMultiplicity_mem hS.1
  have hmpos : 0 < m := numericalMultiplicity_pos hS.1
  have hm3 : 3 ≤ m := by
    by_contra; rcases (by omega : m = 1 ∨ m = 2) with hm1 | hm2
    · exact h1not (hm1 ▸ hmS)
    · exact h2S (hm2 ▸ hmS)
  have hsub_mg : (S : Set ℕ) ∩ Set.Icc 1 g ⊆ Set.Icc m g := fun x ⟨hxS, hxI⟩ ↦ by
    rw [Set.mem_Icc] at hxI ⊢; exact ⟨numericalMultiplicity_le hxS (by omega), hxI.2⟩
  have hm_le_g : m ≤ g := by
    obtain ⟨x, hx⟩ := (Set.ncard_pos ((Set.finite_Icc 1 g).subset Set.inter_subset_right)).mp hr_pos
    exact (Set.mem_Icc.mp (hsub_mg hx)).1.trans (Set.mem_Icc.mp hx.2).2
  have hmr_bound : m + g / 2 ≤ g + 1 := by
    have hc := Set.ncard_le_ncard hsub_mg (Set.finite_Icc m g)
    rw [hr_card, ncard_Icc_nat] at hc; omega
  have hg4 : 4 ≤ g := by omega
  set b := sInf (S.numericalGaps ∩ Set.Ici (g + 1)) with hb_def
  obtain ⟨hb_mem, hb_ge, h2r, hdiff_card⟩ := sInf_gaps_above_genus_reflection hS hr_pos hb_def
  rw [hr_card] at h2r hdiff_card
  have hb_not : b ∉ S := (mem_numericalGaps _).mp hb_mem.1
  have hB_card : (S.numericalGaps ∩ Set.Ici (g + 1)).ncard = g / 2 := by
    have hc := ncard_gaps_inter_Ici_eq hS.1; rwa [hS.2, hr_card] at hc
  let U := Set.Icc 1 (b - 1) \ (((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) ∪
    (fun x : ℕ ↦ b - x) '' ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)))
  have hU_fin : U.Finite := (Set.finite_Icc 1 (b - 1)).subset Set.sdiff_subset
  by_cases hmid : ∃ j ∈ Set.Icc 1 (m - 1), j ∈ U
  · obtain ⟨j₀, hj₀_mem, hj₀_U⟩ := hmid
    have hU_pos : 1 ≤ U.ncard := (Set.ncard_pos hU_fin).mpr ⟨j₀, hj₀_U⟩
    change U.ncard = _ at hdiff_card
    have hb_eq : g = 2 * (g / 2) + 1 ∧ b = g + 1 ∧ U.ncard = 1 := by omega
    set k := g / 2
    have hk1_U : k + 1 ∈ U := by
      refine ⟨⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
      rcases hmem with ⟨hkS, _⟩ | ⟨x, ⟨hxS, hxI⟩, hbx⟩
      · exact hb_not ((show (k + 1) + (k + 1) = b by omega) ▸ S.add_mem hkS hkS)
      · rw [Set.mem_Icc] at hxI; dsimp only at hbx
        exact hb_not ((show x + x = b by omega) ▸ S.add_mem hxS hxS)
    have hU_eq : U = {k + 1} := (Set.eq_of_subset_of_ncard_le
      (Set.singleton_subset_iff.mpr hk1_U) (by rw [hb_eq.2.2, Set.ncard_singleton]) hU_fin).symm
    rw [hU_eq, Set.mem_singleton_iff] at hj₀_U; rw [Set.mem_Icc] at hj₀_mem
    have hm_eq : m = k + 2 := by omega
    have hIcc_eq : (S : Set ℕ) ∩ Set.Icc 1 g = Set.Icc m g :=
      Set.eq_of_subset_of_ncard_le hsub_mg (by rw [ncard_Icc_nat, hr_card]; omega)
        (Set.finite_Icc m g)
    have hB_sub : S.numericalGaps ∩ Set.Ici (g + 1) ⊆ {2 * k + 2, 2 * k + 3} := by
      intro n ⟨hn_gap, hn_ge⟩
      have hn_lt : n < 2 * g := numericalGaps_subset_Iio_two_mul hS hn_gap
      rw [Set.mem_Ici] at hn_ge; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra
      set x := min (n - (k + 2)) (2 * k + 1)
      have hxS : x ∈ S := (hIcc_eq.symm ▸ (Set.mem_Icc.mpr ⟨by omega, by omega⟩ :
        x ∈ Set.Icc m g)).1
      have hyS : n - x ∈ S := (hIcc_eq.symm ▸ (Set.mem_Icc.mpr ⟨by omega, by omega⟩ :
        n - x ∈ Set.Icc m g)).1
      exact ((mem_numericalGaps _).mp hn_gap) ((show x + (n - x) = n by omega) ▸ S.add_mem hxS hyS)
    have hB_le : (S.numericalGaps ∩ Set.Ici (g + 1)).ncard ≤ 2 :=
      (Set.ncard_le_ncard hB_sub ((Set.finite_singleton _).insert _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    omega
  · push Not at hmid
    have hsub_bm : ∀ j ∈ Set.Icc 1 (m - 1), b - j ∈ S := fun j hj ↦ by
      have hj_lt_m : j < m := by rw [Set.mem_Icc] at hj; omega
      have hj_UR : j ∈ ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) ∪
          (fun x : ℕ ↦ b - x) '' ((S : Set ℕ) ∩ Set.Icc 1 (b - 1)) := by
        by_contra hnot; exact hmid j hj ⟨by rw [Set.mem_Icc] at hj ⊢; omega, hnot⟩
      rcases hj_UR with ⟨hjS, _⟩ | ⟨x, ⟨hxS, hxI⟩, hbx⟩
      · exact absurd (numericalMultiplicity_le hjS (Set.mem_Icc.mp hj).1) (by omega)
      · rw [Set.mem_Icc] at hxI; dsimp only at hbx; exact (show b - j = x by omega) ▸ hxS
    have hmaps : Set.MapsTo (fun n : ℕ ↦ (n - b) / m)
        (S.numericalGaps ∩ Set.Ici (g + 1)) (Set.Iio ((g - 2) / m + 1)) := fun n hnB ↦ by
      dsimp only; have : n < 2 * g := numericalGaps_subset_Iio_two_mul hS hnB.1
      have : b ≤ n := hb_def ▸ Nat.sInf_le hnB
      have : (n - b) / m ≤ (g - 2) / m := Nat.div_le_div_right (by omega)
      exact Set.mem_Iio.mpr (by omega)
    have hmod_zero : ∀ n ∈ S.numericalGaps ∩ Set.Ici (g + 1), (n - b) % m = 0 := fun n hnB ↦ by
      have hbn : b ≤ n := hb_def ▸ Nat.sInf_le hnB
      refine Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' hbn).mp (by_contra fun hne_mod ↦ ?_))
      exact ((mem_numericalGaps _).mp hnB.1) (mem_of_sub_mem_below_multiplicity hmS hmpos
        hsub_bm (by omega) hbn (Ne.symm hne_mod))
    have hinjB : Set.InjOn (fun n : ℕ ↦ (n - b) / m) (S.numericalGaps ∩ Set.Ici (g + 1)) := by
      intro n₁ hn₁ n₂ hn₂ hq; dsimp only at hq
      have hb₁ : b ≤ n₁ := hb_def ▸ Nat.sInf_le hn₁
      have hb₂ : b ≤ n₂ := hb_def ▸ Nat.sInf_le hn₂
      have hd₁ := Nat.div_add_mod (n₁ - b) m; have hd₂ := Nat.div_add_mod (n₂ - b) m
      rw [hmod_zero n₁ hn₁, add_zero] at hd₁
      rw [hmod_zero n₂ hn₂, add_zero, ← hq] at hd₂; omega
    have hcard_le := Set.ncard_le_ncard_of_injOn _ hmaps hinjB (Set.finite_lt_nat _)
    rw [hB_card, ncard_Iio_nat_eq] at hcard_le
    have : (g - 2) / m ≤ (g - 2) / 3 := Nat.div_le_div_left hm3 (by omega); omega

/-- **Uniqueness of the extremal ordinarization semigroup**: for every `g ≥ 1` with `g ∉ {3, 5}`,
`⟨2, 2g + 1⟩` is the unique numerical semigroup of genus `g` attaining `r(S) = ⌊g / 2⌋`. -/
theorem eq_closure_two_odd_of_ordinarizationNumber_eq_half {g : ℕ} {S : AddSubmonoid ℕ}
    (hg : 1 ≤ g) (hg3 : g ≠ 3) (hg5 : g ≠ 5) (hS : S ∈ numericalSemigroupsOfGenus g)
    (hr : S.ordinarizationNumber = g / 2) :
    S = closure ({2, 2 * g + 1} : Set ℕ) := by
  rcases eq_or_lt_of_le hg with rfl | hg2
  · have h1 : S = ordinaryNumericalSemigroup 1 := by
      simpa only [numericalSemigroupsOfGenus_one, Set.mem_singleton_iff] using hS
    have hm : closure ({2, 2 * 1 + 1} : Set ℕ) ∈ numericalSemigroupsOfGenus 1 :=
      ⟨isNumericalSemigroup_closure_two_odd 1, numericalGenus_closure_two_odd 1⟩
    rw [numericalSemigroupsOfGenus_one, Set.mem_singleton_iff] at hm
    exact h1.trans hm.symm
  · have h2S := two_mem_of_ordinarizationNumber_eq_half hg2 hg3 hg5 hS hr
    apply eq_of_numericalGaps_eq
    have hsub : S.numericalGaps ⊆ (closure ({2, 2 * g + 1} : Set ℕ)).numericalGaps := by
      intro x hx; rw [numericalGaps_closure_two_odd, Set.mem_image]
      have hlt : x < 2 * g := numericalGaps_subset_Iio_two_mul hS hx
      rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exfalso
        have hkS : k + k ∈ S := by have h := S.nsmul_mem h2S k; rwa [nsmul_eq_mul, mul_two] at h
        exact ((mem_numericalGaps _).mp hx) hkS
      · exact ⟨k, Set.mem_Iio.mpr (by omega), rfl⟩
    exact Set.eq_of_subset_of_ncard_le hsub
      (by rw [← numericalGenus_def, numericalGenus_closure_two_odd, ← numericalGenus_def, hS.2])
      (isNumericalSemigroup_closure_two_odd g).finite_numericalGaps

/-- **Sharpness at `g = 3`**: `⟨3, 4⟩ ∈ 𝒮_3` attains `r(⟨3, 4⟩) = 1 = ⌊3 / 2⌋` with
`⟨3, 4⟩ ≠ ⟨2, 7⟩`. -/
theorem closure_three_four_mem_and_ordinarizationNumber :
    closure ({3, 4} : Set ℕ) ∈ numericalSemigroupsOfGenus 3 ∧
      (closure ({3, 4} : Set ℕ)).ordinarizationNumber = 3 / 2 ∧
      closure ({3, 4} : Set ℕ) ≠ closure ({2, 2 * 3 + 1} : Set ℕ) := by
  have hnum := ((isSymmetricNumerical_iff _).mp isSymmetricNumerical_closure_three_four).1
  refine ⟨⟨hnum, numericalGenus_closure_three_four⟩, ?_, ?_⟩
  · rw [ordinarizationNumber_eq_ncard hnum, numericalGenus_closure_three_four,
      show (closure ({3, 4} : Set ℕ) : Set ℕ) ∩ Set.Icc 1 3 = {3} from by
        ext n; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_closure_pair, smul_eq_mul,
          Set.mem_Icc, Set.mem_singleton_iff]
        refine ⟨?_, fun _ ↦ ⟨⟨1, 0, by omega⟩, by omega, by omega⟩⟩
        rintro ⟨⟨a, b, rfl⟩, h1, h3⟩
        rcases a with _ | _ | a <;> rcases b with _ | b <;> omega,
      Set.ncard_singleton]
  · intro hEq
    have h2 : (2 : ℕ) ∈ closure ({2, 2 * 3 + 1} : Set ℕ) := subset_closure (by simp)
    rw [← hEq, mem_closure_pair] at h2
    obtain ⟨a, b, hab⟩ := h2; simp only [smul_eq_mul] at hab
    rcases a with _ | a <;> rcases b with _ | b <;> omega

private lemma mem_closure_four_five_eleven {n : ℕ} :
    n ∈ closure ({4, 5, 11} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 5 ∨ 8 ≤ n := by
  constructor
  · intro hn
    refine closure_induction (fun x hx ↦ ?_) (Or.inl rfl) (fun _ _ _ _ hx hy ↦ ?_) hn
    · rcases hx with rfl | rfl | rfl <;> omega
    · rcases hx with rfl | rfl | rfl | hx <;> rcases hy with rfl | rfl | rfl | hy <;> omega
  · rintro (rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · have h4 : (4 : ℕ) ∈ closure ({4, 5, 11} : Set ℕ) := subset_closure (by simp)
      have h5 : (5 : ℕ) ∈ closure ({4, 5, 11} : Set ℕ) := subset_closure (by simp)
      have h11 : (11 : ℕ) ∈ closure ({4, 5, 11} : Set ℕ) := subset_closure (by simp)
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
      · exact (show n = (n / 4) • 4 by simp only [smul_eq_mul]; omega) ▸ nsmul_mem h4 _
      · exact (show n = ((n - 5) / 4) • 4 + 5 by simp only [smul_eq_mul]; omega) ▸
          add_mem (nsmul_mem h4 _) h5
      · exact (show n = ((n - 10) / 4) • 4 + 2 • 5 by simp only [smul_eq_mul]; omega) ▸
          add_mem (nsmul_mem h4 _) (nsmul_mem h5 2)
      · exact (show n = ((n - 11) / 4) • 4 + 11 by simp only [smul_eq_mul]; omega) ▸
          add_mem (nsmul_mem h4 _) h11

/-- **Sharpness at `g = 5`**: `⟨4, 5, 11⟩ ∈ 𝒮_5` attains `r(⟨4, 5, 11⟩) = 2 = ⌊5 / 2⌋` with
`⟨4, 5, 11⟩ ≠ ⟨2, 11⟩`. -/
theorem closure_four_five_eleven_mem_and_ordinarizationNumber :
    closure ({4, 5, 11} : Set ℕ) ∈ numericalSemigroupsOfGenus 5 ∧
      (closure ({4, 5, 11} : Set ℕ)).ordinarizationNumber = 5 / 2 ∧
      closure ({4, 5, 11} : Set ℕ) ≠ closure ({2, 2 * 5 + 1} : Set ℕ) := by
  have hnum : (closure ({4, 5, 11} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound _).mpr
      ⟨8, fun _ hn ↦ mem_closure_four_five_eleven.mpr (Or.inr (Or.inr (Or.inr hn)))⟩
  have hgaps : (closure ({4, 5, 11} : Set ℕ)).numericalGaps = {1, 2, 3, 6, 7} := by
    ext n; simp only [mem_numericalGaps, mem_closure_four_five_eleven, Set.mem_insert_iff,
      Set.mem_singleton_iff]; omega
  have hgen : (closure ({4, 5, 11} : Set ℕ)).numericalGenus = 5 := by
    rw [numericalGenus_def, hgaps]; norm_num
  refine ⟨⟨hnum, hgen⟩, ?_, ?_⟩
  · rw [ordinarizationNumber_eq_ncard hnum, hgen,
      show (closure ({4, 5, 11} : Set ℕ) : Set ℕ) ∩ Set.Icc 1 5 = {4, 5} from by
        ext n; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_closure_four_five_eleven,
          Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega]
    norm_num
  · intro hEq
    have h2 : (2 : ℕ) ∈ closure ({2, 2 * 5 + 1} : Set ℕ) := subset_closure (by simp)
    rw [← hEq, mem_closure_four_five_eleven] at h2; omega

end HalfGenusBoundAndUniqueness

section BrasAmorosConjectures

/-- **Bras-Amorós Fibonacci conjecture**: `N(g - 1) + N(g - 2) ≤ N(g)` for all `g ≥ 2`. -/
def BrasAmorosFibonacciConjecture : Prop :=
  ∀ g : ℕ, 2 ≤ g →
    numericalSemigroupGenusCount (g - 1) + numericalSemigroupGenusCount (g - 2) ≤
      numericalSemigroupGenusCount g

/-- Definitional unfolding of `AddSubmonoid.BrasAmorosFibonacciConjecture`. -/
theorem brasAmorosFibonacciConjecture_def :
    BrasAmorosFibonacciConjecture =
      ∀ g : ℕ, 2 ≤ g →
        numericalSemigroupGenusCount (g - 1) + numericalSemigroupGenusCount (g - 2) ≤
          numericalSemigroupGenusCount g := rfl

/-- Logical characterization of `AddSubmonoid.BrasAmorosFibonacciConjecture`. -/
@[grind =] theorem brasAmorosFibonacciConjecture_iff :
    BrasAmorosFibonacciConjecture ↔
      ∀ g : ℕ, 2 ≤ g →
        numericalSemigroupGenusCount (g - 1) + numericalSemigroupGenusCount (g - 2) ≤
          numericalSemigroupGenusCount g := Iff.rfl

/-- **Bras-Amorós monotonicity conjecture**: `N(g - 1) ≤ N(g)` for all `g ≥ 1`. -/
def BrasAmorosMonotoneConjecture : Prop :=
  ∀ g : ℕ, 1 ≤ g → numericalSemigroupGenusCount (g - 1) ≤ numericalSemigroupGenusCount g

/-- Definitional unfolding of `AddSubmonoid.BrasAmorosMonotoneConjecture`. -/
theorem brasAmorosMonotoneConjecture_def :
    BrasAmorosMonotoneConjecture =
      ∀ g : ℕ, 1 ≤ g → numericalSemigroupGenusCount (g - 1) ≤ numericalSemigroupGenusCount g := rfl

/-- Logical characterization of `AddSubmonoid.BrasAmorosMonotoneConjecture`. -/
@[grind =] theorem brasAmorosMonotoneConjecture_iff :
    BrasAmorosMonotoneConjecture ↔
      ∀ g : ℕ, 1 ≤ g → numericalSemigroupGenusCount (g - 1) ≤ numericalSemigroupGenusCount g :=
  Iff.rfl

/-- **Bras-Amorós ordinarization conjecture**: `n_{g, r} ≤ n_{g + 1, r}` for all `r, g ≥ 1`. -/
def BrasAmorosOrdinarizationConjecture : Prop :=
  ∀ r g : ℕ, 1 ≤ r → 1 ≤ g → ordinarizationCount g r ≤ ordinarizationCount (g + 1) r

/-- Definitional unfolding of `AddSubmonoid.BrasAmorosOrdinarizationConjecture`. -/
theorem brasAmorosOrdinarizationConjecture_def :
    BrasAmorosOrdinarizationConjecture =
      ∀ r g : ℕ, 1 ≤ r → 1 ≤ g → ordinarizationCount g r ≤ ordinarizationCount (g + 1) r := rfl

/-- Logical characterization of `AddSubmonoid.BrasAmorosOrdinarizationConjecture`. -/
@[grind =] theorem brasAmorosOrdinarizationConjecture_iff :
    BrasAmorosOrdinarizationConjecture ↔
      ∀ r g : ℕ, 1 ≤ r → 1 ≤ g → ordinarizationCount g r ≤ ordinarizationCount (g + 1) r :=
  Iff.rfl

/-- The Bras-Amorós Fibonacci conjecture implies the Bras-Amorós monotonicity conjecture. -/
theorem brasAmorosMonotoneConjecture_of_fibonacci (h : BrasAmorosFibonacciConjecture) :
    BrasAmorosMonotoneConjecture := by
  intro g hg; rcases eq_or_lt_of_le hg with rfl | hg2
  · simp
  · have := h g hg2; omega

/-- The Bras-Amorós ordinarization conjecture implies the Bras-Amorós monotonicity conjecture. -/
theorem brasAmorosMonotoneConjecture_of_ordinarization (h : BrasAmorosOrdinarizationConjecture) :
    BrasAmorosMonotoneConjecture := by
  intro g' hg'; rcases eq_or_lt_of_le hg' with rfl | hg2
  · simp
  · set g := g' - 1
    rw [show g' = g + 1 by omega]
    calc numericalSemigroupGenusCount g
        = ∑ r ∈ Finset.range (g / 2 + 1), ordinarizationCount g r :=
          (sum_ordinarizationCount g).symm
      _ ≤ ∑ r ∈ Finset.range (g / 2 + 1), ordinarizationCount (g + 1) r := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rcases eq_or_ne r 0 with rfl | hr0
          · simp
          · exact h r g (Nat.pos_of_ne_zero hr0) (by omega)
      _ ≤ ∑ r ∈ Finset.range ((g + 1) / 2 + 1), ordinarizationCount (g + 1) r :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = numericalSemigroupGenusCount (g + 1) := sum_ordinarizationCount (g + 1)

/-- The Bras-Amorós monotonicity conjecture is equivalent to `N(g) ≤ ∑_{S ∈ 𝒮_g} h(S)` for all
`g ≥ 1`. -/
theorem brasAmorosMonotoneConjecture_iff_sum_effectivity :
    BrasAmorosMonotoneConjecture ↔
      ∀ g : ℕ, 1 ≤ g →
        numericalSemigroupGenusCount g ≤
          ∑ S ∈ (finite_numericalSemigroupsOfGenus g).toFinset, S.numericalEffectivity := by
  simp_rw [sum_numericalEffectivity_eq_genusCount_succ]
  refine ⟨fun h g _ ↦ h (g + 1) (by omega), fun h g' hg' ↦ ?_⟩
  rcases eq_or_lt_of_le hg' with rfl | hg2
  · simp
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ g')] using h (g' - 1) (by omega)

end BrasAmorosConjectures

end AddSubmonoid
