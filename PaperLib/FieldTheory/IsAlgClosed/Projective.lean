module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Projective Nullstellensatz, Krull-Height Criterion, and Homogeneous Intersections

This module develops the homogeneous (projective) Nullstellensatz, the Krull-height criterion for
nontrivial affine cone zeros, and the projective hypersurface intersection theorem over
algebraically closed fields, building on `PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz`,
`Mathlib.RingTheory.MvPolynomial.Ideal`, `TauCeti.RingTheory.MvPolynomial.Ideal`, and
`TauCeti.RingTheory.KrullDimension.FiniteType`.

1. **Irrelevant ideal and homogeneous cone geometry**: identifying
   `HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)` with `MvPolynomial.idealOfVars σ R`,
   verifying that zero loci of homogeneous ideals are cones containing the origin iff proper.
2. **Weak and strong Projective Nullstellensatz**: the 6-way equivalence
   `MvPolynomial.projective_nullstellensatz_tfae`, characterization of nontrivial cone zeros via
   non-containment of `idealOfVars` in `I.radical`, the strong projective Nullstellensatz on the
   punctured cone (`MvPolynomial.vanishingIdeal_zeroLocus_sdiff_zero_eq_radical`,
   `MvPolynomial.mem_radical_iff_forall_ne_zero_zeroLocus`), and the positive-degree homogeneous
   generator criterion.
3. **Krull-height criterion and homogeneous hypersurface intersections**: any ideal `I` of
   `MvPolynomial σ k` with `I.height < Nat.card σ` has a nonzero zero over any algebraically
   closed extension `K / k`, yielding the common-zero theorem for fewer than `Fintype.card ι`
   positive-degree homogeneous forms (`IsAlgClosed.exists_aeval_eq_zero_of_isHomogeneous_of_card_lt`
   and `IsAlgClosed.exists_eval_eq_zero_of_isHomogeneous_of_card_lt`).
4. **Separating witnesses**: failure of the projective Nullstellensatz and homogeneous
   intersection theorem over `ℝ` (`MvPolynomial.zeroLocus_real_sum_two_sq_eq_singleton_zero`,
   `MvPolynomial.complex_sum_sq_has_nonzero_zero_and_real_only_zero`).

## Main declarations

- `MvPolynomial.mem_idealOfVars_iff_eval_zero`,
  `MvPolynomial.toIdeal_irrelevant_homogeneousSubmodule`, `MvPolynomial.isHomogeneous_idealOfVars`,
  `MvPolynomial.zeroLocus_idealOfVars`, `MvPolynomial.vanishingIdeal_singleton_zero`,
  `MvPolynomial.smul_mem_zeroLocus_of_isHomogeneous`,
  `MvPolynomial.le_idealOfVars_iff_ne_top_of_isHomogeneous`,
  `MvPolynomial.zero_mem_zeroLocus_iff_ne_top_of_isHomogeneous`.
- `MvPolynomial.projective_nullstellensatz_tfae`,
  `MvPolynomial.zeroLocus_eq_singleton_zero_iff_radical_eq_idealOfVars`,
  `MvPolynomial.exists_ne_zero_mem_zeroLocus_iff_not_le_radical`,
  `MvPolynomial.zeroLocus_eq_singleton_zero_iff_forall_exists_X_pow_mem`,
  `MvPolynomial.vanishingIdeal_zeroLocus_sdiff_zero_eq_radical`,
  `MvPolynomial.mem_radical_iff_forall_ne_zero_zeroLocus`,
  `MvPolynomial.exists_ne_zero_mem_zeroLocus_iff_radical_ne_idealOfVars`.
- `MvPolynomial.exists_ne_zero_mem_zeroLocus_of_height_lt_natCard`,
  `MvPolynomial.exists_ne_zero_mem_zeroLocus_of_height_lt`,
  `IsAlgClosed.exists_aeval_eq_zero_of_isHomogeneous_of_card_lt`,
  `IsAlgClosed.exists_eval_eq_zero_of_isHomogeneous_of_card_lt`.
- `MvPolynomial.zeroLocus_real_sum_two_sq_eq_singleton_zero`,
  `MvPolynomial.complex_sum_sq_has_nonzero_zero_and_real_only_zero`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Irrelevant ideal and homogeneous cone geometry -/

section IrrelevantIdeal

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial lies in the irrelevant ideal `MvPolynomial.idealOfVars σ R` if and only if it
vanishes at the origin `0 : σ → R`. -/
theorem mem_idealOfVars_iff_eval_zero {p : MvPolynomial σ R} :
    p ∈ idealOfVars σ R ↔ eval 0 p = 0 := by
  rw [← ker_constantCoeff, RingHom.mem_ker, eval_zero]

variable (σ R) in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The underlying ideal of Mathlib's graded irrelevant ideal
`HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)` coincides with
`MvPolynomial.idealOfVars σ R`. -/
theorem toIdeal_irrelevant_homogeneousSubmodule :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).toIdeal = idealOfVars σ R := by
  ext p
  have hdec : (DirectSum.decompose (homogeneousSubmodule σ R) p 0 : MvPolynomial σ R) =
      homogeneousComponent 0 p :=
    decomposition.decompose'_apply p 0
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    hdec, homogeneousComponent_zero, C_eq_zero, ← constantCoeff_eq,
    ← ker_constantCoeff, RingHom.mem_ker]

variable (σ R) in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The irrelevant ideal `MvPolynomial.idealOfVars σ R` is homogeneous with respect to the
standard degree grading. -/
theorem isHomogeneous_idealOfVars :
    (idealOfVars σ R).IsHomogeneous (homogeneousSubmodule σ R) := by
  rw [← toIdeal_irrelevant_homogeneousSubmodule]
  exact (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).isHomogeneous

end CommSemiring

section FieldBridge

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- The zero locus of the irrelevant ideal `MvPolynomial.idealOfVars σ k` in `σ → K` is `{0}`. -/
theorem zeroLocus_idealOfVars :
    zeroLocus K (idealOfVars σ k) = {0} := by
  ext x
  simp only [idealOfVars, zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range, aeval_X,
    Set.mem_singleton_iff, funext_iff, Pi.zero_apply]

/-- The vanishing ideal of the origin `{0} ⊆ (σ → K)` in `MvPolynomial σ k` is
`MvPolynomial.idealOfVars σ k`. -/
theorem vanishingIdeal_singleton_zero :
    vanishingIdeal k ({0} : Set (σ → K)) = idealOfVars σ k := by
  ext p
  rw [mem_vanishingIdeal_singleton_iff, aeval_zero, ← ker_constantCoeff, RingHom.mem_ker,
    map_eq_zero]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The zero locus of a homogeneous ideal is a cone: it is closed under scalar multiplication. -/
theorem smul_mem_zeroLocus_of_isHomogeneous {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) {x : σ → K} (hx : x ∈ zeroLocus K I)
    (t : K) : t • x ∈ zeroLocus K I := by
  intro p hp
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hcomp : homogeneousComponent d p ∈ I := homogeneousComponent_mem_of_mem hI hp d
  have haeval_smul : aeval (t • x) (homogeneousComponent d p) =
      t ^ d * aeval x (homogeneousComponent d p) := by
    simp only [aeval_def, eval₂_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(homogeneousComponent_isHomogeneous d p).degree_eq_sum_deg_support hm, mul_left_comm]
  rw [haeval_smul, hx _ hcomp, mul_zero]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- A homogeneous ideal of `MvPolynomial σ k` is proper if and only if it is contained in the
irrelevant ideal `MvPolynomial.idealOfVars σ k`. -/
theorem le_idealOfVars_iff_ne_top_of_isHomogeneous {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) :
    I ≤ idealOfVars σ k ↔ I ≠ ⊤ := by
  refine ⟨fun hle htop ↦ (isMaximal_idealOfVars σ k).ne_top (top_le_iff.mp (htop ▸ hle)),
    fun hne p hp ↦ ?_⟩
  rw [← ker_constantCoeff, RingHom.mem_ker]
  by_contra hc
  have h0 : C (constantCoeff p) ∈ I := by
    rw [constantCoeff_eq, ← homogeneousComponent_zero]
    exact homogeneousComponent_mem_of_mem hI hp 0
  have h1 : (1 : MvPolynomial σ k) ∈ I := by
    have hmul := I.mul_mem_left (C (constantCoeff p)⁻¹) h0
    rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at hmul
  exact hne (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- A homogeneous ideal of `MvPolynomial σ k` vanishes at the origin `0 : σ → K` if and only if it
is a proper ideal. -/
theorem zero_mem_zeroLocus_iff_ne_top_of_isHomogeneous {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) :
    (0 : σ → K) ∈ zeroLocus K I ↔ I ≠ ⊤ := by
  rw [← le_idealOfVars_iff_ne_top_of_isHomogeneous hI, ← vanishingIdeal_singleton_zero (K := K),
    ← le_zeroLocus_iff_le_vanishingIdeal]
  simp

end FieldBridge

end IrrelevantIdeal

/-! ### Weak and strong Projective Nullstellensatz -/

section ProjectiveNullstellensatz

section Extension

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- **Weak Projective Nullstellensatz**: for an algebraically closed extension `K / k` and an ideal
`I` of `MvPolynomial σ k` in finitely many variables `σ`, the following are equivalent:
1. `zeroLocus K I ⊆ {0}` (empty projective zero locus);
2. `idealOfVars σ k ≤ I.radical`;
3. `I.radical = ⊤ ∨ I.radical = idealOfVars σ k`;
4. every variable `X i` has a positive power lying in `I`;
5. some power `idealOfVars σ k ^ N` is contained in `I`;
6. there exists `N : ℕ` such that every homogeneous polynomial of degree `d ≥ N` lies in `I`. -/
theorem projective_nullstellensatz_tfae (I : Ideal (MvPolynomial σ k)) :
    List.TFAE [
      zeroLocus K I ⊆ {0},
      idealOfVars σ k ≤ I.radical,
      I.radical = ⊤ ∨ I.radical = idealOfVars σ k,
      ∀ i : σ, ∃ m : ℕ, 0 < m ∧ (X i : MvPolynomial σ k) ^ m ∈ I,
      ∃ N : ℕ, idealOfVars σ k ^ N ≤ I,
      ∃ N : ℕ, ∀ d ≥ N, ∀ p : MvPolynomial σ k, p.IsHomogeneous d → p ∈ I
    ] := by
  tfae_have 1 → 2 := fun h ↦ by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), ← vanishingIdeal_singleton_zero (K := K)]
    exact vanishingIdeal_anti_mono h
  tfae_have 2 → 3 := fun h ↦ by
    by_cases htop : I.radical = ⊤
    · exact Or.inl htop
    · exact Or.inr ((isMaximal_idealOfVars σ k).eq_of_le htop h).symm
  tfae_have 3 → 4 := fun h i ↦ by
    have hXi : (X i : MvPolynomial σ k) ∈ I.radical := by
      rcases h with htop | heq
      · rw [htop]; exact Submodule.mem_top
      · rw [heq]; exact Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hXi
    exact ⟨n + 1, Nat.succ_pos n, by rw [pow_succ']; exact I.mul_mem_left (X i) hn⟩
  tfae_have 4 → 5 := fun h ↦ by
    classical
    have := Fintype.ofFinite σ
    choose m hmpos hmI using h
    refine ⟨(∑ i : σ, m i) + 1, ?_⟩
    rw [pow_idealOfVars_eq_span, Ideal.span_le]
    rintro _ ⟨d, hd, rfl⟩
    have hdeg : ∑ i : σ, d i = (∑ i : σ, m i) + 1 := by
      rw [← Finsupp.degree_eq_sum]; exact Set.mem_preimage.mp hd
    have hex : ∃ i : σ, m i ≤ d i := by
      by_contra hlt
      push Not at hlt
      have hsum : ∑ i : σ, d i ≤ ∑ i : σ, m i := Finset.sum_le_sum fun i _ ↦ (hlt i).le
      omega
    obtain ⟨i, hi⟩ := hex
    obtain ⟨e, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
    dsimp only
    rw [show monomial (Finsupp.single i (m i) + e) (1 : k) =
        monomial e 1 * (X i : MvPolynomial σ k) ^ m i by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, add_comm]]
    exact I.mul_mem_left _ (hmI i)
  tfae_have 5 → 6 := fun ⟨N, hN⟩ ↦ ⟨N, fun d hd p hp ↦ by
    rw [p.as_sum]
    refine I.sum_mem fun s hs ↦ ?_
    have hdeg : s.degree = d := by
      rw [Finsupp.degree_apply, ← hp.degree_eq_sum_deg_support hs]
    have hmon : monomial s (1 : k) ∈ idealOfVars σ k ^ d := by
      rw [pow_idealOfVars_eq_span]
      exact Ideal.subset_span ⟨s, hdeg, rfl⟩
    have hsc : monomial s (p.coeff s) = C (p.coeff s) * monomial s 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hsc]
    exact I.mul_mem_left _ ((Ideal.pow_le_pow_right hd).trans hN hmon)⟩
  tfae_have 6 → 1 := fun ⟨N, hN⟩ x hx ↦ by
    refine Set.mem_singleton_iff.mpr <| funext fun i ↦ ?_
    have hhom : ((X i : MvPolynomial σ k) ^ (N + 1)).IsHomogeneous (N + 1) := by
      simpa using (isHomogeneous_X k i).pow (N + 1)
    have hmem : (X i : MvPolynomial σ k) ^ (N + 1) ∈ I := hN (N + 1) (Nat.le_succ N) _ hhom
    have h0 : (x i) ^ (N + 1) = 0 := by simpa [map_pow, aeval_X] using hx _ hmem
    exact eq_zero_of_pow_eq_zero h0
  tfae_finish

/-- Over an algebraically closed extension `K / k` in finitely many variables `σ`, an ideal `I` of
`MvPolynomial σ k` has zero locus `{0}` if and only if `I.radical = idealOfVars σ k`. -/
theorem zeroLocus_eq_singleton_zero_iff_radical_eq_idealOfVars (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K I = {0} ↔ I.radical = idealOfVars σ k := by
  rw [← zeroLocus_idealOfVars (k := k) (K := K), ← radical_eq_radical_iff_zeroLocus_eq (K := K),
    (isMaximal_idealOfVars σ k).isPrime.isRadical.radical]

/-- **Projective Nullstellensatz (nontrivial-zero criterion)**: `zeroLocus K I` contains a nonzero
point if and only if the irrelevant ideal `idealOfVars σ k` is not contained in `I.radical`. -/
theorem exists_ne_zero_mem_zeroLocus_iff_not_le_radical (I : Ideal (MvPolynomial σ k)) :
    (∃ x ∈ zeroLocus K I, x ≠ 0) ↔ ¬ idealOfVars σ k ≤ I.radical := by
  have h1 : (∃ x ∈ zeroLocus K I, x ≠ 0) ↔ ¬ zeroLocus K I ⊆ {0} := by
    simp only [Set.subset_singleton_iff, not_forall, exists_prop]
  have h2 : zeroLocus K I ⊆ {0} ↔ idealOfVars σ k ≤ I.radical :=
    (projective_nullstellensatz_tfae (K := K) I).out 1 2
  rw [h1, h2]

/-- For an ideal `I` of `MvPolynomial σ k` vanishing at the origin, `zeroLocus K I = {0}` if and
only if every variable `X i` has some power lying in `I`. -/
theorem zeroLocus_eq_singleton_zero_iff_forall_exists_X_pow_mem
    (I : Ideal (MvPolynomial σ k)) (h0 : (0 : σ → K) ∈ zeroLocus K I) :
    zeroLocus K I = {0} ↔ ∀ i : σ, ∃ n : ℕ, (X i : MvPolynomial σ k) ^ n ∈ I := by
  have h1 : zeroLocus K I = {0} ↔ zeroLocus K I ⊆ {0} :=
    ⟨fun h ↦ h.subset, fun h ↦ Set.Subset.antisymm h (Set.singleton_subset_iff.mpr h0)⟩
  have h2 : zeroLocus K I ⊆ {0} ↔ idealOfVars σ k ≤ I.radical :=
    (projective_nullstellensatz_tfae (K := K) I).out 1 2
  rw [h1, h2, idealOfVars, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- An ideal generated by a set `S` of homogeneous polynomials of positive degrees admits a nonzero
common zero in `σ → K` if and only if `(Ideal.span S).radical ≠ idealOfVars σ k`. -/
theorem exists_ne_zero_mem_zeroLocus_iff_radical_ne_idealOfVars {S : Set (MvPolynomial σ k)}
    (hS : ∀ p ∈ S, ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d) :
    (∃ x : σ → K, x ≠ 0 ∧ x ∈ zeroLocus K (Ideal.span S)) ↔
      (Ideal.span S).radical ≠ idealOfVars σ k := by
  have hle : Ideal.span S ≤ idealOfVars σ k := Ideal.span_le.mpr fun p hp ↦ by
    obtain ⟨d, hd, hhom⟩ := hS p hp
    rw [SetLike.mem_coe, ← ker_constantCoeff, RingHom.mem_ker]
    exact hhom.constantCoeff_eq_zero hd.ne'
  have hrad_ne_top : (Ideal.span S).radical ≠ ⊤ := fun htop ↦
    (isMaximal_idealOfVars σ k).ne_top
      (top_le_iff.mp (htop ▸ (isMaximal_idealOfVars σ k).isPrime.isRadical.radical_le_iff.mpr hle))
  have hnot : (∃ x : σ → K, x ≠ 0 ∧ x ∈ zeroLocus K (Ideal.span S)) ↔
      ¬ zeroLocus K (Ideal.span S) ⊆ {0} := by
    simp only [Set.subset_singleton_iff, not_forall, exists_prop, and_comm]
  have h3 : zeroLocus K (Ideal.span S) ⊆ {0} ↔
      (Ideal.span S).radical = ⊤ ∨ (Ideal.span S).radical = idealOfVars σ k :=
    (projective_nullstellensatz_tfae (K := K) (Ideal.span S)).out 1 3
  rw [hnot, h3]
  simp [hrad_ne_top]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Strong Projective Nullstellensatz**: for an algebraically closed extension `K / k` and a
homogeneous ideal `I` of `MvPolynomial σ k` whose punctured cone `zeroLocus K I \ {0}` is nonempty,
the vanishing ideal of `zeroLocus K I \ {0}` over `k` equals `I.radical`. -/
theorem vanishingIdeal_zeroLocus_sdiff_zero_eq_radical {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hne : (zeroLocus K I \ {0}).Nonempty) :
    vanishingIdeal k (zeroLocus K I \ {0}) = I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  refine le_antisymm (fun p hp x hx ↦ ?_) (vanishingIdeal_anti_mono Set.sdiff_subset)
  by_cases hx0 : x = 0
  · obtain ⟨v, hvI, hv0⟩ := hne
    have h0mem : (0 : σ → K) ∈ zeroLocus K (vanishingIdeal k (zeroLocus K I \ {0})) :=
      mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem fun t ht ↦ by
        rw [zero_add]
        exact ⟨smul_mem_zeroLocus_of_isHomogeneous hI hvI t,
          smul_ne_zero ht (Set.mem_singleton_iff.not.mp hv0)⟩
    exact hx0 ▸ h0mem p hp
  · exact hp x ⟨hx, Set.mem_singleton_iff.not.mp hx0⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Strong Projective Nullstellensatz (pointwise form)**: for an algebraically closed extension
`K / k` and a homogeneous ideal `I` of `MvPolynomial σ k` with nonempty projective zero locus,
`f ∈ I.radical` if and only if `aeval x f = 0` for every nonzero `x ∈ zeroLocus K I`. -/
theorem mem_radical_iff_forall_ne_zero_zeroLocus {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hne : (zeroLocus K I \ {0}).Nonempty) (f : MvPolynomial σ k) :
    f ∈ I.radical ↔ ∀ x ∈ zeroLocus K I, x ≠ 0 → aeval x f = 0 := by
  rw [← vanishingIdeal_zeroLocus_sdiff_zero_eq_radical (K := K) hI hne, mem_vanishingIdeal_iff]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_imp]

end Extension

end ProjectiveNullstellensatz

/-! ### Krull-height criterion for nontrivial affine cone zeros -/

section KrullHeightCriterion

/-- **Krull-height criterion for nonzero zeros (`Nat.card` form)**: for an algebraically closed
extension `K / k` and finite `σ`, every ideal `I` of `MvPolynomial σ k` with
`I.height < Nat.card σ` admits a nonzero zero in `σ → K`. -/
theorem exists_ne_zero_mem_zeroLocus_of_height_lt_natCard {k K σ : Type*}
    [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (hht : I.height < Nat.card σ) :
    ∃ x ∈ zeroLocus K I, x ≠ 0 := by
  rw [exists_ne_zero_mem_zeroLocus_iff_not_le_radical I]
  intro hle
  have hm_max : (idealOfVars σ k).IsMaximal := isMaximal_idealOfVars σ k
  have hm_ht : (idealOfVars σ k).height = Nat.card σ :=
    MvPolynomial.height_eq_natCard_of_isMaximal (idealOfVars σ k)
  have hcard_le : (Nat.card σ : ℕ∞) ≤ I.height :=
    calc (Nat.card σ : ℕ∞) = (idealOfVars σ k).height := hm_ht.symm
      _ ≤ I.radical.height := Ideal.height_mono hle
      _ = I.height := by
        rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes,
          Ideal.radical_minimalPrimes]
  exact not_le_of_gt hht hcard_le

/-- **Krull-height criterion for nonzero zeros (`Fintype.card` form)**: for an algebraically closed
extension `K / k` and `[Fintype σ]`, every ideal `I` of `MvPolynomial σ k` with
`I.height < Fintype.card σ` admits a nonzero zero in `σ → K`. -/
theorem exists_ne_zero_mem_zeroLocus_of_height_lt {k K σ : Type*}
    [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Fintype σ] {I : Ideal (MvPolynomial σ k)}
    (hht : I.height < Fintype.card σ) :
    ∃ x ∈ zeroLocus K I, x ≠ 0 :=
  exists_ne_zero_mem_zeroLocus_of_height_lt_natCard (by rwa [Nat.card_eq_fintype_card])

end KrullHeightCriterion

end MvPolynomial

/-! ### Homogeneous hypersurface intersection theorem -/

namespace IsAlgClosed

/-- **Homogeneous intersection theorem over algebraically closed extensions**: for an algebraically
closed extension `K / k` and finite index types `κ`, `ι` with `Fintype.card κ < Fintype.card ι`,
any family of homogeneous polynomials `g : κ → MvPolynomial ι k` of positive degrees admits a
common nonzero zero in `ι → K`. -/
theorem exists_aeval_eq_zero_of_isHomogeneous_of_card_lt {k K κ ι : Type*}
    [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Fintype κ] [Fintype ι]
    (hcard : Fintype.card κ < Fintype.card ι) {d : κ → ℕ} (hd : ∀ j, 0 < d j)
    {g : κ → MvPolynomial ι k} (hg : ∀ j, (g j).IsHomogeneous (d j)) :
    ∃ z : ι → K, z ≠ 0 ∧ ∀ j, MvPolynomial.aeval z (g j) = 0 := by
  let I : Ideal (MvPolynomial ι k) := Ideal.span (Set.range g)
  have h0 : (0 : ι → K) ∈ MvPolynomial.zeroLocus K I := by
    rw [MvPolynomial.zeroLocus_span]
    rintro _ ⟨j, rfl⟩
    rw [MvPolynomial.aeval_zero, (hg j).constantCoeff_eq_zero (hd j).ne', map_zero]
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by rw [htop, MvPolynomial.zeroLocus_top] at h0; exact h0
  have hht : I.height < Fintype.card ι := by
    have hle : I.height ≤ (Set.range g).encard :=
      Ideal.height_span_le_encard_of_span_ne_top hI_ne_top
    have hcard_range : (Set.range g).encard ≤ Fintype.card κ := by
      rw [← Set.image_univ]; exact (Set.encard_image_le g Set.univ).trans (by simp)
    exact (hle.trans hcard_range).trans_lt (Nat.cast_lt.mpr hcard)
  obtain ⟨z, hzI, hz0⟩ := MvPolynomial.exists_ne_zero_mem_zeroLocus_of_height_lt (K := K) hht
  exact ⟨z, hz0, fun j ↦ (MvPolynomial.mem_zeroLocus_iff.mp hzI) (g j) (Ideal.subset_span ⟨j, rfl⟩)⟩

/-- **Homogeneous intersection theorem over an algebraically closed field**: for an algebraically
closed field `K` and finite index types `κ`, `ι` with `Fintype.card κ < Fintype.card ι`, any family
of homogeneous polynomials `g : κ → MvPolynomial ι K` of positive degrees admits a common nonzero
zero in `ι → K`. -/
theorem exists_eval_eq_zero_of_isHomogeneous_of_card_lt {K κ ι : Type*}
    [Field K] [IsAlgClosed K] [Fintype κ] [Fintype ι]
    (hcard : Fintype.card κ < Fintype.card ι) {d : κ → ℕ} (hd : ∀ k, 0 < d k)
    {g : κ → MvPolynomial ι K} (hg : ∀ k, (g k).IsHomogeneous (d k)) :
    ∃ z : ι → K, z ≠ 0 ∧ ∀ k, MvPolynomial.eval z (g k) = 0 := by
  simpa only [MvPolynomial.aeval_eq_eval] using
    exists_aeval_eq_zero_of_isHomogeneous_of_card_lt (k := K) (K := K) hcard hd hg

end IsAlgClosed

/-! ### Separating witnesses over `ℝ` and `ℂ` -/

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Failure of the projective Nullstellensatz over `ℝ`**: the proper homogeneous ideal
`I = Ideal.span {X 0 ^ 2 + X 1 ^ 2}` in `MvPolynomial (Fin 2) ℝ` satisfies `zeroLocus ℝ I = {0}`
yet `X 0 ∉ I.radical`. -/
theorem zeroLocus_real_sum_two_sq_eq_singleton_zero :
    let I : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {X 0 ^ 2 + X 1 ^ 2}
    I.IsHomogeneous (homogeneousSubmodule (Fin 2) ℝ) ∧ I ≠ ⊤ ∧
      zeroLocus ℝ I = {0} ∧ (X 0 : MvPolynomial (Fin 2) ℝ) ∉ I.radical := by
  intro I
  have hzero : zeroLocus ℝ I = {0} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
    · have h0 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
        simpa using hx (X 0 ^ 2 + X 1 ^ 2) (Ideal.subset_span rfl)
      obtain ⟨h0sq, h1sq⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))).mp h0
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp h0sq
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp h1sq
      refine Set.mem_singleton_iff.mpr <| funext fun i ↦ ?_
      fin_cases i <;> assumption
    · simp [I, zeroLocus_span]
  refine ⟨?_,
    fun htop ↦ (Set.singleton_nonempty (0 : Fin 2 → ℝ)).ne_empty
      (by simpa [htop] using hzero.symm),
    hzero, fun hrad ↦ ?_⟩
  · refine Ideal.homogeneous_span (homogeneousSubmodule (Fin 2) ℝ) _ fun p hp ↦ ?_
    rw [Set.mem_singleton_iff.mp hp]
    exact ⟨2, (isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) 2).add
      (isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) 2)⟩
  · obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hrad
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hm
    let v : Fin 2 → Polynomial ℝ := fun i ↦ if i = 0 then 1 else Polynomial.X
    have heval := congrArg (aeval v) hq
    have h1eq : (1 + Polynomial.X ^ 2 : Polynomial ℝ) * aeval v q = 1 := by
      simpa [v] using heval.symm
    have hp0 : (1 + Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval 0) h; simp at this
    have hq0 : aeval v q ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1eq; exact zero_ne_one h1eq
    have hdeg := congrArg Polynomial.natDegree h1eq
    have hdeg_p : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hp0 hq0, hdeg_p] at hdeg
    omega

/-- Separating witness for the homogeneous intersection theorem: the degree-`2` homogeneous form
`X₀² + X₁²` in `2 > 1` variables has a nonzero zero `![1, I]` over `ℂ`, whereas over `ℝ` its only
zero is the origin. -/
theorem complex_sum_sq_has_nonzero_zero_and_real_only_zero :
    (∃ z : Fin 2 → ℂ, z ≠ 0 ∧ eval z ((X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + X 1 ^ 2) = 0) ∧
      ∀ z : Fin 2 → ℝ, eval z ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) = 0 → z = 0 := by
  refine ⟨⟨![1, Complex.I], fun h ↦ one_ne_zero (congrFun h 0), by simp [Complex.I_sq]⟩, ?_⟩
  intro z hz
  simp only [map_add, map_pow, eval_X] at hz
  have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  ext i; fin_cases i <;> assumption

end MvPolynomial
