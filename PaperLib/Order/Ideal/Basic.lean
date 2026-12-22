module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Order.Filter.Analytic
public import PaperLib.Order.Filter.ModFiniteTukey
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import PaperLib.Topology.Sets.IdealTopology.LocalFunction

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Ideals on Power Sets, Admissibility, Maximal Dichotomy, and P-Ideals

This module develops foundational theory for ideals on power sets (`Order.Ideal (Set α)`),
connecting `Order.Ideal.finite`, `Filter.negligibleIdeal`, and `Order.Ideal.complFilter` to
admissibility (`Order.Ideal.IsAdmissible`), the maximal ideal dichotomy, $P$-ideals
(`Order.Ideal.IsPIdeal`) and their equivalence with `Filter.HasCountablePseudointersections`, the
natural density zero ideal (`Order.Ideal.densityZero`), summable ideals
(`Order.Ideal.summableIdeal`), and analytic ideals on $\mathbb{N}$ (`Order.Ideal.IsAnalytic`).

## Main declarations

- `Order.Ideal.finite_eq_negligibleIdeal_cofinite`: identification of `Order.Ideal.finite α` with
  `(Filter.cofinite : Filter α).negligibleIdeal`.
- `Order.Ideal.IsAdmissible`, `Order.Ideal.isAdmissible_iff`, `Order.Ideal.isAdmissible_iff'`,
  `Order.Ideal.IsAdmissible.mem_of_finite`, `Order.Ideal.IsAdmissible.singleton_mem`,
  `Order.Ideal.IsAdmissible.infinite_of_notMem`,
- `Order.Ideal.isAdmissible_iff_complFilter_isFree`,
  `Order.Ideal.isAdmissible_iff_complFilter_le_atTop`, `Order.Ideal.isAdmissible_finite`,
  `Order.Ideal.isAdmissible_negligibleIdeal_of_isFree`: proper ideals containing all finite
  subsets and their equivalence with free dual filters.
- `Order.Ideal.IsMaximal.mem_or_compl_mem`, `Order.Ideal.isMaximal_iff_mem_or_compl_mem`,
  `Order.Ideal.IsMaximal.notMem_compl_iff`, `Order.Ideal.IsMaximal.compl_notMem_iff`:
  maximal ideal dichotomy on `Set α`.
- `Order.Ideal.IsPIdeal`, `Order.Ideal.isPIdeal_def`, `Order.Ideal.isPIdeal_iff`,
  `Order.Ideal.isPIdeal_iff_complFilter_hasCountablePseudointersections`,
  `Order.Ideal.isPIdeal_finite`, `Order.Ideal.exists_isAdmissible_not_isPIdeal_nat`:
  $P$-ideals, duality with countable pseudo-intersections, $P$-idealness of the finite ideal,
  and an explicit admissible non-$P$-ideal on $\mathbb{N}$.
- `Order.Ideal.densityZero`, `Order.Ideal.densityZero_def`, `Order.Ideal.mem_densityZero_iff`,
  `Order.Ideal.mem_densityZero_iff_hasAsymptoticDensity`,
  `Order.Ideal.isAdmissible_densityZero`, `Order.Ideal.finite_lt_densityZero`,
  `Order.Ideal.not_isMaximal_densityZero`, `Order.Ideal.isPIdeal_densityZero`:
  properties of the upper natural density zero ideal on $\mathbb{N}$.
- `Order.Ideal.summableIdeal`, `Order.Ideal.summableIdeal_def`,
  `Order.Ideal.mem_summableIdeal_iff`, `Order.Ideal.isAdmissible_summableIdeal_iff`,
  `Order.Ideal.isAdmissible_summableIdeal_harmonic`,
  `Order.Ideal.finite_lt_summableIdeal_harmonic`,
  `Order.Ideal.not_isMaximal_summableIdeal_harmonic`:
  summable ideals dual to `Filter.summableFilter` and harmonic series witnesses.
- `Order.Ideal.IsAnalytic`, `Order.Ideal.isAnalytic_def`, `Order.Ideal.isAnalytic_iff`,
  `Order.Ideal.isAnalytic_iff_analyticSet_cantor`,
  `Order.Ideal.isAnalytic_of_isBoldfacePi0`, `Order.Ideal.isAnalytic_of_isBoldfaceSigma0`,
  `Order.Ideal.isAnalytic_finite`, `Order.Ideal.isAnalytic_summableIdeal`,
  `Order.Ideal.isAnalytic_densityZero`,
  `Order.Ideal.not_isAnalytic_of_isAdmissible_isMaximal`:
  analytic ideals on $\mathbb{N}$, Cantor-space and Borel criteria, analyticity of the finite,
  summable, and density-zero ideals, and non-analyticity of maximal admissible ideals.

## References

* Tamim Aziz, Sanjoy Ghosal, *On the role of the Ky Fan metric in rough ideal convergence in
  probability*, arXiv:2601.01797 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Order.Ideal

section AdmissibleIdeals

variable {α : Type*}

/-- The finite ideal `Order.Ideal.finite α` coincides with the negligible ideal of
`Filter.cofinite`. -/
theorem finite_eq_negligibleIdeal_cofinite (α : Type*) :
    PaperLib.Order.Ideal.finite α = (Filter.cofinite : Filter α).negligibleIdeal := by
  ext A
  change A ∈ PaperLib.Order.Ideal.finite α ↔ A ∈ (Filter.cofinite : Filter α).negligibleIdeal
  rw [PaperLib.Order.Ideal.mem_finite, Filter.negligibleIdeal_cofinite]

/-- An ideal `I : Order.Ideal (Set α)` is *admissible* if it is proper and contains every finite
subset of `α`. -/
@[mk_iff]
class IsAdmissible (I : Order.Ideal (Set α)) : Prop extends I.IsProper where
  /-- Every finite subset of `α` lies in `I`. -/
  finite_le : PaperLib.Order.Ideal.finite α ≤ I

/-- Characterization of admissibility via properness and membership of all singletons. -/
theorem isAdmissible_iff' {I : Order.Ideal (Set α)} :
    I.IsAdmissible ↔ I.IsProper ∧ ∀ x : α, {x} ∈ I := by
  rw [isAdmissible_iff]
  refine ⟨fun ⟨hprop, hfin⟩ ↦
      ⟨hprop, fun x ↦ hfin (PaperLib.Order.Ideal.mem_finite.mpr (Set.finite_singleton x))⟩,
    fun ⟨hprop, hsing⟩ ↦ ⟨hprop, fun A hA ↦ ?_⟩⟩
  rw [PaperLib.Order.Ideal.mem_finite] at hA
  induction A, hA using Set.Finite.induction_on with
  | empty => exact I.bot_mem
  | @insert a s _ _ ih =>
    rw [Set.insert_eq]
    exact sup_mem (hsing a) ih

/-- Every finite subset lies in any admissible ideal. -/
lemma IsAdmissible.mem_of_finite {I : Order.Ideal (Set α)} (hI : I.IsAdmissible) {A : Set α}
    (hA : A.Finite) : A ∈ I :=
  hI.finite_le (PaperLib.Order.Ideal.mem_finite.mpr hA)

/-- Every singleton lies in any admissible ideal. -/
lemma IsAdmissible.singleton_mem {I : Order.Ideal (Set α)} (hI : I.IsAdmissible) (x : α) :
    {x} ∈ I :=
  hI.mem_of_finite (Set.finite_singleton x)

/-- Every subset outside an admissible ideal is infinite. -/
lemma IsAdmissible.infinite_of_notMem {I : Order.Ideal (Set α)} (hI : I.IsAdmissible) {A : Set α}
    (hA : A ∉ I) : A.Infinite :=
  fun hfin ↦ hA (hI.mem_of_finite hfin)

/-- An ideal `I` on `Set α` is admissible if and only if its dual filter `I.complFilter` is
free. -/
theorem isAdmissible_iff_complFilter_isFree {I : Order.Ideal (Set α)} :
    I.IsAdmissible ↔ I.complFilter.IsFree := by
  rw [isAdmissible_iff, finite_eq_negligibleIdeal_cofinite,
    ← negligibleIdeal_complFilter I, ← Filter.isFree_iff_negligibleIdeal,
    negligibleIdeal_complFilter]

/-- An ideal `I` on `Set ℕ` is admissible if and only if it is proper and its dual filter refines
`Filter.atTop`. -/
theorem isAdmissible_iff_complFilter_le_atTop {I : Order.Ideal (Set ℕ)} :
    I.IsAdmissible ↔ I.IsProper ∧ I.complFilter ≤ Filter.atTop := by
  rw [isAdmissible_iff_complFilter_isFree, Filter.IsFree.nat_iff, isProper_iff_complFilter_neBot]

/-- On an infinite type `α`, the finite ideal `Order.Ideal.finite α` is admissible. -/
theorem isAdmissible_finite (α : Type*) [Infinite α] :
    (PaperLib.Order.Ideal.finite α).IsAdmissible := by
  rw [isAdmissible_iff_complFilter_isFree, finite_eq_negligibleIdeal_cofinite,
    Filter.complFilter_negligibleIdeal]
  exact Filter.isFree_cofinite

/-- The negligible ideal of any free filter is admissible. -/
theorem isAdmissible_negligibleIdeal_of_isFree {F : Filter α} (hF : F.IsFree) :
    F.negligibleIdeal.IsAdmissible :=
  isAdmissible_iff_complFilter_isFree.mpr
    (by simpa only [Filter.complFilter_negligibleIdeal] using hF)

end AdmissibleIdeals

section MaximalDichotomy

variable {α : Type*}

/-- **Maximal ideal dichotomy**: for a maximal ideal `I` on `Set α` and any `A : Set α`, either
`A ∈ I` or `Aᶜ ∈ I`. -/
theorem IsMaximal.mem_or_compl_mem {I : Order.Ideal (Set α)} (hI : I.IsMaximal) (A : Set α) :
    A ∈ I ∨ Aᶜ ∈ I := by
  have hmax : I.complFilter.negligibleIdeal.IsMaximal := by
    rwa [negligibleIdeal_complFilter]
  obtain ⟨U, hU⟩ := Filter.negligibleIdeal_isMaximal_iff.mp hmax
  rcases U.mem_or_compl_mem Aᶜ with hA | hAc
  · exact Or.inl (by
      change Aᶜ ∈ (U : Filter α) at hA
      rwa [hU, mem_complFilter_iff, compl_compl] at hA)
  · exact Or.inr (by
      change Aᶜᶜ ∈ (U : Filter α) at hAc
      rwa [hU, mem_complFilter_iff, compl_compl] at hAc)

/-- An ideal `I` on `Set α` is maximal if and only if it is proper and decides every subset or its
complement. -/
theorem isMaximal_iff_mem_or_compl_mem {I : Order.Ideal (Set α)} :
    I.IsMaximal ↔ I.IsProper ∧ ∀ A : Set α, A ∈ I ∨ Aᶜ ∈ I := by
  refine ⟨fun hI ↦ ⟨hI.toIsProper, hI.mem_or_compl_mem⟩, fun ⟨hprop, hmem⟩ ↦ ?_⟩
  rw [isMaximal_iff_isCoatom]
  refine ⟨hprop.ne_top, fun J hIJ ↦ ?_⟩
  obtain ⟨A, hAJ, hAI⟩ := exists_mem_notMem_of_lt hIJ
  have hAcI : Aᶜ ∈ I := (hmem A).resolve_left hAI
  have htop : (⊤ : Set α) ∈ J := by
    simpa only [Set.union_compl_self, Set.top_eq_univ] using sup_mem hAJ (hIJ.le hAcI)
  exact top_of_top_mem htop

/-- In a maximal ideal `I` on `Set α`, `A ∉ I` if and only if `Aᶜ ∈ I`. -/
theorem IsMaximal.notMem_compl_iff {I : Order.Ideal (Set α)} (hI : I.IsMaximal) {A : Set α} :
    A ∉ I ↔ Aᶜ ∈ I :=
  ⟨(hI.mem_or_compl_mem A).resolve_left, hI.toIsProper.notMem_of_compl_mem⟩

/-- In a maximal ideal `I` on `Set α`, `Aᶜ ∉ I` if and only if `A ∈ I`. -/
theorem IsMaximal.compl_notMem_iff {I : Order.Ideal (Set α)} (hI : I.IsMaximal) {A : Set α} :
    Aᶜ ∉ I ↔ A ∈ I := by
  simpa only [compl_compl] using hI.notMem_compl_iff (A := Aᶜ)

end MaximalDichotomy

section PIdeals

variable {α : Type*}

/-- An ideal `I : Order.Ideal (Set α)` is a *$P$-ideal* if every countable family of members of `I`
admits a pseudo-union `B ∈ I` covering each member modulo a finite set. -/
@[expose] def IsPIdeal (I : Order.Ideal (Set α)) : Prop :=
  ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ I) → ∃ B ∈ I, ∀ n : ℕ, (A n \ B).Finite

/-- Definitional equality unfolding `Order.Ideal.IsPIdeal`. -/
lemma isPIdeal_def (I : Order.Ideal (Set α)) :
    I.IsPIdeal =
      ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ I) → ∃ B ∈ I, ∀ n : ℕ, (A n \ B).Finite :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.IsPIdeal`. -/
@[simp, grind =]
lemma isPIdeal_iff {I : Order.Ideal (Set α)} :
    I.IsPIdeal ↔
      ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ I) → ∃ B ∈ I, ∀ n : ℕ, (A n \ B).Finite :=
  Iff.rfl

/-- An ideal `I` on `Set α` is a $P$-ideal if and only if its dual filter `I.complFilter` has
countable pseudo-intersections. -/
theorem isPIdeal_iff_complFilter_hasCountablePseudointersections {I : Order.Ideal (Set α)} :
    I.IsPIdeal ↔ I.complFilter.HasCountablePseudointersections := by
  rw [isPIdeal_iff, Filter.hasCountablePseudointersections_iff]
  refine ⟨fun hI S hS ↦ ?_, fun hF A hA ↦ ?_⟩
  · have hSc : ∀ n : ℕ, (S n)ᶜ ∈ I := fun n ↦ (mem_complFilter_iff.mp (hS n))
    obtain ⟨B, hBI, hfin⟩ := hI (fun n ↦ (S n)ᶜ) hSc
    refine ⟨Bᶜ, ?_, fun n ↦ ?_⟩
    · rwa [mem_complFilter_iff, compl_compl]
    · have heq : Bᶜ \ S n = (S n)ᶜ \ B := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_compl_iff]
        exact and_comm
      rw [heq]
      exact hfin n
  · have hAc : ∀ n : ℕ, (A n)ᶜ ∈ I.complFilter := fun n ↦ by
      rw [mem_complFilter_iff, compl_compl]
      exact hA n
    obtain ⟨C, hCF, hfin⟩ := hF (fun n ↦ (A n)ᶜ) hAc
    refine ⟨Cᶜ, mem_complFilter_iff.mp hCF, fun n ↦ ?_⟩
    have heq : A n \ Cᶜ = C \ (A n)ᶜ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_compl_iff, not_not]
      exact and_comm
    rw [heq]
    exact hfin n

/-- For every type `α`, the finite ideal `Order.Ideal.finite α` is a $P$-ideal. -/
theorem isPIdeal_finite (α : Type*) : (PaperLib.Order.Ideal.finite α).IsPIdeal := by
  rw [isPIdeal_iff_complFilter_hasCountablePseudointersections,
    finite_eq_negligibleIdeal_cofinite, Filter.complFilter_negligibleIdeal]
  exact Filter.hasCountablePseudointersections_cofinite α

/-- Existence of an admissible non-$P$-ideal on `ℕ`, generated modulo finite sets by the
pairwise-disjoint infinite blocks `Set.range (Nat.pair k)`. -/
theorem exists_isAdmissible_not_isPIdeal_nat :
    ∃ I : Order.Ideal (Set ℕ), I.IsAdmissible ∧ ¬ I.IsPIdeal := by
  let B : ℕ → Set ℕ := fun k ↦ Set.range (Nat.pair k)
  have hB_inj : ∀ k : ℕ, Function.Injective (Nat.pair k) := fun k j₁ j₂ h ↦ by
    have hu := congrArg Nat.unpair h
    simp only [Nat.unpair_pair] at hu
    exact (Prod.mk.inj hu).2
  have hB_inf : ∀ k : ℕ, (B k).Infinite := fun k ↦ Set.infinite_range_of_injective (hB_inj k)
  have hB_disj : ∀ {i j : ℕ}, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
    have hu := congrArg Nat.unpair hab
    simp only [Nat.unpair_pair] at hu
    exact hij (Prod.mk.inj hu).1.symm
  let I : Order.Ideal (Set ℕ) :=
    { carrier := {A : Set ℕ | ∃ s : Finset ℕ, (A \ ⋃ k ∈ s, B k).Finite}
      lower' := fun {A₁ A₂} hsub ⟨s, hs⟩ ↦
        ⟨s, hs.subset (Set.sdiff_subset_sdiff_left hsub)⟩
      nonempty' := ⟨∅, ⟨∅, by simp⟩⟩
      directed' := fun A₁ ⟨s₁, hs₁⟩ A₂ ⟨s₂, hs₂⟩ ↦ by
        refine ⟨A₁ ∪ A₂, ⟨s₁ ∪ s₂, (hs₁.union hs₂).subset ?_⟩,
          Set.subset_union_left, Set.subset_union_right⟩
        rintro x ⟨hx₁ | hx₂, hxU⟩
        · exact Or.inl ⟨hx₁, fun hx ↦ hxU (by
            rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
            exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_union_left s₂ hk, hxk⟩)⟩
        · exact Or.inr ⟨hx₂, fun hx ↦ hxU (by
            rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
            exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_union_right s₁ hk, hxk⟩)⟩ }
  have hI_fin : PaperLib.Order.Ideal.finite ℕ ≤ I :=
    fun A hA ↦ ⟨∅, by simpa using PaperLib.Order.Ideal.mem_finite.mp hA⟩
  have hI_proper : I.IsProper := by
    refine isProper_of_notMem (p := Set.univ) ?_
    rintro ⟨s, hs⟩
    let m : ℕ := s.sup id + 1
    have hm : m ∉ s := fun hms ↦
      Nat.not_succ_le_self (s.sup id) (Finset.le_sup (f := id) hms)
    have hsub : B m ⊆ Set.univ \ ⋃ k ∈ s, B k := fun x hx ↦ by
      refine ⟨trivial, fun hxU ↦ ?_⟩
      rcases Set.mem_iUnion₂.mp hxU with ⟨k, hk, hxk⟩
      exact (Set.disjoint_left.mp (hB_disj (fun hmk ↦ by subst hmk; exact hm hk))) hx hxk
    exact hB_inf m (hs.subset hsub)
  have hI_not_p : ¬ I.IsPIdeal := by
    intro hp
    have hB_mem : ∀ k : ℕ, B k ∈ I := fun k ↦
      ⟨{k}, by
        have hempty : B k \ ⋃ j ∈ ({k} : Finset ℕ), B j = ∅ := by
          ext x
          simp
        rw [hempty]
        exact Set.finite_empty⟩
    obtain ⟨C, ⟨s, hsC⟩, hfin⟩ := hp B hB_mem
    let m : ℕ := s.sup id + 1
    have hm : m ∉ s := fun hms ↦
      Nat.not_succ_le_self (s.sup id) (Finset.le_sup (f := id) hms)
    have hinter_sub : B m ∩ C ⊆ C \ ⋃ k ∈ s, B k := fun x ⟨hxB, hxC⟩ ↦ by
      refine ⟨hxC, fun hxU ↦ ?_⟩
      rcases Set.mem_iUnion₂.mp hxU with ⟨k, hk, hxk⟩
      exact (Set.disjoint_left.mp (hB_disj (fun hmk ↦ by subst hmk; exact hm hk))) hxB hxk
    have hBm_eq : B m = (B m \ C) ∪ (B m ∩ C) := (Set.sdiff_union_inter (B m) C).symm
    have hBm_fin : (B m).Finite := by
      rw [hBm_eq]
      exact (hfin m).union (hsC.subset hinter_sub)
    exact hB_inf m hBm_fin
  exact ⟨I, { toIsProper := hI_proper, finite_le := hI_fin }, hI_not_p⟩

end PIdeals

section DensityZeroIdeal

private lemma prefixCardIcc_union_le (A B : Set ℕ) (N : ℕ) :
    Dynamics.prefixCardIcc (A ∪ B) N ≤ Dynamics.prefixCardIcc A N + Dynamics.prefixCardIcc B N := by
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def,
    Set.union_inter_distrib_right]
  exact Set.ncard_union_le _ _

private lemma upperNaturalDensity_union_le (A B : Set ℕ) :
    Dynamics.upperNaturalDensity (A ∪ B) ≤
      Dynamics.upperNaturalDensity A + Dynamics.upperNaturalDensity B := by
  rw [Dynamics.upperNaturalDensity_def, Dynamics.upperNaturalDensity_def,
    Dynamics.upperNaturalDensity_def]
  have hle : (fun N : ℕ ↦ (Dynamics.prefixCardIcc (A ∪ B) N : ℝ) / (N : ℝ)) ≤ᶠ[Filter.atTop]
      (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) +
        (fun N : ℕ ↦ (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ)) :=
    Filter.Eventually.of_forall fun N ↦ by
      change (Dynamics.prefixCardIcc (A ∪ B) N : ℝ) / (N : ℝ) ≤
        (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) + (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ)
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast prefixCardIcc_union_le A B N) (Nat.cast_nonneg N)
  have hlim_le : Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc (A ∪ B) N : ℝ) / (N : ℝ))
        Filter.atTop ≤
      Filter.limsup
        ((fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) +
          (fun N : ℕ ↦ (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ))) Filter.atTop :=
    Filter.limsup_le_limsup hle (Dynamics.isCoboundedUnder_prefixCardIcc_div (A ∪ B))
      (Filter.isBoundedUnder_le_add (Dynamics.isBoundedUnder_prefixCardIcc_div A)
        (Dynamics.isBoundedUnder_prefixCardIcc_div B))
  have hA_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) :=
    Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg A⟩
  exact hlim_le.trans (limsup_add_le hA_ge (Dynamics.isBoundedUnder_prefixCardIcc_div A)
    (Dynamics.isCoboundedUnder_prefixCardIcc_div B) (Dynamics.isBoundedUnder_prefixCardIcc_div B))

/-- The ideal `Order.Ideal.densityZero` of subsets of `ℕ` having upper natural density `0`. -/
@[expose] def densityZero : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | Dynamics.upperNaturalDensity A = 0}
  lower' {B A} hAB (hB : Dynamics.upperNaturalDensity B = 0) :=
    le_antisymm ((Dynamics.upperNaturalDensity_mono hAB).trans_eq hB)
      (Dynamics.upperNaturalDensity_nonneg A)
  nonempty' := ⟨∅, Dynamics.upperNaturalDensity_empty⟩
  directed' A (hA : Dynamics.upperNaturalDensity A = 0)
      B (hB : Dynamics.upperNaturalDensity B = 0) := by
    refine ⟨A ∪ B, ?_, Set.subset_union_left, Set.subset_union_right⟩
    change Dynamics.upperNaturalDensity (A ∪ B) = 0
    refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg (A ∪ B))
    calc
      Dynamics.upperNaturalDensity (A ∪ B)
          ≤ Dynamics.upperNaturalDensity A + Dynamics.upperNaturalDensity B :=
        upperNaturalDensity_union_le A B
      _ = 0 := by rw [hA, hB, add_zero]

/-- Definitional equality unfolding `Order.Ideal.densityZero`. -/
lemma densityZero_def :
    (densityZero : Set (Set ℕ)) = {A : Set ℕ | Dynamics.upperNaturalDensity A = 0} :=
  rfl

/-- Membership characterization for `Order.Ideal.densityZero`. -/
@[simp, grind =]
lemma mem_densityZero_iff {A : Set ℕ} :
    A ∈ densityZero ↔ Dynamics.upperNaturalDensity A = 0 :=
  Iff.rfl

private lemma natInitialDensity_eq_prefixCard_div (A : Set ℕ) (n : ℕ) :
    ProbabilityTheory.natInitialDensity A n = (Dynamics.prefixCard A n : ℝ) / (n : ℝ) := by
  classical
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter,
    Dynamics.prefixCard_eq_card_filter]

/-- A subset `A ⊆ ℕ` lies in `Order.Ideal.densityZero` if and only if it has asymptotic natural
density `0`. -/
theorem mem_densityZero_iff_hasAsymptoticDensity {A : Set ℕ} :
    A ∈ densityZero ↔ ProbabilityTheory.HasAsymptoticDensity A 0 := by
  rw [mem_densityZero_iff, Dynamics.upperNaturalDensity_eq_limsup_prefixCard,
    ProbabilityTheory.hasAsymptoticDensity_iff]
  have hfun : ProbabilityTheory.natInitialDensity A =
      fun n : ℕ ↦ (Dynamics.prefixCard A n : ℝ) / (n : ℝ) :=
    funext (natInitialDensity_eq_prefixCard_div A)
  rw [hfun]
  refine ⟨fun hlim ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun htend ↦ htend.limsup_eq⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (Dynamics.prefixCard A n : ℝ) / (n : ℝ) < ε :=
    Filter.eventually_lt_of_limsup_lt (hlim ▸ hε) (Dynamics.isBoundedUnder_prefixCard_div A)
  refine hev.mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Dynamics.prefixCard_div_nonneg A n)]
  exact hn

/-- The natural density zero ideal `Order.Ideal.densityZero` is admissible. -/
theorem isAdmissible_densityZero : densityZero.IsAdmissible := by
  rw [isAdmissible_iff]
  refine ⟨isProper_of_notMem (p := Set.univ) ?_, fun A hA ↦ ?_⟩
  · rw [mem_densityZero_iff, Dynamics.upperNaturalDensity_univ]
    norm_num
  · rw [mem_densityZero_iff]
    exact Dynamics.upperNaturalDensity_eq_zero_of_finite (PaperLib.Order.Ideal.mem_finite.mp hA)

/-- The density zero ideal strictly contains the finite ideal on `ℕ`. -/
theorem finite_lt_densityZero : PaperLib.Order.Ideal.finite ℕ < densityZero := by
  refine lt_of_le_of_ne isAdmissible_densityZero.finite_le fun heq ↦ ?_
  let S : Set ℕ := Set.range (fun m : ℕ ↦ m ^ 2)
  have hS_inj : Function.Injective (fun m : ℕ ↦ m ^ 2) := fun m₁ m₂ hm ↦ by
    have h1 : m₁ * m₁ = m₂ * m₂ := by simpa only [sq] using hm
    exact (Nat.mul_self_inj).mp h1
  have hS_inf : S.Infinite := Set.infinite_range_of_injective hS_inj
  have hS_dens : S ∈ densityZero := by
    rw [mem_densityZero_iff]
    refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg S)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨M : ℕ, hM⟩ := exists_nat_one_div_lt (half_pos hε)
    have hM_pos : 0 < M + 1 := Nat.succ_pos M
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ) ≤ ε := by
      refine (Filter.eventually_ge_atTop ((M + 1) ^ 2)).mono fun N hN ↦ ?_
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ N := le_trans (Nat.one_le_pow 2 (M + 1) hM_pos) hN
        exact_mod_cast this
      have hcard_le : Dynamics.prefixCardIcc S N ≤ Nat.sqrt N + 1 := by
        have hsub : S ∩ Set.Icc 1 N ⊆ ((Finset.range (Nat.sqrt N + 1)).image (· ^ 2) : Set ℕ) := by
          rintro k ⟨⟨m, rfl⟩, _, hmN⟩
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, rfl⟩)
          have hsq : m * m ≤ N := by simpa only [sq] using hmN
          exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq)
        calc Dynamics.prefixCardIcc S N
            = (S ∩ Set.Icc 1 N).ncard := Dynamics.prefixCardIcc_def S N
          _ ≤ (((Finset.range (Nat.sqrt N + 1)).image (· ^ 2) : Finset ℕ) : Set ℕ).ncard :=
              Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = ((Finset.range (Nat.sqrt N + 1)).image (· ^ 2)).card := Set.ncard_coe_finset _
          _ ≤ (Finset.range (Nat.sqrt N + 1)).card := Finset.card_image_le
          _ = Nat.sqrt N + 1 := Finset.card_range _
      have hM_le_sqrt : M + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa only [sq] using hN)
      have hsqrt_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hM_pos hM_le_sqrt
      have hsqrt_sq : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.sqrt_le N
      have hM_le_N : (M + 1 : ℝ) ≤ (N : ℝ) := by
        have h1 : M + 1 ≤ (M + 1) ^ 2 := by nlinarith
        exact_mod_cast h1.trans hN
      have hterm1 : (Nat.sqrt N : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) := by
        have h1 : (Nat.sqrt N : ℝ) / (N : ℝ) ≤
            (Nat.sqrt N : ℝ) / ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) :=
          div_le_div_of_nonneg_left hsqrt_pos.le (mul_pos hsqrt_pos hsqrt_pos) hsqrt_sq
        have h2 : (Nat.sqrt N : ℝ) / ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) =
            1 / (Nat.sqrt N : ℝ) := by
          field_simp [hsqrt_pos.ne']
        have h3 : 1 / (Nat.sqrt N : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM_le_sqrt)
        exact h1.trans (h2.le.trans h3)
      have hterm2 : (1 : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hM_le_N
      calc (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)
          ≤ ((Nat.sqrt N : ℝ) + 1) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hN_pos.le
        _ = (Nat.sqrt N : ℝ) / (N : ℝ) + 1 / (N : ℝ) := add_div _ _ _
        _ ≤ 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) := add_le_add hterm1 hterm2
        _ ≤ ε / 2 + ε / 2 := add_le_add hM.le hM.le
        _ = ε := add_halves ε
    exact Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc hev
  rw [← heq, PaperLib.Order.Ideal.mem_finite] at hS_dens
  exact hS_inf hS_dens

/-- The natural density zero ideal is not maximal. -/
theorem not_isMaximal_densityZero : ¬ densityZero.IsMaximal := by
  intro hmax
  let E : Set ℕ := {n : ℕ | Even n}
  rcases hmax.mem_or_compl_mem E with hE | hEc
  · rw [mem_densityZero_iff_hasAsymptoticDensity] at hE
    have hhalf : ProbabilityTheory.HasAsymptoticDensity E (1 / 2) :=
      ProbabilityTheory.hasAsymptoticDensity_even
    have heq := hE.unique hhalf
    norm_num at heq
  · rw [mem_densityZero_iff_hasAsymptoticDensity] at hEc
    have hhalf : ProbabilityTheory.HasAsymptoticDensity Eᶜ (1 - 1 / 2) :=
      ProbabilityTheory.hasAsymptoticDensity_even.compl
    have heq := hEc.unique hhalf
    norm_num at heq

private def unionPrefix (A : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => A 0
  | n + 1 => unionPrefix A n ∪ A (n + 1)

private def seqThreshold (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | k + 1 => max (seqThreshold M k + 1) (M (k + 1))

/-- The natural density zero ideal `Order.Ideal.densityZero` is a $P$-ideal. -/
theorem isPIdeal_densityZero : densityZero.IsPIdeal := by
  classical
  intro A hA
  let U : ℕ → Set ℕ := unionPrefix A
  have hU_succ : ∀ n : ℕ, U (n + 1) = U n ∪ A (n + 1) := fun _ ↦ rfl
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun n ↦ by
    rw [hU_succ]
    exact Set.subset_union_left
  have hA_sub_U : ∀ n : ℕ, A n ⊆ U n := fun n ↦ by
    cases n with
    | zero => exact Set.Subset.rfl
    | succ m =>
      rw [hU_succ]
      exact Set.subset_union_right
  have hU_mem : ∀ n : ℕ, U n ∈ densityZero := fun n ↦ by
    induction n with
    | zero => exact hA 0
    | succ m ih =>
      rw [hU_succ]
      exact sup_mem ih (hA (m + 1))
  have hbound : ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      (Dynamics.prefixCardIcc (U k) N : ℝ) / (N : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hk_lim : Dynamics.upperNaturalDensity (U k) < 1 / ((k : ℝ) + 1) := by
      rw [mem_densityZero_iff.mp (hU_mem k)]
      positivity
    rw [Dynamics.upperNaturalDensity_def] at hk_lim
    exact Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt hk_lim (Dynamics.isBoundedUnder_prefixCardIcc_div (U k)))
  choose M hM using hbound
  let L : ℕ → ℕ := seqThreshold M
  have hL_succ : ∀ k : ℕ, L (k + 1) = max (L k + 1) (M (k + 1)) := fun _ ↦ rfl
  have hL_strictMono : StrictMono L := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hL_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self (L k)) (le_max_left _ _)
  have hM_le_L : ∀ k : ℕ, M k ≤ L k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ m =>
      rw [hL_succ]
      exact le_max_right _ _
  let B : Set ℕ := ⋃ j : ℕ, (U j ∩ Set.Ici (L j))
  refine ⟨B, ?_, fun n ↦ ?_⟩
  · rw [mem_densityZero_iff]
    refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg B)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨K : ℕ, hK⟩ := exists_nat_one_div_lt hε
    refine Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc ?_
    refine (Filter.eventually_ge_atTop (L K)).mono fun N hLN ↦ ?_
    let S : Finset ℕ := (Finset.range (N + 1)).filter (fun j ↦ L j ≤ N)
    have hK_mem : K ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hL_strictMono.id_le K).trans hLN)), hLN⟩
    let k : ℕ := S.max' ⟨K, hK_mem⟩
    have hk_mem : k ∈ S := Finset.max'_mem S ⟨K, hK_mem⟩
    have hLk_le : L k ≤ N := (Finset.mem_filter.mp hk_mem).2
    have hK_le_k : K ≤ k := Finset.le_max' S K hK_mem
    have hj_le_k : ∀ j : ℕ, L j ≤ N → j ≤ k := fun j hjN ↦
      Finset.le_max' S j (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hL_strictMono.id_le j).trans hjN)), hjN⟩)
    have hsub : B ∩ Set.Icc 1 N ⊆ U k ∩ Set.Icc 1 N := by
      rintro x ⟨hxB, hxIcc⟩
      rcases Set.mem_iUnion.mp hxB with ⟨j, hxUj, hxLj⟩
      have hjN : L j ≤ N := le_trans hxLj hxIcc.2
      exact ⟨hU_mono (hj_le_k j hjN) hxUj, hxIcc⟩
    have hcard : Dynamics.prefixCardIcc B N ≤ Dynamics.prefixCardIcc (U k) N := by
      rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
      exact Set.ncard_le_ncard hsub ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
    have hk_bound : (Dynamics.prefixCardIcc (U k) N : ℝ) / (N : ℝ) < 1 / ((k : ℝ) + 1) :=
      hM k N ((hM_le_L k).trans hLk_le)
    have hK_bound : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hK_le_k 1)
    calc (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ)
        ≤ (Dynamics.prefixCardIcc (U k) N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg N)
      _ ≤ 1 / ((k : ℝ) + 1) := hk_bound.le
      _ ≤ 1 / ((K : ℝ) + 1) := hK_bound
      _ ≤ ε := hK.le
  · refine (Set.finite_Iio (L n)).subset fun x ⟨hxA, hxB⟩ ↦ ?_
    rw [Set.mem_Iio]
    by_contra hge
    exact hxB (Set.mem_iUnion.mpr ⟨n, hA_sub_U n hxA, not_lt.mp hge⟩)

end DensityZeroIdeal

section SummableIdeals

variable {α : Type*}

/-- The *summable ideal* `Order.Ideal.summableIdeal s` associated with `s : α → ℝ`: the ideal
of subsets `A ⊆ α` on which `s` is unconditionally summable. -/
@[expose] def summableIdeal (s : α → ℝ) : Order.Ideal (Set α) :=
  (Filter.summableFilter s).negligibleIdeal

/-- Definitional equality unfolding `Order.Ideal.summableIdeal`. -/
lemma summableIdeal_def (s : α → ℝ) :
    summableIdeal s = (Filter.summableFilter s).negligibleIdeal :=
  rfl

/-- Membership characterization for `Order.Ideal.summableIdeal`. -/
@[simp, grind =]
lemma mem_summableIdeal_iff {s : α → ℝ} {A : Set α} :
    A ∈ summableIdeal s ↔ Summable (fun k : ↥A ↦ s k) := by
  rw [summableIdeal_def, Filter.mem_negligibleIdeal_iff, Filter.mem_summableFilter_iff,
    compl_compl]

/-- A summable ideal `Order.Ideal.summableIdeal s` is admissible if and only if `s` is not
summable. -/
theorem isAdmissible_summableIdeal_iff {s : α → ℝ} :
    (summableIdeal s).IsAdmissible ↔ ¬ Summable s := by
  rw [summableIdeal_def, isAdmissible_iff_complFilter_isFree,
    Filter.complFilter_negligibleIdeal, Filter.isFree_summableFilter_iff]

/-- The harmonic summable ideal on `ℕ` is admissible. -/
theorem isAdmissible_summableIdeal_harmonic :
    (summableIdeal (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).IsAdmissible := by
  rw [summableIdeal_def, isAdmissible_iff_complFilter_isFree, Filter.complFilter_negligibleIdeal]
  exact Filter.isFree_summableFilter_harmonic

/-- The harmonic summable ideal strictly contains the finite ideal on `ℕ`. -/
theorem finite_lt_summableIdeal_harmonic :
    PaperLib.Order.Ideal.finite ℕ < summableIdeal (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  rw [finite_eq_negligibleIdeal_cofinite, summableIdeal_def]
  refine lt_of_le_of_ne
    (Filter.negligibleIdeal_le_iff.mpr Filter.summableFilter_harmonic_lt_cofinite.le)
    fun heq ↦ ?_
  exact Filter.summableFilter_harmonic_lt_cofinite.not_ge
    (Filter.negligibleIdeal_le_iff.mp heq.ge)

/-- The harmonic summable ideal on `ℕ` is not maximal. -/
theorem not_isMaximal_summableIdeal_harmonic :
    ¬ (summableIdeal (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).IsMaximal := by
  intro hmax
  have hnot_sum : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
    isAdmissible_summableIdeal_iff.mp isAdmissible_summableIdeal_harmonic
  let E : Set ℕ := {n : ℕ | Even n}
  rcases hmax.mem_or_compl_mem E with hE | hEc
  · rw [mem_summableIdeal_iff] at hE
    let f : ℕ → ↥E := fun k ↦ ⟨2 * k, even_two_mul k⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
      have hval : 2 * k₁ = 2 * k₂ := congrArg Subtype.val h
      omega
    have hsub := hE.comp_injective hf_inj
    dsimp only [Function.comp_def, f] at hsub
    have hhalf : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsub
      have hle : ((2 * k : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
        push_cast
        linarith
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      calc (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))
          = 1 / (2 * ((k : ℝ) + 1)) := by field_simp
        _ ≤ 1 / (((2 * k : ℕ) : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle
    have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
      have h2 := hhalf.const_smul (2 : ℝ)
      refine h2.congr fun k ↦ ?_
      simp only [smul_eq_mul]
      ring
    exact hnot_sum hsum
  · rw [mem_summableIdeal_iff] at hEc
    let g : ℕ → ↥Eᶜ := fun k ↦ ⟨2 * k + 1, by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E, Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩⟩
    have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
      have hval : 2 * k₁ + 1 = 2 * k₂ + 1 := congrArg Subtype.val h
      omega
    have hsub := hEc.comp_injective hg_inj
    dsimp only [Function.comp_def, g] at hsub
    have hhalf : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) := by
      refine hsub.congr fun k ↦ ?_
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
      have h2 := hhalf.const_smul (2 : ℝ)
      refine h2.congr fun k ↦ ?_
      simp only [smul_eq_mul]
      ring
    exact hnot_sum hsum

end SummableIdeals

section AnalyticIdeals

private def bitComplHomeomorph : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun ω n := !ω n
  invFun ω n := !ω n
  left_inv ω := by ext n; simp
  right_inv ω := by ext n; simp
  continuous_toFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply n)
  continuous_invFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply n)

private lemma bitComplHomeomorph_preimage_cantorSet (I : Order.Ideal (Set ℕ)) :
    bitComplHomeomorph ⁻¹' I.complFilter.cantorSet =
      {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ I} := by
  ext ω
  simp only [Set.mem_preimage, Filter.mem_cantorSet_iff, mem_complFilter_iff, Set.mem_ofPred_eq]
  have hset : ({n : ℕ | bitComplHomeomorph ω n = true})ᶜ = {n : ℕ | ω n = true} := by
    ext n
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, bitComplHomeomorph]
    cases h : ω n <;> simp [h]
  rw [hset]

private lemma bitComplHomeomorph_image_cantorSet (I : Order.Ideal (Set ℕ)) :
    bitComplHomeomorph '' I.complFilter.cantorSet =
      {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ I} := by
  rw [← bitComplHomeomorph_preimage_cantorSet I]
  have hsymm : bitComplHomeomorph.symm = bitComplHomeomorph := rfl
  nth_rw 1 [← hsymm]
  exact bitComplHomeomorph.image_symm_eq_preimage _

/-- An ideal `I : Order.Ideal (Set ℕ)` is *analytic* if its dual filter `I.complFilter` is
analytic (`Filter.IsAnalytic`). -/
@[expose] def IsAnalytic (I : Order.Ideal (Set ℕ)) : Prop :=
  I.complFilter.IsAnalytic

/-- Definitional equality unfolding `Order.Ideal.IsAnalytic`. -/
lemma isAnalytic_def (I : Order.Ideal (Set ℕ)) :
    I.IsAnalytic = I.complFilter.IsAnalytic :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.IsAnalytic`. -/
@[simp, grind =]
lemma isAnalytic_iff {I : Order.Ideal (Set ℕ)} :
    I.IsAnalytic ↔ I.complFilter.IsAnalytic :=
  Iff.rfl

/-- An ideal `I` on `Set ℕ` is analytic if and only if its Cantor-space indicator code
`{ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ I}` is an analytic subset of `ℕ → Bool`. -/
theorem isAnalytic_iff_analyticSet_cantor {I : Order.Ideal (Set ℕ)} :
    I.IsAnalytic ↔ MeasureTheory.AnalyticSet {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ I} := by
  rw [isAnalytic_iff, Filter.isAnalytic_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← bitComplHomeomorph_image_cantorSet I]
    exact h.image_of_continuous bitComplHomeomorph.continuous
  · have himg : bitComplHomeomorph '' {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ I} =
        I.complFilter.cantorSet := by
      rw [← bitComplHomeomorph_preimage_cantorSet I, bitComplHomeomorph.image_preimage]
    rw [← himg]
    exact h.image_of_continuous bitComplHomeomorph.continuous

/-- Every ideal on `Set ℕ` whose Cantor-space code lies in $\boldsymbol{\Pi}^0_m$ is
analytic. -/
theorem isAnalytic_of_isBoldfacePi0 {I : Order.Ideal (Set ℕ)} {m : ℕ}
    (hI : PaperLib.Descriptive.IsBoldfacePi0 m {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ I}) :
    I.IsAnalytic := by
  rw [← bitComplHomeomorph_preimage_cantorSet I,
    (PaperLib.Descriptive.isBoldfacePi0_preimage_homeomorph_iff bitComplHomeomorph)]
    at hI
  exact isAnalytic_iff.mpr (Filter.isAnalytic_of_isBoldfacePi0 hI)

/-- Every ideal on `Set ℕ` whose Cantor-space code lies in $\boldsymbol{\Sigma}^0_m$ is
analytic. -/
theorem isAnalytic_of_isBoldfaceSigma0 {I : Order.Ideal (Set ℕ)} {m : ℕ}
    (hI : PaperLib.Descriptive.IsBoldfaceSigma0 m {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ I}) :
    I.IsAnalytic := by
  rw [← bitComplHomeomorph_preimage_cantorSet I,
    (PaperLib.Descriptive.isBoldfaceSigma0_preimage_homeomorph_iff bitComplHomeomorph)]
    at hI
  exact isAnalytic_iff.mpr (Filter.isAnalytic_of_isBoldfaceSigma0 hI)

/-- The finite ideal `Order.Ideal.finite ℕ` is analytic. -/
theorem isAnalytic_finite : (PaperLib.Order.Ideal.finite ℕ).IsAnalytic := by
  rw [isAnalytic_iff, finite_eq_negligibleIdeal_cofinite, Filter.complFilter_negligibleIdeal]
  exact Filter.isAnalytic_cofinite

/-- Every summable ideal `Order.Ideal.summableIdeal s` on `ℕ` is analytic. -/
theorem isAnalytic_summableIdeal (s : ℕ → ℝ) : (summableIdeal s).IsAnalytic := by
  rw [isAnalytic_iff, summableIdeal_def, Filter.complFilter_negligibleIdeal]
  exact Filter.isAnalytic_summableFilter s

/-- The natural density zero ideal `Order.Ideal.densityZero` is analytic (in fact
$\boldsymbol{\Pi}^0_3$). -/
theorem isAnalytic_densityZero : densityZero.IsAnalytic := by
  refine isAnalytic_of_isBoldfacePi0 (m := 3) ?_
  let E : ℕ → ℕ → ℕ → Set (ℕ → Bool) := fun k M N ↦
    {ω : ℕ → Bool |
      (Dynamics.prefixCardIcc {n : ℕ | ω n = true} N : ℝ) / (N : ℝ) ≤ 1 / ((k : ℝ) + 1)}
  have hE_eq : ∀ k M N : ℕ, E k M N =
      (fun ω : ℕ → Bool ↦ fun i : Fin (N + 1) ↦ ω i.val) ⁻¹'
        {v : Fin (N + 1) → Bool |
          (Dynamics.prefixCardIcc {n : ℕ | ∃ h : n ≤ N, v ⟨n, Nat.lt_succ_of_le h⟩ = true} N :
            ℝ) / (N : ℝ) ≤ 1 / ((k : ℝ) + 1)} := by
    intro k M N
    ext ω
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq]
    have hset : {n : ℕ | ω n = true} ∩ Set.Icc 1 N =
        {n : ℕ | ∃ h : n ≤ N, ω n = true} ∩ Set.Icc 1 N := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨hn, h1, h2⟩ ↦ ⟨⟨h2, hn⟩, h1, h2⟩, fun ⟨⟨_, hn⟩, h1, h2⟩ ↦ ⟨hn, h1, h2⟩⟩
    rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, hset]
  have hE_closed : ∀ k M N : ℕ, IsClosed (E k M N) := fun k M N ↦ by
    rw [hE_eq k M N]
    have hcont : Continuous (fun ω : ℕ → Bool ↦ fun i : Fin (N + 1) ↦ ω i.val) :=
      continuous_pi fun i ↦ continuous_apply i.val
    exact (isClosed_discrete _).preimage hcont
  let F : ℕ → ℕ → Set (ℕ → Bool) := fun k M ↦ ⋂ N : ℕ, ⋂ (_ : M ≤ N), E k M N
  have hF_closed : ∀ k M : ℕ, IsClosed (F k M) := fun k M ↦
    isClosed_iInter fun N ↦ isClosed_iInter fun _ ↦ hE_closed k M N
  have hG_sigma2 : ∀ k : ℕ, PaperLib.Descriptive.IsBoldfaceSigma0 2 (⋃ M : ℕ, F k M) := fun k ↦
    PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨F k, hF_closed k, rfl⟩
  rw [PaperLib.Descriptive.isBoldfacePi0_add_two_iff]
  refine ⟨fun k ↦ ⋃ M : ℕ, F k M, hG_sigma2, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, mem_densityZero_iff, Set.mem_iInter, Set.mem_iUnion, F, E]
  refine ⟨fun h k ↦ ?_, fun h ↦ le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg _)⟩
  · have hlim : Dynamics.upperNaturalDensity {n : ℕ | ω n = true} < 1 / ((k : ℝ) + 1) := by
      rw [h]
      positivity
    rw [Dynamics.upperNaturalDensity_def] at hlim
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlim
      (Dynamics.isBoundedUnder_prefixCardIcc_div {n : ℕ | ω n = true}))
    exact ⟨M, fun N hNM ↦ (hM N hNM).le⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨k : ℕ, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := h k
    exact Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc
      (Filter.eventually_atTop.mpr ⟨M, fun N hNM ↦ (hM N hNM).trans hk.le⟩)

/-- No maximal admissible ideal on `ℕ` is analytic. -/
theorem not_isAnalytic_of_isAdmissible_isMaximal {I : Order.Ideal (Set ℕ)}
    (hadm : I.IsAdmissible) (hmax : I.IsMaximal) : ¬ I.IsAnalytic := by
  have hmax' : I.complFilter.negligibleIdeal.IsMaximal := by
    rwa [negligibleIdeal_complFilter]
  obtain ⟨U, hU⟩ := Filter.negligibleIdeal_isMaximal_iff.mp hmax'
  have hU_free : U.IsFree := (Ultrafilter.isFree_iff_coe_isFree U).mpr
    (hU.symm ▸ isAdmissible_iff_complFilter_isFree.mp hadm)
  rw [isAnalytic_iff, ← hU]
  exact Ultrafilter.not_isAnalytic_of_isFree hU_free

end AnalyticIdeals

end Order.Ideal
