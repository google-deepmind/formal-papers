module

public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.FVector
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior Monomial Ideals, Graded Two-Sidedness, and Exterior Face Rings

Homogeneous two-sidedness, monomial ideals, the Stanley--Reisner Galois correspondence, standard
monomial bases, and Hilbert functions for `ExteriorAlgebra R V`.

## Main declarations

- `ExteriorAlgebra.isTwoSided_of_isHomogeneous`, `ExteriorAlgebra.isHomogeneous_iff_integerGrading`,
  `ExteriorAlgebra.isTwoSided_of_isHomogeneous_integerGrading`,
  `ExteriorAlgebra.isHomogeneous_evenOdd_of_isHomogeneous`
- `ExteriorAlgebra.IsMonomialIdeal`, `ExteriorAlgebra.stanleyReisnerIdeal`,
  `ExteriorAlgebra.stanleyReisnerComplex`, `ExteriorAlgebra.stanleyReisnerOrderIso`
- `ExteriorAlgebra.faceSupportedSubmodule`, `ExteriorAlgebra.faceTruncate`,
  `ExteriorAlgebra.stanleyReisnerLinearEquiv`, `ExteriorAlgebra.stanleyReisnerMonomialBasis`,
  `ExteriorAlgebra.finrank_quotientPiece_stanleyReisnerIdeal`,
  `ExteriorAlgebra.finrank_quotientPiece_artinianStanleyReisner`,
  `ExteriorAlgebra.finrank_quotientPiece_eq_artinianStanleyReisner`
- `ExteriorAlgebra.exists_isMonomialIdeal`, `ExteriorAlgebra.not_isMonomialIdeal_span_add`,
  `ExteriorAlgebra.exists_isHomogeneous_not_isMonomialIdeal`,
  `ExteriorAlgebra.span_one_add_ι_eq_top`,
  `ExteriorAlgebra.not_isHomogeneous_submodule_span_one_add`,
  `ExteriorAlgebra.not_isHomogeneous_span_two_add_int`, `ExteriorAlgebra.exists_not_isHomogeneous`

## References

* Jan Snellman, *Hilbert functions over the exterior algebra and f-vectors in higher rank I:
  Amata-Crupi monomial modules, Kozlov polytopes, and r-vectors of simplicial complexes*,
  arXiv:2609.23605 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum

namespace ExteriorAlgebra

/-! ### 1. Graded Left Ideals Are Two-Sided -/

section GradedTwoSided
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Every `ℕ`-homogeneous left ideal of `ExteriorAlgebra R V` is two-sided, since homogeneous
elements `a ∈ ⋀[R]^p V` and `b ∈ ⋀[R]^q V` supercommute up to `(-1 : R) ^ (p * q)`. -/
theorem isTwoSided_of_isHomogeneous {I : Ideal (ExteriorAlgebra R V)}
    (hI : I.IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n V)) : I.IsTwoSided := by
  classical
  let 𝒜 : ℕ → Submodule R (ExteriorAlgebra R V) := fun n ↦ ⋀[R]^n V
  refine ⟨fun {a} b ha ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 a, ← DirectSum.sum_support_decompose 𝒜 b, Finset.sum_mul]
  refine I.sum_mem fun p _ ↦ ?_; rw [Finset.mul_sum]; refine I.sum_mem fun q _ ↦ ?_
  rw [TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
      (DirectSum.decompose 𝒜 a p).property (DirectSum.decompose 𝒜 b q).property,
    Algebra.smul_def]
  exact I.mul_mem_left _ (I.mul_mem_left _ (hI p ha))

private lemma coe_decompose_integerGrading_natCast (x : ExteriorAlgebra R V) (m : ℕ) :
    (DirectSum.decompose (TauCeti.ExteriorAlgebra.integerGrading R V) x (m : ℤ) :
      ExteriorAlgebra R V) =
      (DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n V) x m : ExteriorAlgebra R V) := by
  classical
  let 𝒜 : ℕ → Submodule R (ExteriorAlgebra R V) := fun n ↦ ⋀[R]^n V
  let ℬ := TauCeti.ExteriorAlgebra.integerGrading R V
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases hm : m ∈ (DirectSum.decompose 𝒜 x).support
  · rw [Finset.sum_eq_single m _ fun hnot ↦ (hnot hm).elim]
    · exact DirectSum.decompose_of_mem_same ℬ
        ((TauCeti.ExteriorAlgebra.integerGrading_natCast m).ge (DirectSum.decompose 𝒜 x m).property)
    · intro n _ hnm; exact DirectSum.decompose_of_mem_ne ℬ
        ((TauCeti.ExteriorAlgebra.integerGrading_natCast n).ge (DirectSum.decompose 𝒜 x n).property)
        (Nat.cast_injective.ne hnm)
  · rw [DFinsupp.notMem_support_iff.mp hm, ZeroMemClass.coe_zero]
    exact Finset.sum_eq_zero fun n hn ↦ DirectSum.decompose_of_mem_ne ℬ
      ((TauCeti.ExteriorAlgebra.integerGrading_natCast n).ge (DirectSum.decompose 𝒜 x n).property)
      (Nat.cast_injective.ne fun heq ↦ hm (heq ▸ hn))

/-- Equivalence of `ℕ`-homogeneity (`⋀[R]^n V`) and `ℤ`-homogeneity (`integerGrading R V`). -/
theorem isHomogeneous_iff_integerGrading {I : Ideal (ExteriorAlgebra R V)} :
    I.IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n V) ↔
      I.IsHomogeneous (TauCeti.ExteriorAlgebra.integerGrading R V) := by
  refine ⟨fun hI d x hx ↦ ?_, fun hI n x hx ↦ ?_⟩
  · rcases lt_or_ge d 0 with hd | hd
    · rw [(Submodule.mem_bot R).mp ((TauCeti.ExteriorAlgebra.integerGrading_of_neg hd).le
        (DirectSum.decompose (TauCeti.ExteriorAlgebra.integerGrading R V) x d).property)]
      exact I.zero_mem
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      rw [coe_decompose_integerGrading_natCast]; exact hI m hx
  · rw [← coe_decompose_integerGrading_natCast]; exact hI (n : ℤ) hx

/-- Every `ℤ`-homogeneous left ideal for `integerGrading R V` is two-sided. -/
theorem isTwoSided_of_isHomogeneous_integerGrading {I : Ideal (ExteriorAlgebra R V)}
    (hI : I.IsHomogeneous (TauCeti.ExteriorAlgebra.integerGrading R V)) : I.IsTwoSided :=
  isTwoSided_of_isHomogeneous (isHomogeneous_iff_integerGrading.mpr hI)

private lemma exteriorPower_le_evenOdd (n : ℕ) :
    ⋀[R]^n V ≤ CliffordAlgebra.evenOdd (0 : QuadraticForm R V) (n : ZMod 2) := by
  intro x hx; induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [Nat.cast_zero]; exact SetLike.algebraMap_mem_graded _ r
  | add _ _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | mem_mul _ hm k _ _ ih =>
    obtain ⟨v, rfl⟩ := hm; rw [Nat.cast_succ, add_comm]
    exact SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ v) ih

/-- Every `ℕ`-homogeneous ideal is `ZMod 2`-homogeneous for `CliffordAlgebra.evenOdd 0`. -/
theorem isHomogeneous_evenOdd_of_isHomogeneous {I : Ideal (ExteriorAlgebra R V)}
    (hI : I.IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n V)) :
    I.IsHomogeneous (CliffordAlgebra.evenOdd (0 : QuadraticForm R V)) := by
  classical
  let 𝒜 : ℕ → Submodule R (ExteriorAlgebra R V) := fun n ↦ ⋀[R]^n V
  let ℰ := CliffordAlgebra.evenOdd (0 : QuadraticForm R V)
  intro i x hx; change (DirectSum.decompose ℰ x i : ExteriorAlgebra R V) ∈ I
  nth_rw 1 [← DirectSum.sum_support_decompose 𝒜 x]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine I.sum_mem fun n _ ↦ ?_
  have hmem := exteriorPower_le_evenOdd n (DirectSum.decompose 𝒜 x n).property
  by_cases hi : (n : ZMod 2) = i
  · rw [← hi, DirectSum.decompose_of_mem_same ℰ hmem]; exact hI n hx
  · rw [DirectSum.decompose_of_mem_ne ℰ hmem hi]; exact I.zero_mem

/-- Any left ideal of `ExteriorAlgebra R V` generated by homogeneous elements is two-sided. -/
theorem isTwoSided_span_of_isHomogeneous {S : Set (ExteriorAlgebra R V)}
    (hS : ∀ x ∈ S, SetLike.IsHomogeneousElem (fun n : ℕ ↦ ⋀[R]^n V) x) :
    (Ideal.span S).IsTwoSided :=
  isTwoSided_of_isHomogeneous (Ideal.homogeneous_span (fun n : ℕ ↦ ⋀[R]^n V) S hS)

end GradedTwoSided

/-! ### 2. Exterior Monomial Ideals and Stanley--Reisner Correspondence -/

section MonomialIdeals
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder ι]
  (b : Module.Basis ι R V)

private lemma basis_mul_of_not_disjoint_finset {ρ σ : Finset ι} (h : ¬ Disjoint ρ σ) :
    b.ExteriorAlgebra ρ * b.ExteriorAlgebra σ = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint b ⟨ρ, rfl⟩ ⟨σ, rfl⟩ h

/-- For disjoint `ρ, σ : Finset ι`, `b.ExteriorAlgebra ρ * b.ExteriorAlgebra σ = u •
b.ExteriorAlgebra (ρ ∪ σ)` for a sign unit `u : ℤˣ`. -/
theorem exists_unit_basis_mul_of_disjoint {ρ σ : Finset ι} (h : Disjoint ρ σ) :
    ∃ u : ℤˣ, b.ExteriorAlgebra ρ * b.ExteriorAlgebra σ = u • b.ExteriorAlgebra (ρ ∪ σ) := by
  let ρ' : Set.powersetCard ι ρ.card := ⟨ρ, rfl⟩; let σ' : Set.powersetCard ι σ.card := ⟨σ, rfl⟩
  refine ⟨(Set.powersetCard.permOfDisjoint (s := ρ') (t := σ') h).sign, ?_⟩
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint b ρ' σ' h
  have hdu : (Set.powersetCard.disjUnion (s := ρ') (t := σ') h : Finset ι) = ρ ∪ σ := by
    rw [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union]
  rwa [hdu] at hmul

/-- Any left ideal containing `b.ExteriorAlgebra τ` contains `b.ExteriorAlgebra σ` for `τ ⊆ σ`. -/
theorem basis_mem_of_subset_of_mem {I : Ideal (ExteriorAlgebra R V)} {τ σ : Finset ι}
    (hτσ : τ ⊆ σ) (hτ : b.ExteriorAlgebra τ ∈ I) : b.ExteriorAlgebra σ ∈ I := by
  classical
  obtain ⟨u, hu⟩ := exists_unit_basis_mul_of_disjoint b (ρ := σ \ τ) (σ := τ)
    disjoint_sdiff_self_left
  rw [Finset.sdiff_union_of_subset hτσ] at hu
  have hmul := I.mul_mem_left (b.ExteriorAlgebra (σ \ τ)) hτ
  rw [hu] at hmul; rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hmul
  · simpa [Units.neg_smul] using Submodule.neg_mem I hmul

/-- An ideal `I : Ideal (ExteriorAlgebra R V)` is a **monomial ideal** relative to `b` if for
every `f ∈ I` and `σ ∈ (b.ExteriorAlgebra.repr f).support`, `b.ExteriorAlgebra σ ∈ I`. -/
def IsMonomialIdeal (I : Ideal (ExteriorAlgebra R V)) : Prop :=
  ∀ ⦃f : ExteriorAlgebra R V⦄, f ∈ I →
    ∀ σ ∈ (b.ExteriorAlgebra.repr f).support, b.ExteriorAlgebra σ ∈ I

lemma isMonomialIdeal_def (I : Ideal (ExteriorAlgebra R V)) : IsMonomialIdeal b I =
    (∀ ⦃f : ExteriorAlgebra R V⦄, f ∈ I →
      ∀ σ ∈ (b.ExteriorAlgebra.repr f).support, b.ExteriorAlgebra σ ∈ I) := rfl

@[grind =] lemma isMonomialIdeal_iff {b : Module.Basis ι R V} {I : Ideal (ExteriorAlgebra R V)} :
    IsMonomialIdeal b I ↔ ∀ ⦃f : ExteriorAlgebra R V⦄, f ∈ I →
      ∀ σ ∈ (b.ExteriorAlgebra.repr f).support, b.ExteriorAlgebra σ ∈ I := Iff.rfl

/-- Membership criterion for `Ideal.span (b.ExteriorAlgebra '' S)`. -/
theorem mem_ideal_span_basis_image {S : Set (Finset ι)} {f : ExteriorAlgebra R V} :
    f ∈ Ideal.span (b.ExteriorAlgebra '' S) ↔
      ∀ σ ∈ (b.ExteriorAlgebra.repr f).support, ∃ τ ∈ S, τ ⊆ σ := by
  classical
  let U : Set (Finset ι) := {σ : Finset ι | ∃ τ ∈ S, τ ⊆ σ}
  let N : Submodule R (ExteriorAlgebra R V) := Submodule.span R (b.ExteriorAlgebra '' U)
  have hmul : ∀ (a : ExteriorAlgebra R V) ⦃x : ExteriorAlgebra R V⦄, x ∈ N → a * x ∈ N := by
    intro a x hx; rw [← b.ExteriorAlgebra.linearCombination_repr a,
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    refine N.sum_mem fun ρ _ ↦ ?_; rw [Algebra.smul_mul_assoc]; refine N.smul_mem _ ?_
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨σ, ⟨τ, hτS, hτσ⟩, rfl⟩ := hy
      by_cases hdisj : Disjoint ρ σ
      · obtain ⟨u, hu⟩ := exists_unit_basis_mul_of_disjoint b hdisj
        have hb : b.ExteriorAlgebra (ρ ∪ σ) ∈ N :=
          Submodule.subset_span ⟨ρ ∪ σ, ⟨τ, hτS, hτσ.trans Finset.subset_union_right⟩, rfl⟩
        rw [hu]; rcases Int.units_eq_one_or u with rfl | rfl
        · simpa using hb
        · simpa [Units.neg_smul] using N.neg_mem hb
      · rw [basis_mul_of_not_disjoint_finset b hdisj]; exact N.zero_mem
    | zero => rw [mul_zero]; exact N.zero_mem
    | add _ _ _ _ ihy ihz => rw [mul_add]; exact N.add_mem ihy ihz
    | smul r _ _ ihy => rw [mul_smul_comm]; exact N.smul_mem r ihy
  let J : Ideal (ExteriorAlgebra R V) :=
    { carrier := N, add_mem' := N.add_mem, zero_mem' := N.zero_mem, smul_mem' := hmul }
  have hEq : Ideal.span (b.ExteriorAlgebra '' S) = J := by
    refine le_antisymm (Ideal.span_le.mpr fun _ ⟨τ, hτ, hfl⟩ ↦ hfl ▸
        Submodule.subset_span ⟨τ, ⟨τ, hτ, Finset.Subset.rfl⟩, rfl⟩) fun x hx ↦ ?_
    change x ∈ N at hx; induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨_, ⟨τ, hτS, hτσ⟩, rfl⟩ := hy
                  exact basis_mem_of_subset_of_mem b hτσ (Ideal.subset_span ⟨τ, hτS, rfl⟩)
    | zero => exact Ideal.zero_mem _
    | add _ _ _ _ ihy ihz => exact Ideal.add_mem _ ihy ihz
    | smul r y _ ihy =>
      have hs : r • y = algebraMap R (ExteriorAlgebra R V) r * y := Algebra.smul_def r y
      rw [hs]; exact Ideal.mul_mem_left _ _ ihy
  have hmemJ : f ∈ J ↔ f ∈ N := Iff.rfl
  rw [hEq, hmemJ, b.ExteriorAlgebra.mem_span_image]; rfl

/-- Every ideal generated by exterior basis monomials is a monomial ideal. -/
theorem isMonomialIdeal_span_basis_image (S : Set (Finset ι)) :
    IsMonomialIdeal b (Ideal.span (b.ExteriorAlgebra '' S)) := fun _ hf σ hσ ↦
  let ⟨_, hτS, hτσ⟩ := (mem_ideal_span_basis_image b).mp hf σ hσ
  basis_mem_of_subset_of_mem b hτσ (Ideal.subset_span ⟨_, hτS, rfl⟩)

/-- Every monomial ideal is spanned by the exterior basis monomials belonging to it. -/
theorem IsMonomialIdeal.eq_span_basis {b : Module.Basis ι R V} {I : Ideal (ExteriorAlgebra R V)}
    (hI : IsMonomialIdeal b I) :
    I = Ideal.span (b.ExteriorAlgebra '' {σ : Finset ι | b.ExteriorAlgebra σ ∈ I}) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr fun _ ⟨_, hσ, hrfl⟩ ↦ hrfl ▸ hσ)
  rw [← b.ExteriorAlgebra.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Ideal.sum_mem _ fun σ hσ ↦ ?_
  have hs : b.ExteriorAlgebra.repr f σ • b.ExteriorAlgebra σ =
      algebraMap R (ExteriorAlgebra R V) (b.ExteriorAlgebra.repr f σ) * b.ExteriorAlgebra σ :=
    Algebra.smul_def _ _
  rw [hs]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ, isMonomialIdeal_iff.mp hI hf σ hσ, rfl⟩)

/-- An ideal is monomial relative to `b` iff it is spanned by a subset of `b.ExteriorAlgebra`. -/
theorem isMonomialIdeal_iff_exists_span {I : Ideal (ExteriorAlgebra R V)} :
    IsMonomialIdeal b I ↔ ∃ S : Set (Finset ι), I = Ideal.span (b.ExteriorAlgebra '' S) :=
  ⟨fun hI ↦ ⟨{σ : Finset ι | b.ExteriorAlgebra σ ∈ I}, hI.eq_span_basis⟩,
    fun ⟨S, hS⟩ ↦ hS ▸ isMonomialIdeal_span_basis_image b S⟩

/-- Membership criterion for an exterior monomial ideal. -/
theorem IsMonomialIdeal.mem_iff {b : Module.Basis ι R V} {I : Ideal (ExteriorAlgebra R V)}
    (hI : IsMonomialIdeal b I) {f : ExteriorAlgebra R V} :
    f ∈ I ↔ ∀ σ ∈ (b.ExteriorAlgebra.repr f).support, b.ExteriorAlgebra σ ∈ I := by
  refine ⟨fun hf σ hσ ↦ isMonomialIdeal_iff.mp hI hf σ hσ, fun hf ↦ ?_⟩
  rw [← b.ExteriorAlgebra.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
  exact I.sum_mem fun σ hσ ↦ Algebra.smul_def (b.ExteriorAlgebra.repr f σ) (b.ExteriorAlgebra σ) ▸
    I.mul_mem_left _ (hf σ hσ)

/-- Two monomial ideals relative to `b` are equal iff they contain the same basis monomials. -/
theorem IsMonomialIdeal.ext_iff {b : Module.Basis ι R V} {I J : Ideal (ExteriorAlgebra R V)}
    (hI : IsMonomialIdeal b I) (hJ : IsMonomialIdeal b J) :
    I = J ↔ ∀ σ : Finset ι, b.ExteriorAlgebra σ ∈ I ↔ b.ExteriorAlgebra σ ∈ J :=
  ⟨fun h _ ↦ h ▸ Iff.rfl,
    fun h ↦ by rw [hI.eq_span_basis, hJ.eq_span_basis]; congr 1; ext; simp [h]⟩

/-- Every exterior monomial ideal is `ℕ`-homogeneous for `fun n : ℕ ↦ ⋀[R]^n V`. -/
theorem IsMonomialIdeal.isHomogeneous {b : Module.Basis ι R V} {I : Ideal (ExteriorAlgebra R V)}
    (hI : IsMonomialIdeal b I) : I.IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n V) := by
  rw [hI.eq_span_basis]
  exact Ideal.homogeneous_span _ _ fun _ ⟨σ, _, hσ⟩ ↦ hσ ▸ ⟨σ.card, basis_mem_exteriorPower b σ⟩

/-- Every exterior monomial ideal is two-sided. -/
theorem IsMonomialIdeal.isTwoSided {b : Module.Basis ι R V} {I : Ideal (ExteriorAlgebra R V)}
    (hI : IsMonomialIdeal b I) : I.IsTwoSided := isTwoSided_of_isHomogeneous hI.isHomogeneous

@[simp] theorem isMonomialIdeal_bot : IsMonomialIdeal b (⊥ : Ideal (ExteriorAlgebra R V)) := by
  intro f hf σ hσ; rw [Ideal.mem_bot.mp hf, map_zero, Finsupp.support_zero] at hσ
  exact (Finset.notMem_empty σ hσ).elim

@[simp] theorem isMonomialIdeal_top : IsMonomialIdeal b (⊤ : Ideal (ExteriorAlgebra R V)) :=
  fun _ _ _ _ ↦ Submodule.mem_top

/-- Binary sums of exterior monomial ideals are monomial ideals. -/
theorem IsMonomialIdeal.sup {b : Module.Basis ι R V} {I J : Ideal (ExteriorAlgebra R V)}
    (hI : IsMonomialIdeal b I) (hJ : IsMonomialIdeal b J) : IsMonomialIdeal b (I ⊔ J) := by
  obtain ⟨S₁, rfl⟩ := (isMonomialIdeal_iff_exists_span b).mp hI
  obtain ⟨S₂, rfl⟩ := (isMonomialIdeal_iff_exists_span b).mp hJ
  rw [← Ideal.span_union, ← Set.image_union]; exact isMonomialIdeal_span_basis_image b (S₁ ∪ S₂)

/-- Binary intersections of exterior monomial ideals are monomial ideals. -/
theorem IsMonomialIdeal.inf {b : Module.Basis ι R V} {I J : Ideal (ExteriorAlgebra R V)}
    (hI : IsMonomialIdeal b I) (hJ : IsMonomialIdeal b J) : IsMonomialIdeal b (I ⊓ J) :=
  fun _ hf σ hσ ↦ ⟨isMonomialIdeal_iff.mp hI hf.1 σ hσ, isMonomialIdeal_iff.mp hJ hf.2 σ hσ⟩

/-- Arbitrary suprema of exterior monomial ideals are monomial ideals. -/
theorem isMonomialIdeal_iSup {κ : Sort*} {I : κ → Ideal (ExteriorAlgebra R V)}
    (hI : ∀ k, IsMonomialIdeal b (I k)) : IsMonomialIdeal b (⨆ k, I k) := by
  rw [isMonomialIdeal_iff_exists_span]; refine ⟨⋃ k, {σ : Finset ι | b.ExteriorAlgebra σ ∈ I k}, ?_⟩
  rw [Set.image_iUnion, Ideal.span_iUnion]; exact iSup_congr fun k ↦ (hI k).eq_span_basis

/-- Arbitrary infima of exterior monomial ideals are monomial ideals. -/
theorem isMonomialIdeal_iInf {κ : Sort*} {I : κ → Ideal (ExteriorAlgebra R V)}
    (hI : ∀ k, IsMonomialIdeal b (I k)) : IsMonomialIdeal b (⨅ k, I k) := by
  intro f hf σ hσ; rw [Ideal.mem_iInf] at hf ⊢
  exact fun k ↦ isMonomialIdeal_iff.mp (hI k) (hf k) σ hσ

/-- Over `[Nontrivial R]`, `b.ExteriorAlgebra σ ∈ I ⊔ J ↔ b.ExteriorAlgebra σ ∈ I ∨
b.ExteriorAlgebra σ ∈ J` for monomial ideals `I, J`. -/
theorem IsMonomialIdeal.basis_mem_sup_iff [Nontrivial R] {b : Module.Basis ι R V}
    {I J : Ideal (ExteriorAlgebra R V)} (hI : IsMonomialIdeal b I) (hJ : IsMonomialIdeal b J)
    {σ : Finset ι} :
    b.ExteriorAlgebra σ ∈ I ⊔ J ↔ b.ExteriorAlgebra σ ∈ I ∨ b.ExteriorAlgebra σ ∈ J := by
  refine ⟨fun hmem ↦ ?_, fun h ↦ h.elim Ideal.mem_sup_left Ideal.mem_sup_right⟩
  rw [hI.eq_span_basis, hJ.eq_span_basis, ← Ideal.span_union, ← Set.image_union,
    mem_ideal_span_basis_image] at hmem
  have hsupp : σ ∈ (b.ExteriorAlgebra.repr (b.ExteriorAlgebra σ)).support := by
    rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self σ
  obtain ⟨τ, hτ, hτσ⟩ := hmem σ hsupp
  exact hτ.imp (fun hτI ↦ basis_mem_of_subset_of_mem b hτσ hτI)
    (fun hτJ ↦ basis_mem_of_subset_of_mem b hτσ hτJ)

/-- The **exterior Stanley--Reisner ideal** of `Δ : LowerSet (Finset ι)` relative to `b`. -/
noncomputable def stanleyReisnerIdeal (Δ : LowerSet (Finset ι)) : Ideal (ExteriorAlgebra R V) :=
  Ideal.span ((fun σ ↦ b.ExteriorAlgebra σ) '' {σ : Finset ι | σ ∉ Δ})

lemma stanleyReisnerIdeal_def (Δ : LowerSet (Finset ι)) : stanleyReisnerIdeal b Δ =
    Ideal.span ((fun σ ↦ b.ExteriorAlgebra σ) '' {σ : Finset ι | σ ∉ Δ}) := rfl

theorem basis_mem_stanleyReisnerIdeal {Δ : LowerSet (Finset ι)} {σ : Finset ι} (hσ : σ ∉ Δ) :
    b.ExteriorAlgebra σ ∈ stanleyReisnerIdeal b Δ := Ideal.subset_span ⟨σ, hσ, rfl⟩

@[grind =] theorem mem_stanleyReisnerIdeal_iff {Δ : LowerSet (Finset ι)} {f : ExteriorAlgebra R V} :
    f ∈ stanleyReisnerIdeal b Δ ↔ ∀ σ ∈ (b.ExteriorAlgebra.repr f).support, σ ∉ Δ := by
  rw [stanleyReisnerIdeal_def, mem_ideal_span_basis_image]
  exact ⟨fun h σ hσ hmem ↦ let ⟨_, hτ, hτσ⟩ := h σ hσ; hτ (Δ.lower hτσ hmem),
    fun h σ hσ ↦ ⟨σ, h σ hσ, Finset.Subset.rfl⟩⟩

@[simp, grind =] theorem basis_mem_stanleyReisnerIdeal_iff [Nontrivial R]
    {Δ : LowerSet (Finset ι)} {σ : Finset ι} :
    b.ExteriorAlgebra σ ∈ stanleyReisnerIdeal b Δ ↔ σ ∉ Δ := by
  rw [mem_stanleyReisnerIdeal_iff, Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero]
  simp

/-- Every exterior Stanley--Reisner ideal is a monomial ideal. -/
theorem isMonomialIdeal_stanleyReisnerIdeal (Δ : LowerSet (Finset ι)) :
    IsMonomialIdeal b (stanleyReisnerIdeal b Δ) := isMonomialIdeal_span_basis_image b _

/-- Every exterior Stanley--Reisner ideal is `ℕ`-homogeneous. -/
theorem isHomogeneous_stanleyReisnerIdeal (Δ : LowerSet (Finset ι)) :
    (stanleyReisnerIdeal b Δ).IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n V) :=
  (isMonomialIdeal_stanleyReisnerIdeal b Δ).isHomogeneous

/-- Every exterior Stanley--Reisner ideal is two-sided. -/
instance isTwoSided_stanleyReisnerIdeal (Δ : LowerSet (Finset ι)) :
    (stanleyReisnerIdeal b Δ).IsTwoSided := (isMonomialIdeal_stanleyReisnerIdeal b Δ).isTwoSided

@[simp, grind =] theorem stanleyReisnerIdeal_bot :
    stanleyReisnerIdeal b (⊥ : LowerSet (Finset ι)) = ⊤ := by
  rw [Ideal.eq_top_iff_one, show (1 : ExteriorAlgebra R V) = b.ExteriorAlgebra ∅ by
    simp [ExteriorAlgebra.basis_apply]]
  exact basis_mem_stanleyReisnerIdeal b LowerSet.notMem_bot

@[simp, grind =] theorem stanleyReisnerIdeal_top :
    stanleyReisnerIdeal b (⊤ : LowerSet (Finset ι)) = ⊥ := by
  rw [stanleyReisnerIdeal_def, show {σ : Finset ι | σ ∉ (⊤ : LowerSet (Finset ι))} = ∅ by
    ext σ; simp, Set.image_empty, Ideal.span_empty]

theorem stanleyReisnerIdeal_anti :
    Antitone (stanleyReisnerIdeal b : LowerSet (Finset ι) → Ideal (ExteriorAlgebra R V)) :=
  fun _ _ h _ hf ↦ (mem_stanleyReisnerIdeal_iff b).mpr fun σ hσ hmem ↦
    ((mem_stanleyReisnerIdeal_iff b).mp hf) σ hσ (h hmem)

@[simp, grind =] theorem stanleyReisnerIdeal_sup (Δ₁ Δ₂ : LowerSet (Finset ι)) :
    stanleyReisnerIdeal b (Δ₁ ⊔ Δ₂) = stanleyReisnerIdeal b Δ₁ ⊓ stanleyReisnerIdeal b Δ₂ := by
  ext f; simp only [mem_stanleyReisnerIdeal_iff, LowerSet.mem_sup_iff, not_or, Ideal.mem_inf]
  exact ⟨fun h ↦ ⟨fun σ hσ ↦ (h σ hσ).1, fun σ hσ ↦ (h σ hσ).2⟩,
    fun ⟨h1, h2⟩ σ hσ ↦ ⟨h1 σ hσ, h2 σ hσ⟩⟩

@[simp, grind =] theorem stanleyReisnerIdeal_inf (Δ₁ Δ₂ : LowerSet (Finset ι)) :
    stanleyReisnerIdeal b (Δ₁ ⊓ Δ₂) = stanleyReisnerIdeal b Δ₁ ⊔ stanleyReisnerIdeal b Δ₂ := by
  rw [stanleyReisnerIdeal_def, stanleyReisnerIdeal_def, stanleyReisnerIdeal_def,
    ← Ideal.span_union, ← Set.image_union]
  congr 2; ext σ; simp only [Set.mem_ofPred_eq, LowerSet.mem_inf_iff, not_and_or, Set.mem_union]

/-- Whenever `∅ ∈ Δ` (`Δ ≠ ⊥`), `stanleyReisnerIdeal b Δ` lies in `ker exteriorAugmentation`. -/
theorem stanleyReisnerIdeal_le_ker_exteriorAugmentation {Δ : LowerSet (Finset ι)}
    (h0 : (∅ : Finset ι) ∈ Δ) :
    stanleyReisnerIdeal b Δ ≤ RingHom.ker (Superalgebra.exteriorAugmentation R V).toRingHom := by
  rw [← Superalgebra.bodyIdeal_exteriorAlgebra_eq_ker, stanleyReisnerIdeal_def, Ideal.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨i, hi⟩ := (Finset.ne_empty_iff_nonempty (s := σ)).mp fun h ↦ hσ (h ▸ h0)
  have hι : b.ExteriorAlgebra {i} ∈
      Superalgebra.bodyIdeal (CliffordAlgebra.evenOdd (0 : QuadraticForm R V)) := by
    rw [TauCeti.ExteriorAlgebra.basis_singleton]
    exact Superalgebra.mem_bodyIdeal_of_mem_one (CliffordAlgebra.ι_mem_evenOdd_one _ (b i))
  exact basis_mem_of_subset_of_mem b (Finset.singleton_subset_iff.mpr hi) hι

/-- The **Stanley--Reisner complex** `{σ : Finset ι | b.ExteriorAlgebra σ ∉ I}` of an ideal `I`. -/
def stanleyReisnerComplex (I : Ideal (ExteriorAlgebra R V)) : LowerSet (Finset ι) where
  carrier := {σ : Finset ι | b.ExteriorAlgebra σ ∉ I}
  lower' _ _ hτσ hσ hτ := hσ (basis_mem_of_subset_of_mem b hτσ hτ)

lemma stanleyReisnerComplex_def (I : Ideal (ExteriorAlgebra R V)) :
    stanleyReisnerComplex b I = ⟨{σ : Finset ι | b.ExteriorAlgebra σ ∉ I},
      fun _ _ hτσ hσ hτ ↦ hσ (basis_mem_of_subset_of_mem b hτσ hτ)⟩ := rfl

@[simp] lemma coe_stanleyReisnerComplex (I : Ideal (ExteriorAlgebra R V)) :
    (stanleyReisnerComplex b I : Set (Finset ι)) = {σ : Finset ι | b.ExteriorAlgebra σ ∉ I} := rfl

@[simp, grind =] theorem mem_stanleyReisnerComplex_iff {I : Ideal (ExteriorAlgebra R V)}
    {σ : Finset ι} : σ ∈ stanleyReisnerComplex b I ↔ b.ExteriorAlgebra σ ∉ I := Iff.rfl

theorem stanleyReisnerComplex_anti :
    Antitone (stanleyReisnerComplex b : Ideal (ExteriorAlgebra R V) → LowerSet (Finset ι)) :=
  fun _ _ hIJ _ hσ hmem ↦ hσ (hIJ hmem)

@[simp, grind =] theorem stanleyReisnerComplex_top :
    stanleyReisnerComplex b (⊤ : Ideal (ExteriorAlgebra R V)) = ⊥ :=
  SetLike.ext fun _ ↦ ⟨fun h ↦ (h Submodule.mem_top).elim, False.elim⟩

@[simp, grind =] theorem stanleyReisnerComplex_bot [Nontrivial R] :
    stanleyReisnerComplex b (⊥ : Ideal (ExteriorAlgebra R V)) = ⊤ := SetLike.ext fun σ ↦
  ⟨fun _ ↦ LowerSet.mem_top, fun _ hmem ↦ b.ExteriorAlgebra.ne_zero σ (Ideal.mem_bot.mp hmem)⟩

@[simp, grind =] theorem stanleyReisnerComplex_inf (I J : Ideal (ExteriorAlgebra R V)) :
    stanleyReisnerComplex b (I ⊓ J) = stanleyReisnerComplex b I ⊔ stanleyReisnerComplex b J :=
  SetLike.ext fun _ ↦ by
    simp only [LowerSet.mem_sup_iff, mem_stanleyReisnerComplex_iff, Ideal.mem_inf, not_and_or]

theorem stanleyReisnerComplex_sup [Nontrivial R] {I J : Ideal (ExteriorAlgebra R V)}
    (hI : IsMonomialIdeal b I) (hJ : IsMonomialIdeal b J) :
    stanleyReisnerComplex b (I ⊔ J) = stanleyReisnerComplex b I ⊓ stanleyReisnerComplex b J :=
  SetLike.ext fun _ ↦ by
    simp only [LowerSet.mem_inf_iff, mem_stanleyReisnerComplex_iff, hI.basis_mem_sup_iff hJ, not_or]

@[simp, grind =] theorem stanleyReisnerIdeal_stanleyReisnerComplex_eq_self
    {I : Ideal (ExteriorAlgebra R V)} (hI : IsMonomialIdeal b I) :
    stanleyReisnerIdeal b (stanleyReisnerComplex b I) = I := by
  have heq : {σ : Finset ι | σ ∉ stanleyReisnerComplex b I} =
      {σ : Finset ι | b.ExteriorAlgebra σ ∈ I} := by ext σ; simp
  rw [stanleyReisnerIdeal_def, heq, ← hI.eq_span_basis]

theorem isMonomialIdeal_iff_stanleyReisnerIdeal_eq {I : Ideal (ExteriorAlgebra R V)} :
    IsMonomialIdeal b I ↔ stanleyReisnerIdeal b (stanleyReisnerComplex b I) = I :=
  ⟨fun hI ↦ stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b hI,
    fun h ↦ h ▸ isMonomialIdeal_stanleyReisnerIdeal b (stanleyReisnerComplex b I)⟩

@[simp, grind =] theorem stanleyReisnerComplex_stanleyReisnerIdeal [Nontrivial R]
    (Δ : LowerSet (Finset ι)) : stanleyReisnerComplex b (stanleyReisnerIdeal b Δ) = Δ :=
  SetLike.ext fun _ ↦ by
    rw [mem_stanleyReisnerComplex_iff, basis_mem_stanleyReisnerIdeal_iff, not_not]

@[simp, grind =] theorem stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff [Nontrivial R]
    {Δ₁ Δ₂ : LowerSet (Finset ι)} :
    stanleyReisnerIdeal b Δ₁ ≤ stanleyReisnerIdeal b Δ₂ ↔ Δ₂ ≤ Δ₁ :=
  ⟨fun h ↦ by rw [← stanleyReisnerComplex_stanleyReisnerIdeal b Δ₂,
      ← stanleyReisnerComplex_stanleyReisnerIdeal b Δ₁]; exact stanleyReisnerComplex_anti b h,
    fun h ↦ stanleyReisnerIdeal_anti b h⟩

/-- Order-reversing Galois isomorphism between `LowerSet (Finset ι)` and exterior monomial ideals
of `ExteriorAlgebra R V` over `[Nontrivial R]`. -/
noncomputable def stanleyReisnerOrderIso [Nontrivial R] :
    LowerSet (Finset ι) ≃o {I : Ideal (ExteriorAlgebra R V) // IsMonomialIdeal b I}ᵒᵈ where
  toFun Δ := OrderDual.toDual ⟨stanleyReisnerIdeal b Δ, isMonomialIdeal_stanleyReisnerIdeal b Δ⟩
  invFun I := stanleyReisnerComplex b (OrderDual.ofDual I).val
  left_inv Δ := stanleyReisnerComplex_stanleyReisnerIdeal b Δ
  right_inv I := OrderDual.toDual.injective <| Subtype.ext <|
    stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b (OrderDual.ofDual I).property
  map_rel_iff' := stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff b

lemma stanleyReisnerOrderIso_def [Nontrivial R] : stanleyReisnerOrderIso b =
    { toFun := fun Δ ↦ OrderDual.toDual
        ⟨stanleyReisnerIdeal b Δ, isMonomialIdeal_stanleyReisnerIdeal b Δ⟩
      invFun := fun I ↦ stanleyReisnerComplex b (OrderDual.ofDual I).val
      left_inv := fun Δ ↦ stanleyReisnerComplex_stanleyReisnerIdeal b Δ
      right_inv := fun I ↦ OrderDual.toDual.injective <| Subtype.ext <|
        stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b (OrderDual.ofDual I).property
      map_rel_iff' := stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff b } := rfl

@[simp, grind =] lemma stanleyReisnerOrderIso_apply [Nontrivial R] (Δ : LowerSet (Finset ι)) :
    stanleyReisnerOrderIso b Δ =
      OrderDual.toDual ⟨stanleyReisnerIdeal b Δ, isMonomialIdeal_stanleyReisnerIdeal b Δ⟩ := rfl

@[simp, grind =] lemma stanleyReisnerOrderIso_symm_apply [Nontrivial R]
    (I : {I : Ideal (ExteriorAlgebra R V) // IsMonomialIdeal b I}ᵒᵈ) :
    (stanleyReisnerOrderIso b).symm I = stanleyReisnerComplex b (OrderDual.ofDual I).val := rfl

end MonomialIdeals

/-! ### 3. Standard Monomial Basis and Hilbert Function of Exterior Face Rings -/

section StandardMonomialBasis
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder ι]
  (b : Module.Basis ι R V)

/-- `R`-submodule of `ExteriorAlgebra R V` spanned by `{b.ExteriorAlgebra σ | σ ∈ Δ}`. -/
noncomputable def faceSupportedSubmodule (Δ : LowerSet (Finset ι)) :
    Submodule R (ExteriorAlgebra R V) :=
  Submodule.span R (b.ExteriorAlgebra '' (Δ : Set (Finset ι)))

lemma faceSupportedSubmodule_def (Δ : LowerSet (Finset ι)) :
    faceSupportedSubmodule b Δ = Submodule.span R (b.ExteriorAlgebra '' (Δ : Set (Finset ι))) := rfl

@[grind =] theorem mem_faceSupportedSubmodule_iff {Δ : LowerSet (Finset ι)}
    {f : ExteriorAlgebra R V} :
    f ∈ faceSupportedSubmodule b Δ ↔ ∀ σ ∈ (b.ExteriorAlgebra.repr f).support, σ ∈ Δ := by
  rw [faceSupportedSubmodule_def, b.ExteriorAlgebra.mem_span_image]; rfl

theorem mem_faceSupportedSubmodule_iff_repr {Δ : LowerSet (Finset ι)} {f : ExteriorAlgebra R V} :
    f ∈ faceSupportedSubmodule b Δ ↔ ∀ σ : Finset ι, σ ∉ Δ → b.ExteriorAlgebra.repr f σ = 0 := by
  rw [mem_faceSupportedSubmodule_iff]
  exact ⟨fun h σ hσ ↦ by_contra fun hne ↦ hσ (h σ (Finsupp.mem_support_iff.mpr hne)),
    fun h σ hσ ↦ by_contra fun hnot ↦ Finsupp.mem_support_iff.mp hσ (h σ hnot)⟩

@[simp, grind =] theorem faceSupportedSubmodule_bot :
    faceSupportedSubmodule b (⊥ : LowerSet (Finset ι)) = ⊥ := by
  rw [faceSupportedSubmodule_def, LowerSet.coe_bot, Set.image_empty, Submodule.span_empty]

@[simp, grind =] theorem faceSupportedSubmodule_top :
    faceSupportedSubmodule b (⊤ : LowerSet (Finset ι)) = ⊤ := by
  rw [faceSupportedSubmodule_def, LowerSet.coe_top, Set.image_univ, b.ExteriorAlgebra.span_eq]

/-- Idempotent `R`-linear projection retaining basis monomials indexed by faces of `Δ`. -/
noncomputable def faceTruncate (Δ : LowerSet (Finset ι)) :
    ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V :=
  let _ := Classical.decPred fun σ : Finset ι ↦ σ ∈ Δ
  b.ExteriorAlgebra.repr.symm.toLinearMap ∘ₗ
    (Submodule.subtype _ ∘ₗ Finsupp.restrictDom R R (Δ : Set (Finset ι))) ∘ₗ
    b.ExteriorAlgebra.repr.toLinearMap

lemma faceTruncate_def (Δ : LowerSet (Finset ι)) : faceTruncate b Δ =
    let _ := Classical.decPred fun σ : Finset ι ↦ σ ∈ Δ
    b.ExteriorAlgebra.repr.symm.toLinearMap ∘ₗ
      (Submodule.subtype _ ∘ₗ Finsupp.restrictDom R R (Δ : Set (Finset ι))) ∘ₗ
      b.ExteriorAlgebra.repr.toLinearMap := rfl

theorem repr_faceTruncate (Δ : LowerSet (Finset ι)) [DecidablePred (· ∈ Δ)]
    (f : ExteriorAlgebra R V) (σ : Finset ι) :
    b.ExteriorAlgebra.repr (faceTruncate b Δ f) σ =
      if σ ∈ Δ then b.ExteriorAlgebra.repr f σ else 0 := by
  let _ := Classical.decPred fun τ : Finset ι ↦ τ ∈ Δ
  have hdef : b.ExteriorAlgebra.repr (faceTruncate b Δ f) =
      Finsupp.filter (fun τ : Finset ι ↦ τ ∈ Δ) (b.ExteriorAlgebra.repr f) :=
    b.ExteriorAlgebra.repr.apply_symm_apply _
  rw [hdef, Finsupp.filter_apply]; congr

@[simp] theorem repr_faceTruncate_of_mem {Δ : LowerSet (Finset ι)} (f : ExteriorAlgebra R V)
    {σ : Finset ι} (hσ : σ ∈ Δ) :
    b.ExteriorAlgebra.repr (faceTruncate b Δ f) σ = b.ExteriorAlgebra.repr f σ := by
  classical
  rw [repr_faceTruncate, ite_eq_left hσ]

@[simp] theorem repr_faceTruncate_of_notMem {Δ : LowerSet (Finset ι)} (f : ExteriorAlgebra R V)
    {σ : Finset ι} (hσ : σ ∉ Δ) :
    b.ExteriorAlgebra.repr (faceTruncate b Δ f) σ = 0 := by
  classical
  rw [repr_faceTruncate, ite_eq_right hσ]

theorem faceTruncate_mem_faceSupportedSubmodule (Δ : LowerSet (Finset ι))
    (f : ExteriorAlgebra R V) : faceTruncate b Δ f ∈ faceSupportedSubmodule b Δ :=
  (mem_faceSupportedSubmodule_iff_repr b).mpr fun _ hσ ↦ repr_faceTruncate_of_notMem b f hσ

theorem faceTruncate_eq_self_of_mem {Δ : LowerSet (Finset ι)} {f : ExteriorAlgebra R V}
    (hf : f ∈ faceSupportedSubmodule b Δ) : faceTruncate b Δ f = f := by
  classical
  apply b.ExteriorAlgebra.repr.injective; ext σ; rw [repr_faceTruncate]
  split_ifs with hσ
  · rfl
  · exact ((mem_faceSupportedSubmodule_iff_repr b).mp hf σ hσ).symm

@[simp, grind =] theorem faceTruncate_idem (Δ : LowerSet (Finset ι)) :
    faceTruncate b Δ ∘ₗ faceTruncate b Δ = faceTruncate b Δ := LinearMap.ext fun f ↦ by
  rw [LinearMap.comp_apply]
  exact faceTruncate_eq_self_of_mem b (faceTruncate_mem_faceSupportedSubmodule b Δ f)

@[simp, grind =] theorem ker_faceTruncate (Δ : LowerSet (Finset ι)) :
    LinearMap.ker (faceTruncate b Δ) = (stanleyReisnerIdeal b Δ).restrictScalars R := by
  classical
  ext f; rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_stanleyReisnerIdeal_iff]
  refine ⟨fun h σ hσ hmem ↦ ?_, fun h ↦ ?_⟩
  · have hc : b.ExteriorAlgebra.repr (faceTruncate b Δ f) σ = 0 := by rw [h, map_zero]; rfl
    rw [repr_faceTruncate_of_mem b f hmem] at hc; exact (Finsupp.mem_support_iff.mp hσ) hc
  · apply b.ExteriorAlgebra.repr.injective; ext σ
    rw [repr_faceTruncate, map_zero, zero_apply]
    split_ifs with hσ
    · by_contra hne; exact h σ (Finsupp.mem_support_iff.mpr hne) hσ
    · rfl

@[simp, grind =] theorem range_faceTruncate (Δ : LowerSet (Finset ι)) :
    LinearMap.range (faceTruncate b Δ) = faceSupportedSubmodule b Δ :=
  le_antisymm (by rintro _ ⟨f, rfl⟩; exact faceTruncate_mem_faceSupportedSubmodule b Δ f)
    (fun f hf ↦ ⟨f, faceTruncate_eq_self_of_mem b hf⟩)

private lemma faceTruncate_sub_mem_stanleyReisnerIdeal (Δ : LowerSet (Finset ι))
    (f : ExteriorAlgebra R V) : faceTruncate b Δ f - f ∈ stanleyReisnerIdeal b Δ := by
  rw [← Submodule.restrictScalars_mem R, ← ker_faceTruncate b Δ, LinearMap.mem_ker, map_sub]
  have hid := LinearMap.congr_fun (faceTruncate_idem b Δ) f
  rw [LinearMap.comp_apply] at hid; rw [hid, sub_self]

/-- Canonical `R`-linear isomorphism between `ExteriorAlgebra R V ⧸ stanleyReisnerIdeal b Δ` and
`faceSupportedSubmodule b Δ`. -/
noncomputable def stanleyReisnerLinearEquiv (Δ : LowerSet (Finset ι)) :
    (ExteriorAlgebra R V ⧸ stanleyReisnerIdeal b Δ) ≃ₗ[R] faceSupportedSubmodule b Δ :=
  let fwdHom := QuotientAddGroup.lift (stanleyReisnerIdeal b Δ).toAddSubgroup
    ((faceTruncate b Δ).codRestrict (faceSupportedSubmodule b Δ)
      (faceTruncate_mem_faceSupportedSubmodule b Δ)).toAddMonoidHom
    (fun f hf ↦ Subtype.ext <| by
      change faceTruncate b Δ f = 0
      rw [← LinearMap.mem_ker, ker_faceTruncate, Submodule.restrictScalars_mem]; exact hf)
  { toFun := fwdHom, map_add' := fwdHom.map_add
    map_smul' := fun r x ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hsmul : r • Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) f =
          Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) (r • f) :=
        (map_smul (Ideal.Quotient.mkₐ R (stanleyReisnerIdeal b Δ)) r f).symm
      rw [hsmul]
      change (⟨faceTruncate b Δ (r • f), faceTruncate_mem_faceSupportedSubmodule b Δ _⟩ :
        faceSupportedSubmodule b Δ) = r • ⟨faceTruncate b Δ f, _⟩
      exact Subtype.ext (map_smul (faceTruncate b Δ) r f)
    invFun := fun g ↦ Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) g.val
    left_inv := fun x ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) (faceTruncate b Δ f) = _
      rw [Ideal.Quotient.eq]; exact faceTruncate_sub_mem_stanleyReisnerIdeal b Δ f
    right_inv := fun g ↦ Subtype.ext (faceTruncate_eq_self_of_mem b g.property) }

@[simp, grind =] theorem coe_stanleyReisnerLinearEquiv_mk (Δ : LowerSet (Finset ι))
    (f : ExteriorAlgebra R V) : ((stanleyReisnerLinearEquiv b Δ
      (Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) f)) : ExteriorAlgebra R V) =
      faceTruncate b Δ f := rfl

@[simp, grind =] theorem stanleyReisnerLinearEquiv_symm_apply (Δ : LowerSet (Finset ι))
    (g : faceSupportedSubmodule b Δ) :
    (stanleyReisnerLinearEquiv b Δ).symm g =
        Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) g.val := rfl

/-- Image of `faceSupportedSubmodule b Δ` under `b.ExteriorAlgebra.repr`. -/
theorem map_repr_faceSupportedSubmodule (Δ : LowerSet (Finset ι)) :
    (faceSupportedSubmodule b Δ).map b.ExteriorAlgebra.repr.toLinearMap =
      Finsupp.supported R R (Δ : Set (Finset ι)) := by
  rw [faceSupportedSubmodule_def, Submodule.map_span, Finsupp.supported_eq_span_single]
  congr 1; ext y; simp only [Set.mem_image, LinearEquiv.coe_toLinearMap, SetLike.mem_coe,
    exists_exists_and_eq_and, Module.Basis.repr_self]

/-- `R`-linear equivalence `faceSupportedSubmodule b Δ ≃ₗ[R] ({σ : Finset ι // σ ∈ Δ} →₀ R)`. -/
noncomputable def faceSupportedSubmoduleEquivFinsupp (Δ : LowerSet (Finset ι)) :
    faceSupportedSubmodule b Δ ≃ₗ[R] ({σ : Finset ι // σ ∈ Δ} →₀ R) :=
  ((Submodule.equivMapOfInjective b.ExteriorAlgebra.repr.toLinearMap
      b.ExteriorAlgebra.repr.injective (faceSupportedSubmodule b Δ)).trans
    (LinearEquiv.ofEq _ _ (map_repr_faceSupportedSubmodule b Δ))).trans
    (Finsupp.supportedEquivFinsupp (Δ : Set (Finset ι)))

lemma faceSupportedSubmoduleEquivFinsupp_def (Δ : LowerSet (Finset ι)) :
    faceSupportedSubmoduleEquivFinsupp b Δ =
      ((Submodule.equivMapOfInjective b.ExteriorAlgebra.repr.toLinearMap
          b.ExteriorAlgebra.repr.injective (faceSupportedSubmodule b Δ)).trans
        (LinearEquiv.ofEq _ _ (map_repr_faceSupportedSubmodule b Δ))).trans
        (Finsupp.supportedEquivFinsupp (Δ : Set (Finset ι))) := rfl

@[simp] theorem faceSupportedSubmoduleEquivFinsupp_apply (Δ : LowerSet (Finset ι))
    (g : faceSupportedSubmodule b Δ) (σ : {σ : Finset ι // σ ∈ Δ}) :
    faceSupportedSubmoduleEquivFinsupp b Δ g σ = b.ExteriorAlgebra.repr g.val σ.val := rfl

@[simp] theorem coe_faceSupportedSubmoduleEquivFinsupp_symm_single (Δ : LowerSet (Finset ι))
    (σ : {σ : Finset ι // σ ∈ Δ}) (r : R) :
    ((faceSupportedSubmoduleEquivFinsupp b Δ).symm (Finsupp.single σ r) :
      ExteriorAlgebra R V) = r • b.ExteriorAlgebra σ.val := by
  classical
  have hmem := Submodule.smul_mem (faceSupportedSubmodule b Δ) r
    (Submodule.subset_span ⟨σ.val, σ.property, rfl⟩)
  have hfwd : faceSupportedSubmoduleEquivFinsupp b Δ ⟨r • b.ExteriorAlgebra σ.val, hmem⟩ =
      Finsupp.single σ r := by
    ext τ; rw [faceSupportedSubmoduleEquivFinsupp_apply, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Subtype.val_inj]
  exact congrArg Subtype.val ((faceSupportedSubmoduleEquivFinsupp b Δ).symm_apply_eq.mpr hfwd.symm)

/-- Standard monomial `R`-basis of `ExteriorAlgebra R V ⧸ stanleyReisnerIdeal b Δ`. -/
noncomputable def stanleyReisnerMonomialBasis (Δ : LowerSet (Finset ι)) :
    Module.Basis {σ : Finset ι // σ ∈ Δ} R (ExteriorAlgebra R V ⧸ stanleyReisnerIdeal b Δ) :=
  Module.Basis.ofRepr <|
    (stanleyReisnerLinearEquiv b Δ).trans (faceSupportedSubmoduleEquivFinsupp b Δ)

lemma stanleyReisnerMonomialBasis_def (Δ : LowerSet (Finset ι)) :
    stanleyReisnerMonomialBasis b Δ = Module.Basis.ofRepr
      ((stanleyReisnerLinearEquiv b Δ).trans (faceSupportedSubmoduleEquivFinsupp b Δ)) := rfl

@[simp, grind =] theorem stanleyReisnerMonomialBasis_apply (Δ : LowerSet (Finset ι))
    (σ : {σ : Finset ι // σ ∈ Δ}) :
    stanleyReisnerMonomialBasis b Δ σ =
      Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) (b.ExteriorAlgebra σ.val) := by
  change (stanleyReisnerLinearEquiv b Δ).symm
      ((faceSupportedSubmoduleEquivFinsupp b Δ).symm (Finsupp.single σ 1)) = _
  rw [stanleyReisnerLinearEquiv_symm_apply, coe_faceSupportedSubmoduleEquivFinsupp_symm_single,
    one_smul]

@[simp, grind =] theorem stanleyReisnerMonomialBasis_repr_mk_apply (Δ : LowerSet (Finset ι))
    (f : ExteriorAlgebra R V) (σ : {σ : Finset ι // σ ∈ Δ}) :
    (stanleyReisnerMonomialBasis b Δ).repr (Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) f) σ =
      b.ExteriorAlgebra.repr f σ.val := by
  change faceSupportedSubmoduleEquivFinsupp b Δ
    (stanleyReisnerLinearEquiv b Δ (Ideal.Quotient.mk (stanleyReisnerIdeal b Δ) f)) σ = _
  rw [faceSupportedSubmoduleEquivFinsupp_apply, coe_stanleyReisnerLinearEquiv_mk,
    repr_faceTruncate_of_mem b f σ.property]

/-- Over `[Nontrivial R]`, `ExteriorAlgebra R V ⧸ stanleyReisnerIdeal b Δ` is nontrivial iff
`Δ ≠ ⊥`. -/
theorem nontrivial_quotient_stanleyReisnerIdeal_iff [Nontrivial R] {Δ : LowerSet (Finset ι)} :
    Nontrivial (ExteriorAlgebra R V ⧸ stanleyReisnerIdeal b Δ) ↔ Δ ≠ ⊥ := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, not_iff_not]
  exact ⟨fun h ↦ by
      rw [← stanleyReisnerComplex_stanleyReisnerIdeal b Δ, h, stanleyReisnerComplex_top],
    fun h ↦ by rw [h, stanleyReisnerIdeal_bot]⟩

/-- The degree-`j` quotient piece of `ExteriorAlgebra R V ⧸ stanleyReisnerIdeal b Δ` is spanned
by the standard monomial basis vectors indexed by faces of cardinality `j`. -/
theorem quotientPiece_stanleyReisnerIdeal_eq_span (Δ : LowerSet (Finset ι)) (j : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece (fun n : ℕ ↦ ⋀[R]^n V) (stanleyReisnerIdeal b Δ) j =
      Submodule.span R ((stanleyReisnerMonomialBasis b Δ) ''
        {σ : {σ : Finset ι // σ ∈ Δ} | σ.val.card = j}) := by
  classical
  refine le_antisymm ?_ ?_
  · intro x hx; obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    let B := b.exteriorPower j
    have hfsum : f = (B.repr ⟨f, hf⟩).sum fun s r ↦ r • b.ExteriorAlgebra s.val := by
      have hsub := congrArg (⋀[R]^j V).subtype (B.linearCombination_repr ⟨f, hf⟩).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hsub
      refine hsub.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
      rw [Submodule.coe_subtype, SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
    change Ideal.Quotient.mkₐ R (stanleyReisnerIdeal b Δ) f ∈ _
    rw [hfsum, Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    by_cases hs : s.val ∈ Δ
    · refine Submodule.subset_span ⟨⟨s.val, hs⟩, s.property, ?_⟩
      rw [stanleyReisnerMonomialBasis_apply, Ideal.Quotient.mkₐ_eq_mk]
    · have hz : (Ideal.Quotient.mkₐ R (stanleyReisnerIdeal b Δ)) (b.ExteriorAlgebra s.val) = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact basis_mem_stanleyReisnerIdeal b hs
      rw [hz]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨⟨σ, hσ⟩, hcard, rfl⟩; rw [stanleyReisnerMonomialBasis_apply]
    refine TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ?_
    rw [← hcard]; exact basis_mem_exteriorPower b σ

end StandardMonomialBasis

section HilbertComparison

private lemma finrank_span_basis_image {κ k E : Type*} [Field k] [AddCommGroup E]
    [Module k E] (B : Module.Basis κ k E) (s : Set κ) [Fintype s] :
    Module.finrank k (Submodule.span k (B '' s)) = Fintype.card s := by
  have hmap : (Submodule.span k (B '' s)).map B.repr.toLinearMap = Finsupp.supported k k s := by
    rw [Submodule.map_span, Finsupp.supported_eq_span_single]; congr 1; ext y
    simp only [Set.mem_image, LinearEquiv.coe_toLinearMap, exists_exists_and_eq_and,
        Module.Basis.repr_self]
  let e : Submodule.span k (B '' s) ≃ₗ[k] (s →₀ k) :=
    ((Submodule.equivMapOfInjective B.repr.toLinearMap B.repr.injective _).trans
      (LinearEquiv.ofEq _ _ hmap)).trans (Finsupp.supportedEquivFinsupp s)
  rw [e.finrank_eq, Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis s k _)]

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Fintype ι] [LinearOrder ι] (b : Module.Basis ι k V)

/-- Exact Hilbert function of the exterior face ring: `Module.finrank k` of its degree-`j`
quotient piece equals `Δ.faceCount j`. -/
theorem finrank_quotientPiece_stanleyReisnerIdeal (Δ : LowerSet (Finset ι)) (j : ℕ) :
    Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece (fun n : ℕ ↦ ⋀[k]^n V)
          (stanleyReisnerIdeal b Δ) j) = Δ.faceCount j := by
  classical
  rw [quotientPiece_stanleyReisnerIdeal_eq_span]
  let eqv : ↥{σ : {σ : Finset ι // σ ∈ Δ} | σ.val.card = j} ≃ Δ.facesOfCard j :=
    { toFun := fun ⟨⟨σ, hσ⟩, hcard⟩ ↦ ⟨σ, LowerSet.mem_facesOfCard.mpr ⟨hσ, hcard⟩⟩
      invFun := fun ⟨σ, hmem⟩ ↦
        ⟨⟨σ, (LowerSet.mem_facesOfCard.mp hmem).1⟩, (LowerSet.mem_facesOfCard.mp hmem).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : Fintype.card ↥{σ : {σ : Finset ι // σ ∈ Δ} | σ.val.card = j} = Δ.faceCount j := by
    rw [Fintype.card_congr eqv, Fintype.card_coe, LowerSet.faceCount_def]
  rw [finrank_span_basis_image (stanleyReisnerMonomialBasis b Δ), hcard]

/-- Total dimension of `ExteriorAlgebra k V ⧸ stanleyReisnerIdeal b Δ` equals `Δ.facesFinset.card`.
-/
theorem finrank_quotient_stanleyReisnerIdeal (Δ : LowerSet (Finset ι)) :
    Module.finrank k (ExteriorAlgebra k V ⧸ stanleyReisnerIdeal b Δ) = Δ.facesFinset.card := by
  classical
  let eqv : {σ : Finset ι // σ ∈ Δ} ≃ Δ.facesFinset :=
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, LowerSet.mem_facesFinset.mpr hσ⟩
      invFun := fun ⟨σ, hmem⟩ ↦ ⟨σ, LowerSet.mem_facesFinset.mp hmem⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Module.finrank_eq_card_basis (stanleyReisnerMonomialBasis b Δ),
    Fintype.card_congr eqv, Fintype.card_coe]

/-- Summing `finrank` of the degree-`j` pieces for `Δ = ⊤` recovers
`Module.finrank k (ExteriorAlgebra k V) = 2 ^ Module.finrank k V`. -/
theorem sum_finrank_quotientPiece_stanleyReisnerIdeal_top :
    ∑ j ∈ Finset.range (Fintype.card ι + 1),
        Module.finrank k
          (TauCeti.GradedAlgebra.quotientPiece (fun n : ℕ ↦ ⋀[k]^n V)
            (stanleyReisnerIdeal b (⊤ : LowerSet (Finset ι))) j) =
      Module.finrank k (ExteriorAlgebra k V) := by
  have _ : Module.Free k V := Module.Free.of_basis b
  have _ : Module.Finite k V := Module.Finite.of_basis b
  simp_rw [finrank_quotientPiece_stanleyReisnerIdeal]
  rw [LowerSet.sum_faceCount, LowerSet.facesFinset_top, Finset.card_univ, Fintype.card_finset,
    ← Module.finrank_eq_card_basis b, TauCeti.ExteriorAlgebra.finrank_eq_two_pow]

omit [Fintype ι] [LinearOrder ι] in
private lemma mem_artinianStanleyReisnerIdeal_iff (Δ : LowerSet (Finset ι))
    {f : MvPolynomial ι k} :
    f ∈ MvPolynomial.stanleyReisnerIdeal k Δ.toSetLowerSet ⊔
        Ideal.span (Set.range fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι k) ^ 2) ↔
      ∀ m ∈ f.support, (∃ i : ι, 2 ≤ m i) ∨ m.support ∉ Δ := by
  classical
  let S₁ : Set (ι →₀ ℕ) :=
    (fun σ : Finset ι ↦ σ.sum fun i ↦ Finsupp.single i 1) '' {σ : Finset ι | σ ∉ Δ}
  let S₂ : Set (ι →₀ ℕ) := Set.range fun i : ι ↦ Finsupp.single i 2
  have hSR : MvPolynomial.stanleyReisnerIdeal k Δ.toSetLowerSet =
      Ideal.span ((fun m ↦ MvPolynomial.monomial m (1 : k)) '' S₁) := by
    rw [MvPolynomial.stanleyReisnerIdeal_def]; congr 1; ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, LowerSet.mem_toSetLowerSet_coe, S₁,
      exists_exists_and_eq_and, MvPolynomial.squarefreeMonomial_eq_monomial]
  have hSq : Ideal.span (Set.range fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι k) ^ 2) =
      Ideal.span ((fun m ↦ MvPolynomial.monomial m (1 : k)) '' S₂) := by
    congr 1; ext p
    simp only [Set.mem_range, Set.mem_image, S₂, exists_exists_eq_and,
      MvPolynomial.X_pow_eq_monomial]
  rw [hSR, hSq, ← Ideal.span_union, ← Set.image_union, MvPolynomial.mem_ideal_span_monomial_image]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨s, hs | hs, hsm⟩ := h m hm
    · right; obtain ⟨σ, hσ, rfl⟩ := hs; refine fun hmem ↦ hσ (Δ.lower (fun i hi ↦ ?_) hmem)
      have h1 : 1 ≤ m i := by simpa [sum_apply, Finsupp.single_apply, hi] using hsm i
      exact Finsupp.mem_support_iff.mpr (by omega)
    · left; obtain ⟨i, rfl⟩ := hs; exact ⟨i, by simpa using hsm i⟩
  · rcases h m hm with ⟨i, hi⟩ | hmΔ
    · refine ⟨Finsupp.single i 2, Or.inr ⟨i, rfl⟩, fun j ↦ ?_⟩
      by_cases hj : i = j
      · subst hj; simpa using hi
      · simp [Finsupp.single_eq_of_ne (Ne.symm hj)]
    · refine ⟨m.support.sum fun i ↦ Finsupp.single i 1, Or.inl ⟨m.support, hmΔ, rfl⟩, fun j ↦ ?_⟩
      by_cases hj : j ∈ m.support
      · simpa [sum_apply, Finsupp.single_apply, hj] using
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      · simp [sum_apply, Finsupp.single_apply, hj]

omit [LinearOrder ι] in
/-- Hilbert-function comparison with the artinified polynomial Stanley--Reisner ring:
the degree-`j` quotient piece of the artinified polynomial Stanley--Reisner ring
`MvPolynomial ι k ⧸ (stanleyReisnerIdeal k Δ.toSetLowerSet ⊔ Ideal.span (Set.range (X · ^ 2)))`
also has `k`-dimension `Δ.faceCount j`. -/
theorem finrank_quotientPiece_artinianStanleyReisner (Δ : LowerSet (Finset ι)) (j : ℕ) :
    Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι k)
          (MvPolynomial.stanleyReisnerIdeal k Δ.toSetLowerSet ⊔
            Ideal.span (Set.range fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι k) ^ 2)) j) =
      Δ.faceCount j := by
  classical
  let J : Ideal (MvPolynomial ι k) :=
    MvPolynomial.stanleyReisnerIdeal k Δ.toSetLowerSet ⊔
      Ideal.span (Set.range fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι k) ^ 2)
  let indExp : Finset ι → (ι →₀ ℕ) := fun σ ↦ σ.sum fun i ↦ Finsupp.single i 1
  have hindExp_le : ∀ (σ : Finset ι) (i : ι), indExp σ i ≤ 1 := fun σ i ↦ by
    simp only [indExp, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq]
    split_ifs <;> simp
  have hindExp_deg : ∀ (σ : Finset ι), (indExp σ).degree = σ.card := fun σ ↦ by
    dsimp [indExp]; rw [map_sum]; simp
  let S := Δ.facesOfCard j
  let ψ : MvPolynomial ι k →ₗ[k] (S → k) :=
    { toFun := fun f σ ↦ f.coeff (indExp σ.val), map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hψ_ker : ∀ f ∈ J, ψ f = 0 := by
    intro f hf; ext ⟨σ, hσ⟩; by_contra hne
    rcases (mem_artinianStanleyReisnerIdeal_iff Δ).mp hf (indExp σ)
        (MvPolynomial.mem_support_iff.mpr hne) with ⟨i, hi⟩ | hnotΔ
    · have := hindExp_le σ i; omega
    · rw [MvPolynomial.support_finset_sum_single_one] at hnotΔ
      exact hnotΔ (LowerSet.mem_facesOfCard.mp hσ).1
  let ψHom := QuotientAddGroup.lift J.toAddSubgroup ψ.toAddMonoidHom hψ_ker
  let ψBar : (MvPolynomial ι k ⧸ J) →ₗ[k] (S → k) :=
    { toFun := ψHom, map_add' := ψHom.map_add
      map_smul' := fun r x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hsmul : r • Ideal.Quotient.mk J f = Ideal.Quotient.mk J (r • f) :=
          (map_smul (Ideal.Quotient.mkₐ k J) r f).symm
        rw [hsmul]; exact map_smul ψ r f }
  let P := TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι k) J j
  let ψP : P →ₗ[k] (S → k) := ψBar.comp P.subtype
  have hinj : Function.Injective ψP := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ h0
    obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero]; dsimp only
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_artinianStanleyReisnerIdeal_iff]
    intro m hm; by_contra hnot; push Not at hnot
    have hm_eq : m = indExp m.support := by
      ext i; simp only [indExp, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq]
      split_ifs with hi
      · have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi); have := hnot.1 i; omega
      · exact Finsupp.notMem_support_iff.mp hi
    have hm_card : m.support.card = j := by
      have hm_deg : m.degree = j := by
        rw [Finsupp.degree_eq_weight_one]
        exact (MvPolynomial.mem_homogeneousSubmodule j f).mp hf (MvPolynomial.mem_support_iff.mp hm)
      exact (hindExp_deg m.support).symm.trans (hm_eq ▸ hm_deg)
    have hcoeff := congrFun h0 ⟨m.support, LowerSet.mem_facesOfCard.mpr ⟨hnot.2, hm_card⟩⟩
    change f.coeff (indExp m.support) = 0 at hcoeff
    rw [← hm_eq] at hcoeff; exact MvPolynomial.mem_support_iff.mp hm hcoeff
  have hsurj : Function.Surjective ψP := by
    intro g; let f : MvPolynomial ι k := ∑ σ : S, MvPolynomial.monomial (indExp σ.val) (g σ)
    have hf : f ∈ MvPolynomial.homogeneousSubmodule ι k j :=
      Submodule.sum_mem _ fun σ _ ↦ (MvPolynomial.mem_homogeneousSubmodule j _).mpr
        (MvPolynomial.isHomogeneous_monomial (g σ)
          (by rw [hindExp_deg, (LowerSet.mem_facesOfCard.mp σ.property).2]))
    refine ⟨⟨Ideal.Quotient.mk J f, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hf⟩, ?_⟩
    ext τ; change f.coeff (indExp τ.val) = g τ; dsimp only [f]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single τ]
    · simp
    · intro σ _ hστ; rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq; apply hστ; apply Subtype.ext
      simpa [indExp, MvPolynomial.support_finset_sum_single_one] using
        congrArg Finsupp.support heq.symm
    · intro hnot; exact (hnot (Finset.mem_univ τ)).elim
  rw [(LinearEquiv.ofBijective ψP ⟨hinj, hsurj⟩).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, LowerSet.faceCount_def]

omit [Fintype ι] in
/-- Exact Hilbert-function identity between the exterior face ring and the artinified polynomial
Stanley--Reisner ring over any field `k` and finite vertex type `ι`. -/
theorem finrank_quotientPiece_eq_artinianStanleyReisner [Finite ι] (Δ : LowerSet (Finset ι))
    (j : ℕ) :
    Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece (fun n : ℕ ↦ ⋀[k]^n V)
          (stanleyReisnerIdeal b Δ) j) =
      Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι k)
          (MvPolynomial.stanleyReisnerIdeal k Δ.toSetLowerSet ⊔
            Ideal.span (Set.range fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι k) ^ 2)) j) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [finrank_quotientPiece_stanleyReisnerIdeal, finrank_quotientPiece_artinianStanleyReisner]

end HilbertComparison

/-! ### 4. Nontriviality and Sharpness Witnesses -/

section Witnesses

private lemma repr_mul_basis_eq_zero_of_not {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [LinearOrder ι] (b : Module.Basis ι R V) {ρ τ σ : Finset ι}
    (h : Disjoint ρ τ → ρ ∪ τ ≠ σ) :
    b.ExteriorAlgebra.repr (b.ExteriorAlgebra ρ * b.ExteriorAlgebra τ) σ = 0 := by
  by_cases hdisj : Disjoint ρ τ
  · obtain ⟨u, hu⟩ := exists_unit_basis_mul_of_disjoint b hdisj
    have hne : ρ ∪ τ ≠ σ := h hdisj
    rw [hu]; rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul, hne]
  · rw [basis_mul_of_not_disjoint_finset b hdisj, map_zero, zero_apply]

private lemma repr_mul_basis_eq_zero_of_card_le {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [LinearOrder ι] (b : Module.Basis ι R V) {ρ τ σ : Finset ι}
    (hρ : ρ.Nonempty) (hcard : σ.card ≤ τ.card) :
    b.ExteriorAlgebra.repr (b.ExteriorAlgebra ρ * b.ExteriorAlgebra τ) σ = 0 :=
  repr_mul_basis_eq_zero_of_not b fun hdisj heq ↦ by
    have h1 := Finset.card_pos.mpr hρ; have h2 := Finset.card_union_of_disjoint hdisj
    rw [heq] at h2; omega

private lemma repr_mul_eq_sum {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [LinearOrder ι] (b : Module.Basis ι R V) (a y : ExteriorAlgebra R V) (σ : Finset ι) :
    b.ExteriorAlgebra.repr (a * y) σ = ∑ ρ ∈ (b.ExteriorAlgebra.repr a).support,
      b.ExteriorAlgebra.repr a ρ * b.ExteriorAlgebra.repr (b.ExteriorAlgebra ρ * y) σ := by
  conv_lhs => rw [← b.ExteriorAlgebra.linearCombination_repr a, Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.sum_mul, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Algebra.smul_mul_assoc, map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, smul_eq_mul]

private lemma exteriorAugmentation_eq_repr_empty {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [LinearOrder ι] (b : Module.Basis ι R V) (a : ExteriorAlgebra R V) :
    Superalgebra.exteriorAugmentation R V a = b.ExteriorAlgebra.repr a ∅ := by
  conv_lhs => rw [← b.ExteriorAlgebra.linearCombination_repr a, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  rw [Finset.sum_eq_single ∅ _ fun hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul, map_zero]]
  · have h1 : b.ExteriorAlgebra (∅ : Finset ι) = 1 := by simp [ExteriorAlgebra.basis_apply]
    rw [map_smul, h1, map_one, smul_eq_mul, mul_one]
  · intro ρ _ hρ
    have hker := stanleyReisnerIdeal_le_ker_exteriorAugmentation b (Δ := LowerSet.Iic ∅)
      (by simp) (basis_mem_stanleyReisnerIdeal b (by simpa [Finset.subset_empty] using hρ))
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hker
    rw [map_smul, hker, smul_zero]

/-- Over `[Nontrivial R]`, `stanleyReisnerIdeal b (LowerSet.Iic {1})` in
`ExteriorAlgebra R (Fin 2 → R)` is a nonzero proper monomial ideal. -/
theorem exists_isMonomialIdeal (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ I : Ideal (ExteriorAlgebra R (Fin 2 → R)),
      IsMonomialIdeal (Pi.basisFun R (Fin 2)) I ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
  let b := Pi.basisFun R (Fin 2); let Δ : LowerSet (Finset (Fin 2)) := LowerSet.Iic {1}
  refine ⟨stanleyReisnerIdeal b Δ, isMonomialIdeal_stanleyReisnerIdeal b Δ, ?_, ?_⟩
  · intro hbot; have hmem : b.ExteriorAlgebra {0} ∈ stanleyReisnerIdeal b Δ :=
      basis_mem_stanleyReisnerIdeal b (by simp [Δ])
    rw [hbot, Ideal.mem_bot] at hmem; exact b.ExteriorAlgebra.ne_zero {0} hmem
  · intro htop; have hb0 : b.ExteriorAlgebra ∅ ∈ stanleyReisnerIdeal b Δ := by
      simpa [ExteriorAlgebra.basis_apply] using htop.symm ▸ Submodule.mem_top
    exact (basis_mem_stanleyReisnerIdeal_iff b).mp hb0 (by simp [Δ])

/-- Over `[Nontrivial R]`, `Ideal.span {e_0 + e_1}` in `ExteriorAlgebra R (Fin 2 → R)` is not a
monomial ideal relative to the standard basis. -/
theorem not_isMonomialIdeal_span_add (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsMonomialIdeal (Pi.basisFun R (Fin 2))
      (Ideal.span ({ι R (Pi.basisFun R (Fin 2) 0) + ι R (Pi.basisFun R (Fin 2) 1)} :
        Set (ExteriorAlgebra R (Fin 2 → R)))) := by
  let b := Pi.basisFun R (Fin 2)
  let I : Ideal (ExteriorAlgebra R (Fin 2 → R)) := Ideal.span ({ι R (b 0) + ι R (b 1)} : Set _)
  intro hmon
  have h0supp : ({0} : Finset (Fin 2)) ∈
      (b.ExteriorAlgebra.repr (ι R (b 0) + ι R (b 1))).support := by
    rw [← TauCeti.ExteriorAlgebra.basis_singleton b 0,
      ← TauCeti.ExteriorAlgebra.basis_singleton b 1,
      map_add, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.mem_support_iff,
      add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : ({0} : Finset (Fin 2)) ≠ {1}), add_zero]
    exact one_ne_zero
  have hb0 : ι R (b 0) ∈ I := by
    rw [← TauCeti.ExteriorAlgebra.basis_singleton b 0]
    exact hmon (Ideal.subset_span (Set.mem_singleton _)) {0} h0supp
  let f : (Fin 2 → R) →ₗ[R] R :=
    { toFun := fun v ↦ v 0 - v 1, map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  let φ : ExteriorAlgebra R (Fin 2 → R) →ₐ[R] ExteriorAlgebra R R := ExteriorAlgebra.map f
  have hker : I ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_le]; rintro _ rfl; change φ (ι R (b 0) + ι R (b 1)) = 0; simp [φ, f, b]
  have hzero : φ (ι R (b 0)) = 0 := hker hb0
  rw [show φ (ι R (b 0)) = Superalgebra.dualGrassmannGen R by
    simp [φ, Superalgebra.dualGrassmannGen_def, f, b]] at hzero
  exact Superalgebra.dualGrassmannGen_ne_zero R hzero

/-- Over `[Nontrivial R]`, `ExteriorAlgebra R (Fin 2 → R)` admits a nonzero proper
`ℕ`-homogeneous two-sided ideal that is not a monomial ideal. -/
theorem exists_isHomogeneous_not_isMonomialIdeal (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ I : Ideal (ExteriorAlgebra R (Fin 2 → R)),
      I.IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n (Fin 2 → R)) ∧ I.IsTwoSided ∧
        ¬ IsMonomialIdeal (Pi.basisFun R (Fin 2)) I ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
  let b := Pi.basisFun R (Fin 2); let g : ExteriorAlgebra R (Fin 2 → R) := ι R (b 0) + ι R (b 1)
  let I : Ideal (ExteriorAlgebra R (Fin 2 → R)) := Ideal.span ({g} : Set _)
  have hg1 : g ∈ ⋀[R]^1 (Fin 2 → R) := by
    rw [ExteriorAlgebra.exteriorPower, pow_one]
    exact Submodule.add_mem _ (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hhom : I.IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n (Fin 2 → R)) :=
    Ideal.homogeneous_span _ _ fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ⟨1, hg1⟩
  refine ⟨I, hhom, isTwoSided_of_isHomogeneous hhom, not_isMonomialIdeal_span_add R, ?_, ?_⟩
  · intro hbot
    have hg0 : g = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    have hc := congrArg (fun x ↦ b.ExteriorAlgebra.repr x {0}) hg0
    rw [show g = b.ExteriorAlgebra {0} + b.ExteriorAlgebra {1} by
      simp [g, TauCeti.ExteriorAlgebra.basis_singleton], map_add, Module.Basis.repr_self,
      Module.Basis.repr_self, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : ({0} : Finset (Fin 2)) ≠ {1}), add_zero, map_zero,
      zero_apply] at hc
    exact one_ne_zero hc
  · intro htop
    have hle : I ≤ RingHom.ker (Superalgebra.exteriorAugmentation R (Fin 2 → R)).toRingHom := by
      rw [Ideal.span_le]; rintro _ rfl
      change Superalgebra.exteriorAugmentation R _ g = 0; simp [g, map_add]
    have haug : Superalgebra.exteriorAugmentation R (Fin 2 → R) 1 = 0 :=
      hle (htop.symm ▸ Submodule.mem_top)
    rw [map_one] at haug; exact one_ne_zero haug

/-- In `ExteriorAlgebra R (Fin 2 → R)`, `1 + ι R (e 0)` is a unit so
`Ideal.span {1 + ι R (e 0)} = ⊤`. -/
theorem span_one_add_ι_eq_top (R : Type*) [CommRing R] :
    Ideal.span ({1 + ι R (Pi.basisFun R (Fin 2) 0)} :
      Set (ExteriorAlgebra R (Fin 2 → R))) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hmul : (1 - ι R (Pi.basisFun R (Fin 2) 0)) * (1 + ι R (Pi.basisFun R (Fin 2) 0)) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, ι_sq_zero, add_zero,
      add_sub_cancel_right]
  have hmem : (1 - ι R (Pi.basisFun R (Fin 2) 0)) * (1 + ι R (Pi.basisFun R (Fin 2) 0)) ∈
      Ideal.span ({1 + ι R (Pi.basisFun R (Fin 2) 0)} : Set (ExteriorAlgebra R (Fin 2 → R))) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  rwa [hmul] at hmem

/-- Over `[Nontrivial R]`, `Submodule.span R {1 + ι R (e 0)}` is not `ℕ`-homogeneous in
`ExteriorAlgebra R (Fin 2 → R)`. -/
theorem not_isHomogeneous_submodule_span_one_add (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Submodule.IsHomogeneous
      (Submodule.span R ({1 + ι R (Pi.basisFun R (Fin 2) 0)} :
        Set (ExteriorAlgebra R (Fin 2 → R))))
      (fun n : ℕ ↦ ⋀[R]^n (Fin 2 → R)) := by
  let 𝒜 : ℕ → Submodule R (ExteriorAlgebra R (Fin 2 → R)) := fun n ↦ ⋀[R]^n (Fin 2 → R)
  let e0 := ι R (Pi.basisFun R (Fin 2) 0); intro hhom
  have h0 : (DirectSum.decompose 𝒜 (1 + e0) 0 : ExteriorAlgebra R (Fin 2 → R)) ∈
      Submodule.span R ({1 + e0} : Set _) := hhom 0 (Submodule.subset_span (Set.mem_singleton _))
  have he01 : e0 ∈ 𝒜 1 := by dsimp [𝒜]; rw [ExteriorAlgebra.exteriorPower, pow_one]; exact ⟨_, rfl⟩
  have hdecomp0 : (DirectSum.decompose 𝒜 (1 + e0) 0 : ExteriorAlgebra R (Fin 2 → R)) = 1 := by
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜)),
      DirectSum.decompose_of_mem_ne 𝒜 he01 (by decide : 1 ≠ 0)]
    simp
  rw [hdecomp0, Submodule.mem_span_singleton] at h0; obtain ⟨r, hr⟩ := h0
  have haug := congrArg (Superalgebra.exteriorAugmentation R (Fin 2 → R)) hr
  rw [map_smul, map_add, map_one, Superalgebra.exteriorAugmentation_ι, add_zero, smul_eq_mul,
    mul_one] at haug
  rw [haug, one_smul, add_eq_left] at hr
  have hc := congrArg (fun x ↦ (Pi.basisFun R (Fin 2)).ExteriorAlgebra.repr x {0}) hr
  rw [show e0 = (Pi.basisFun R (Fin 2)).ExteriorAlgebra {0} from
    (TauCeti.ExteriorAlgebra.basis_singleton _ 0).symm, Module.Basis.repr_self,
    Finsupp.single_eq_same, map_zero, zero_apply] at hc
  exact one_ne_zero hc

/-- Over `ℤ`, `Ideal.span {2 + ι ℤ (e 0)}` in `ExteriorAlgebra ℤ (Fin 2 → ℤ)` is not
`ℕ`-homogeneous. -/
theorem not_isHomogeneous_span_two_add_int :
    ¬ (Ideal.span ({(2 : ExteriorAlgebra ℤ (Fin 2 → ℤ)) + ι ℤ (Pi.basisFun ℤ (Fin 2) 0)} :
        Set (ExteriorAlgebra ℤ (Fin 2 → ℤ)))).IsHomogeneous
      (fun n : ℕ ↦ ⋀[ℤ]^n (Fin 2 → ℤ)) := by
  let b := Pi.basisFun ℤ (Fin 2)
  let 𝒜 : ℕ → Submodule ℤ (ExteriorAlgebra ℤ (Fin 2 → ℤ)) := fun n ↦ ⋀[ℤ]^n (Fin 2 → ℤ)
  let g : ExteriorAlgebra ℤ (Fin 2 → ℤ) := 2 + ι ℤ (b 0); intro hhom
  have h0 : (DirectSum.decompose 𝒜 g 0 : ExteriorAlgebra ℤ (Fin 2 → ℤ)) ∈
      Ideal.span ({g} : Set (ExteriorAlgebra ℤ (Fin 2 → ℤ))) :=
    hhom 0 (Ideal.subset_span (Set.mem_singleton _))
  have h2mem : (2 : ExteriorAlgebra ℤ (Fin 2 → ℤ)) ∈ 𝒜 0 := by
    rw [← map_ofNat (algebraMap ℤ (ExteriorAlgebra ℤ (Fin 2 → ℤ))) 2]
    exact SetLike.algebraMap_mem_graded _ 2
  have he01 : ι ℤ (b 0) ∈ 𝒜 1 := by
    dsimp [𝒜]; rw [ExteriorAlgebra.exteriorPower, pow_one]; exact ⟨_, rfl⟩
  have hdec : (DirectSum.decompose 𝒜 g 0 : ExteriorAlgebra ℤ (Fin 2 → ℤ)) = 2 := by
    dsimp [g]; rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same 𝒜 h2mem,
      DirectSum.decompose_of_mem_ne 𝒜 he01 (by decide : 1 ≠ 0)]
    simp
  rw [hdec] at h0; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h0; rw [smul_eq_mul] at ha
  have haug := congrArg (Superalgebra.exteriorAugmentation ℤ (Fin 2 → ℤ)) ha
  have hga : Superalgebra.exteriorAugmentation ℤ (Fin 2 → ℤ) g = 2 := by
    simp [g, map_add, map_ofNat]
  rw [map_mul, hga, map_ofNat, exteriorAugmentation_eq_repr_empty b] at haug
  have ha0 : b.ExteriorAlgebra.repr a ∅ = 1 := by omega
  have hae0 : b.ExteriorAlgebra.repr (a * ι ℤ (b 0)) {0} = b.ExteriorAlgebra.repr a ∅ := by
    rw [← TauCeti.ExteriorAlgebra.basis_singleton b 0, repr_mul_eq_sum]
    rw [Finset.sum_eq_single ∅ _ fun hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]]
    · have h1 : b.ExteriorAlgebra (∅ : Finset (Fin 2)) = 1 := by simp [ExteriorAlgebra.basis_apply]
      rw [h1, one_mul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    · intro ρ _ hρ
      rw [repr_mul_basis_eq_zero_of_card_le b (Finset.ne_empty_iff_nonempty.mp hρ) le_rfl,
        mul_zero]
  have h2coord : b.ExteriorAlgebra.repr (2 : ExteriorAlgebra ℤ (Fin 2 → ℤ)) {0} = 0 := by
    have h1 : (1 : ExteriorAlgebra ℤ (Fin 2 → ℤ)) = b.ExteriorAlgebra ∅ := by
      simp [ExteriorAlgebra.basis_apply]
    rw [show (2 : ExteriorAlgebra ℤ (Fin 2 → ℤ)) = 1 + 1 by norm_num, h1, map_add,
      Module.Basis.repr_self, add_apply,
      Finsupp.single_eq_of_ne (by decide : ({0} : Finset (Fin 2)) ≠ ∅), add_zero]
  have hmul : b.ExteriorAlgebra.repr (a * g) {0} =
      2 * b.ExteriorAlgebra.repr a {0} + b.ExteriorAlgebra.repr a ∅ := by
    dsimp [g]; rw [mul_add, show a * (2 : ExteriorAlgebra ℤ (Fin 2 → ℤ)) = (2 : ℤ) • a by
      rw [mul_two, two_zsmul], map_add, map_zsmul, add_apply, smul_apply,
      smul_eq_mul, hae0]
  have hc := congrArg (fun x ↦ b.ExteriorAlgebra.repr x {0}) ha
  rw [hmul, ha0, h2coord] at hc; omega

/-- Over `[Nontrivial R]`, `Ideal.span {e_0 + e_1 * e_2}` in `ExteriorAlgebra R (Fin 3 → R)` is a
nonzero proper ideal that is not `ℕ`-homogeneous. -/
theorem exists_not_isHomogeneous (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ I : Ideal (ExteriorAlgebra R (Fin 3 → R)),
      ¬ I.IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n (Fin 3 → R)) ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
  let b := Pi.basisFun R (Fin 3)
  let 𝒜 : ℕ → Submodule R (ExteriorAlgebra R (Fin 3 → R)) := fun n ↦ ⋀[R]^n (Fin 3 → R)
  let g : ExteriorAlgebra R (Fin 3 → R) := ι R (b 0) + ι R (b 1) * ι R (b 2)
  let I : Ideal (ExteriorAlgebra R (Fin 3 → R)) := Ideal.span ({g} : Set _)
  have hg_eq : g = b.ExteriorAlgebra {0} + b.ExteriorAlgebra {1, 2} := by
    rw [TauCeti.ExteriorAlgebra.basis_singleton,
      TauCeti.ExteriorAlgebra.basis_pair b (by decide : (1 : Fin 3) < 2)]
  have hinv : ∀ x ∈ I, b.ExteriorAlgebra.repr x {0} = b.ExteriorAlgebra.repr x {1, 2} := by
    intro x hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hx : x ∈ Ideal.span ({g} : Set _))
    rw [smul_eq_mul] at ha; subst ha
    rw [repr_mul_eq_sum b a g {0}, repr_mul_eq_sum b a g {1, 2}]
    refine Finset.sum_congr rfl fun ρ _ ↦ congrArg _ ?_
    rw [hg_eq, mul_add]; rcases ρ.eq_empty_or_nonempty with rfl | hρ
    · have h1 : b.ExteriorAlgebra (∅ : Finset (Fin 3)) = 1 := by simp [ExteriorAlgebra.basis_apply]
      rw [h1, one_mul, one_mul, map_add, Module.Basis.repr_self, Module.Basis.repr_self]
      simp [show ({0} : Finset (Fin 3)) ≠ {1, 2} by decide,
        show ({1, 2} : Finset (Fin 3)) ≠ {0} by decide]
    · have h1 := repr_mul_basis_eq_zero_of_card_le b hρ (σ := {0}) (τ := {0}) le_rfl
      have h2 := repr_mul_basis_eq_zero_of_card_le b hρ (σ := {0}) (τ := {1, 2}) (by decide)
      have h3 := repr_mul_basis_eq_zero_of_card_le b hρ (σ := {1, 2}) (τ := {1, 2}) le_rfl
      have h4 := repr_mul_basis_eq_zero_of_not b (ρ := ρ) (τ := {0}) (σ := {1, 2}) fun _ heq ↦ by
        have h0m : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) :=
          heq ▸ Finset.mem_union_right ρ (Finset.mem_singleton_self 0)
        revert h0m; decide
      rw [map_add, add_apply, add_apply, h1, h2, h3, h4]
  refine ⟨I, ?_, ?_, ?_⟩
  · intro hhom
    have h1 : (DirectSum.decompose 𝒜 g 1 : ExteriorAlgebra R (Fin 3 → R)) ∈ I :=
      hhom 1 (Ideal.subset_span (Set.mem_singleton _))
    have hm0 : b.ExteriorAlgebra {0} ∈ 𝒜 1 := by
      simpa only [Finset.card_singleton] using basis_mem_exteriorPower b {0}
    have hm12 : b.ExteriorAlgebra {1, 2} ∈ 𝒜 2 := by
      simpa only [show ({1, 2} : Finset (Fin 3)).card = 2 by decide] using
        basis_mem_exteriorPower b {1, 2}
    have hdec : (DirectSum.decompose 𝒜 g 1 : ExteriorAlgebra R (Fin 3 → R)) =
        b.ExteriorAlgebra {0} := by
      rw [hg_eq, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        DirectSum.decompose_of_mem_same 𝒜 hm0,
        DirectSum.decompose_of_mem_ne 𝒜 hm12 (by decide : 2 ≠ 1)]
      simp
    rw [hdec] at h1; have hc := hinv _ h1
    rw [Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0})] at hc
    exact one_ne_zero hc
  · intro hbot
    have hg0 : g = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    have hc := congrArg (fun x ↦ b.ExteriorAlgebra.repr x {0}) hg0
    rw [hg_eq, map_add, Module.Basis.repr_self, Module.Basis.repr_self, add_apply,
      Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : ({0} : Finset (Fin 3)) ≠ {1, 2}),
      add_zero, map_zero, zero_apply] at hc
    exact one_ne_zero hc
  · intro htop
    have hle : I ≤ RingHom.ker (Superalgebra.exteriorAugmentation R (Fin 3 → R)).toRingHom := by
      rw [Ideal.span_le]; rintro _ rfl; change Superalgebra.exteriorAugmentation R _ g = 0
      simp [g, map_add, map_mul]
    have haug : Superalgebra.exteriorAugmentation R (Fin 3 → R) 1 = 0 :=
      hle (htop.symm ▸ Submodule.mem_top)
    rw [map_one] at haug; exact one_ne_zero haug

end Witnesses

end ExteriorAlgebra
