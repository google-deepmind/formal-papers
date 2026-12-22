module

public import PaperLib.RingTheory.Groebner.PommaretBasis.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Descending Strongly Stable Ideals, Borel-Fixed Ideals, and Symmetric Monomial Ideals

This module develops the theory of descending strongly stable monomial ideals
(`X 0 > X 1 > ⋯ > X (d - 1)`), Borel-fixed ideals under upper-triangular invertible linear
transformations, and symmetric (permutation-invariant) monomial ideals in `MvPolynomial (Fin d) R`.

## Main declarations

- Descending strongly stable ideals: `PaperLib.MvPolynomial.IsDescStronglyStable`,
  `PaperLib.MvPolynomial.isDescStronglyStable_def`,
  `PaperLib.MvPolynomial.isDescStronglyStable_iff`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.isMonomialIdeal`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.exchange`,
  `PaperLib.MvPolynomial.isDescStronglyStable_bot`,
  `PaperLib.MvPolynomial.isDescStronglyStable_top`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.inf`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.sup`.
- Reversal equivalence with ascending strong stability:
  `PaperLib.MvPolynomial.IsMonomialIdeal.map_rename_equiv`,
  `PaperLib.MvPolynomial.isMonomialIdeal_map_rename_equiv_iff`,
  `PaperLib.MvPolynomial.isMonomialIdeal_map_rename_rev_iff`,
  `PaperLib.MvPolynomial.mem_map_rename_equiv_iff`,
  `PaperLib.MvPolynomial.isDescStronglyStable_iff_isStronglyStable_map_rev`.
- Minimal-generator criterion and pure-power degree bound:
  `PaperLib.MvPolynomial.isDescStronglyStable_of_minimalMonomialExponents`,
  `PaperLib.MvPolynomial.isDescStronglyStable_of_minimalMonomialFinset`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.monomial_mem_of_le_degree`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.degree_le_of_mem_minimalMonomialExponents`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.le_of_single_mem_minimalMonomialExponents`.
- Borel group inversion, Borel-fixed ideals, and characteristic-zero equivalence:
  `PaperLib.Matrix.IsUpperTriangular.inv_of_isUnit_det`,
  `PaperLib.MvPolynomial.linearSubst_leftInverse_of_isUnit_det`,
  `PaperLib.MvPolynomial.linearSubst_rightInverse_of_isUnit_det`,
  `PaperLib.MvPolynomial.linearSubst_bijective_of_isUnit_det`,
  `PaperLib.MvPolynomial.IsBorelFixed`, `PaperLib.MvPolynomial.isBorelFixed_def`,
  `PaperLib.MvPolynomial.isBorelFixed_iff`, `PaperLib.MvPolynomial.IsBorelFixed.mem_iff`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.isBorelFixed`,
  `PaperLib.MvPolynomial.IsBorelFixed.isDescStronglyStable`,
  `PaperLib.MvPolynomial.isDescStronglyStable_iff_isBorelFixed_of_isMonomialIdeal`.
- Symmetric monomial ideals and monotone orbit representatives:
  `PaperLib.MvPolynomial.IsSymmetricIdeal`, `PaperLib.MvPolynomial.isSymmetricIdeal_def`,
  `PaperLib.MvPolynomial.isSymmetricIdeal_iff`, `PaperLib.MvPolynomial.IsSymmetricIdeal.mem_iff`,
  `PaperLib.MvPolynomial.symmetrizeExponents`, `PaperLib.MvPolynomial.symmetrizeFinset`,
  `PaperLib.MvPolynomial.isSymmetricIdeal_iff_minimalMonomialExponents`,
  `PaperLib.MvPolynomial.IsSymmetricIdeal.symmetrize_minimalMonomialExponents_inter_monotone`,
  `PaperLib.MvPolynomial.monotone_le_of_perm_le`,
  `PaperLib.MvPolynomial.monotone_le_of_mapDomain_le`,
  `PaperLib.MvPolynomial.isAntichain_symmetrizeExponents_of_monotone`,
  `PaperLib.MvPolynomial.minimalMonomialExponents_span_symmetrize`,
  `PaperLib.MvPolynomial.minimalMonomialExponents_span_symmetrize_inter_monotone`.
- Concrete `Fin 2` witnesses over `ℚ`: `PaperLib.MvPolynomial.descBorelWitnessIdeal`,
  `PaperLib.MvPolynomial.isDescStronglyStable_descBorelWitnessIdeal`,
  `PaperLib.MvPolynomial.not_isStronglyStable_descBorelWitnessIdeal`,
  `PaperLib.MvPolynomial.not_isSymmetricIdeal_descBorelWitnessIdeal`,
  `PaperLib.MvPolynomial.isBorelFixed_descBorelWitnessIdeal`,
  `PaperLib.MvPolynomial.symmetricWitnessIdeal`,
  `PaperLib.MvPolynomial.isSymmetricIdeal_symmetricWitnessIdeal`,
  `PaperLib.MvPolynomial.not_isDescStronglyStable_symmetricWitnessIdeal`,
  `PaperLib.MvPolynomial.not_isBorelFixed_symmetricWitnessIdeal`.

## References

* Seth Ireland, *A bijection between strongly stable and totally symmetric partitions*,
  arXiv:2302.02505 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

section UpperTriangular

/-- If `A` is an invertible upper-triangular square matrix over a linearly ordered index type
and a commutative ring, then `A⁻¹` is also upper-triangular and has unit determinant. -/
theorem IsUpperTriangular.inv_of_isUnit_det {m R : Type*} [LinearOrder m] [Fintype m]
    [DecidableEq m] [CommRing R] {A : _root_.Matrix m m R} (hA : A.IsUpperTriangular)
    (hdet : IsUnit A.det) : A⁻¹.IsUpperTriangular ∧ IsUnit A⁻¹.det :=
  ⟨@_root_.Matrix.blockTriangular_inv_of_blockTriangular m m R A id _ _ _ _
    (_root_.Matrix.invertibleOfIsUnitDet A hdet) hA, _root_.Matrix.isUnit_nonsing_inv_det A hdet⟩

end UpperTriangular

end PaperLib.Matrix

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open scoped _root_.Matrix

/-! ### 1. Descending strongly stable ideals -/

section DescStronglyStable

variable {d : ℕ} {R : Type*} [CommSemiring R]

/-- A monomial ideal `I` of `MvPolynomial (Fin d) R` is *descending strongly stable* (with respect
to `X 0 > X 1 > ⋯ > X (d - 1)`) if for every `monomial α 1 ∈ I` and all indices `i < j` with
`0 < α j`, `monomial (α - single j 1 + single i 1) 1 ∈ I`. -/
@[expose]
def IsDescStronglyStable (I : Ideal (MvPolynomial (Fin d) R)) : Prop :=
  IsMonomialIdeal I ∧
    ∀ (α : Fin d →₀ ℕ) (i j : Fin d), i < j → 0 < α j → monomial α (1 : R) ∈ I →
      monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsDescStronglyStable`. -/
theorem isDescStronglyStable_def (I : Ideal (MvPolynomial (Fin d) R)) :
    IsDescStronglyStable I =
      (IsMonomialIdeal I ∧
        ∀ (α : Fin d →₀ ℕ) (i j : Fin d), i < j → 0 < α j → monomial α (1 : R) ∈ I →
          monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I) := rfl

@[grind =]
theorem isDescStronglyStable_iff {I : Ideal (MvPolynomial (Fin d) R)} :
    IsDescStronglyStable I ↔
      IsMonomialIdeal I ∧
        ∀ (α : Fin d →₀ ℕ) (i j : Fin d), i < j → 0 < α j → monomial α (1 : R) ∈ I →
          monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I := Iff.rfl

/-- Every descending strongly stable ideal is a monomial ideal. -/
theorem IsDescStronglyStable.isMonomialIdeal {I : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsDescStronglyStable I) : IsMonomialIdeal I := hI.1

/-- Exchange step for a descending strongly stable ideal: if `monomial α 1 ∈ I`, `i < j`, and
`0 < α j`, then `monomial (α - single j 1 + single i 1) 1 ∈ I`. -/
theorem IsDescStronglyStable.exchange {I : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsDescStronglyStable I) {α : Fin d →₀ ℕ} {i j : Fin d} (hij : i < j)
    (hαj : 0 < α j) (hmem : monomial α (1 : R) ∈ I) :
    monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I :=
  hI.2 α i j hij hαj hmem

@[simp]
theorem isDescStronglyStable_bot : IsDescStronglyStable (⊥ : Ideal (MvPolynomial (Fin d) R)) :=
  ⟨isMonomialIdeal_bot, fun _ _ _ _ _ hmem ↦ by
    have h1 : (1 : R) = 0 := monomial_eq_zero.mp (Ideal.mem_bot.mp hmem)
    rw [h1, monomial_zero]
    exact Ideal.zero_mem _⟩

@[simp]
theorem isDescStronglyStable_top : IsDescStronglyStable (⊤ : Ideal (MvPolynomial (Fin d) R)) :=
  ⟨isMonomialIdeal_top, fun _ _ _ _ _ _ ↦ Submodule.mem_top⟩

/-- Binary intersections of descending strongly stable ideals are descending strongly stable. -/
theorem IsDescStronglyStable.inf {I J : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsDescStronglyStable I) (hJ : IsDescStronglyStable J) :
    IsDescStronglyStable (I ⊓ J) :=
  ⟨hI.isMonomialIdeal.inf hJ.isMonomialIdeal, fun _ _ _ hij hαj hmem ↦
    ⟨hI.exchange hij hαj hmem.1, hJ.exchange hij hαj hmem.2⟩⟩

/-- Binary sums of descending strongly stable ideals are descending strongly stable. -/
theorem IsDescStronglyStable.sup {I J : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsDescStronglyStable I) (hJ : IsDescStronglyStable J) :
    IsDescStronglyStable (I ⊔ J) := by
  refine ⟨hI.isMonomialIdeal.sup hJ.isMonomialIdeal, fun α i j hij hαj hmem ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have h1 : (1 : R) = 0 := Subsingleton.elim _ _
    rw [h1, monomial_zero]
    exact Ideal.zero_mem _
  · rcases (hI.isMonomialIdeal.monomial_mem_sup_iff hJ.isMonomialIdeal).mp hmem with hI' | hJ'
    · exact Ideal.mem_sup_left (hI.exchange hij hαj hI')
    · exact Ideal.mem_sup_right (hJ.exchange hij hαj hJ')

end DescStronglyStable

/-! ### 2. Reversal equivalence with ascending strong stability -/

section Reversal

/-- Pushing forward a monomial ideal along a variable equivalence produces a monomial ideal. -/
theorem IsMonomialIdeal.map_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) :
    IsMonomialIdeal (Ideal.map (rename e).toRingHom I) := by
  rw [hI.eq_span_monomial, Ideal.map_span]
  have himg : ((rename (R := R) e).toRingHom ''
      ((fun m : σ →₀ ℕ ↦ monomial m (1 : R)) '' {m | monomial m (1 : R) ∈ I})) =
      (fun m : τ →₀ ℕ ↦ monomial m (1 : R)) ''
        (Finsupp.mapDomain e '' {m | monomial m (1 : R) ∈ I}) := by
    simp only [Set.image_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial]
  rw [himg]
  exact isMonomialIdeal_span_monomial_image _

/-- Pushing forward an ideal along a variable equivalence preserves being a monomial ideal. -/
theorem isMonomialIdeal_map_rename_equiv_iff {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    {I : Ideal (MvPolynomial σ R)} :
    IsMonomialIdeal (Ideal.map (rename e).toRingHom I) ↔ IsMonomialIdeal I := by
  refine ⟨fun hmap ↦ ?_, fun hI ↦ IsMonomialIdeal.map_rename_equiv e hI⟩
  have hid : Ideal.map (rename e.symm).toRingHom (Ideal.map (rename e).toRingHom I) = I := by
    rw [Ideal.map_map]
    have hcomp : (rename (R := R) e.symm).toRingHom.comp (rename (R := R) e).toRingHom =
        RingHom.id (MvPolynomial σ R) := by
      refine RingHom.ext fun p ↦ ?_
      simp [e.symm_comp_self]
    rw [hcomp, Ideal.map_id]
  exact hid ▸ IsMonomialIdeal.map_rename_equiv e.symm hmap

/-- Reversing the variable order via `Fin.rev` preserves the monomial-ideal property. -/
theorem isMonomialIdeal_map_rename_rev_iff {d : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin d) R)} :
    IsMonomialIdeal (Ideal.map (rename (Fin.rev : Fin d → Fin d)).toRingHom I) ↔
      IsMonomialIdeal I := by
  have hrev : (Fin.revPerm : Fin d → Fin d) = Fin.rev := funext Fin.revPerm_apply
  rw [← hrev]
  exact isMonomialIdeal_map_rename_equiv_iff (Fin.revPerm : Equiv.Perm (Fin d))

/-- Membership in the pushforward of an ideal along a variable equivalence `e`: `f` lies in
`Ideal.map (rename e).toRingHom I` if and only if `rename e.symm f ∈ I`. -/
theorem mem_map_rename_equiv_iff {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    {I : Ideal (MvPolynomial σ R)} {f : MvPolynomial τ R} :
    f ∈ Ideal.map (rename e).toRingHom I ↔ rename e.symm f ∈ I := by
  let re : MvPolynomial σ R ≃+* MvPolynomial τ R := (renameEquiv R e).toRingEquiv
  have hcoe : (re : MvPolynomial σ R →+* MvPolynomial τ R) = (rename e).toRingHom := rfl
  have hsymm : re.symm f = rename e.symm f := rfl
  rw [← hcoe, ← hsymm]
  exact (Ideal.symm_apply_mem_of_equiv_iff (I := I) (f := re) (y := f)).symm

private lemma monomial_mem_map_rename_rev_iff {d : ℕ} {R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial (Fin d) R)) (β : Fin d →₀ ℕ) :
    monomial β (1 : R) ∈ Ideal.map (rename (Fin.rev : Fin d → Fin d)).toRingHom I ↔
      monomial (β.mapDomain Fin.rev) (1 : R) ∈ I := by
  have hrev : (Fin.revPerm : Fin d → Fin d) = Fin.rev := funext Fin.revPerm_apply
  rw [← hrev, mem_map_rename_equiv_iff (Fin.revPerm : Equiv.Perm (Fin d)), rename_monomial,
    Fin.revPerm_symm]

private lemma mapDomain_rev_apply {d : ℕ} (α : Fin d →₀ ℕ) (k : Fin d) :
    α.mapDomain Fin.rev k = α k.rev := by
  have hrev : (Fin.revPerm : Fin d → Fin d) = Fin.rev := funext Fin.revPerm_apply
  rw [← hrev, Finsupp.mapDomain_equiv_apply, Fin.revPerm_symm, Fin.revPerm_apply]

private lemma mapDomain_rev_involutive {d : ℕ} (α : Fin d →₀ ℕ) :
    (α.mapDomain Fin.rev).mapDomain Fin.rev = α := by
  ext k
  rw [mapDomain_rev_apply, mapDomain_rev_apply, Fin.rev_rev]

private lemma mapDomain_rev_sub_add {d : ℕ} (α : Fin d →₀ ℕ) (a b : Fin d) :
    (α - Finsupp.single a 1 + Finsupp.single b 1).mapDomain Fin.rev =
      α.mapDomain Fin.rev - Finsupp.single a.rev 1 + Finsupp.single b.rev 1 := by
  ext k
  simp only [mapDomain_rev_apply, add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
    Fin.rev_eq_iff]

/-- Reversal correspondence: `I` is descending strongly stable (`X 0 > ⋯ > X (d - 1)`) if and
only if its pushforward under the order-reversing variable renaming `Fin.rev` is ascending strongly
stable (`X 0 < ⋯ < X (d - 1)`). -/
theorem isDescStronglyStable_iff_isStronglyStable_map_rev {d : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin d) R)} :
    IsDescStronglyStable I ↔
      IsStronglyStable (Ideal.map (rename (Fin.rev : Fin d → Fin d)).toRingHom I) := by
  rw [isDescStronglyStable_iff, isStronglyStable_iff, isMonomialIdeal_map_rename_rev_iff]
  refine and_congr_right fun _ ↦ ⟨fun h β i j hij hβi hmem ↦ ?_, fun h α i j hij hαj hmem ↦ ?_⟩
  · have hαmem : monomial (β.mapDomain Fin.rev) (1 : R) ∈ I :=
      (monomial_mem_map_rename_rev_iff I β).mp hmem
    have hlt : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hpos : 0 < (β.mapDomain Fin.rev) i.rev := by
      simpa [mapDomain_rev_apply, Fin.rev_rev] using hβi
    have hstep := h (β.mapDomain Fin.rev) j.rev i.rev hlt hpos hαmem
    rw [← mapDomain_rev_sub_add] at hstep
    exact (monomial_mem_map_rename_rev_iff I _).mpr hstep
  · have hβmem : monomial (α.mapDomain Fin.rev) (1 : R) ∈
        Ideal.map (rename (Fin.rev : Fin d → Fin d)).toRingHom I :=
      (monomial_mem_map_rename_rev_iff I _).mpr (by rwa [mapDomain_rev_involutive])
    have hlt : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hpos : 0 < (α.mapDomain Fin.rev) j.rev := by
      simpa [mapDomain_rev_apply, Fin.rev_rev] using hαj
    have hstep := h (α.mapDomain Fin.rev) j.rev i.rev hlt hpos hβmem
    have heq : (α.mapDomain Fin.rev - Finsupp.single j.rev 1 +
        Finsupp.single i.rev 1).mapDomain Fin.rev =
        α - Finsupp.single j 1 + Finsupp.single i 1 := by
      rw [mapDomain_rev_sub_add, mapDomain_rev_involutive, Fin.rev_rev, Fin.rev_rev]
    rw [← heq]
    exact (monomial_mem_map_rename_rev_iff I _).mp hstep

end Reversal

/-! ### 3. Minimal-generator criterion -/

section GeneratorCriterion

variable {d : ℕ} {R : Type*} [CommSemiring R]

/-- Generator criterion for descending strong stability: a monomial ideal `I` is descending
strongly stable if the exchange property holds on `minimalMonomialExponents I`. -/
theorem isDescStronglyStable_of_minimalMonomialExponents {I : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsMonomialIdeal I)
    (hgen : ∀ α ∈ minimalMonomialExponents I, ∀ i j : Fin d, i < j → 0 < α j →
      monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I) :
    IsDescStronglyStable I := by
  refine ⟨hI, fun α i j hij _hαj hmem ↦ ?_⟩
  obtain ⟨γ, hγmin, hγα⟩ :=
    exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmem)
  by_cases hγj : 0 < γ j
  · have hle : γ - Finsupp.single j 1 + Finsupp.single i 1 ≤
        α - Finsupp.single j 1 + Finsupp.single i 1 := by
      intro k
      simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      have hγk := hγα k
      split_ifs <;> omega
    exact monomial_one_mem_of_le hle (hgen γ hγmin i j hij hγj)
  · have hγj0 : γ j = 0 := Nat.eq_zero_of_not_pos hγj
    have hle : γ ≤ α - Finsupp.single j 1 + Finsupp.single i 1 := by
      intro k
      simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      have hγk := hγα k
      by_cases hkj : k = j
      · subst hkj
        rw [hγj0]
        exact Nat.zero_le _
      · simp only [hkj, ↓reduceIte, Nat.sub_zero]
        exact hγk.trans (Nat.le_add_right _ _)
    exact monomial_one_mem_of_le hle hγmin.prop

/-- Finite-generator criterion for descending strong stability using `minimalMonomialFinset I`. -/
theorem isDescStronglyStable_of_minimalMonomialFinset {I : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsMonomialIdeal I)
    (hgen : ∀ α ∈ minimalMonomialFinset I, ∀ i j : Fin d, i < j → 0 < α j →
      monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I) :
    IsDescStronglyStable I :=
  isDescStronglyStable_of_minimalMonomialExponents hI fun α hα ↦
    hgen α (mem_minimalMonomialFinset_iff.mpr hα)

end GeneratorCriterion

/-! ### 4. Pure-power degree bound -/

section PurePowerBound

private lemma monomial_mem_of_degree_eq {d n : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hd : 0 < d) (hI : IsDescStronglyStable I)
    (hlast : X ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ^ n ∈ I) :
    ∀ (m : ℕ) (α : Fin d →₀ ℕ),
      α.degree = n → α.degree - α ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = m →
        monomial α (1 : R) ∈ I := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  intro m
  induction m with
  | zero =>
    intro α hαdeg hm
    change α.degree - α last = 0 at hm
    have hle : α.degree ≤ α last := Nat.sub_eq_zero_iff_le.mp hm
    have hall : ∀ k : Fin d, k ≠ last → α k = 0 := by
      intro k hk
      have hsum : α last + α k ≤ ∑ x : Fin d, α x := by
        have hsub : ({last, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle_sum := Finset.sum_le_sum_of_subset (f := fun x ↦ α x) hsub
        rwa [Finset.sum_pair hk.symm] at hle_sum
      rw [← Finsupp.degree_eq_sum] at hsum
      omega
    have heq : α = Finsupp.single last n := by
      ext k
      by_cases hk : k = last
      · subst hk
        have hle2 : α last ≤ α.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hk]
        exact hall k hk
    rw [heq, ← X_pow_eq_monomial]
    exact hlast
  | succ m' ih =>
    intro α hαdeg hm
    change α.degree - α last = m' + 1 at hm
    have hex : ∃ i : Fin d, i ≠ last ∧ 0 < α i := by
      by_contra hno
      push Not at hno
      have hsum : α.degree = α last := by
        rw [Finsupp.degree_eq_sum, Finset.sum_eq_single last]
        · intro k _ hk
          exact Nat.le_zero.mp (hno k hk)
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ last))
      omega
    obtain ⟨i, hilast, hαi⟩ := hex
    have hilt : i < last := by
      refine Fin.lt_def.mpr ?_
      have hi_lt := i.isLt
      have hne_val : i.val ≠ d - 1 := fun heq ↦ hilast (Fin.ext heq)
      dsimp only [last]
      omega
    let β : Fin d →₀ ℕ := α - Finsupp.single i 1 + Finsupp.single last 1
    have hβlast : 0 < β last := by
      simp only [β, add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]
      omega
    have hstep_sub : (α - Finsupp.single i 1).degree + 1 = α.degree := by
      have hsingle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr hαi
      have h := congrArg Finsupp.degree (tsub_add_cancel_of_le (b := α) hsingle)
      rwa [map_add, Finsupp.degree_single] at h
    have hβdeg : β.degree = n := by
      dsimp only [β]
      rw [map_add, Finsupp.degree_single]
      omega
    have hβm : β.degree - β last = m' := by
      have hlast_eq : β last = α last + 1 := by
        simp [β, Finsupp.single_eq_of_ne hilast.symm]
      rw [hβdeg, hlast_eq]
      omega
    have hβmem : monomial β (1 : R) ∈ I := ih β hβdeg hβm
    have hαeq : β - Finsupp.single last 1 + Finsupp.single i 1 = α := by
      ext k
      simp only [β, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hki : k = i <;> by_cases hkl : k = last
      · exact False.elim (hilast (hki.symm.trans hkl))
      · subst hki
        simp only [↓reduceIte, hkl]
        omega
      · subst hkl
        simp only [↓reduceIte, hki, add_tsub_cancel_right, add_zero, Nat.sub_zero]
      · simp [hki, hkl]
    rw [← hαeq]
    exact hI.exchange hilt hβlast hβmem

private lemma exists_le_degree_eq {d n : ℕ} :
    ∀ (k : ℕ) (α : Fin d →₀ ℕ), α.degree - n = k → n ≤ α.degree →
      ∃ γ ≤ α, γ.degree = n := by
  intro k
  induction k with
  | zero =>
    intro α hk hle
    exact ⟨α, le_rfl, by omega⟩
  | succ k' ih =>
    intro α hk hle
    have hpos : 0 < α.degree := by omega
    have hne : α ≠ 0 := fun h ↦ by simp [h] at hpos
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hαi : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let α' : Fin d →₀ ℕ := α - Finsupp.single i 1
    have hstep : α'.degree + 1 = α.degree := by
      have h := congrArg Finsupp.degree
        (tsub_add_cancel_of_le (b := α) (Finsupp.single_le_iff.mpr hαi))
      rwa [map_add, Finsupp.degree_single] at h
    obtain ⟨γ, hγα', hγdeg⟩ := ih α' (by omega) (by omega)
    exact ⟨γ, hγα'.trans tsub_le_self, hγdeg⟩

/-- Pure-power degree containment: if `d > 0`, `I` is descending strongly stable, and
`X (d - 1) ^ n ∈ I`, then `I` contains every monomial of total degree at least `n`. -/
theorem IsDescStronglyStable.monomial_mem_of_le_degree {d n : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hd : 0 < d) (hI : IsDescStronglyStable I)
    (hlast : X ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ^ n ∈ I)
    {α : Fin d →₀ ℕ} (hdeg : n ≤ α.degree) :
    monomial α (1 : R) ∈ I := by
  obtain ⟨γ, hγα, hγdeg⟩ := exists_le_degree_eq (α.degree - n) α rfl hdeg
  exact monomial_one_mem_of_le hγα
    (monomial_mem_of_degree_eq hd hI hlast (γ.degree - γ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
      γ hγdeg rfl)

/-- If `d > 0`, `I` is descending strongly stable, and `X (d - 1) ^ n ∈ I`, then every minimal
monomial generator `α ∈ minimalMonomialExponents I` has total degree at most `n`. -/
theorem IsDescStronglyStable.degree_le_of_mem_minimalMonomialExponents {d n : ℕ} {R : Type*}
    [CommSemiring R] {I : Ideal (MvPolynomial (Fin d) R)} (hd : 0 < d)
    (hI : IsDescStronglyStable I)
    (hlast : X ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ^ n ∈ I)
    {α : Fin d →₀ ℕ} (hα : α ∈ minimalMonomialExponents I) :
    α.degree ≤ n := by
  by_contra hgt
  push Not at hgt
  have hne : α ≠ 0 := fun h ↦ by simp [h] at hgt
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hαi : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let β : Fin d →₀ ℕ := α - Finsupp.single i 1
  have hstep : β.degree + 1 = α.degree := by
    have h := congrArg Finsupp.degree
      (tsub_add_cancel_of_le (b := α) (Finsupp.single_le_iff.mpr hαi))
    rwa [map_add, Finsupp.degree_single] at h
  have hβmem : β ∈ monomialUpperSet I :=
    mem_monomialUpperSet_iff.mpr (hI.monomial_mem_of_le_degree hd hlast (by omega))
  have hβα_eq : β = α := hα.eq_of_le hβmem tsub_le_self
  have hβi : β i = α i - 1 := by simp [β]
  rw [hβα_eq] at hβi
  omega

/-- If `d > 0`, `I` is descending strongly stable, and `X (d - 1) ^ n ∈ I`, then every pure power
`Finsupp.single j k ∈ minimalMonomialExponents I` satisfies `k ≤ n`. -/
theorem IsDescStronglyStable.le_of_single_mem_minimalMonomialExponents {d n : ℕ} {R : Type*}
    [CommSemiring R] {I : Ideal (MvPolynomial (Fin d) R)} (hd : 0 < d)
    (hI : IsDescStronglyStable I)
    (hlast : X ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ^ n ∈ I)
    {j : Fin d} {k : ℕ} (hjk : Finsupp.single j k ∈ minimalMonomialExponents I) :
    k ≤ n := by
  simpa only [Finsupp.degree_single] using
    hI.degree_le_of_mem_minimalMonomialExponents hd hlast hjk

end PurePowerBound

/-! ### 5. Borel group action and Borel-fixed ideals -/

section BorelFixed

section SubstInverse

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Left inverse property for `linearSubst A` when `IsUnit A.det`. -/
theorem linearSubst_leftInverse_of_isUnit_det {A : Matrix σ σ R} (hA : IsUnit A.det) :
    Function.LeftInverse (linearSubst A⁻¹) (linearSubst A) := fun p ↦ by
  rw [← linearSubst_mul_apply, Matrix.mul_nonsing_inv A hA, linearSubst_one, AlgHom.id_apply]

/-- Right inverse property for `linearSubst A` when `IsUnit A.det`. -/
theorem linearSubst_rightInverse_of_isUnit_det {A : Matrix σ σ R} (hA : IsUnit A.det) :
    Function.RightInverse (linearSubst A⁻¹) (linearSubst A) := fun p ↦ by
  rw [← linearSubst_mul_apply, Matrix.nonsing_inv_mul A hA, linearSubst_one, AlgHom.id_apply]

/-- `linearSubst A` is bijective whenever `IsUnit A.det`. -/
theorem linearSubst_bijective_of_isUnit_det {A : Matrix σ σ R} (hA : IsUnit A.det) :
    Function.Bijective (linearSubst (R := R) A) :=
  ⟨(linearSubst_leftInverse_of_isUnit_det hA).injective,
    (linearSubst_rightInverse_of_isUnit_det hA).surjective⟩

/-- `linearSubst A⁻¹ᵀ` is left inverse to `linearSubst Aᵀ` when `IsUnit A.det`. -/
theorem linearSubst_inv_transpose_transpose {A : Matrix σ σ R} (hA : IsUnit A.det)
    (p : MvPolynomial σ R) :
    linearSubst A⁻¹ᵀ (linearSubst Aᵀ p) = p := by
  rw [Matrix.transpose_nonsing_inv]
  exact linearSubst_leftInverse_of_isUnit_det (by rwa [Matrix.det_transpose]) p

/-- `linearSubst A⁻¹ᵀ` is right inverse to `linearSubst Aᵀ` when `IsUnit A.det`. -/
theorem linearSubst_transpose_inv_transpose {A : Matrix σ σ R} (hA : IsUnit A.det)
    (p : MvPolynomial σ R) :
    linearSubst Aᵀ (linearSubst A⁻¹ᵀ p) = p := by
  rw [Matrix.transpose_nonsing_inv]
  exact linearSubst_rightInverse_of_isUnit_det (by rwa [Matrix.det_transpose]) p

/-- `linearSubst Aᵀ` is bijective whenever `IsUnit A.det`. -/
theorem linearSubst_transpose_bijective_of_isUnit_det {A : Matrix σ σ R} (hA : IsUnit A.det) :
    Function.Bijective (linearSubst (R := R) Aᵀ) :=
  linearSubst_bijective_of_isUnit_det (by rwa [Matrix.det_transpose])

end SubstInverse

section DefAndEquiv

variable {d : ℕ} {R : Type*} [CommRing R]

/-- An ideal `I` of `MvPolynomial (Fin d) R` is *Borel-fixed* if it is invariant under the linear
substitution `X j ↦ ∑ i, A i j * X i` (`linearSubst Aᵀ`) for every invertible upper-triangular
matrix `A : Matrix (Fin d) (Fin d) R`. -/
@[expose]
def IsBorelFixed (I : Ideal (MvPolynomial (Fin d) R)) : Prop :=
  ∀ A : Matrix (Fin d) (Fin d) R, A.IsUpperTriangular → IsUnit A.det →
    Ideal.map (linearSubst Aᵀ).toRingHom I = I

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsBorelFixed`. -/
theorem isBorelFixed_def (I : Ideal (MvPolynomial (Fin d) R)) :
    IsBorelFixed I =
      (∀ A : Matrix (Fin d) (Fin d) R, A.IsUpperTriangular → IsUnit A.det →
        Ideal.map (linearSubst Aᵀ).toRingHom I = I) := rfl

theorem isBorelFixed_iff {I : Ideal (MvPolynomial (Fin d) R)} :
    IsBorelFixed I ↔
      ∀ A : Matrix (Fin d) (Fin d) R, A.IsUpperTriangular → IsUnit A.det →
        Ideal.map (linearSubst Aᵀ).toRingHom I = I := Iff.rfl

private noncomputable def borelRingEquiv (A : Matrix (Fin d) (Fin d) R) (hA : IsUnit A.det) :
    MvPolynomial (Fin d) R ≃+* MvPolynomial (Fin d) R where
  toFun := linearSubst Aᵀ
  invFun := linearSubst A⁻¹ᵀ
  left_inv := linearSubst_inv_transpose_transpose hA
  right_inv := linearSubst_transpose_inv_transpose hA
  map_mul' := map_mul (linearSubst Aᵀ)
  map_add' := map_add (linearSubst Aᵀ)

/-- Membership invariance for a Borel-fixed ideal: `linearSubst Aᵀ f ∈ I ↔ f ∈ I` whenever `A` is
upper-triangular with unit determinant. -/
theorem IsBorelFixed.mem_iff {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsBorelFixed I)
    {A : Matrix (Fin d) (Fin d) R} (hA : A.IsUpperTriangular) (hdet : IsUnit A.det)
    {f : MvPolynomial (Fin d) R} :
    linearSubst Aᵀ f ∈ I ↔ f ∈ I := by
  let re := borelRingEquiv A hdet
  have hmap : Ideal.map (re : MvPolynomial (Fin d) R →+* MvPolynomial (Fin d) R) I = I :=
    hI A hA hdet
  have happly : (re f ∈ Ideal.map (re : MvPolynomial (Fin d) R →+* MvPolynomial (Fin d) R) I ↔
      f ∈ I) := Ideal.apply_mem_of_equiv_iff
  change re f ∈ I ↔ f ∈ I
  simpa only [hmap] using happly

/-- Elementwise characterization of Borel-fixedness: `I` is Borel-fixed iff `linearSubst Aᵀ` maps
every element of `I` back into `I` for every invertible upper-triangular matrix `A`. -/
theorem isBorelFixed_iff_forall_mem {I : Ideal (MvPolynomial (Fin d) R)} :
    IsBorelFixed I ↔
      ∀ A : Matrix (Fin d) (Fin d) R, A.IsUpperTriangular → IsUnit A.det →
        ∀ f ∈ I, linearSubst Aᵀ f ∈ I := by
  refine ⟨fun h A hA hdet f hf ↦ (h.mem_iff hA hdet).mpr hf, fun h A hA hdet ↦ ?_⟩
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun f hf ↦ h A hA hdet f hf) fun f hf ↦ ?_
  obtain ⟨hA_inv, hdet_inv⟩ := PaperLib.Matrix.IsUpperTriangular.inv_of_isUnit_det hA hdet
  have hinv_mem : linearSubst A⁻¹ᵀ f ∈ I := h A⁻¹ hA_inv hdet_inv f hf
  rw [← linearSubst_transpose_inv_transpose hdet f]
  exact Ideal.mem_map_of_mem _ hinv_mem

private inductive BorelReach {d : ℕ} : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) → Prop
  | refl (α : Fin d →₀ ℕ) : BorelReach α α
  | step {α β : Fin d →₀ ℕ} {i j : Fin d} :
      BorelReach α β → i < j → 0 < β j →
        BorelReach α (β - Finsupp.single j 1 + Finsupp.single i 1)

private lemma borelReach_monomial_mem {I : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsDescStronglyStable I) {α β : Fin d →₀ ℕ} (hreach : BorelReach α β)
    (hα : monomial α (1 : R) ∈ I) : monomial β (1 : R) ∈ I := by
  induction hreach with
  | refl => exact hα
  | step _ hij hpos ih => exact hI.exchange hij hpos ih

private lemma borelReach_add_right {α β : Fin d →₀ ℕ} (c : Fin d →₀ ℕ)
    (hreach : BorelReach α β) : BorelReach (α + c) (β + c) := by
  induction hreach with
  | refl => exact .refl _
  | @step δ i j _ hij hpos ih =>
    have hpos' : 0 < (δ + c) j := by
      rw [add_apply]
      omega
    have heq : (δ - Finsupp.single j 1 + Finsupp.single i 1) + c =
        (δ + c) - Finsupp.single j 1 + Finsupp.single i 1 := by
      ext k
      simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hjk : k = j
      · subst hjk
        simp only [↓reduceIte]
        omega
      · simp [hjk]; omega
    rw [heq]
    exact .step ih hij hpos'

private lemma borelReach_add_single_of_le {α β : Fin d →₀ ℕ} {i j : Fin d} (hij : i ≤ j)
    (hreach : BorelReach α β) :
    BorelReach (α + Finsupp.single j 1) (β + Finsupp.single i 1) := by
  have h1 : BorelReach (α + Finsupp.single j 1) (β + Finsupp.single j 1) :=
    borelReach_add_right (Finsupp.single j 1) hreach
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact h1
  · have hpos : 0 < (β + Finsupp.single j (1 : ℕ)) j := by
      rw [add_apply, Finsupp.single_eq_same]
      omega
    have heq : (β + Finsupp.single j 1) - Finsupp.single j 1 + Finsupp.single i 1 =
        β + Finsupp.single i 1 := by
      rw [add_tsub_cancel_right]
    rw [← heq]
    exact .step h1 hlt hpos

private lemma borelReach_of_mem_support_linearSubst_transpose
    {A : Matrix (Fin d) (Fin d) R} (hA : A.IsUpperTriangular) :
    ∀ (n : ℕ) (α : Fin d →₀ ℕ), α.degree = n →
      ∀ β ∈ (linearSubst Aᵀ (monomial α (1 : R))).support, BorelReach α β := by
  classical
  intro n
  induction n with
  | zero =>
    intro α hαdeg β hβ
    have hα0 : α = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]
      exact hαdeg
    rw [hα0, ← one_def, map_one] at hβ
    have hβ0 : β = 0 := by
      by_contra hne
      have hc := mem_support_iff.mp hβ
      rw [coeff_one, ite_eq_right hne] at hc
      exact hc rfl
    rw [hα0, hβ0]
    exact .refl 0
  | succ n ih =>
    intro α hαdeg β hβ
    have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hαdeg
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hα0
    have hαj : 0 < α j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    let α' : Fin d →₀ ℕ := α - Finsupp.single j 1
    have hα_eq : α = α' + Finsupp.single j 1 :=
      (tsub_add_cancel_of_le (b := α) (Finsupp.single_le_iff.mpr hαj)).symm
    have hα'deg : α'.degree = n := by
      have h := congrArg Finsupp.degree hα_eq.symm
      rw [map_add, Finsupp.degree_single, hαdeg] at h
      omega
    have hmul : monomial α (1 : R) = monomial α' 1 * X j := by
      rw [hα_eq, X, monomial_mul_monomial, mul_one]
    rw [hmul, map_mul] at hβ
    obtain ⟨β', hβ', γ, hγ, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hβ)
    rw [linearSubst_X] at hγ
    obtain ⟨i, _, hγi⟩ := Finset.mem_biUnion.mp (support_sum hγ)
    have hγi_eq : γ = Finsupp.single i 1 ∧ A i j ≠ 0 := by
      simpa [X, C_mul_monomial, mul_one, Matrix.transpose_apply, mem_support_iff] using hγi
    have hij : i ≤ j := by
      by_contra hlt
      exact hγi_eq.2 (hA (lt_of_not_ge hlt))
    rw [hα_eq, hγi_eq.1]
    exact borelReach_add_single_of_le hij (ih α' hα'deg β' hβ')

/-- Over any commutative ring `R`, every descending strongly stable ideal is Borel-fixed. -/
theorem IsDescStronglyStable.isBorelFixed {I : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsDescStronglyStable I) : IsBorelFixed I := by
  refine isBorelFixed_iff_forall_mem.mpr fun A hA _ f hf ↦ ?_
  have hle : Ideal.map (linearSubst Aᵀ).toRingHom I ≤ I := by
    conv_lhs => rw [hI.isMonomialIdeal.eq_span_monomial]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    refine hI.isMonomialIdeal.mem_iff.mpr fun β hβ ↦ ?_
    exact borelReach_monomial_mem hI
      (borelReach_of_mem_support_linearSubst_transpose hA α.degree α rfl β hβ) hα
  exact hle (Ideal.mem_map_of_mem _ hf)

end DefAndEquiv

section CharZeroConverse

variable {d : ℕ} {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma linearSubst_shear_transpose_X (i j k : Fin d) :
    linearSubst (1 + Matrix.single i j (1 : K))ᵀ (X k) =
      if k = j then X i + X j else X k := by
  rw [linearSubst_X]
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    map_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ l : Fin d, C (if l = k then (1 : K) else 0) * X l = X k := by
    rw [Finset.sum_eq_single k (fun l _ h ↦ by simp [h]) (by simp)]
    simp
  have h2 : ∑ l : Fin d, C (if i = l ∧ j = k then (1 : K) else 0) * X l =
      if k = j then X i else 0 := by
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, Finset.sum_eq_single i
        (fun l _ h ↦ by simp [Ne.symm h]) (by simp)]
      simp
    · rw [ite_eq_right hkj]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hkj]
  rw [h1, h2]
  by_cases hkj : k = j
  · subst hkj
    simp [add_comm]
  · simp [hkj]

omit [CharZero K] in
private lemma linearSubst_shear_transpose_monomial {i j : Fin d} (hij : i < j)
    (α : Fin d →₀ ℕ) :
    linearSubst (1 + Matrix.single i j (1 : K))ᵀ (monomial α 1) =
      ∑ r ∈ Finset.range (α j + 1),
        monomial (α - r • Finsupp.single j 1 + r • Finsupp.single i 1)
          (Nat.choose (α j) r : K) := by
  classical
  let E : Matrix (Fin d) (Fin d) K := 1 + Matrix.single i j 1
  let α' : Fin d →₀ ℕ := α - Finsupp.single j (α j)
  have hα : α = α' + Finsupp.single j (α j) := by
    ext k
    simp only [α', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  have hfix : linearSubst Eᵀ (monomial α' 1) = monomial α' 1 := by
    rw [monomial_eq, map_mul, algHom_C, algebraMap_eq, map_one, one_mul, one_mul,
      Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [map_pow, linearSubst_shear_transpose_X, ite_eq_right]
    rintro rfl
    simp [α', Finsupp.mem_support_iff] at hk
  have hXj : linearSubst Eᵀ (monomial (Finsupp.single j (α j)) 1) = (X i + X j) ^ (α j) := by
    rw [← X_pow_eq_monomial, map_pow, linearSubst_shear_transpose_X, ite_eq_left rfl]
  conv_lhs => rw [hα]
  rw [show monomial (α' + Finsupp.single j (α j)) (1 : K) =
      monomial α' 1 * monomial (Finsupp.single j (α j)) 1 by rw [monomial_mul_monomial, mul_one],
    map_mul, hfix, hXj, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hexp : α' + Finsupp.single i r + Finsupp.single j (α j - r) =
      α - r • Finsupp.single j 1 + r • Finsupp.single i 1 := by
    ext k
    simp only [α', add_apply, Finsupp.tsub_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : k = j <;> by_cases h2 : k = i
    · exact False.elim (ne_of_lt hij (h2.symm.trans h1))
    · subst h1
      simp [h2]
    · subst h2
      simp [h1]
    · simp [h1, h2]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, ← C_eq_natCast]
  calc monomial α' 1 * (monomial (Finsupp.single i r) 1 *
          monomial (Finsupp.single j (α j - r)) 1 * C ((α j).choose r : K))
      = monomial α' 1 * monomial (Finsupp.single i r) 1 *
          monomial (Finsupp.single j (α j - r)) 1 * C ((α j).choose r : K) := by ring
    _ = monomial (α' + Finsupp.single i r + Finsupp.single j (α j - r))
          ((α j).choose r : K) := by
        rw [monomial_mul_monomial, monomial_mul_monomial, mul_comm _ (C _), C_mul_monomial,
          mul_one, mul_one, mul_one]
    _ = _ := by rw [hexp]

/-- Over a field of characteristic zero, every Borel-fixed monomial ideal is descending strongly
stable. -/
theorem IsBorelFixed.isDescStronglyStable {I : Ideal (MvPolynomial (Fin d) K)}
    (hM : IsMonomialIdeal I) (hB : IsBorelFixed I) :
    IsDescStronglyStable I := by
  classical
  refine ⟨hM, fun α i j hij hαj hmem ↦ ?_⟩
  let E : Matrix (Fin d) (Fin d) K := 1 + Matrix.single i j 1
  have hE_tri : E.IsUpperTriangular :=
    Matrix.blockTriangular_one.add (Matrix.blockTriangular_single (b := id) (le_of_lt hij) 1)
  have hE_det : IsUnit E.det := by
    rw [Matrix.det_of_isUpperTriangular hE_tri, Finset.prod_eq_one]
    · exact isUnit_one
    · intro k _
      simp only [E, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ↓reduceIte,
        add_eq_left, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro hik hjk
      exact hij.ne (hik.trans hjk.symm)
  have hE_mem : linearSubst Eᵀ (monomial α (1 : K)) ∈ I :=
    (hB.mem_iff hE_tri hE_det).mpr hmem
  let δ : Fin d →₀ ℕ := α - Finsupp.single j 1 + Finsupp.single i 1
  have hcoeff : (linearSubst Eᵀ (monomial α (1 : K))).coeff δ ≠ 0 := by
    rw [linearSubst_shear_transpose_monomial hij α, coeff_sum, Finset.sum_eq_single 1]
    · simp only [one_smul, δ, coeff_monomial, ↓reduceIte, Nat.choose_one_right,
        Nat.cast_ne_zero]
      exact Nat.ne_of_gt hαj
    · intro r _ hne
      rw [coeff_monomial, ite_eq_right]
      intro heq
      have hi := congrArg (fun f : Fin d →₀ ℕ ↦ f i) heq
      simp only [δ, add_apply, Finsupp.tsub_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finsupp.single_apply, ne_of_lt hij, ↓reduceIte, Nat.sub_zero,
        mul_one] at hi
      exact hne (by omega)
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  exact hM.mem_iff.mp hE_mem δ (mem_support_iff.mpr hcoeff)

/-- Over a field of characteristic zero, a monomial ideal is descending strongly stable if and
only if it is Borel-fixed. -/
theorem isDescStronglyStable_iff_isBorelFixed_of_isMonomialIdeal
    {I : Ideal (MvPolynomial (Fin d) K)} (hM : IsMonomialIdeal I) :
    IsDescStronglyStable I ↔ IsBorelFixed I :=
  ⟨fun h ↦ h.isBorelFixed, fun h ↦ h.isDescStronglyStable hM⟩

end CharZeroConverse

end BorelFixed

/-! ### 6. Symmetric monomial ideals and monotone orbit representatives -/

section SymmetricIdeals

section SymmetricDef

variable {d : ℕ} {R : Type*} [CommSemiring R]

/-- An ideal `I` of `MvPolynomial (Fin d) R` is *symmetric* if
`Ideal.map (rename σ).toRingHom I = I` for every permutation `σ : Equiv.Perm (Fin d)`. -/
@[expose]
def IsSymmetricIdeal (I : Ideal (MvPolynomial (Fin d) R)) : Prop :=
  ∀ σ : Equiv.Perm (Fin d), Ideal.map (rename σ).toRingHom I = I

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsSymmetricIdeal`. -/
theorem isSymmetricIdeal_def (I : Ideal (MvPolynomial (Fin d) R)) :
    IsSymmetricIdeal I =
      (∀ σ : Equiv.Perm (Fin d), Ideal.map (rename σ).toRingHom I = I) := rfl

@[grind =]
theorem isSymmetricIdeal_iff {I : Ideal (MvPolynomial (Fin d) R)} :
    IsSymmetricIdeal I ↔ ∀ σ : Equiv.Perm (Fin d), Ideal.map (rename σ).toRingHom I = I :=
  Iff.rfl

/-- Membership invariance for a symmetric ideal: `rename σ f ∈ I ↔ f ∈ I` for every
permutation `σ : Equiv.Perm (Fin d)`. -/
theorem IsSymmetricIdeal.mem_iff {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsSymmetricIdeal I)
    (σ : Equiv.Perm (Fin d)) {f : MvPolynomial (Fin d) R} :
    rename σ f ∈ I ↔ f ∈ I := by
  let re : MvPolynomial (Fin d) R ≃+* MvPolynomial (Fin d) R := (renameEquiv R σ).toRingEquiv
  have hmap : Ideal.map (re : MvPolynomial (Fin d) R →+* MvPolynomial (Fin d) R) I = I := hI σ
  have happly : re f ∈ Ideal.map (re : MvPolynomial (Fin d) R →+* MvPolynomial (Fin d) R) I ↔
      f ∈ I := Ideal.apply_mem_of_equiv_iff
  change re f ∈ I ↔ f ∈ I
  simpa only [hmap] using happly

@[simp]
theorem isSymmetricIdeal_bot : IsSymmetricIdeal (⊥ : Ideal (MvPolynomial (Fin d) R)) :=
  fun σ ↦ Ideal.map_bot (f := (rename (R := R) σ).toRingHom)

@[simp]
theorem isSymmetricIdeal_top : IsSymmetricIdeal (⊤ : Ideal (MvPolynomial (Fin d) R)) :=
  fun σ ↦ Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (Submodule.mem_top : (1 : MvPolynomial (Fin d) R) ∈ ⊤))
    (by simp)

end SymmetricDef

section SymmetrizeExponents

variable {d : ℕ}

/-- The symmetrization (permutation closure) of a set of exponent vectors `A : Set (Fin d →₀ ℕ)`. -/
@[expose]
def symmetrizeExponents (A : Set (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  {β | ∃ α ∈ A, ∃ σ : Equiv.Perm (Fin d), β = α.mapDomain σ}

/-- Definitional unfolding of `PaperLib.MvPolynomial.symmetrizeExponents`. -/
theorem symmetrizeExponents_def (A : Set (Fin d →₀ ℕ)) :
    symmetrizeExponents A = {β | ∃ α ∈ A, ∃ σ : Equiv.Perm (Fin d), β = α.mapDomain σ} := rfl

@[grind =]
theorem mem_symmetrizeExponents_iff {A : Set (Fin d →₀ ℕ)} {β : Fin d →₀ ℕ} :
    β ∈ symmetrizeExponents A ↔ ∃ α ∈ A, ∃ σ : Equiv.Perm (Fin d), β = α.mapDomain σ :=
  Iff.rfl

theorem subset_symmetrizeExponents (A : Set (Fin d →₀ ℕ)) :
    A ⊆ symmetrizeExponents A := fun α hα ↦ ⟨α, hα, 1, by simp⟩

theorem mapDomain_mem_symmetrizeExponents {A : Set (Fin d →₀ ℕ)} {α : Fin d →₀ ℕ}
    (hα : α ∈ A) (σ : Equiv.Perm (Fin d)) :
    α.mapDomain σ ∈ symmetrizeExponents A :=
  ⟨α, hα, σ, rfl⟩

theorem symmetrizeExponents_mono {A B : Set (Fin d →₀ ℕ)} (hAB : A ⊆ B) :
    symmetrizeExponents A ⊆ symmetrizeExponents B := by
  rintro β ⟨α, hα, σ, rfl⟩
  exact ⟨α, hAB hα, σ, rfl⟩

@[simp]
theorem symmetrizeExponents_empty : symmetrizeExponents (∅ : Set (Fin d →₀ ℕ)) = ∅ := by
  ext β
  simp [mem_symmetrizeExponents_iff]

@[simp]
theorem symmetrizeExponents_idem (A : Set (Fin d →₀ ℕ)) :
    symmetrizeExponents (symmetrizeExponents A) = symmetrizeExponents A := by
  refine Set.Subset.antisymm ?_ (subset_symmetrizeExponents _)
  rintro γ ⟨β, ⟨α, hα, σ, rfl⟩, τ, rfl⟩
  exact ⟨α, hα, τ * σ, by rw [← Finsupp.mapDomain_comp]; rfl⟩

/-- The symmetrization of a finite set of exponent vectors `A : Finset (Fin d →₀ ℕ)`. -/
@[expose]
noncomputable def symmetrizeFinset (A : Finset (Fin d →₀ ℕ)) : Finset (Fin d →₀ ℕ) :=
  A.biUnion fun α ↦
    (Finset.univ : Finset (Equiv.Perm (Fin d))).image
      (fun σ : Equiv.Perm (Fin d) ↦ α.mapDomain (σ : Fin d → Fin d))

/-- Definitional unfolding of `PaperLib.MvPolynomial.symmetrizeFinset`. -/
theorem symmetrizeFinset_def (A : Finset (Fin d →₀ ℕ)) :
    symmetrizeFinset A =
      A.biUnion fun α ↦
        (Finset.univ : Finset (Equiv.Perm (Fin d))).image
          (fun σ : Equiv.Perm (Fin d) ↦ α.mapDomain (σ : Fin d → Fin d)) := rfl

@[grind =]
theorem mem_symmetrizeFinset_iff {A : Finset (Fin d →₀ ℕ)} {β : Fin d →₀ ℕ} :
    β ∈ symmetrizeFinset A ↔ ∃ α ∈ A, ∃ σ : Equiv.Perm (Fin d), β = α.mapDomain σ := by
  simp only [symmetrizeFinset_def, Finset.mem_biUnion, Finset.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨σ, _, h⟩ ↦ ⟨σ, h.symm⟩, fun ⟨σ, h⟩ ↦ ⟨σ, Finset.mem_univ _, h.symm⟩⟩

@[simp, grind =]
theorem coe_symmetrizeFinset (A : Finset (Fin d →₀ ℕ)) :
    (symmetrizeFinset A : Set (Fin d →₀ ℕ)) = symmetrizeExponents (A : Set (Fin d →₀ ℕ)) := by
  ext β
  simp only [Finset.mem_coe, mem_symmetrizeFinset_iff, mem_symmetrizeExponents_iff]

@[simp]
theorem symmetrizeFinset_empty : symmetrizeFinset (∅ : Finset (Fin d →₀ ℕ)) = ∅ := by
  ext β
  simp [mem_symmetrizeFinset_iff]

/-- Monomial ideals spanned by symmetrized exponent sets are symmetric ideals. -/
theorem isSymmetricIdeal_span_symmetrize {R : Type*} [CommSemiring R] (A : Set (Fin d →₀ ℕ)) :
    IsSymmetricIdeal
      (Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : R)) '' symmetrizeExponents A)) := by
  intro σ
  rw [Ideal.map_span]
  have himg : ((rename (R := R) σ).toRingHom ''
      ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : R)) '' symmetrizeExponents A)) =
      (fun α : Fin d →₀ ℕ ↦ monomial α (1 : R)) '' symmetrizeExponents A := by
    ext p
    simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      mem_symmetrizeExponents_iff]
    constructor
    · rintro ⟨_, ⟨β, ⟨α, hα, τ, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(α.mapDomain τ).mapDomain σ, ⟨α, hα, σ * τ, ?_⟩, ?_⟩
      · rw [← Finsupp.mapDomain_comp]
        rfl
      · rw [rename_monomial]
    · rintro ⟨β, ⟨α, hα, τ, rfl⟩, rfl⟩
      refine ⟨monomial (α.mapDomain (σ.symm * τ)) (1 : R),
        ⟨α.mapDomain (σ.symm * τ), ⟨α, hα, σ.symm * τ, rfl⟩, rfl⟩, ?_⟩
      rw [rename_monomial, ← Finsupp.mapDomain_comp]
      congr 2
      ext k
      simp
  rw [himg]

end SymmetrizeExponents

section SymmetricGenerators

/-- A monomial ideal `I` is symmetric if and only if `minimalMonomialExponents I` is closed under
coordinate permutations. -/
theorem isSymmetricIdeal_iff_minimalMonomialExponents {d : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hM : IsMonomialIdeal I) :
    IsSymmetricIdeal I ↔
      ∀ α ∈ minimalMonomialExponents I, ∀ σ : Equiv.Perm (Fin d),
        α.mapDomain σ ∈ minimalMonomialExponents I := by
  constructor
  · intro hS α hα σ
    rw [mem_minimalMonomialExponents_iff]
    refine ⟨?_, fun β hβ hle ↦ ?_⟩
    · dsimp only
      rw [mem_monomialUpperSet_iff, ← rename_monomial]
      exact (hS.mem_iff σ).mpr hα.prop
    · have hβ' : β.mapDomain σ.symm ∈ monomialUpperSet I := by
        rw [mem_monomialUpperSet_iff, ← rename_monomial]
        exact (hS.mem_iff σ.symm).mpr hβ
      have hle' : β.mapDomain σ.symm ≤ α := by
        have hm := Finsupp.mapDomain_mono (f := (σ.symm : Fin d → Fin d)) hle
        simpa [← Finsupp.mapDomain_comp] using hm
      have hα_le := hα.le_of_le hβ' hle'
      have hm := Finsupp.mapDomain_mono (f := (σ : Fin d → Fin d)) hα_le
      simpa [← Finsupp.mapDomain_comp] using hm
  · intro hmin σ
    have himg : Finsupp.mapDomain (σ : Fin d → Fin d) '' minimalMonomialExponents I =
        minimalMonomialExponents I := by
      ext β
      refine ⟨?_, fun hβ ↦ ?_⟩
      · rintro ⟨α, hα, rfl⟩
        exact hmin α hα σ
      · refine ⟨β.mapDomain σ.symm, hmin β hβ σ.symm, ?_⟩
        rw [← Finsupp.mapDomain_comp]
        simp
    conv_lhs => rw [hM.eq_span_minimalMonomialExponents, Ideal.map_span]
    have hcomp : ((rename (R := R) σ).toRingHom ''
        ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : R)) '' minimalMonomialExponents I)) =
        (fun α : Fin d →₀ ℕ ↦ monomial α (1 : R)) ''
          (Finsupp.mapDomain (σ : Fin d → Fin d) '' minimalMonomialExponents I) := by
      simp only [Set.image_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial]
    rw [hcomp, himg, ← hM.eq_span_minimalMonomialExponents]

/-- For a symmetric monomial ideal `I`, the minimal monomial exponents are the symmetrization of
the weakly increasing minimal monomial exponents. -/
theorem IsSymmetricIdeal.symmetrize_minimalMonomialExponents_inter_monotone {d : ℕ} {R : Type*}
    [CommSemiring R] {I : Ideal (MvPolynomial (Fin d) R)} (hM : IsMonomialIdeal I)
    (hS : IsSymmetricIdeal I) :
    symmetrizeExponents (minimalMonomialExponents I ∩ {α | Monotone (α : Fin d → ℕ)}) =
      minimalMonomialExponents I := by
  have hcl := (isSymmetricIdeal_iff_minimalMonomialExponents hM).mp hS
  refine Set.Subset.antisymm ?_ fun β hβ ↦ ?_
  · rintro γ ⟨α, ⟨hα, _⟩, σ, rfl⟩
    exact hcl α hα σ
  · let σ : Equiv.Perm (Fin d) := Tuple.sort (β : Fin d → ℕ)
    let α : Fin d →₀ ℕ := β.mapDomain σ.symm
    have hα_min : α ∈ minimalMonomialExponents I := hcl β hβ σ.symm
    have hα_mono : Monotone (α : Fin d → ℕ) := by
      intro i j hij
      change (β.mapDomain σ.symm) i ≤ (β.mapDomain σ.symm) j
      rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      exact Tuple.monotone_sort (β : Fin d → ℕ) hij
    refine ⟨α, ⟨hα_min, hα_mono⟩, σ, ?_⟩
    dsimp only [α]
    rw [← Finsupp.mapDomain_comp]
    simp

/-- **Monotone rearrangement inequality**: if `u, v : Fin d → α` are monotone and some coordinate
permutation `u ∘ σ.symm` is pointwise bounded by `v`, then `u ≤ v`. -/
theorem monotone_le_of_perm_le {d : ℕ} {α : Type*} [Preorder α] {u v : Fin d → α}
    (hu : Monotone u) (hv : Monotone v) (hperm : ∃ σ : Equiv.Perm (Fin d), u ∘ σ.symm ≤ v) :
    u ≤ v := by
  obtain ⟨σ, huv⟩ := hperm
  intro k
  let S : Finset (Fin d) := (Finset.Iic k).image σ.symm
  let T : Finset (Fin d) := Finset.Iio k
  have hScard : S.card = k.val + 1 := by
    rw [Finset.card_image_of_injective _ σ.symm.injective, Fin.card_Iic]
  have hTcard : T.card = k.val := Fin.card_Iio k
  have hnot : ¬ S ⊆ T := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hnot
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxS
  have hjk : j ≤ k := Finset.mem_Iic.mp hj
  have hkj : k ≤ σ.symm j := by
    rw [Finset.mem_Iio, not_lt] at hxT
    exact hxT
  exact (hu hkj).trans ((huv j).trans (hv hjk))

/-- `Finsupp` form of the monotone rearrangement inequality: if `α, β : Fin d →₀ ℕ` are monotone
and `α.mapDomain σ ≤ β` for some permutation `σ`, then `α ≤ β`. -/
theorem monotone_le_of_mapDomain_le {d : ℕ} {α β : Fin d →₀ ℕ}
    (hα : Monotone (α : Fin d → ℕ)) (hβ : Monotone (β : Fin d → ℕ))
    (hperm : ∃ σ : Equiv.Perm (Fin d), α.mapDomain σ ≤ β) : α ≤ β := by
  obtain ⟨σ, hle⟩ := hperm
  refine monotone_le_of_perm_le hα hβ ⟨σ, fun k ↦ ?_⟩
  simpa only [Function.comp_apply, Finsupp.mapDomain_equiv_apply] using hle k

private lemma degree_mapDomain_perm {d : ℕ} (α : Fin d →₀ ℕ) (σ : Equiv.Perm (Fin d)) :
    (α.mapDomain σ).degree = α.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  refine Fintype.sum_equiv σ.symm _ _ fun k ↦ ?_
  rw [Finsupp.mapDomain_equiv_apply]

/-- Intersecting `symmetrizeExponents A` with monotone exponents recovers `A` whenever `A` consists
of monotone exponents. -/
theorem inter_monotone_symmetrizeExponents_eq {d : ℕ} {A : Set (Fin d →₀ ℕ)}
    (hA : A ⊆ {α : Fin d →₀ ℕ | Monotone (α : Fin d → ℕ)}) :
    symmetrizeExponents A ∩ {α : Fin d →₀ ℕ | Monotone (α : Fin d → ℕ)} = A := by
  refine Set.Subset.antisymm ?_ fun α hα ↦ ⟨subset_symmetrizeExponents A hα, hA hα⟩
  rintro β ⟨⟨α, hα, σ, rfl⟩, hβ_mono⟩
  have hcomp : (α : Fin d → ℕ) ∘ (σ.symm : Equiv.Perm (Fin d)) = (α : Fin d → ℕ) ∘
      ((1 : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d)) := by
    refine Tuple.unique_monotone ?_ (hA hα)
    intro i j hij
    have hle := hβ_mono hij
    simpa [Function.comp_apply, Finsupp.mapDomain_equiv_apply] using hle
  have heq : α.mapDomain σ = α := by
    ext k
    rw [Finsupp.mapDomain_equiv_apply]
    exact congrFun hcomp k
  rw [heq]
  exact hα

/-- If `A` is an antichain of monotone exponent vectors, then `symmetrizeExponents A` is also an
antichain. -/
theorem isAntichain_symmetrizeExponents_of_monotone {d : ℕ} {A : Set (Fin d →₀ ℕ)}
    (hA_mono : A ⊆ {α : Fin d →₀ ℕ | Monotone (α : Fin d → ℕ)})
    (hA_anti : IsAntichain (· ≤ ·) A) :
    IsAntichain (· ≤ ·) (symmetrizeExponents A) := by
  rintro β₁ ⟨α₁, hα₁, σ₁, rfl⟩ β₂ ⟨α₂, hα₂, σ₂, rfl⟩ hne hle
  have hperm : α₁.mapDomain (σ₂.symm * σ₁ : Equiv.Perm (Fin d)) ≤ α₂ := by
    have hm := Finsupp.mapDomain_mono (f := (σ₂.symm : Fin d → Fin d)) hle
    have hl : (α₁.mapDomain σ₁).mapDomain σ₂.symm = α₁.mapDomain (σ₂.symm * σ₁) := by
      rw [← Finsupp.mapDomain_comp]
      rfl
    have hr : (α₂.mapDomain σ₂).mapDomain σ₂.symm = α₂ := by
      rw [← Finsupp.mapDomain_comp]
      simp
    rwa [hl, hr] at hm
  have hα_le : α₁ ≤ α₂ :=
    monotone_le_of_mapDomain_le (hA_mono hα₁) (hA_mono hα₂) ⟨σ₂.symm * σ₁, hperm⟩
  have hα_eq : α₁ = α₂ := hA_anti.eq hα₁ hα₂ hα_le
  subst hα_eq
  have hdeg : (α₁.mapDomain σ₁).degree = (α₁.mapDomain σ₂).degree := by
    rw [degree_mapDomain_perm, degree_mapDomain_perm]
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hdeg
  have hpt : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      (α₁.mapDomain σ₁) k = (α₁.mapDomain σ₂) k :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle k)).mp hdeg
  exact hne (Finsupp.ext fun k ↦ hpt k (Finset.mem_univ k))

/-- Over a nontrivial commutative semiring `R`, if `A` is an antichain of monotone exponent vectors,
then `symmetrizeExponents A` is the unique minimal monomial generating set of the ideal it spans. -/
theorem minimalMonomialExponents_span_symmetrize {d : ℕ} {R : Type*} [CommSemiring R]
    [Nontrivial R] {A : Set (Fin d →₀ ℕ)}
    (hA_mono : A ⊆ {α : Fin d →₀ ℕ | Monotone (α : Fin d → ℕ)})
    (hA_anti : IsAntichain (· ≤ ·) A) :
    minimalMonomialExponents
        (Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : R)) '' symmetrizeExponents A)) =
      symmetrizeExponents A :=
  ((isMonomialIdeal_span_monomial_image (R := R)
      (symmetrizeExponents A)).eq_minimalMonomialExponents_iff.mpr
      ⟨isAntichain_symmetrizeExponents_of_monotone hA_mono hA_anti, rfl⟩).symm

/-- Over a nontrivial commutative semiring `R`, intersecting the minimal monomial exponents of the
ideal spanned by `symmetrizeExponents A` with monotone exponents recovers `A` when `A` is a
monotone antichain. -/
theorem minimalMonomialExponents_span_symmetrize_inter_monotone {d : ℕ} {R : Type*}
    [CommSemiring R] [Nontrivial R] {A : Set (Fin d →₀ ℕ)}
    (hA_mono : A ⊆ {α : Fin d →₀ ℕ | Monotone (α : Fin d → ℕ)})
    (hA_anti : IsAntichain (· ≤ ·) A) :
    minimalMonomialExponents
          (Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : R)) '' symmetrizeExponents A)) ∩
        {α : Fin d →₀ ℕ | Monotone (α : Fin d → ℕ)} =
      A := by
  rw [minimalMonomialExponents_span_symmetrize hA_mono hA_anti]
  exact inter_monotone_symmetrizeExponents_eq hA_mono

end SymmetricGenerators

end SymmetricIdeals

/-! ### 7. Concrete `Fin 2` witnesses over `ℚ` -/

section Witnesses

/-- The descending Borel-fixed monomial ideal `(X 0 ^ 2, X 0 * X 1)` in `MvPolynomial (Fin 2) ℚ`. -/
@[expose]
noncomputable def descBorelWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))

private lemma descBorelWitnessIdeal_eq_span_monomial :
    descBorelWitnessIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}) := by
  rw [descBorelWitnessIdeal]
  congr 1
  ext p
  have hmul : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  rw [X_pow_eq_monomial, hmul]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩)
    (fun hp ↦ hp ▸ ⟨_, Or.inr rfl, rfl⟩),
    by rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp⟩

private lemma monomial_mem_descBorelWitnessIdeal_iff {α : Fin 2 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ descBorelWitnessIdeal ↔ 1 ≤ α 0 ∧ 2 ≤ α 0 + α 1 := by
  classical
  rw [descBorelWitnessIdeal_eq_span_monomial, mem_ideal_span_monomial_image,
    support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, Finsupp.single_le_iff]
  constructor
  · rintro (h0 | h01)
    · have : 2 ≤ α 0 := by simpa using h0
      omega
    · have h0' := h01 0
      have h1' := h01 1
      simp only [add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        add_zero, zero_add] at h0' h1'
      omega
  · rintro ⟨h0, hsum⟩
    by_cases h1 : 1 ≤ α 1
    · refine Or.inr fun k ↦ ?_
      fin_cases k <;> simp <;> omega
    · exact Or.inl (by omega)

/-- `descBorelWitnessIdeal` is descending strongly stable. -/
theorem isDescStronglyStable_descBorelWitnessIdeal :
    IsDescStronglyStable descBorelWitnessIdeal := by
  refine ⟨descBorelWitnessIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _,
    fun α i j hij hαj hmem ↦ ?_⟩
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  subst hi hj
  obtain ⟨h0, _⟩ := monomial_mem_descBorelWitnessIdeal_iff.mp hmem
  refine monomial_mem_descBorelWitnessIdeal_iff.mpr ?_
  simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
  omega

/-- `descBorelWitnessIdeal` is Borel-fixed. -/
theorem isBorelFixed_descBorelWitnessIdeal : IsBorelFixed descBorelWitnessIdeal :=
  isDescStronglyStable_descBorelWitnessIdeal.isBorelFixed

/-- `descBorelWitnessIdeal` is not ascending strongly stable (`IsStronglyStable`). -/
theorem not_isStronglyStable_descBorelWitnessIdeal :
    ¬ IsStronglyStable descBorelWitnessIdeal := by
  intro hss
  have hmem : monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : ℚ) ∈
      descBorelWitnessIdeal :=
    monomial_mem_descBorelWitnessIdeal_iff.mpr (by simp)
  have hstep := (isStronglyStable_iff.mp hss).2
    (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) 0 1 Fin.zero_lt_one
    (by simp) hmem
  have hcontra := monomial_mem_descBorelWitnessIdeal_iff.mp hstep
  simp at hcontra

/-- `descBorelWitnessIdeal` is not symmetric. -/
theorem not_isSymmetricIdeal_descBorelWitnessIdeal :
    ¬ IsSymmetricIdeal descBorelWitnessIdeal := by
  intro hsym
  have hmem : monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℚ) ∈ descBorelWitnessIdeal :=
    monomial_mem_descBorelWitnessIdeal_iff.mpr (by simp)
  have hswap := (hsym.mem_iff (Equiv.swap (0 : Fin 2) 1)).mpr hmem
  rw [rename_monomial] at hswap
  have hcontra := monomial_mem_descBorelWitnessIdeal_iff.mp hswap
  simp at hcontra

/-- The symmetric monomial ideal `(X 0 ^ 2, X 1 ^ 2)` in `MvPolynomial (Fin 2) ℚ`. -/
@[expose]
noncomputable def symmetricWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span ({X (0 : Fin 2) ^ 2, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))

private lemma symmetricWitnessIdeal_eq_span_symmetrize :
    symmetricWitnessIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        symmetrizeExponents {Finsupp.single (1 : Fin 2) 2}) := by
  rw [symmetricWitnessIdeal]
  congr 1
  ext p
  rw [X_pow_eq_monomial, X_pow_eq_monomial]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
    mem_symmetrizeExponents_iff, exists_eq_left]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨Finsupp.single 0 2, ⟨Equiv.swap 0 1, ?_⟩, rfl⟩
      ext k
      fin_cases k <;> simp
    · exact ⟨Finsupp.single 1 2, ⟨1, by simp⟩, rfl⟩
  · rintro ⟨β, ⟨σ, rfl⟩, rfl⟩
    rw [Finsupp.mapDomain_single]
    have hval : (σ 1).val = 0 ∨ (σ 1).val = 1 := by omega
    rcases hval with h0 | h1
    · left
      rw [show σ 1 = 0 from Fin.ext h0]
    · right
      rw [show σ 1 = 1 from Fin.ext h1]

/-- `symmetricWitnessIdeal` is a monomial ideal. -/
theorem isMonomialIdeal_symmetricWitnessIdeal : IsMonomialIdeal symmetricWitnessIdeal :=
  symmetricWitnessIdeal_eq_span_symmetrize ▸ isMonomialIdeal_span_monomial_image _

/-- `symmetricWitnessIdeal` is symmetric. -/
theorem isSymmetricIdeal_symmetricWitnessIdeal : IsSymmetricIdeal symmetricWitnessIdeal :=
  symmetricWitnessIdeal_eq_span_symmetrize ▸ isSymmetricIdeal_span_symmetrize _

private lemma monomial_mem_symmetricWitnessIdeal_iff {α : Fin 2 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ symmetricWitnessIdeal ↔ 2 ≤ α 0 ∨ 2 ≤ α 1 := by
  classical
  have hspan : symmetricWitnessIdeal =
      Ideal.span ((fun β : Fin 2 →₀ ℕ ↦ monomial β (1 : ℚ)) ''
        {Finsupp.single 0 2, Finsupp.single 1 2}) := by
    rw [symmetricWitnessIdeal]
    congr 1
    ext p
    rw [X_pow_eq_monomial, X_pow_eq_monomial]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩)
      (fun hp ↦ hp ▸ ⟨_, Or.inr rfl, rfl⟩),
      by rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp⟩
  rw [hspan, mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, Finsupp.single_le_iff]

/-- `symmetricWitnessIdeal` is not descending strongly stable. -/
theorem not_isDescStronglyStable_symmetricWitnessIdeal :
    ¬ IsDescStronglyStable symmetricWitnessIdeal := by
  intro hdss
  have hmem : monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℚ) ∈ symmetricWitnessIdeal :=
    monomial_mem_symmetricWitnessIdeal_iff.mpr (Or.inr (by simp))
  have hstep := hdss.exchange Fin.zero_lt_one (by simp) hmem
  have hcontra := monomial_mem_symmetricWitnessIdeal_iff.mp hstep
  simp at hcontra

/-- `symmetricWitnessIdeal` is not Borel-fixed. -/
theorem not_isBorelFixed_symmetricWitnessIdeal :
    ¬ IsBorelFixed symmetricWitnessIdeal := by
  intro hbf
  exact not_isDescStronglyStable_symmetricWitnessIdeal
    ((isDescStronglyStable_iff_isBorelFixed_of_isMonomialIdeal
      isMonomialIdeal_symmetricWitnessIdeal).mpr hbf)

end Witnesses

end PaperLib.MvPolynomial
