/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.KoszulComplex.SymmetricFactorization
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.KoszulComplex.Basic

import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.CohenMacaulay.Smooth
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KoszulComplex.Basis
import TauCeti.RingTheory.KoszulComplex.Presentation
import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Nullstellensatz
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Height-Generated Koszul Acyclicity, Sub-Origin Zero Loci, and Graded First Syzygies

This module extends Koszul acyclicity and the first-syzygy theorem beyond globally weakly regular
sequences:

1. **Unit-ideal and stalk-localization Koszul exactness** (`TauCeti`, `RingTheory.Sequence`):
   when `1 ∈ LinearMap.range φ`, `TauCeti.koszulDifferential φ` is surjective in degree `0` and
   exact in every positive degree; for `x: Fin m → R`, weak regularity at all maximal (or prime)
   ideals containing `Ideal.ofList (List.ofFn x)` implies global positive-degree exactness of
   `TauCeti.koszulComplex (Fintype.linearCombination R x)`; and degree-one exactness is equivalent
   to the four-way `RingTheory.Sequence.koszulSyzygyGen` characterization of first syzygies.
2. **Height-generated Koszul acyclicity over Cohen–Macaulay rings**
   (`TauCeti.Ring.IsCohenMacaulay`): when `Ideal.ofList (List.ofFn x) = ⊤` or
   `(m: ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height`, the Koszul complex of `x` is exact in all
   positive degrees and satisfies the four-way Koszul first-syzygy `List.TFAE`.
3. **Sub-origin zero-locus Koszul acyclicity over algebraically closed fields** (`MvPolynomial`):
   when `zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}`, Hilbert's Nullstellensatz and smoothness of
   `MvPolynomial` over `K` yield positive-degree Koszul exactness and the four-way syzygy `TFAE`.
4. **`AddCommGroup`-graded homogeneous Koszul first syzygies** (`RingTheory.Sequence`,
   `TauCeti.Ring.IsCohenMacaulay`, `MvPolynomial`): homogeneous projection via
   `DirectSum.decompose 𝒜` upgrades any upper-triangular `koszulSyzygyGen` expansion of a
   homogeneous syzygy `a i ∈ 𝒜 (δ - γ i)` (`x i ∈ 𝒜 (γ i)`) to homogeneous coefficients
   `P i j ∈ 𝒜 (δ - γ i - γ j)` satisfying `a l = (∑ i < l, P i l * x i) - (∑ j > l, P l j * x j)`.
5. **Concrete `[Nontrivial]` separation witness** (`MvPolynomial`): on `MvPolynomial (Fin 3) ℂ`,
   `![X 0 * (X 1 - 1), X 2 * (X 1 - 1), X 1]` is not weakly regular in that order, yet has zero
   locus `{0}`, height `3`, and an exact Koszul complex in all positive degrees.

## Main declarations

 * `RingTheory.Sequence.koszulDifferential_zero_surjective_of_one_mem_range`,
   `RingTheory.Sequence.exact_koszulDifferential_of_one_mem_range`,
   `TauCeti.koszulComplex.exactAt_succ_of_one_mem_range`,
   `RingTheory.Sequence.exact_koszulDifferential_of_ofList_eq_top`,
   `TauCeti.koszulComplex.exactAt_succ_of_ofList_eq_top`: unit-ideal Koszul exactness.
 * `RingTheory.Sequence.exact_koszulDifferential_of_localization_maximal`,
   `RingTheory.Sequence.exact_koszulDifferential_of_isWeaklyRegular_localization_maximal`,
   `TauCeti.koszulComplex.exactAt_of_isWeaklyRegular_localization_maximal`,
   `RingTheory.Sequence.exact_koszulDifferential_of_isWeaklyRegular_localization_prime`,
   `TauCeti.koszulComplex.exactAt_of_isWeaklyRegular_localization_prime`,
   `RingTheory.Sequence.koszulFirstSyzygy_tfae_of_exact`,
   `TauCeti.koszulComplex.exactAt_one_iff_forall_mem_span_koszulSyzygyGen`: stalk-localization
   Koszul exactness and degree-one syzygy characterization.
 * `TauCeti.Ring.IsCohenMacaulay.exact_koszulDifferential_of_eq_top_or_le_height`,
   `TauCeti.Ring.IsCohenMacaulay.exactAt_koszulComplex_of_eq_top_or_le_height`,
   `TauCeti.Ring.IsCohenMacaulay.exactAt_koszulComplex_of_le_height`,
   `TauCeti.Ring.IsCohenMacaulay.koszulFirstSyzygy_tfae_of_eq_top_or_le_height`,
   `TauCeti.Ring.IsCohenMacaulay.exists_alternating_matrix_of_eq_top_or_le_height`:
   height-generated Cohen–Macaulay Koszul acyclicity and first-syzygy `TFAE`.
 * `MvPolynomial.isCohenMacaulay_of_field`, `MvPolynomial.zeroLocus_span_range_subset_zero_iff`,
   `MvPolynomial.eq_top_or_height_eq_natCard_of_zeroLocus_subset_singleton`,
   `MvPolynomial.ofList_eq_top_or_le_height_of_zeroLocus_subset_zero`,
   `MvPolynomial.height_ofList_eq_of_zeroLocus_eq_zero`,
   `MvPolynomial.exact_koszulDifferential_of_zeroLocus_subset_zero`,
   `MvPolynomial.exactAt_koszulComplex_of_zeroLocus_subset_zero`,
   `MvPolynomial.exactAt_koszulComplex_of_eval_eq_zero_imp_eq_zero`,
   `MvPolynomial.koszulFirstSyzygy_tfae_of_zeroLocus_subset_zero`,
   `MvPolynomial.koszulFirstSyzygy_tfae_of_eval_eq_zero_imp_eq_zero`: sub-origin zero-locus Koszul
   acyclicity over algebraically closed fields.
 * `RingTheory.Sequence.decompose_koszulSyzygyGen_sum_eq`,
   `RingTheory.Sequence.neg_decompose_koszulSyzygyGen_coord`,
   `RingTheory.Sequence.exists_homogeneous_koszulFirstSyzygy_of_exactAt_one`,
   `TauCeti.Ring.IsCohenMacaulay.exists_homogeneous_koszulFirstSyzygy`,
   `MvPolynomial.exists_homogeneous_koszulFirstSyzygy_of_zeroLocus_subset_zero`,
   `MvPolynomial.exists_homogeneous_koszulFirstSyzygy_of_eval_eq_zero_imp_eq_zero`,
   `MvPolynomial.exists_isHomogeneous_koszulFirstSyzygy_of_eval_eq_zero_imp_eq_zero`,
   `MvPolynomial.not_isWeaklyRegular_and_exactAt_koszulComplex_complex_fin_three`: graded
   homogeneous Koszul syzygies, Zariski–Esteves lemmas, and separation witness over `ℂ`.

 ## Source correspondence
:

  and
 correspond respectively to Sections 1–5 below.

## References

* Miguel Rodríguez Peña, *The Poincar\'e Problem for foliations on Compact Toric Orbifolds*,
  arXiv:1904.12229 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum

universe u v

/-! ### 1. Unit-ideal and stalk-localization exactness of the Koszul complex -/

namespace RingTheory.Sequence

section UnitIdealExactness

open TauCeti

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- If `1 ∈ LinearMap.range φ`, then `koszulDifferential φ 0` is surjective. -/
theorem koszulDifferential_zero_surjective_of_one_mem_range {φ : Module.Dual R M}
    (h1 : (1 : R) ∈ LinearMap.range φ) : Function.Surjective (koszulDifferential φ 0) := by
  obtain ⟨m, hm⟩ := h1
  exact fun z ↦ ⟨ExteriorAlgebra.wedgeLeft m 0 z, by
    simpa [hm] using LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero φ m) z⟩

/-- **Unit-ideal exactness of `koszulDifferential`**: if `1 ∈ LinearMap.range φ`, then
`koszulDifferential φ (k + 1)` and `koszulDifferential φ k` are exact for every `k : ℕ`. -/
theorem exact_koszulDifferential_of_one_mem_range {φ : Module.Dual R M}
    (h1 : (1 : R) ∈ LinearMap.range φ) (k : ℕ) :
    Function.Exact (koszulDifferential φ (k + 1)) (koszulDifferential φ k) := by
  obtain ⟨m, hm⟩ := h1
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential φ k) fun z hz ↦
    ⟨ExteriorAlgebra.wedgeLeft m (k + 1) z, ?_⟩
  simpa [hz, hm] using LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add φ m k) z

/-- If `Ideal.ofList (List.ofFn x) = ⊤`, the Koszul differentials of `x` are exact in every
positive degree `k + 1`. -/
theorem exact_koszulDifferential_of_ofList_eq_top {m : ℕ} {x : Fin m → R}
    (htop : Ideal.ofList (List.ofFn x) = ⊤) (k : ℕ) :
    Function.Exact (koszulDifferential (Fintype.linearCombination R x) (k + 1))
      (koszulDifferential (Fintype.linearCombination R x) k) := by
  refine exact_koszulDifferential_of_one_mem_range ?_ k
  rw [Fintype.range_linearCombination]
  change (1 : R) ∈ Ideal.span (Set.range x)
  rw [← Ideal.ofList_ofFn, htop]
  exact Submodule.mem_top

end UnitIdealExactness

end RingTheory.Sequence

namespace TauCeti.koszulComplex

section UnitIdealExactness

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- If `1 ∈ LinearMap.range φ`, then `(koszulComplex φ).ExactAt (k + 1)` holds for all `k : ℕ`. -/
theorem exactAt_succ_of_one_mem_range {φ : Module.Dual R M}
    (h1 : (1 : R) ∈ LinearMap.range φ) (k : ℕ) : (koszulComplex φ).ExactAt (k + 1) :=
  (exactAt_succ_iff φ k).mpr (RingTheory.Sequence.exact_koszulDifferential_of_one_mem_range h1 k)

/-- If `Ideal.ofList (List.ofFn x) = ⊤`, then
`(koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1)` holds for every `k : ℕ`. -/
theorem exactAt_succ_of_ofList_eq_top {m : ℕ} {x : Fin m → R}
    (htop : Ideal.ofList (List.ofFn x) = ⊤) (k : ℕ) :
    (koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1) :=
  (exactAt_succ_iff _ k).mpr (RingTheory.Sequence.exact_koszulDifferential_of_ofList_eq_top htop k)

end UnitIdealExactness

end TauCeti.koszulComplex

namespace RingTheory.Sequence

section LocalizationExactness

open TauCeti

variable {R : Type u} [CommRing R]

private noncomputable def koszulCoordDiff {A : Type*} [CommRing A] {m : ℕ} (y : Fin m → A)
    (n : ℕ) :
    (Set.powersetCard (Fin m) (n + 1) →₀ A) →ₗ[A] (Set.powersetCard (Fin m) n →₀ A) :=
  ((Pi.basisFun A (Fin m)).exteriorPower n).repr.toLinearMap ∘ₗ
    koszulDifferential (Fintype.linearCombination A y) n ∘ₗ
      ((Pi.basisFun A (Fin m)).exteriorPower (n + 1)).repr.symm.toLinearMap

private theorem exact_koszulCoordDiff_iff {A : Type*} [CommRing A] {m : ℕ} (y : Fin m → A)
    (k : ℕ) :
    Function.Exact (koszulCoordDiff y (k + 1)) (koszulCoordDiff y k) ↔
      Function.Exact (koszulDifferential (Fintype.linearCombination A y) (k + 1))
        (koszulDifferential (Fintype.linearCombination A y) k) := by
  let e₂ := ((Pi.basisFun A (Fin m)).exteriorPower (k + 2)).repr
  let e₁ := ((Pi.basisFun A (Fin m)).exteriorPower (k + 1)).repr
  let e₀ := ((Pi.basisFun A (Fin m)).exteriorPower k).repr
  change Function.Exact (e₁.toLinearMap ∘ₗ koszulDifferential _ (k + 1) ∘ₗ e₂.symm.toLinearMap)
      (e₀.toLinearMap ∘ₗ koszulDifferential _ k ∘ₗ e₁.symm.toLinearMap) ↔ _
  refine ⟨fun hex z ↦ ⟨fun hz ↦ ?_,
      fun ⟨w, hw⟩ ↦ hw ▸ koszulDifferential_koszulDifferential _ k w⟩,
    fun hex z ↦ ⟨fun hz ↦ ?_,
      fun ⟨u, hu⟩ ↦ by rw [← hu]; simp [koszulDifferential_koszulDifferential]⟩⟩
  · obtain ⟨u, hu⟩ := (hex (e₁ z)).mp (by simp [hz])
    exact ⟨e₂.symm u, e₁.injective (by simpa using hu)⟩
  · obtain ⟨w, hw⟩ := (hex (e₁.symm z)).mp (e₀.injective (by simpa using hz))
    exact ⟨e₂ w, by simp [hw]⟩

private theorem koszulCoordDiff_single_one {A : Type*} [CommRing A] {m : ℕ} (y : Fin m → A)
    (n : ℕ) (s : Set.powersetCard (Fin m) (n + 1)) :
    koszulCoordDiff y n (Finsupp.single s 1) =
      ∑ i : Fin m, y i •
        if h : i ∈ s.val then
          ExteriorAlgebra.basisEraseSign i s.val •
            Finsupp.single (Set.powersetCard.eraseOfMem s h) (1 : A)
        else 0 := by
  let b := Pi.basisFun A (Fin m)
  change (b.exteriorPower n).repr (koszulDifferential (Fintype.linearCombination A y) n
    ((b.exteriorPower (n + 1)).repr.symm (Finsupp.single s 1))) = _
  rw [Module.Basis.repr_symm_single_one, b.koszulDifferential_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hφ : Fintype.linearCombination A y (b i) = y i := by simp [b, Pi.basisFun_apply]
  rw [hφ, map_smul]; congr 1
  by_cases hi : i ∈ s.val
  · simp only [hi, ↓reduceDIte]
    rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem hi,
      Units.smul_def, map_zsmul, Module.Basis.repr_self, Units.smul_def]
  · simp only [hi, ↓reduceDIte]
    rw [b.koszulDifferential_coord_exteriorPower_basis_of_notMem hi, map_zero]

private theorem koszulCoordDiff_comm_mapRange {S : Type*} [CommRing S] [Algebra R S] {m : ℕ}
    (x : Fin m → R) (n : ℕ) :
    (koszulCoordDiff (algebraMap R S ∘ x) n).restrictScalars R ∘ₗ
        Finsupp.mapRange.linearMap (Algebra.linearMap R S) =
      Finsupp.mapRange.linearMap (Algebra.linearMap R S) ∘ₗ koszulCoordDiff x n := by
  let g (q : ℕ) :
      (Set.powersetCard (Fin m) q →₀ R) →ₗ[R] (Set.powersetCard (Fin m) q →₀ S) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap R S)
  change (koszulCoordDiff (algebraMap R S ∘ x) n).restrictScalars R ∘ₗ g (n + 1) =
    g n ∘ₗ koszulCoordDiff x n
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  change koszulCoordDiff (algebraMap R S ∘ x) n (g (n + 1) (Finsupp.single s 1)) =
    g n (koszulCoordDiff x n (Finsupp.single s 1))
  have hg1 : g (n + 1) (Finsupp.single s 1) = Finsupp.single s 1 := by simp [g]
  rw [hg1, koszulCoordDiff_single_one, koszulCoordDiff_single_one, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, (g n).map_smul, ← algebraMap_smul S]
  by_cases hi : i ∈ s.val <;> simp [g, hi, Units.smul_def]

/-- **Maximal-localization descent for Koszul exactness**: if at every maximal ideal `p` of `R`
containing `Ideal.ofList (List.ofFn x)` the localized Koszul differentials over
`Localization.AtPrime p` are exact at degree `k + 1`, then the global Koszul differentials over `R`
are exact at degree `k + 1`. -/
theorem exact_koszulDifferential_of_localization_maximal {m : ℕ} {x : Fin m → R} {k : ℕ}
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], Ideal.ofList (List.ofFn x) ≤ p →
      Function.Exact
        (koszulDifferential (Fintype.linearCombination (Localization.AtPrime p)
          (algebraMap R (Localization.AtPrime p) ∘ x)) (k + 1))
        (koszulDifferential (Fintype.linearCombination (Localization.AtPrime p)
          (algebraMap R (Localization.AtPrime p) ∘ x)) k)) :
    Function.Exact (koszulDifferential (Fintype.linearCombination R x) (k + 1))
      (koszulDifferential (Fintype.linearCombination R x) k) := by
  rw [← exact_koszulCoordDiff_iff, LinearMap.exact_iff]
  let f (q : ℕ) (p : Ideal R) [p.IsMaximal] :
      (Set.powersetCard (Fin m) q →₀ R) →ₗ[R]
        (Set.powersetCard (Fin m) q →₀ Localization.AtPrime p) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap R (Localization.AtPrime p))
  refine Submodule.eq_of_localization_maximal (fun p _ ↦ Localization.AtPrime p)
    (fun p _ ↦ Set.powersetCard (Fin m) (k + 1) →₀ Localization.AtPrime p) (f (k + 1))
    fun p _ ↦ ?_
  let S := Localization.AtPrime p
  have hexS : Function.Exact (koszulCoordDiff (algebraMap R S ∘ x) (k + 1))
      (koszulCoordDiff (algebraMap R S ∘ x) k) := by
    rw [exact_koszulCoordDiff_iff]
    by_cases hle : Ideal.ofList (List.ofFn x) ≤ p
    · exact hloc p hle
    · refine exact_koszulDifferential_of_ofList_eq_top ?_ k
      rw [← List.map_ofFn, ← Ideal.map_ofList, Ideal.eq_top_iff_one]
      obtain ⟨r, hrI, hrp⟩ : ∃ r ∈ Ideal.ofList (List.ofFn x), r ∉ p := by
        by_contra! hall; exact hle hall
      obtain ⟨u, hu⟩ := IsLocalization.map_units S (⟨r, hrp⟩ : p.primeCompl)
      exact u.mul_inv ▸ Ideal.mul_mem_right _ _ (hu ▸ Ideal.mem_map_of_mem (algebraMap R S) hrI)
  have hmap (q : ℕ) :
      (IsLocalizedModule.map p.primeCompl (f (q + 1) p) (f q p)
        (koszulCoordDiff x q)).extendScalarsOfIsLocalization p.primeCompl S =
      koszulCoordDiff (algebraMap R S ∘ x) q := by
    apply LinearMap.restrictScalars_injective R
    refine IsLocalizedModule.linearMap_ext p.primeCompl (f (q + 1) p) (f q p) ?_
    rw [LinearMap.restrictScalars_extendScalarsOfIsLocalization, IsLocalizedModule.map_comp]
    exact (koszulCoordDiff_comm_mapRange (S := S) x q).symm
  rw [LinearMap.localized'_ker_eq_ker_localizedMap S p.primeCompl (f (k + 1) p) (f k p),
    LinearMap.localized'_range_eq_range_localizedMap S p.primeCompl (f (k + 2) p) (f (k + 1) p),
    hmap k, hmap (k + 1), ← LinearMap.exact_iff]
  exact hexS

/-- **Maximal-localization weak-regularity criterion for `koszulDifferential`**: if at every
maximal ideal `p` containing `Ideal.ofList (List.ofFn x)` the mapped sequence is weakly regular
over `Localization.AtPrime p`, then `koszulDifferential (Fintype.linearCombination R x)` is
globally exact in every positive degree `k + 1`. -/
theorem exact_koszulDifferential_of_isWeaklyRegular_localization_maximal {m : ℕ} {x : Fin m → R}
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], Ideal.ofList (List.ofFn x) ≤ p →
      IsWeaklyRegular (Localization.AtPrime p)
        ((List.ofFn x).map (algebraMap R (Localization.AtPrime p))))
    (k : ℕ) :
    Function.Exact (koszulDifferential (Fintype.linearCombination R x) (k + 1))
      (koszulDifferential (Fintype.linearCombination R x) k) :=
  exact_koszulDifferential_of_localization_maximal fun p _ hle ↦
    (koszulComplex.exactAt_succ_iff _ k).mp
      (koszulComplex.exactAt_of_isWeaklyRegular _ (by simpa only [List.map_ofFn] using hloc p hle)
        k)

/-- **Prime-localization weak-regularity criterion for `koszulDifferential`**: weak regularity at
all prime ideals containing `Ideal.ofList (List.ofFn x)` implies global exactness of
`koszulDifferential (Fintype.linearCombination R x)` in every positive degree `k + 1`. -/
theorem exact_koszulDifferential_of_isWeaklyRegular_localization_prime {m : ℕ} {x : Fin m → R}
    (hloc : ∀ (p : Ideal R) [p.IsPrime], Ideal.ofList (List.ofFn x) ≤ p →
      IsWeaklyRegular (Localization.AtPrime p)
        ((List.ofFn x).map (algebraMap R (Localization.AtPrime p))))
    (k : ℕ) :
    Function.Exact (koszulDifferential (Fintype.linearCombination R x) (k + 1))
      (koszulDifferential (Fintype.linearCombination R x) k) :=
  exact_koszulDifferential_of_isWeaklyRegular_localization_maximal (fun p _ hle ↦ hloc p hle) k

end LocalizationExactness

end RingTheory.Sequence

namespace TauCeti.koszulComplex

section LocalizationExactness

variable {R : Type u} [CommRing R]

/-- **Maximal-localization weak-regularity criterion for `koszulComplex`**: weak regularity at all
maximal ideals containing `Ideal.ofList (List.ofFn x)` implies positive-degree exactness of
`koszulComplex (Fintype.linearCombination R x)`. -/
theorem exactAt_of_isWeaklyRegular_localization_maximal {m : ℕ} {x : Fin m → R}
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], Ideal.ofList (List.ofFn x) ≤ p →
      RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime p)
        ((List.ofFn x).map (algebraMap R (Localization.AtPrime p))))
    (k : ℕ) : (koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1) :=
  (exactAt_succ_iff _ k).mpr
    (RingTheory.Sequence.exact_koszulDifferential_of_isWeaklyRegular_localization_maximal hloc k)

/-- **Prime-localization weak-regularity criterion for `koszulComplex`**: weak regularity at all
prime ideals containing `Ideal.ofList (List.ofFn x)` implies positive-degree exactness of
`koszulComplex (Fintype.linearCombination R x)`. -/
theorem exactAt_of_isWeaklyRegular_localization_prime {m : ℕ} {x : Fin m → R}
    (hloc : ∀ (p : Ideal R) [p.IsPrime], Ideal.ofList (List.ofFn x) ≤ p →
      RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime p)
        ((List.ofFn x).map (algebraMap R (Localization.AtPrime p))))
    (k : ℕ) : (koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1) :=
  (exactAt_succ_iff _ k).mpr
    (RingTheory.Sequence.exact_koszulDifferential_of_isWeaklyRegular_localization_prime hloc k)

end LocalizationExactness

end TauCeti.koszulComplex

namespace RingTheory.Sequence

section ExactFirstSyzygy

variable {R : Type u} [CommRing R]

private theorem sum_koszulSyzygyGen_apply_sub {m : ℕ} (x : Fin m → R) (t : Fin m → Fin m → R)
    (l : Fin m) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), t i j • koszulSyzygyGen x i j) l =
      (∑ j ∈ Finset.univ.filter (l < ·), t l j * x j) -
        (∑ i ∈ Finset.univ.filter (· < l), t i l * x i) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, koszulSyzygyGen_apply, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_zero]
  congr 1
  · trans ∑ i : Fin m, if l = i then ∑ j ∈ Finset.univ.filter (i < ·), t i j * x j else 0
    · exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    · simp
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_ite_eq]; simp [Finset.mem_filter]

/-- **Koszul first-syzygy equivalence from degree-one exactness**: when `koszulDifferential` of
`x : Fin m → R` is exact at degree `1`, a vector `a : Fin m → R` satisfies `∑ i, a i * x i = 0` iff
it lies in the `R`-span of `koszulSyzygyGen x i j` (`i < j`), iff it is an upper-triangular
combination of them, iff it is represented by an alternating matrix with zero diagonal. -/
theorem koszulFirstSyzygy_tfae_of_exact {m : ℕ} {x : Fin m → R}
    (hex : Function.Exact (TauCeti.koszulDifferential (Fintype.linearCombination R x) 1)
      (TauCeti.koszulDifferential (Fintype.linearCombination R x) 0))
    (a : Fin m → R) :
    List.TFAE
      [ ∑ i : Fin m, a i * x i = 0,
        a ∈ Submodule.span R {v | ∃ i j : Fin m, i < j ∧ v = koszulSyzygyGen x i j},
        ∃ t : Fin m → Fin m → R,
          a = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), t i j • koszulSyzygyGen x i j,
        ∃ M : Matrix (Fin m) (Fin m) R,
          (∀ i j, M i j = -M j i) ∧ (∀ i, M i i = 0) ∧ ∀ i, a i = ∑ j : Fin m, M i j * x j ] := by
  tfae_have 1 → 2 := by
    intro ha
    set φ : Module.Dual R (Fin m → R) := Fintype.linearCombination R x
    have hφa : φ a = 0 := by simpa [φ, Fintype.linearCombination_apply, smul_eq_mul] using ha
    obtain ⟨z, hz⟩ := (hex ((exteriorPower.oneEquiv R (Fin m → R)).symm a)).mp (by
      simp [TauCeti.koszulDifferential_zero_oneEquiv_symm, hφa])
    have hmem : a ∈ TauCeti.koszulRelations φ := by
      rw [TauCeti.koszulRelations_def]; exact ⟨z, by simp [hz]⟩
    rw [TauCeti.koszulRelations_eq_span_of_span_eq_top φ
      (Pi.basisFun R (Fin m)) (Pi.basisFun R (Fin m)).span_eq] at hmem
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨i, j, rfl⟩
    have hgen : φ (Pi.basisFun R (Fin m) i) • Pi.basisFun R (Fin m) j -
        φ (Pi.basisFun R (Fin m) j) • Pi.basisFun R (Fin m) i = koszulSyzygyGen x j i := by
      simp [φ, koszulSyzygyGen_def, Pi.basisFun_apply]
    rw [hgen]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [koszulSyzygyGen_swap]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, j, hlt, rfl⟩)
    · rw [koszulSyzygyGen_self]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨j, i, hgt, rfl⟩
  tfae_have 2 → 3 := by
    intro ha; clear tfae_1_to_2
    induction ha using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨i₀, j₀, hlt, rfl⟩
      refine ⟨fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0, ?_⟩
      have hinner (i : Fin m) :
          (∑ j ∈ Finset.univ.filter (i < ·),
            (if i = i₀ ∧ j = j₀ then (1 : R) else 0) • koszulSyzygyGen x i j) =
          if i = i₀ then koszulSyzygyGen x i₀ j₀ else 0 := by
        by_cases hi : i = i₀ <;> simp [hi, hlt]
      simp_rw [hinner]; simp
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ihu ihv =>
      rcases ihu with ⟨t₁, rfl⟩; rcases ihv with ⟨t₂, rfl⟩
      exact ⟨fun i j ↦ t₁ i j + t₂ i j, by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul r _ _ ihu =>
      rcases ihu with ⟨t, rfl⟩
      exact ⟨fun i j ↦ r * t i j, by simp [mul_smul, Finset.smul_sum]⟩
  tfae_have 3 → 4 := by
    rintro ⟨t, rfl⟩
    refine ⟨Matrix.of fun i j ↦ if i < j then t i j else if j < i then -t j i else 0,
      fun i j ↦ by rcases lt_trichotomy i j with hlt | rfl | hgt <;> simp [*, lt_asymm],
      fun i ↦ by simp, fun k ↦ ?_⟩
    rw [sum_koszulSyzygyGen_apply_sub, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rcases lt_trichotomy k j with hlt | rfl | hgt <;> simp [*, lt_asymm]
  tfae_have 4 → 3 := by
    rintro ⟨M, hskew, hdiag, ha⟩
    refine ⟨fun i j ↦ M i j, funext fun k ↦ ?_⟩
    rw [ha k, sum_koszulSyzygyGen_apply_sub, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · simp [hlt, lt_asymm hlt]
    · simp [hdiag]
    · simp [hgt, lt_asymm hgt, hskew k j]
  tfae_have 3 → 1 := by
    rintro ⟨t, rfl⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, sum_koszulSyzygyGen_mul_eq_zero, mul_zero]
  tfae_finish

end ExactFirstSyzygy

end RingTheory.Sequence

namespace TauCeti.koszulComplex

/-- The Koszul complex of `x : Fin m → R` is exact at degree `1` if and only if every first syzygy
`∑ i, a i * x i = 0` belongs to the `R`-span of `{koszulSyzygyGen x i j | i < j}`. -/
theorem exactAt_one_iff_forall_mem_span_koszulSyzygyGen {R : Type u} [CommRing R] {m : ℕ}
    (x : Fin m → R) :
    (koszulComplex (Fintype.linearCombination R x)).ExactAt 1 ↔
      ∀ a : Fin m → R, ∑ i : Fin m, a i * x i = 0 →
        a ∈ Submodule.span R
          {v | ∃ i j : Fin m, i < j ∧ v = RingTheory.Sequence.koszulSyzygyGen x i j} := by
  rw [exactAt_succ_iff]
  refine ⟨fun hex a ha ↦
      ((RingTheory.Sequence.koszulFirstSyzygy_tfae_of_exact hex a).out 1 2).mp ha,
    fun hspan ↦ LinearMap.exact_of_comp_of_mem_range
      (koszulDifferential_comp_koszulDifferential _ 0) fun z hz ↦ ?_⟩
  set φ : Module.Dual R (Fin m → R) := Fintype.linearCombination R x
  let a : Fin m → R := exteriorPower.oneEquiv R (Fin m → R) z
  have hφa : ∑ i : Fin m, a i * x i = 0 := by
    have h0 := congrArg (exteriorPower.zeroEquiv R (Fin m → R)) hz
    rw [zeroEquiv_koszulDifferential_zero, map_zero] at h0
    simpa [φ, a, Fintype.linearCombination_apply, smul_eq_mul] using h0
  have hmem : a ∈ koszulRelations φ := by
    refine Submodule.span_le.mpr ?_ (hspan a hφa)
    rintro _ ⟨i, j, _, rfl⟩
    have hgen : RingTheory.Sequence.koszulSyzygyGen x i j =
        φ (Pi.basisFun R (Fin m) j) • Pi.basisFun R (Fin m) i -
          φ (Pi.basisFun R (Fin m) i) • Pi.basisFun R (Fin m) j := by
      simp [φ, RingTheory.Sequence.koszulSyzygyGen_def, Pi.basisFun_apply]
    exact hgen ▸ smul_sub_smul_mem_koszulRelations φ _ _
  rw [koszulRelations_def] at hmem
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w, (exteriorPower.oneEquiv R (Fin m → R)).injective hw⟩

end TauCeti.koszulComplex

/-! ### 2. Height-generated Koszul acyclicity and first syzygies over Cohen–Macaulay rings -/

namespace TauCeti.Ring.IsCohenMacaulay

variable {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]

/-- **Height-generated Koszul exactness over a Cohen–Macaulay ring**: if
`Ideal.ofList (List.ofFn x) = ⊤` or `(m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height`, then the
Koszul differentials of `x : Fin m → R` are exact in every positive degree `k + 1`. -/
theorem exact_koszulDifferential_of_eq_top_or_le_height {m : ℕ} {x : Fin m → R}
    (h : Ideal.ofList (List.ofFn x) = ⊤ ∨ (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height)
    (k : ℕ) :
    Function.Exact (TauCeti.koszulDifferential (Fintype.linearCombination R x) (k + 1))
      (TauCeti.koszulDifferential (Fintype.linearCombination R x) k) := by
  by_cases htop : Ideal.ofList (List.ofFn x) = ⊤
  · exact RingTheory.Sequence.exact_koszulDifferential_of_ofList_eq_top htop k
  · have hle : ((List.ofFn x).length : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height := by
      simpa [List.length_ofFn] using h.resolve_left htop
    have hstalk := ((ofList_tfae htop).out 1 5).mp hle
    exact RingTheory.Sequence.exact_koszulDifferential_of_isWeaklyRegular_localization_prime
      (fun p _ hp ↦ (hstalk p hp).toIsWeaklyRegular) k

/-- **Height-generated Koszul acyclicity over a Cohen–Macaulay ring**: if
`Ideal.ofList (List.ofFn x) = ⊤` or `(m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height`, then
`(TauCeti.koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1)` holds for all `k : ℕ`. -/
theorem exactAt_koszulComplex_of_eq_top_or_le_height {m : ℕ} {x : Fin m → R}
    (h : Ideal.ofList (List.ofFn x) = ⊤ ∨ (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height)
    (k : ℕ) : (TauCeti.koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1) :=
  (TauCeti.koszulComplex.exactAt_succ_iff _ k).mpr
    (exact_koszulDifferential_of_eq_top_or_le_height h k)

/-- Since `(⊤ : Ideal R).height = ⊤`, `(m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height` implies
positive-degree exactness of `TauCeti.koszulComplex (Fintype.linearCombination R x)`. -/
theorem exactAt_koszulComplex_of_le_height {m : ℕ} {x : Fin m → R}
    (hle : (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height) (k : ℕ) :
    (TauCeti.koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1) :=
  exactAt_koszulComplex_of_eq_top_or_le_height (Or.inr hle) k

/-- **Koszul first-syzygy `TFAE` for height-generated sequences over Cohen–Macaulay rings**: when
`Ideal.ofList (List.ofFn x) = ⊤ ∨ (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height`, the four
first-syzygy conditions are equivalent for every `a : Fin m → R`. -/
theorem koszulFirstSyzygy_tfae_of_eq_top_or_le_height {m : ℕ} {x : Fin m → R}
    (h : Ideal.ofList (List.ofFn x) = ⊤ ∨ (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height)
    (a : Fin m → R) :
    List.TFAE
      [ ∑ i : Fin m, a i * x i = 0,
        a ∈ Submodule.span R
          {v | ∃ i j : Fin m, i < j ∧ v = RingTheory.Sequence.koszulSyzygyGen x i j},
        ∃ t : Fin m → Fin m → R,
          a = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            t i j • RingTheory.Sequence.koszulSyzygyGen x i j,
        ∃ M : Matrix (Fin m) (Fin m) R,
          (∀ i j, M i j = -M j i) ∧ (∀ i, M i i = 0) ∧ ∀ i, a i = ∑ j : Fin m, M i j * x j ] :=
  RingTheory.Sequence.koszulFirstSyzygy_tfae_of_exact
    (exact_koszulDifferential_of_eq_top_or_le_height h 0) a

/-- Over a Cohen–Macaulay ring `R`, when `Ideal.ofList (List.ofFn x) = ⊤` or
`(m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height`, every syzygy `∑ i, a i * x i = 0` is represented
by an alternating matrix with zero diagonal. -/
theorem exists_alternating_matrix_of_eq_top_or_le_height {m : ℕ} {x : Fin m → R}
    (h : Ideal.ofList (List.ofFn x) = ⊤ ∨ (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height)
    {a : Fin m → R} (ha : ∑ i : Fin m, a i * x i = 0) :
    ∃ M : Matrix (Fin m) (Fin m) R,
      (∀ i j, M i j = -M j i) ∧ (∀ i, M i i = 0) ∧ ∀ i, a i = ∑ j : Fin m, M i j * x j :=
  ((koszulFirstSyzygy_tfae_of_eq_top_or_le_height h a).out 1 4).mp ha

end TauCeti.Ring.IsCohenMacaulay

/-! ### 3. Sub-origin zero-locus Koszul acyclicity over algebraically closed fields -/

namespace MvPolynomial

section ZeroLocusHeight

/-- A polynomial ring in finitely many variables over a field is Cohen–Macaulay, via smoothness
over the Cohen–Macaulay base field `K`. -/
theorem isCohenMacaulay_of_field (K σ : Type*) [Field K] [Finite σ] :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ K) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin n) K) :=
    TauCeti.Ring.IsCohenMacaulay.of_smooth (R := K)
  exact (renameEquiv K e.symm).toRingEquiv.isCohenMacaulay

/-- Pointwise evaluation characterization of `zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}`. -/
theorem zeroLocus_span_range_subset_zero_iff {K σ ι : Type*} [Field K]
    (x : ι → MvPolynomial σ K) :
    zeroLocus K (Ideal.span (Set.range x)) ⊆ {0} ↔
      ∀ z : σ → K, (∀ i, eval z (x i) = 0) → z = 0 := by
  rw [zeroLocus_span]
  refine ⟨fun h z hz ↦ Set.mem_singleton_iff.mp (h ?_), fun h z hz ↦ Set.mem_singleton_iff.mpr ?_⟩
  · rintro _ ⟨i, rfl⟩; simpa only [aeval_eq_eval] using hz i
  · exact h z fun i ↦ by simpa only [aeval_eq_eval] using hz (x i) ⟨i, rfl⟩

/-- Over an algebraically closed field `K` and a finite variable set `σ`, if an ideal `I` of
`MvPolynomial σ K` satisfies `zeroLocus K I ⊆ {z₀}`, then either `I = ⊤` or
`I.height = Nat.card σ`. -/
theorem eq_top_or_height_eq_natCard_of_zeroLocus_subset_singleton {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {I : Ideal (MvPolynomial σ K)} {z₀ : σ → K}
    (hV : zeroLocus K I ⊆ {z₀}) : I = ⊤ ∨ I.height = Nat.card σ := by
  rcases Set.subset_singleton_iff_eq.mp hV with hemp | hsing
  · exact Or.inl (zeroLocus_eq_empty_iff.mp hemp)
  · right
    rw [← Ideal.height_radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K) I, hsing]
    exact height_eq_natCard_of_isMaximal (vanishingIdeal K {z₀})

/-- Over an algebraically closed field `K`, if `x : Fin m → MvPolynomial (Fin m) K` satisfies
`zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}`, then either `Ideal.ofList (List.ofFn x) = ⊤` or
`(m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height`. -/
theorem ofList_eq_top_or_le_height_of_zeroLocus_subset_zero {K : Type*} [Field K] [IsAlgClosed K]
    {m : ℕ} {x : Fin m → MvPolynomial (Fin m) K}
    (hV : zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}) :
    Ideal.ofList (List.ofFn x) = ⊤ ∨ (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height := by
  rw [Ideal.ofList_ofFn]
  rcases eq_top_or_height_eq_natCard_of_zeroLocus_subset_singleton hV with htop | hht
  · exact Or.inl htop
  · exact Or.inr (by rw [hht, Nat.card_fin])

/-- Over an algebraically closed field `K`, if `zeroLocus K (Ideal.span (Set.range x)) = {0}`, then
`Ideal.ofList (List.ofFn x)` is a proper ideal of height `m`. -/
theorem height_ofList_eq_of_zeroLocus_eq_zero {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    {x : Fin m → MvPolynomial (Fin m) K} (hV : zeroLocus K (Ideal.span (Set.range x)) = {0}) :
    Ideal.ofList (List.ofFn x) ≠ ⊤ ∧ (Ideal.ofList (List.ofFn x)).height = m := by
  have hne : Ideal.span (Set.range x) ≠ ⊤ := fun htop ↦
    (Set.singleton_nonempty (0 : Fin m → K)).ne_empty (hV.symm.trans (htop ▸ zeroLocus_top))
  rw [Ideal.ofList_ofFn]
  have h := (eq_top_or_height_eq_natCard_of_zeroLocus_subset_singleton hV.le).resolve_left hne
  exact ⟨hne, by rwa [Nat.card_fin] at h⟩

/-- **Sub-origin zero-locus Koszul exactness**: over an algebraically closed field `K`, for any
finite type `ι` and `x : ι → MvPolynomial ι K` with `zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}`,
the Koszul differentials of `x` are exact in all positive degrees. -/
theorem exact_koszulDifferential_of_zeroLocus_subset_zero {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] {x : ι → MvPolynomial ι K}
    (hV : zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}) (k : ℕ) :
    Function.Exact (TauCeti.koszulDifferential (Fintype.linearCombination _ x) (k + 1))
      (TauCeti.koszulDifferential (Fintype.linearCombination _ x) k) := by
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial ι K) := isCohenMacaulay_of_field K ι
  let R' := MvPolynomial ι K
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let x' : Fin (Fintype.card ι) → R' := x ∘ e
  have hspan : Ideal.ofList (List.ofFn x') = Ideal.span (Set.range x) := by
    rw [Ideal.ofList_ofFn]; congr 1; ext p
    exact ⟨fun ⟨i, hp⟩ ↦ ⟨e i, hp⟩, fun ⟨i, hp⟩ ↦ ⟨e.symm i, by simpa [x'] using hp⟩⟩
  have hht : Ideal.ofList (List.ofFn x') = ⊤ ∨
      (Fintype.card ι : ℕ∞) ≤ (Ideal.ofList (List.ofFn x')).height := by
    rw [hspan]
    rcases eq_top_or_height_eq_natCard_of_zeroLocus_subset_singleton hV with htop | hht
    · exact Or.inl htop
    · exact Or.inr (by rw [hht, Nat.card_eq_fintype_card])
  have hex' := TauCeti.Ring.IsCohenMacaulay.exact_koszulDifferential_of_eq_top_or_le_height hht k
  let g : (ι → R') →ₗ[R'] (Fin (Fintype.card ι) → R') := LinearMap.funLeft R' R' e
  let h : (Fin (Fintype.card ι) → R') →ₗ[R'] (ι → R') := LinearMap.funLeft R' R' e.symm
  refine TauCeti.exact_koszulDifferential_of_retract g h
    (LinearMap.ext fun v ↦ funext fun i ↦ by simp [g, h])
    (LinearMap.ext fun v ↦ ?_) k hex'
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, h, LinearMap.funLeft_apply,
    x', Function.comp_apply]
  exact Fintype.sum_equiv e.symm (fun i ↦ v (e.symm i) • x i) (fun j ↦ v j • x (e j)) fun i ↦ by
    simp

/-- **Sub-origin zero-locus Koszul acyclicity**: over an algebraically closed field `K`, if
`x : ι → MvPolynomial ι K` (`[Fintype ι]`) satisfies `zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}`,
then `(TauCeti.koszulComplex (Fintype.linearCombination _ x)).ExactAt (k + 1)` holds for all `k`. -/
theorem exactAt_koszulComplex_of_zeroLocus_subset_zero {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] {x : ι → MvPolynomial ι K}
    (hV : zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}) (k : ℕ) :
    (TauCeti.koszulComplex (Fintype.linearCombination _ x)).ExactAt (k + 1) :=
  (TauCeti.koszulComplex.exactAt_succ_iff _ k).mpr
    (exact_koszulDifferential_of_zeroLocus_subset_zero hV k)

/-- Evaluation-form Koszul acyclicity over an algebraically closed field `K`: if the only common
zero of `x : ι → MvPolynomial ι K` (`[Fintype ι]`) is `0`, then
`(TauCeti.koszulComplex (Fintype.linearCombination _ x)).ExactAt (k + 1)` holds for all `k : ℕ`. -/
theorem exactAt_koszulComplex_of_eval_eq_zero_imp_eq_zero {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] {x : ι → MvPolynomial ι K}
    (h0 : ∀ z : ι → K, (∀ i, eval z (x i) = 0) → z = 0) (k : ℕ) :
    (TauCeti.koszulComplex (Fintype.linearCombination _ x)).ExactAt (k + 1) :=
  exactAt_koszulComplex_of_zeroLocus_subset_zero
    ((zeroLocus_span_range_subset_zero_iff x).mpr h0) k

/-- **Koszul first-syzygy `TFAE` for sub-origin zero-locus polynomial tuples**: over an
algebraically closed field `K`, if `zeroLocus K (Ideal.span (Set.range x)) ⊆ {0}`, every
`a : Fin m → MvPolynomial (Fin m) K` satisfies the four-way Koszul first-syzygy equivalence. -/
theorem koszulFirstSyzygy_tfae_of_zeroLocus_subset_zero {K : Type*} [Field K] [IsAlgClosed K]
    {m : ℕ} {x : Fin m → MvPolynomial (Fin m) K}
    (hV : zeroLocus K (Ideal.span (Set.range x)) ⊆ {0})
    (a : Fin m → MvPolynomial (Fin m) K) :
    List.TFAE
      [ ∑ i : Fin m, a i * x i = 0,
        a ∈ Submodule.span (MvPolynomial (Fin m) K)
          {v | ∃ i j : Fin m, i < j ∧ v = RingTheory.Sequence.koszulSyzygyGen x i j},
        ∃ t : Fin m → Fin m → MvPolynomial (Fin m) K,
          a = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            t i j • RingTheory.Sequence.koszulSyzygyGen x i j,
        ∃ M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) K),
          (∀ i j, M i j = -M j i) ∧ (∀ i, M i i = 0) ∧ ∀ i, a i = ∑ j : Fin m, M i j * x j ] :=
  RingTheory.Sequence.koszulFirstSyzygy_tfae_of_exact
    (exact_koszulDifferential_of_zeroLocus_subset_zero hV 0) a

/-- Evaluation-form Koszul first-syzygy `TFAE` over an algebraically closed field `K`. -/
theorem koszulFirstSyzygy_tfae_of_eval_eq_zero_imp_eq_zero {K : Type*} [Field K] [IsAlgClosed K]
    {m : ℕ} {x : Fin m → MvPolynomial (Fin m) K}
    (h0 : ∀ z : Fin m → K, (∀ i, eval z (x i) = 0) → z = 0)
    (a : Fin m → MvPolynomial (Fin m) K) :
    List.TFAE
      [ ∑ i : Fin m, a i * x i = 0,
        a ∈ Submodule.span (MvPolynomial (Fin m) K)
          {v | ∃ i j : Fin m, i < j ∧ v = RingTheory.Sequence.koszulSyzygyGen x i j},
        ∃ t : Fin m → Fin m → MvPolynomial (Fin m) K,
          a = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            t i j • RingTheory.Sequence.koszulSyzygyGen x i j,
        ∃ M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) K),
          (∀ i j, M i j = -M j i) ∧ (∀ i, M i i = 0) ∧ ∀ i, a i = ∑ j : Fin m, M i j * x j ] :=
  koszulFirstSyzygy_tfae_of_zeroLocus_subset_zero
    ((zeroLocus_span_range_subset_zero_iff x).mpr h0) a

end ZeroLocusHeight

end MvPolynomial

/-! ### 4. `AddCommGroup`-graded homogeneous Koszul first syzygies -/

namespace RingTheory.Sequence

section GradedSyzygies

variable {K A ιG : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [AddCommGroup ιG] [DecidableEq ιG] (𝒜 : ιG → Submodule K A) [GradedAlgebra 𝒜]

private theorem decompose_mul_of_mem_right {b y : A} {ν : ιG} (hy : y ∈ 𝒜 ν) (μ : ιG) :
    (DirectSum.decompose 𝒜 (b * y) μ : A) = (DirectSum.decompose 𝒜 b (μ - ν) : A) * y := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous u =>
    rcases u with ⟨u, hu⟩
    have huy : u * y ∈ 𝒜 (‹_› + ν) := SetLike.mul_mem_graded hu hy
    by_cases h : ‹_› = μ - ν
    · have hadd : ‹_› + ν = μ := by rw [h, sub_add_cancel]
      rw [DirectSum.decompose_of_mem_same 𝒜 (hadd ▸ huy),
        DirectSum.decompose_of_mem_same 𝒜 (h ▸ hu)]
    · have hne : ‹_› + ν ≠ μ := fun heq ↦ h (eq_sub_of_add_eq heq)
      rw [DirectSum.decompose_of_mem_ne 𝒜 huy hne, DirectSum.decompose_of_mem_ne 𝒜 hu h, zero_mul]
  | add _ _ ih₁ ih₂ =>
    simp only [add_mul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih₁, ih₂]

/-- **Homogeneous projection of upper-triangular Koszul syzygies**: if `x i ∈ 𝒜 (γ i)`,
`a i ∈ 𝒜 (δ - γ i)`, and `a = ∑ i, ∑ j ∈ filter (i < ·), t i j • koszulSyzygyGen x i j`, then
replacing `t i j` by `(DirectSum.decompose 𝒜 (t i j) (δ - γ i - γ j) : A)` preserves the sum. -/
theorem decompose_koszulSyzygyGen_sum_eq {m : ℕ} {γ : Fin m → ιG} {δ : ιG}
    {x a : Fin m → A} (hx : ∀ i, x i ∈ 𝒜 (γ i)) (ha : ∀ i, a i ∈ 𝒜 (δ - γ i))
    {t : Fin m → Fin m → A}
    (ht : a = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), t i j • koszulSyzygyGen x i j) :
    a = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
      (DirectSum.decompose 𝒜 (t i j) (δ - γ i - γ j) : A) • koszulSyzygyGen x i j := by
  ext l
  rw [sum_koszulSyzygyGen_apply_sub]
  have hal : a l = (DirectSum.decompose 𝒜 (a l) (δ - γ l) : A) :=
    (DirectSum.decompose_of_mem_same 𝒜 (ha l)).symm
  have hlhs := congrFun ht l
  rw [sum_koszulSyzygyGen_apply_sub] at hlhs
  rw [hal, hlhs, DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub]
  congr 1
  · rw [DirectSum.decompose_sum]; simp only [DirectSum.sum_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ decompose_mul_of_mem_right 𝒜 (hx j) (δ - γ l)
  · rw [DirectSum.decompose_sum]; simp only [DirectSum.sum_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [decompose_mul_of_mem_right 𝒜 (hx i) (δ - γ l), sub_right_comm]

/-- Coordinatewise antisymmetric expansion for
`P i j := -(DirectSum.decompose 𝒜 (t i j) (δ - γ i - γ j) : A)`. -/
theorem neg_decompose_koszulSyzygyGen_coord {m : ℕ} {γ : Fin m → ιG} {δ : ιG}
    {x a : Fin m → A} (hx : ∀ i, x i ∈ 𝒜 (γ i)) (ha : ∀ i, a i ∈ 𝒜 (δ - γ i))
    {t : Fin m → Fin m → A}
    (ht : a = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), t i j • koszulSyzygyGen x i j)
    (l : Fin m) :
    let P : Fin m → Fin m → A := fun i j ↦ -(DirectSum.decompose 𝒜 (t i j) (δ - γ i - γ j) : A)
    a l = (∑ i ∈ Finset.univ.filter (· < l), P i l * x i) -
      (∑ j ∈ Finset.univ.filter (l < ·), P l j * x j) := by
  intro P
  have heq := congrFun (decompose_koszulSyzygyGen_sum_eq 𝒜 hx ha ht) l
  rw [heq, sum_koszulSyzygyGen_apply_sub]
  simp only [P, neg_mul, Finset.sum_neg_distrib]; abel

/-- **Homogeneous Koszul first syzygies from degree-one exactness**: if
`(TauCeti.koszulComplex (Fintype.linearCombination A x)).ExactAt 1`, `x i ∈ 𝒜 (γ i)`,
`a i ∈ 𝒜 (δ - γ i)`, and `∑ i, a i * x i = 0`, then there exist `P i j ∈ 𝒜 (δ - γ i - γ j)` with
`a = ∑ i, ∑ j ∈ filter (i < ·), (-P i j) • koszulSyzygyGen x i j` and
`a l = (∑ i < l, P i l * x i) - (∑ j > l, P l j * x j)`. -/
theorem exists_homogeneous_koszulFirstSyzygy_of_exactAt_one {m : ℕ} {γ : Fin m → ιG} {δ : ιG}
    {x a : Fin m → A}
    (hex : (TauCeti.koszulComplex (Fintype.linearCombination A x)).ExactAt 1)
    (hx : ∀ i, x i ∈ 𝒜 (γ i)) (ha : ∀ i, a i ∈ 𝒜 (δ - γ i))
    (hsum : ∑ i : Fin m, a i * x i = 0) :
    ∃ P : Fin m → Fin m → A,
      (∀ i j, P i j ∈ 𝒜 (δ - γ i - γ j)) ∧
      a = (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), (-P i j) • koszulSyzygyGen x i j) ∧
      ∀ l : Fin m,
        a l = (∑ i ∈ Finset.univ.filter (· < l), P i l * x i) -
          (∑ j ∈ Finset.univ.filter (l < ·), P l j * x j) := by
  have hex' := (TauCeti.koszulComplex.exactAt_succ_iff _ 0).mp hex
  obtain ⟨t, ht⟩ := ((koszulFirstSyzygy_tfae_of_exact hex' a).out 1 3).mp hsum
  refine ⟨fun i j ↦ -(DirectSum.decompose 𝒜 (t i j) (δ - γ i - γ j) : A),
    fun i j ↦ Submodule.neg_mem _ (DirectSum.decompose 𝒜 (t i j) (δ - γ i - γ j)).property, ?_,
    fun l ↦ neg_decompose_koszulSyzygyGen_coord 𝒜 hx ha ht l⟩
  simpa only [neg_neg] using decompose_koszulSyzygyGen_sum_eq 𝒜 hx ha ht

end GradedSyzygies

end RingTheory.Sequence

namespace TauCeti.Ring.IsCohenMacaulay

/-- **Graded Cohen–Macaulay Koszul first-syzygy theorem**: over a Cohen–Macaulay commutative
`K`-algebra `A` internally graded by an `AddCommGroup` `ιG`, if `Ideal.ofList (List.ofFn x) = ⊤` or
`(m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height`, `x i ∈ 𝒜 (γ i)`, `a i ∈ 𝒜 (δ - γ i)`, and
`∑ i, a i * x i = 0`, then `a` decomposes with homogeneous coefficients `P i j ∈ 𝒜 (δ - γ i - γ j)`.
-/
theorem exists_homogeneous_koszulFirstSyzygy {K A ιG : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [TauCeti.Ring.IsCohenMacaulay A] [AddCommGroup ιG] [DecidableEq ιG]
    (𝒜 : ιG → Submodule K A) [GradedAlgebra 𝒜] {m : ℕ} {γ : Fin m → ιG} {δ : ιG}
    {x a : Fin m → A}
    (hht : Ideal.ofList (List.ofFn x) = ⊤ ∨ (m : ℕ∞) ≤ (Ideal.ofList (List.ofFn x)).height)
    (hx : ∀ i, x i ∈ 𝒜 (γ i)) (ha : ∀ i, a i ∈ 𝒜 (δ - γ i))
    (hsum : ∑ i : Fin m, a i * x i = 0) :
    ∃ P : Fin m → Fin m → A,
      (∀ i j, P i j ∈ 𝒜 (δ - γ i - γ j)) ∧
      a = (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
        (-P i j) • RingTheory.Sequence.koszulSyzygyGen x i j) ∧
      ∀ l : Fin m,
        a l = (∑ i ∈ Finset.univ.filter (· < l), P i l * x i) -
          (∑ j ∈ Finset.univ.filter (l < ·), P l j * x j) :=
  RingTheory.Sequence.exists_homogeneous_koszulFirstSyzygy_of_exactAt_one 𝒜
    (exactAt_koszulComplex_of_eq_top_or_le_height hht 0) hx ha hsum

end TauCeti.Ring.IsCohenMacaulay

namespace MvPolynomial

section GradedZariskiEsteves

/-- **Graded Zariski–Esteves syzygy lemma (zero-locus form)** over an algebraically closed field
`K` and any `AddCommGroup`-grading `𝒜` on `MvPolynomial (Fin m) K`. -/
theorem exists_homogeneous_koszulFirstSyzygy_of_zeroLocus_subset_zero {K ιG : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup ιG] [DecidableEq ιG] {m : ℕ}
    (𝒜 : ιG → Submodule K (MvPolynomial (Fin m) K)) [GradedAlgebra 𝒜]
    {γ : Fin m → ιG} {δ : ιG} {x a : Fin m → MvPolynomial (Fin m) K}
    (hV : zeroLocus K (Ideal.span (Set.range x)) ⊆ {0})
    (hx : ∀ i, x i ∈ 𝒜 (γ i)) (ha : ∀ i, a i ∈ 𝒜 (δ - γ i))
    (hsum : ∑ i : Fin m, a i * x i = 0) :
    ∃ P : Fin m → Fin m → MvPolynomial (Fin m) K,
      (∀ i j, P i j ∈ 𝒜 (δ - γ i - γ j)) ∧
      a = (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
        (-P i j) • RingTheory.Sequence.koszulSyzygyGen x i j) ∧
      ∀ l : Fin m,
        a l = (∑ i ∈ Finset.univ.filter (· < l), P i l * x i) -
          (∑ j ∈ Finset.univ.filter (l < ·), P l j * x j) :=
  RingTheory.Sequence.exists_homogeneous_koszulFirstSyzygy_of_exactAt_one 𝒜
    (exactAt_koszulComplex_of_zeroLocus_subset_zero hV 0) hx ha hsum

/-- **Graded Zariski–Esteves syzygy lemma (evaluation form)** over an algebraically closed field
`K` and any `AddCommGroup`-grading `𝒜` on `MvPolynomial (Fin m) K`. -/
theorem exists_homogeneous_koszulFirstSyzygy_of_eval_eq_zero_imp_eq_zero {K ιG : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup ιG] [DecidableEq ιG] {m : ℕ}
    (𝒜 : ιG → Submodule K (MvPolynomial (Fin m) K)) [GradedAlgebra 𝒜]
    {γ : Fin m → ιG} {δ : ιG} {x a : Fin m → MvPolynomial (Fin m) K}
    (h0 : ∀ z : Fin m → K, (∀ i, eval z (x i) = 0) → z = 0)
    (hx : ∀ i, x i ∈ 𝒜 (γ i)) (ha : ∀ i, a i ∈ 𝒜 (δ - γ i))
    (hsum : ∑ i : Fin m, a i * x i = 0) :
    ∃ P : Fin m → Fin m → MvPolynomial (Fin m) K,
      (∀ i j, P i j ∈ 𝒜 (δ - γ i - γ j)) ∧
      a = (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
        (-P i j) • RingTheory.Sequence.koszulSyzygyGen x i j) ∧
      ∀ l : Fin m,
        a l = (∑ i ∈ Finset.univ.filter (· < l), P i l * x i) -
          (∑ j ∈ Finset.univ.filter (l < ·), P l j * x j) :=
  exists_homogeneous_koszulFirstSyzygy_of_zeroLocus_subset_zero 𝒜
    ((zeroLocus_span_range_subset_zero_iff x).mpr h0) hx ha hsum

private theorem mem_weightedHomogeneousSubmodule_int_one_natCast {R σ : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (n : ℕ) :
    p ∈ weightedHomogeneousSubmodule R (1 : σ → ℤ) (n : ℤ) ↔ p.IsHomogeneous n := by
  change IsWeightedHomogeneous (1 : σ → ℤ) p (n : ℤ) ↔ IsWeightedHomogeneous (1 : σ → ℕ) p n
  refine forall₂_congr fun d _ ↦ ?_
  have hw : Finsupp.weight (1 : σ → ℤ) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply]
  rw [hw, Int.ofNat_inj]

private theorem eq_zero_of_mem_weightedHomogeneousSubmodule_int_one_neg {R σ : Type*}
    [CommSemiring R] {p : MvPolynomial σ R} {z : ℤ} (hz : z < 0)
    (hp : p ∈ weightedHomogeneousSubmodule R (1 : σ → ℤ) z) : p = 0 := by
  refine MvPolynomial.ext _ _ fun d ↦ ?_
  change p.coeff d = 0
  by_contra hne
  have hd : Finsupp.weight (1 : σ → ℤ) d = z := hp hne
  have hnonneg : (0 : ℤ) ≤ Finsupp.weight (1 : σ → ℤ) d := by
    simp only [Finsupp.weight_apply, Pi.one_apply]
    exact Finset.sum_nonneg fun _ _ ↦ nsmul_nonneg (by norm_num) _
  omega

/-- **Standard-degree Zariski–Esteves homogeneous syzygy lemma**: over an algebraically closed field
`K`, if `x : Fin m → MvPolynomial (Fin m) K` has `x i` homogeneous of degree `d i ≤ e` and only `0`
as common zero, then every homogeneous syzygy `a i` of degree `e - d i` with `∑ i, a i * x i = 0`
decomposes with `P i j` homogeneous of degree `e - d i - d j` (and `0` when `e < d i + d j`). -/
theorem exists_isHomogeneous_koszulFirstSyzygy_of_eval_eq_zero_imp_eq_zero {K : Type*} [Field K]
    [IsAlgClosed K] {m : ℕ} {d : Fin m → ℕ} {e : ℕ} (hde : ∀ i, d i ≤ e)
    {x a : Fin m → MvPolynomial (Fin m) K}
    (h0 : ∀ z : Fin m → K, (∀ i, eval z (x i) = 0) → z = 0)
    (hx : ∀ i, (x i).IsHomogeneous (d i)) (ha : ∀ i, (a i).IsHomogeneous (e - d i))
    (hsum : ∑ i : Fin m, a i * x i = 0) :
    ∃ P : Fin m → Fin m → MvPolynomial (Fin m) K,
      (∀ i j, d i + d j ≤ e → (P i j).IsHomogeneous (e - d i - d j)) ∧
      (∀ i j, e < d i + d j → P i j = 0) ∧
      a = (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
        (-P i j) • RingTheory.Sequence.koszulSyzygyGen x i j) ∧
      ∀ l : Fin m,
        a l = (∑ i ∈ Finset.univ.filter (· < l), P i l * x i) -
          (∑ j ∈ Finset.univ.filter (l < ·), P l j * x j) := by
  let _ : GradedAlgebra (weightedHomogeneousSubmodule K (1 : Fin m → ℤ)) :=
    weightedGradedAlgebra K (1 : Fin m → ℤ)
  have hx' : ∀ i, x i ∈ weightedHomogeneousSubmodule K (1 : Fin m → ℤ) (d i : ℤ) := fun i ↦
    (mem_weightedHomogeneousSubmodule_int_one_natCast (x i) (d i)).mpr (hx i)
  have ha' : ∀ i, a i ∈ weightedHomogeneousSubmodule K (1 : Fin m → ℤ) ((e : ℤ) - (d i : ℤ)) :=
    fun i ↦ Int.ofNat_sub (hde i) ▸
      (mem_weightedHomogeneousSubmodule_int_one_natCast (a i) (e - d i)).mpr (ha i)
  obtain ⟨P, hP, hsumGen, hcoord⟩ :=
    exists_homogeneous_koszulFirstSyzygy_of_eval_eq_zero_imp_eq_zero
      (weightedHomogeneousSubmodule K (1 : Fin m → ℤ)) h0 hx' ha' hsum
  refine ⟨P, fun i j hij ↦ ?_, fun i j hlt ↦ ?_, hsumGen, hcoord⟩
  · have hcast : ((e - d i - d j : ℕ) : ℤ) = (e : ℤ) - (d i : ℤ) - (d j : ℤ) := by omega
    exact (mem_weightedHomogeneousSubmodule_int_one_natCast (P i j) _).mp (hcast ▸ hP i j)
  · exact eq_zero_of_mem_weightedHomogeneousSubmodule_int_one_neg (by omega) (hP i j)

end GradedZariskiEsteves

/-! ### 5. Concrete `[Nontrivial]` separation witness -/

section Witness

/-- Concrete separation witness on `MvPolynomial (Fin 3) ℂ`: the sequence
`g = ![X 0 * (X 1 - 1), X 2 * (X 1 - 1), X 1]` is not weakly regular in that order
(`X 0 * g 1 = X 2 * g 0` while `X 0 ∉ Ideal.span {g 0}`), yet has `zeroLocus ℂ = {0}` and height
`3`, so its Koszul complex is exact in all positive degrees and its nontrivial first syzygy
`![-X 2, X 0, 0]` belongs to the span of `koszulSyzygyGen g`. -/
theorem not_isWeaklyRegular_and_exactAt_koszulComplex_complex_fin_three :
    let g : Fin 3 → MvPolynomial (Fin 3) ℂ := ![X 0 * (X 1 - 1), X 2 * (X 1 - 1), X 1]
    let a : Fin 3 → MvPolynomial (Fin 3) ℂ := ![-X 2, X 0, 0]
    X 0 * g 1 = X 2 * g 0 ∧
      X 0 ∉ Ideal.span {g 0} ∧
      ¬ RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 3) ℂ) (List.ofFn g) ∧
      zeroLocus ℂ (Ideal.span (Set.range g)) = {0} ∧
      (Ideal.ofList (List.ofFn g)).height = 3 ∧
      (∀ k : ℕ, (TauCeti.koszulComplex (Fintype.linearCombination _ g)).ExactAt (k + 1)) ∧
      a ≠ 0 ∧
      ∑ i : Fin 3, a i * g i = 0 ∧
      a ∈ Submodule.span (MvPolynomial (Fin 3) ℂ)
        {v | ∃ i j : Fin 3, i < j ∧ v = RingTheory.Sequence.koszulSyzygyGen g i j} := by
  intro g a
  have hrel : (X 0 : MvPolynomial (Fin 3) ℂ) * g 1 = X 2 * g 0 := by
    change X 0 * (X 2 * (X 1 - 1)) = X 2 * (X 0 * (X 1 - 1)); ring
  have hnotmem : (X 0 : MvPolynomial (Fin 3) ℂ) ∉ Ideal.span {g 0} := fun hmem ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have heval := congrArg (eval (![1, 1, 0] : Fin 3 → ℂ)) hq
    simp [g] at heval
  have hnotreg : ¬ RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 3) ℂ) (List.ofFn g) := by
    change ¬ RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 3) ℂ) [g 0, g 1, g 2]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    rintro ⟨_, hreg1, _⟩
    have hmem' := TauCeti.isSMulRegular_quotSMulTop_iff.mp hreg1 (X 0) (X 2)
      (by simpa only [smul_eq_mul, mul_comm] using hrel.symm)
    obtain ⟨q, -, hq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem'
    exact hnotmem (Ideal.mem_span_singleton.mpr ⟨q, by simpa [smul_eq_mul] using hq.symm⟩)
  have hzero : zeroLocus ℂ (Ideal.span (Set.range g)) = {0} := by
    rw [zeroLocus_span]; ext z
    change (∀ p ∈ Set.range g, aeval z p = 0) ↔ z = 0
    simp only [Set.forall_mem_range, aeval_eq_eval]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have hz2 : z 1 = 0 := by simpa [g] using hz 2
      have hz0 : z 0 = 0 := by simpa [g, hz2] using hz 0
      have hz1 : z 2 = 0 := by simpa [g, hz2] using hz 1
      ext i; fin_cases i <;> simp [hz0, hz2, hz1]
    · rintro rfl i; fin_cases i <;> simp [g]
  have hht : (Ideal.ofList (List.ofFn g)).height = 3 :=
    (height_ofList_eq_of_zeroLocus_eq_zero hzero).2
  have hexact : ∀ k : ℕ, (TauCeti.koszulComplex (Fintype.linearCombination _ g)).ExactAt (k + 1) :=
    exactAt_koszulComplex_of_zeroLocus_subset_zero hzero.le
  have hane : a ≠ 0 := fun ha0 ↦ by
    have h := congrArg (eval (![0, 0, 1] : Fin 3 → ℂ)) (congrFun ha0 0); simp [a] at h
  have hasum : ∑ i : Fin 3, a i * g i = 0 := by
    rw [Fin.sum_univ_three]
    change -X 2 * (X 0 * (X 1 - 1)) + X 0 * (X 2 * (X 1 - 1)) + 0 * X 1 = 0; ring
  have haspan : a ∈ Submodule.span (MvPolynomial (Fin 3) ℂ)
      {v | ∃ i j : Fin 3, i < j ∧ v = RingTheory.Sequence.koszulSyzygyGen g i j} :=
    ((koszulFirstSyzygy_tfae_of_zeroLocus_subset_zero hzero.le a).out 1 2).mp hasum
  exact ⟨hrel, hnotmem, hnotreg, hzero, hht, hexact, hane, hasum, haspan⟩

end Witness

end MvPolynomial
