/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.MvPolynomial.WeightedPolarization
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.Quotient
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Weighted Hilbert Series of Initial Ideals and Homogeneous Complete Intersections

This module formalizes the weighted-graded Hilbert series theory of polynomial quotients, its
invariance under arbitrary monomial-order initial ideals, and the Hilbert series factorization of
weighted homogeneous complete intersections.

Given a finite variable set `σ`, a strictly positive weight vector `w : σ → ℕ` (`∀ s, 0 < w s`),
and an ideal `I ⊆ K[x_σ]` over a field `K`, we work with the canonical weighted Hilbert series
`MvPolynomial.weightedHilbertSeries K w I ∈ PowerSeries ℤ` from
`PaperLib.RingTheory.MvPolynomial.WeightedPolarization`, whose `n`-th coefficient is
`Module.finrank K (TauCeti.GradedAlgebra.quotientPiece (weightedHomogeneousSubmodule K w) I n)`.

## Main definitions

* `PaperLib.MvPolynomial.weightedHilbertDenom`, `PaperLib.MvPolynomial.weightedHilbertNumerator`:
  denominator and complete-intersection numerator products in `ℤ⟦X⟧` for weighted Hilbert series.

## Main results

* `PaperLib.MvPolynomial.isUnit_weightedHilbertDenom`,
  `PaperLib.MvPolynomial.isUnit_weightedHilbertNumerator`: invertibility in `ℤ⟦X⟧` for strictly
  positive weights and degrees.
* `PaperLib.MvPolynomial.finrank_weightedHomogeneousSubmodule`,
  `PaperLib.MvPolynomial.weightedHilbertSeries_bot_mul_prod_one_sub_X_pow`,
  `PaperLib.MvPolynomial.weightedHilbertSeries_bot_mul_denom`: dimension formula for each
  weighted piece and the ambient identity `H_R(t) * ∏ s, (1 - t^{w s}) = 1`.
* `PaperLib.MonomialOrder.isWeightedHomogeneous_initialIdeal`,
  `PaperLib.MvPolynomial.weightedHilbertSeries_eq_initialIdeal`: initial ideals are weighted
  homogeneous for every weight `w`, and `H_{R/I}(t) = H_{R/in_m(I)}(t)` for every monomial order
  `m` (without requiring compatibility between `m` and `w`).
* Under `PaperLib.MvPolynomial`: `pos_degree_of_isWeightedHomogeneous_of_height_eq`,
  `isRegular_of_isWeightedHomogeneous_of_height_eq`,
  `weightedHilbertSeries_of_isWeightedHomogeneous_of_height_eq`,
  `weightedHilbertSeries_mul_prod_one_sub_X_pow_of_isWeightedHomogeneous_of_height_eq`, and
  `weightedHilbertSeries_of_isHeightGenerated_isWeightedHomogeneous`: for a `w`-homogeneous
  complete intersection `I = ⟨f_1, ..., f_k⟩ ⊊ R` of height `k`, every degree satisfies `0 < d_i`,
  `(f_1, ..., f_k)` is globally `R`-regular, and `H_{R/I}(t) = H_R(t) * ∏ i, (1 - t^{d_i})`,
  equivalently `H_{R/I}(t) * ∏ s, (1 - t^{w_s}) = ∏ i, (1 - t^{d_i})`.

## References

* W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511608681.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* M. Kreuzer and L. Robbiano, *Computational Commutative Algebra 2*, Springer-Verlag, Berlin,
  2005, doi:10.1007/3-540-28296-3.
* Mike Cummings, Sergio Da Silva, Megumi Harada, Jenna Rajchgot, *Gröbner geometry for regular
  nilpotent Hessenberg Schubert cells*, arXiv:2305.19335 (2023) (source licensed under CC BY
  4.0).

## Tags

weighted Hilbert series, initial ideal, complete intersection, regular sequence, Gröbner basis
-/

public section

open _root_.MvPolynomial _root_.TauCeti.GradedAlgebra

namespace PaperLib

namespace MvPolynomial

section Defs

variable {σ : Type*}

/-- The Hilbert denominator product `∏ s : σ, (1 - X ^ w s) ∈ ℤ⟦X⟧` for weights `w`. -/
@[expose]
noncomputable def weightedHilbertDenom [Fintype σ] (w : σ → ℕ) : PowerSeries ℤ :=
  ∏ s : σ, (1 - PowerSeries.X ^ w s)

/-- For strictly positive weights `w : σ → ℕ`, `weightedHilbertDenom w` is a unit in `ℤ⟦X⟧`. -/
theorem isUnit_weightedHilbertDenom [Fintype σ] {w : σ → ℕ} (hw : ∀ s, 0 < w s) :
    IsUnit (weightedHilbertDenom w) := by
  rw [weightedHilbertDenom, PowerSeries.isUnit_iff_constantCoeff, map_prod, Finset.prod_eq_one]
  · exact isUnit_one
  · intro s _
    simp [(hw s).ne']

/-- The complete-intersection Hilbert numerator product `∏ i : Fin k, (1 - X ^ d i) ∈ ℤ⟦X⟧`. -/
@[expose]
noncomputable def weightedHilbertNumerator {k : ℕ} (d : Fin k → ℕ) : PowerSeries ℤ :=
  ∏ i : Fin k, (1 - PowerSeries.X ^ d i)

/-- For strictly positive degrees `d : Fin k → ℕ`, `weightedHilbertNumerator d` is a unit in
`ℤ⟦X⟧`. -/
theorem isUnit_weightedHilbertNumerator {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    IsUnit (weightedHilbertNumerator d) := by
  rw [weightedHilbertNumerator, PowerSeries.isUnit_iff_constantCoeff, map_prod, Finset.prod_eq_one]
  · exact isUnit_one
  · intro i _
    simp [(hd i).ne']

end Defs

/-! ### 1. Ambient weighted Hilbert series -/

section Ambient

variable {σ : Type*}

/-- `Module.finrank K (weightedHomogeneousSubmodule K w n)` equals the number of exponent vectors
of `w`-weight `n`. -/
theorem finrank_weightedHomogeneousSubmodule (K : Type*) [Field K] (w : σ → ℕ) (n : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K w n) =
      Nat.card {e : σ →₀ ℕ // Finsupp.weight w e = n} := by
  classical
  let _ := weightedGradedAlgebra K w
  refine TauCeti.GradedAlgebra.finrank_eq_natCard_weight (weightedHomogeneousSubmodule K w)
    (f := X)
    (fun s ↦ (mem_weightedHomogeneousSubmodule K w (w s) (X s)).2 (isWeightedHomogeneous_X K w s))
    ⟨fun p q hpq ↦ ?_, fun p ↦ ⟨p, aeval_X_left_apply p⟩⟩ n
  simpa [aeval_X_left_apply] using hpq

/-- Over any field `K`, finite `σ`, and strictly positive weights `w : σ → ℕ`, the ambient
weighted Hilbert series satisfies `H_R(t) * ∏ s : σ, (1 - t ^ w s) = 1` in `ℤ⟦X⟧`. -/
theorem weightedHilbertSeries_bot_mul_prod_one_sub_X_pow (K : Type*) [Field K] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ s, 0 < w s) :
    weightedHilbertSeries K w ⊥ * ∏ s : σ, (1 - PowerSeries.X ^ w s) = 1 := by
  classical
  let _ := weightedGradedAlgebra K w
  have hmk : weightedHilbertSeries K w ⊥ =
      PowerSeries.mk fun n ↦ (Module.finrank K (weightedHomogeneousSubmodule K w n) : ℤ) := by
    ext n
    simp [finrank_quotientPiece_bot]
  rw [hmk]
  exact TauCeti.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow (weightedHomogeneousSubmodule K w) ℤ
    (f := X)
    (fun s ↦ (mem_weightedHomogeneousSubmodule K w (w s) (X s)).2 (isWeightedHomogeneous_X K w s))
    ⟨fun p q hpq ↦ by simpa [aeval_X_left_apply] using hpq, fun p ↦ ⟨p, aeval_X_left_apply p⟩⟩
    (fun s ↦ (hw s).ne')

/-- Denominator wrapper form of `weightedHilbertSeries_bot_mul_prod_one_sub_X_pow`. -/
theorem weightedHilbertSeries_bot_mul_denom (K : Type*) [Field K] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ s, 0 < w s) :
    weightedHilbertSeries K w ⊥ * weightedHilbertDenom w = 1 :=
  weightedHilbertSeries_bot_mul_prod_one_sub_X_pow K hw

end Ambient

/-! ### 2. Initial-ideal invariance of the weighted Hilbert series -/

end MvPolynomial

namespace MonomialOrder

section InitialIdeal

variable {σ K : Type*} [Field K]

attribute [local instance] _root_.MvPolynomial.weightedGradedAlgebra

/-- For every monomial order `m` on `σ` (not necessarily compatible with `w`) and every ideal `I`,
`m.initialIdeal I` is `w`-homogeneous. -/
theorem isWeightedHomogeneous_initialIdeal (m : _root_.MonomialOrder σ) (w : σ → ℕ)
    (I : Ideal (_root_.MvPolynomial σ K)) :
    (m.initialIdeal I).IsHomogeneous (weightedHomogeneousSubmodule K w) := by
  rw [_root_.MonomialOrder.initialIdeal_def]
  exact _root_.MonomialOrder.isHomogeneous_span_leadingTerm w I

end InitialIdeal

end MonomialOrder

namespace MvPolynomial

section InitialIdeal

variable {σ K : Type*} [Field K]

attribute [local instance] _root_.MvPolynomial.weightedGradedAlgebra

variable (K) in
/-- For any monomial order `m` on `σ` (not assumed compatible with `w`) and any `w`-homogeneous
ideal `I ⊆ K[x_σ]`, `weightedHilbertSeries K w I` agrees with
`weightedHilbertSeries K w (m.initialIdeal I)`. -/
theorem weightedHilbertSeries_eq_initialIdeal (m : _root_.MonomialOrder σ)
    (w : σ → ℕ) {I : Ideal (_root_.MvPolynomial σ K)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule K w)) :
    weightedHilbertSeries K w I =
      weightedHilbertSeries K w (m.initialIdeal I) := by
  ext n
  rw [coeff_weightedHilbertSeries, coeff_weightedHilbertSeries,
    quotientPiece_def, quotientPiece_def, _root_.MonomialOrder.initialIdeal_def,
    _root_.MonomialOrder.finrank_map_weightedHomogeneousSubmodule_span_leadingTerm hI n]

end InitialIdeal

/-! ### 3. Weighted homogeneous complete intersections -/

section CompleteIntersection

attribute [local instance] _root_.MvPolynomial.weightedGradedAlgebra

private lemma isCohenMacaulay_mvPolynomial (K : Type*) [Field K] (σ : Type*) [Finite σ] :
    TauCeti.Ring.IsCohenMacaulay (_root_.MvPolynomial σ K) := by
  have hk : ∀ (p : Ideal K) [p.IsPrime], Module.IsCohenMacaulay (Localization.AtPrime p)
      (Localization.AtPrime p) :=
    fun _ _ ↦ Module.isCohenMacaulay_of_krullDimLE_zero
  exact TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr
    (_root_.MvPolynomial.isCohenMacaulay_localization_atPrime hk)

private lemma isHomogeneous_span_of_isWeightedHomogeneous {σ K : Type*} [Field K]
    (w : σ → ℕ) {k : ℕ} {f : Fin k → _root_.MvPolynomial σ K} {d : Fin k → ℕ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (d i)) :
    (Ideal.span (Set.range f)).IsHomogeneous (weightedHomogeneousSubmodule K w) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨d i, (mem_weightedHomogeneousSubmodule K w (d i) (f i)).2 (hf i)⟩

private lemma mem_of_mul_mem_of_isHomogeneous_localization {σ K : Type*} [Field K]
    {w : σ → ℕ} (hw : ∀ s, 0 < w s)
    {M : Ideal (_root_.MvPolynomial σ K)} [M.IsPrime]
    (hM : RingHom.ker (constantCoeff (R := K) (σ := σ)) ≤ M)
    {J : Ideal (_root_.MvPolynomial σ K)}
    (hJ_hom : J.IsHomogeneous (weightedHomogeneousSubmodule K w))
    {f : _root_.MvPolynomial σ K} {d : ℕ} (hf_hom : f.IsWeightedHomogeneous w d)
    (hleftS : IsLeftRegular (Ideal.Quotient.mk
      (J.map (algebraMap (_root_.MvPolynomial σ K) (Localization.AtPrime M)))
      (algebraMap _ _ f)))
    {g : _root_.MvPolynomial σ K} (hmul_mem : f * g ∈ J) :
    g ∈ J := by
  classical
  let R := _root_.MvPolynomial σ K
  let S := Localization.AtPrime M
  have hcomp_mem : ∀ n : ℕ, weightedHomogeneousComponent w n g ∈ J := by
    intro n
    have hmul_comp : weightedHomogeneousComponent w (n + d) (g * f) ∈ J :=
      weightedHomogeneousComponent_mem_of_mem K w hJ_hom (mul_comm f g ▸ hmul_mem) _
    have hmul_eq : weightedHomogeneousComponent w (n + d) (g * f) =
        weightedHomogeneousComponent w n g * f := by
      rw [hf_hom.weightedHomogeneousComponent_mul_right]
      simp
    rw [hmul_eq, mul_comm] at hmul_comp
    have hS_gn : algebraMap R S (weightedHomogeneousComponent w n g) ∈ J.map (algebraMap R S) := by
      have heq0 : Ideal.Quotient.mk (J.map (algebraMap R S)) (algebraMap R S f) *
          Ideal.Quotient.mk (J.map (algebraMap R S))
            (algebraMap R S (weightedHomogeneousComponent w n g)) =
          Ideal.Quotient.mk (J.map (algebraMap R S)) (algebraMap R S f) * 0 := by
        rw [mul_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← map_mul]
        exact Ideal.mem_map_of_mem _ hmul_comp
      exact Ideal.Quotient.eq_zero_iff_mem.1 (hleftS heq0)
    obtain ⟨u, huM, hu_mem⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl S J
        (weightedHomogeneousComponent w n g)).1 hS_gn
    have hu_comp : weightedHomogeneousComponent w n
        (u * weightedHomogeneousComponent w n g) ∈ J :=
      weightedHomogeneousComponent_mem_of_mem K w hJ_hom hu_mem n
    have hgn_hom : (weightedHomogeneousComponent w n g).IsWeightedHomogeneous w n :=
      weightedHomogeneousComponent_isWeightedHomogeneous n g
    rw [hgn_hom.weightedHomogeneousComponent_mul_right] at hu_comp
    simp only [le_refl, ↓reduceIte, Nat.sub_self] at hu_comp
    have hu0 : weightedHomogeneousComponent w 0 u = C (constantCoeff u) := by
      rw [(weightedHomogeneousComponent_isWeightedHomogeneous 0 u).eq_C_coeff_zero hw,
        coeff_weightedHomogeneousComponent]
      simp [constantCoeff_eq]
    rw [hu0] at hu_comp
    have hu_ne : constantCoeff u ≠ 0 := by
      intro hc0
      exact huM (hM (by simpa [RingHom.mem_ker] using hc0))
    have hmul_inv := J.mul_mem_left (C (constantCoeff u)⁻¹) hu_comp
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hu_ne, C_1, one_mul] at hmul_inv
  rw [← sum_weightedHomogeneousComponent w g,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp g)]
  exact J.sum_mem fun n _ ↦ hcomp_mem n

/-- If `f_1, ..., f_k` are `w`-homogeneous of degrees `d_1, ..., d_k` (with `∀ s, 0 < w s`)
generating a proper ideal `I = ⟨f_1, ..., f_k⟩ ⊊ K[x_σ]` of Krull height `k`, then `0 < d i` for
every `i : Fin k`. -/
theorem pos_degree_of_isWeightedHomogeneous_of_height_eq {σ K : Type*} [Field K] [Finite σ]
    {w : σ → ℕ} (hw : ∀ s, 0 < w s) {k : ℕ} {f : Fin k → _root_.MvPolynomial σ K} {d : Fin k → ℕ}
    (hf_hom : ∀ i, (f i).IsWeightedHomogeneous w (d i))
    (hI_ne : Ideal.span (Set.range f) ≠ ⊤)
    (hht : (Ideal.span (Set.range f)).height = k) (i : Fin k) :
    0 < d i := by
  classical
  by_contra hnot
  have hdi : d i = 0 := Nat.eq_zero_of_not_pos hnot
  have hfi_C : f i = C (constantCoeff (f i)) := by
    rw [constantCoeff_eq]
    exact (hdi ▸ hf_hom i).eq_C_coeff_zero hw
  by_cases hconst : constantCoeff (f i) = 0
  · have hfi0 : f i = 0 := by rw [hfi_C, hconst, map_zero]
    cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      let g : Fin m → _root_.MvPolynomial σ K := fun j ↦ f (i.succAbove j)
      have hspan : Ideal.span (Set.range f) = Ideal.ofList (List.ofFn g) := by
        rw [Ideal.ofList_ofFn]
        refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
        · rintro _ ⟨j, rfl⟩
          by_cases hji : j = i
          · subst hji
            rw [hfi0]
            exact Ideal.zero_mem _
          · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hji
            exact Ideal.subset_span ⟨t, rfl⟩
        · rintro _ ⟨t, rfl⟩
          exact Ideal.subset_span ⟨i.succAbove t, rfl⟩
      have hht_le : (Ideal.span (Set.range f)).height ≤ (m : ℕ∞) := by
        rw [hspan]
        have hlen := Ideal.height_ofList_le_length (List.ofFn g) (by rwa [← hspan])
        simpa [List.length_ofFn] using hlen
      rw [hht] at hht_le
      have : m + 1 ≤ m := by exact_mod_cast hht_le
      omega
  · have hunit : IsUnit (f i) := by
      rw [hfi_C]
      exact (IsUnit.mk0 (constantCoeff (f i)) hconst).map C
    exact hI_ne (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hunit)

/-- Every `w`-homogeneous complete intersection sequence of length `k` generating a proper ideal of
height `k` is globally `MvPolynomial σ K`-regular. -/
theorem isRegular_of_isWeightedHomogeneous_of_height_eq {σ K : Type*} [Field K] [Finite σ]
    {w : σ → ℕ} (hw : ∀ s, 0 < w s) {k : ℕ} {f : Fin k → _root_.MvPolynomial σ K} {d : Fin k → ℕ}
    (hf_hom : ∀ i, (f i).IsWeightedHomogeneous w (d i))
    (hI_ne : Ideal.span (Set.range f) ≠ ⊤)
    (hht : (Ideal.span (Set.range f)).height = k) :
    RingTheory.Sequence.IsRegular (_root_.MvPolynomial σ K) (List.ofFn f) := by
  classical
  let R := _root_.MvPolynomial σ K
  let M : Ideal R := RingHom.ker (constantCoeff (R := K) (σ := σ))
  have hM_prime : M.IsPrime := RingHom.ker_isPrime _
  -- Step 1: Positivity of degrees places every `f i` inside the irrelevant maximal ideal `M`.
  have hpos := pos_degree_of_isWeightedHomogeneous_of_height_eq hw hf_hom hI_ne hht
  have hmem_M : ∀ i : Fin k, f i ∈ M := fun i ↦ by
    change constantCoeff (f i) = 0
    have hc : (f i).coeff 0 = 0 := by
      by_contra hne
      have h0 : Finsupp.weight w (0 : σ →₀ ℕ) = d i := hf_hom i hne
      rw [map_zero] at h0
      exact (hpos i).ne h0
    simpa [constantCoeff_eq] using hc
  have hIM : Ideal.ofList (List.ofFn f) ≤ M := by
    rw [Ideal.ofList_ofFn]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact hmem_M i
  -- Step 2: Cohen–Macaulayness of `R` makes `(f_1, ..., f_k)` regular after localizing at `M`.
  have hI_ofList_ne : Ideal.ofList (List.ofFn f) ≠ ⊤ := by rwa [Ideal.ofList_ofFn]
  have hI_ofList_ht : (Ideal.ofList (List.ofFn f)).height = (List.ofFn f).length := by
    rw [Ideal.ofList_ofFn, hht, List.length_ofFn]
  have : TauCeti.Ring.IsCohenMacaulay R := isCohenMacaulay_mvPolynomial K σ
  let S := Localization.AtPrime M
  have hstalk : ∀ (p : Ideal R) [p.IsPrime], Ideal.ofList (List.ofFn f) ≤ p →
      RingTheory.Sequence.IsRegular (Localization.AtPrime p)
        ((List.ofFn f).map (algebraMap R (Localization.AtPrime p))) :=
    ((TauCeti.Ring.IsCohenMacaulay.ofList_tfae hI_ofList_ne).out 2 5).mp hI_ofList_ht
  have hregS : RingTheory.Sequence.IsRegular S ((List.ofFn f).map (algebraMap R S)) :=
    hstalk M hIM
  -- Step 3: Lift weak regularity inductively from `S` back to `R` via `w`-homogeneous pieces.
  have hweak : ∀ j ≤ k, RingTheory.Sequence.IsWeaklyRegular R ((List.ofFn f).take j) := by
    intro j hj
    induction j with
    | zero =>
      rw [List.take_zero]
      exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
    | succ j ih =>
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      have hj_lt : j < k := Nat.lt_of_succ_le hj
      let i : Fin k := ⟨j, hj_lt⟩
      have htake_succ : (List.ofFn f).take (j + 1) = (List.ofFn f).take j ++ [f i] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hj_lt)]
        simp [i]
      have hJ_hom : (Ideal.ofList ((List.ofFn f).take j)).IsHomogeneous
          (weightedHomogeneousSubmodule K w) := by
        have htake_ofFn : (List.ofFn f).take j =
            List.ofFn (fun t : Fin j ↦ f (Fin.castLE hj_le t)) := by
          refine List.ext_getElem (by simp [Nat.min_eq_left hj_le]) fun m hm₁ hm₂ ↦ ?_
          simp
        rw [htake_ofFn, Ideal.ofList_ofFn]
        exact isHomogeneous_span_of_isWeightedHomogeneous w fun t ↦ hf_hom _
      have hregS_take : RingTheory.Sequence.IsWeaklyRegular S
          (((List.ofFn f).take j ++ [f i]).map (algebraMap R S)) := by
        have hdrop := List.take_append_drop (j + 1) ((List.ofFn f).map (algebraMap R S))
        rw [← hdrop] at hregS
        have hsplit := (RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).1
          hregS.toIsWeaklyRegular
        have htake_eq : List.take (j + 1) (List.map (algebraMap R S) (List.ofFn f)) =
            List.map (algebraMap R S) ((List.ofFn f).take j ++ [f i]) := by
          rw [← htake_succ, List.map_take]
        exact htake_eq ▸ hsplit.1
      rw [List.map_append, List.map_singleton] at hregS_take
      have hleftS := hregS_take.isLeftRegular_mk_ofList
      rw [← Ideal.map_ofList] at hleftS
      have hstep : IsSMulRegular
          (R ⧸ Ideal.ofList ((List.ofFn f).take j) • (⊤ : Submodule R R)) (f i) := by
        have heq_smul : Ideal.ofList ((List.ofFn f).take j) • (⊤ : Submodule R R) =
            Ideal.ofList ((List.ofFn f).take j) := by
          rw [Ideal.smul_eq_mul, Ideal.mul_top]
        let e := Submodule.quotEquivOfEq
          (Ideal.ofList ((List.ofFn f).take j) • (⊤ : Submodule R R))
          (Ideal.ofList ((List.ofFn f).take j)) heq_smul
        refine fun x y hxy ↦ e.injective (sub_eq_zero.1 ?_)
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (e x - e y)
        rw [← hg, Ideal.Quotient.eq_zero_iff_mem]
        have hmul_mem : f i * g ∈ Ideal.ofList ((List.ofFn f).take j) := by
          have hsmul0 : f i • (e x - e y) = 0 := by
            rw [smul_sub, ← e.map_smul, ← e.map_smul]
            exact sub_eq_zero.2 (congrArg e hxy)
          rw [← hg] at hsmul0
          change Ideal.Quotient.mk (Ideal.ofList ((List.ofFn f).take j)) (f i * g) = 0 at hsmul0
          rwa [Ideal.Quotient.eq_zero_iff_mem] at hsmul0
        exact mem_of_mul_mem_of_isHomogeneous_localization hw le_rfl hJ_hom (hf_hom i) hleftS
          hmul_mem
      rw [htake_succ, RingTheory.Sequence.isWeaklyRegular_append_iff]
      exact ⟨ih hj_le, (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ (f i)).2 hstep⟩
  refine ⟨?_, fun htop ↦ ?_⟩
  · have hlen : (List.ofFn f).length = k := List.length_ofFn
    have hfin := hweak k le_rfl
    rwa [List.take_of_length_le hlen.le] at hfin
  · rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_ofFn] at htop
    exact hI_ne htop.symm

/-- For a finite variable set `σ`, strictly positive weights `w : σ → ℕ`, and `w`-homogeneous
polynomials `f : Fin k → MvPolynomial σ K` of degrees `d : Fin k → ℕ` generating a proper ideal
`I = Ideal.span (Set.range f)` of Krull height `k`,
`weightedHilbertSeries K w I = weightedHilbertSeries K w ⊥ * ∏ i : Fin k, (1 - X ^ d i)`. -/
theorem weightedHilbertSeries_of_isWeightedHomogeneous_of_height_eq {σ K : Type*} [Field K]
    [Finite σ] {w : σ → ℕ} (hw : ∀ s, 0 < w s) {k : ℕ} {f : Fin k → _root_.MvPolynomial σ K}
    {d : Fin k → ℕ} (hf_hom : ∀ i, (f i).IsWeightedHomogeneous w (d i))
    (hI_ne : Ideal.span (Set.range f) ≠ ⊤)
    (hht : (Ideal.span (Set.range f)).height = k) :
    weightedHilbertSeries K w (Ideal.span (Set.range f)) =
      weightedHilbertSeries K w ⊥ * ∏ i : Fin k, (1 - PowerSeries.X ^ d i) := by
  classical
  let _ := weightedGradedAlgebra K w
  have : ∀ n : ℕ, Module.Finite K (weightedHomogeneousSubmodule K w n) := fun n ↦
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg K w (fun s ↦ (hw s).ne') n)
  have hreg := isRegular_of_isWeightedHomogeneous_of_height_eq hw hf_hom hI_ne hht
  let fs : List (_root_.MvPolynomial σ K × ℕ) := List.ofFn fun i : Fin k ↦ (f i, d i)
  have hfs_fst : fs.map Prod.fst = List.ofFn f := by
    simp [fs, List.map_ofFn, Function.comp_def]
  have hfs_hom : ∀ p ∈ fs, p.1 ∈ weightedHomogeneousSubmodule K w p.2 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact (mem_weightedHomogeneousSubmodule K w (d i) (f i)).2 (hf_hom i)
  have hfs_reg : RingTheory.Sequence.IsWeaklyRegular (_root_.MvPolynomial σ K)
      (fs.map Prod.fst) := by
    rw [hfs_fst]
    exact hreg.toIsWeaklyRegular
  have hser := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular
    (S := ℤ) (weightedHomogeneousSubmodule K w) fs hfs_hom hfs_reg
  have hprod : (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ))).prod =
      ∏ i : Fin k, (1 - PowerSeries.X ^ d i) := by
    simp [fs, List.map_ofFn, Function.comp_def, List.prod_ofFn]
  have hI_eq : Ideal.ofList (fs.map Prod.fst) = Ideal.span (Set.range f) := by
    rw [hfs_fst, Ideal.ofList_ofFn]
  rw [hI_eq, hprod] at hser
  have hbot : PowerSeries.mk (fun n ↦ (Module.finrank K (weightedHomogeneousSubmodule K w n) : ℤ)) =
      weightedHilbertSeries K w ⊥ := by
    ext n
    simp [finrank_quotientPiece_bot]
  rw [hbot] at hser
  exact hser

/-- Denominator-cleared product identity in `ℤ⟦X⟧` for a weighted homogeneous complete
intersection: `weightedHilbertSeries K w (Ideal.span (Set.range f)) * ∏ s : σ, (1 - X ^ w s)`
equals `∏ i : Fin k, (1 - X ^ d i)`. -/
theorem weightedHilbertSeries_mul_prod_one_sub_X_pow_of_isWeightedHomogeneous_of_height_eq
    {σ K : Type*} [Field K] [Fintype σ] {w : σ → ℕ} (hw : ∀ s, 0 < w s)
    {k : ℕ} {f : Fin k → _root_.MvPolynomial σ K} {d : Fin k → ℕ}
    (hf_hom : ∀ i, (f i).IsWeightedHomogeneous w (d i))
    (hI_ne : Ideal.span (Set.range f) ≠ ⊤)
    (hht : (Ideal.span (Set.range f)).height = k) :
    weightedHilbertSeries K w (Ideal.span (Set.range f)) * ∏ s : σ, (1 - PowerSeries.X ^ w s) =
      ∏ i : Fin k, (1 - PowerSeries.X ^ d i) := by
  rw [weightedHilbertSeries_of_isWeightedHomogeneous_of_height_eq hw hf_hom hI_ne hht,
    mul_right_comm, weightedHilbertSeries_bot_mul_prod_one_sub_X_pow K hw, one_mul]

/-- Height-generated complete intersection form using `Ideal.IsHeightGenerated` from
`PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs`. -/
theorem weightedHilbertSeries_of_isHeightGenerated_isWeightedHomogeneous
    {σ K : Type*} [Field K] [Fintype σ] {w : σ → ℕ} (hw : ∀ s, 0 < w s)
    {k : ℕ} {f : Fin k → _root_.MvPolynomial σ K} {d : Fin k → ℕ}
    (hf_hom : ∀ i, (f i).IsWeightedHomogeneous w (d i))
    (hgen : (Ideal.span (Set.range f)).IsHeightGenerated (List.ofFn f)) :
    weightedHilbertSeries K w (Ideal.span (Set.range f)) =
      weightedHilbertSeries K w ⊥ * weightedHilbertNumerator d ∧
      weightedHilbertSeries K w (Ideal.span (Set.range f)) * weightedHilbertDenom w =
        weightedHilbertNumerator d := by
  have hht : (Ideal.span (Set.range f)).height = k := by
    simpa [List.length_ofFn] using hgen.height_eq
  refine ⟨?_, ?_⟩
  · exact weightedHilbertSeries_of_isWeightedHomogeneous_of_height_eq hw hf_hom hgen.ne_top hht
  · exact weightedHilbertSeries_mul_prod_one_sub_X_pow_of_isWeightedHomogeneous_of_height_eq
      hw hf_hom hgen.ne_top hht

end CompleteIntersection

end MvPolynomial

end PaperLib
