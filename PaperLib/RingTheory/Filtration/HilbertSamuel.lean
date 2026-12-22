/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.HilbertCoeff
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Noetherian
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Hilbert–Samuel Polynomials of Graded Artinian Ideals and Veronese Powers

Over any field `k` and variable count `n : ℕ` (including `n = 0`), this module establishes the
graded Artinian characterization and module-length–dimension equality on `MvPolynomial (Fin n) k`,
Pierre Samuel's Hilbert–Samuel polynomial theorem with strictly positive multiplicity for proper
homogeneous Artinian ideals, and the closed-form Hilbert–Samuel polynomial and Hilbert coefficients
of the Veronese square `idealOfVars (Fin n) k ^ 2`, together with rational witnesses.

## Main declarations

* `MvPolynomial.isArtinianRing_quotient_iff_exists_pow_idealOfVars_le`,
  `MvPolynomial.finiteDimensional_quotient_of_isArtinianRing`,
  `MvPolynomial.isArtinianRing_quotient_of_finiteDimensional`,
  `MvPolynomial.isArtinianRing_quotient_iff_finiteDimensional`,
  `MvPolynomial.quotientPiece_eq_bot_of_pow_idealOfVars_le`,
  `MvPolynomial.finrank_quotient_eq_sum_quotientPiece`,
  `MvPolynomial.length_eq_finrank_of_pow_idealOfVars_smul_eq_bot`,
  `MvPolynomial.length_quotient_eq_finrank`, `MvPolynomial.length_quotient_ne_top`,
  `MvPolynomial.toNat_length_quotient_eq_finrank`: graded Artinian quotients and length–`finrank`
  bridges.
* `MvPolynomial.isArtinianRing_quotient_pow`,
  `MvPolynomial.exists_hasHilbertCoeffs_adicFiltration`,
  `MvPolynomial.hasHilbertCoeffs_adicFiltration`,
  `MvPolynomial.hilbertCoeff_zero_adicFiltration_pos`: Samuel's Hilbert–Samuel polynomial theorem
  and multiplicity positivity `1 ≤ e_0(I)`.
* `MvPolynomial.finrank_quotient_idealOfVars_pow`, `Ideal.Filtration.veroneseHilbertCoeff`,
  `Ideal.Filtration.choose_two_mul_sub_one_add_eq_hilbertBinomEval`,
  `Ideal.Filtration.choose_two_mul_sub_one_add_eq_sum`,
  `MvPolynomial.hasHilbertCoeffs_adicFiltration_idealOfVars_sq`,
  `MvPolynomial.hilbertCoeff_adicFiltration_idealOfVars_sq`: colengths of powers of `idealOfVars`
  and Hilbert coefficients of `idealOfVars (Fin n) k ^ 2`.
* `MvPolynomial.nontrivial_quotient_idealOfVars_sq_fin_four_rat`,
  `MvPolynomial.length_quotient_idealOfVars_sq_fin_four_rat`,
  `MvPolynomial.hilbertCoeff_idealOfVars_sq_fin_four_rat`,
  `MvPolynomial.nontrivial_quotient_span_X_zero_fin_two_rat`,
  `MvPolynomial.not_isArtinianRing_quotient_span_X_zero_fin_two_rat`: rational witnesses.

## References

* Ralf Froberg, *Hilbert coefficients of quadratic algebras*, arXiv:2311.02860 (2023) (source
  licensed under CC BY 4.0).
-/

open Finset
open scoped DirectSum

public section

/-! ### 1. Graded Artinian quotients of `MvPolynomial` and length–finrank bridges -/

section GradedArtinianQuotients

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma mem_pow_idealOfVars_of_isHomogeneous {σ R : Type*} [CommSemiring R] {i : ℕ}
    {y : MvPolynomial σ R} (hy : y.IsHomogeneous i) : y ∈ idealOfVars σ R ^ i :=
  (mem_pow_idealOfVars_iff i y).mpr fun s hs ↦ by
    rw [Finsupp.degree_eq_weight_one]; exact (hy (mem_support_iff.mp hs)).ge

private noncomputable def quotientIdealOfVarsPowEquiv {k : Type*} [CommRing k] {n s : ℕ}
    (hs : 1 ≤ s) :
    restrictTotalDegree (Fin n) k (s - 1) ≃ₗ[k]
      (MvPolynomial (Fin n) k ⧸ idealOfVars (Fin n) k ^ s) := by
  classical
  refine LinearEquiv.ofBijective
    ((Ideal.Quotient.mkₐ k (idealOfVars (Fin n) k ^ s)).toLinearMap.comp
      (restrictTotalDegree (Fin n) k (s - 1)).subtype) ⟨fun x y hxy ↦ Subtype.ext ?_, fun z ↦ ?_⟩
  · have hmem : (x : MvPolynomial (Fin n) k) - y ∈ idealOfVars (Fin n) k ^ s := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact hxy
    ext d; rw [← sub_eq_zero, ← sub_apply, ← AddMonoidAlgebra.coeff_sub]
    by_cases hd : d.degree < s
    · exact (mem_pow_idealOfVars_iff' s _).mp hmem d hd
    · exact coeff_eq_zero_of_mem_restrictTotalDegree (sub_mem x.property y.property) (by omega)
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    let pLow := ∑ d ∈ p.support with d.degree ≤ s - 1, monomial d (p.coeff d)
    let pHigh := ∑ d ∈ p.support with ¬ d.degree ≤ s - 1, monomial d (p.coeff d)
    have hpLow : pLow ∈ restrictTotalDegree (Fin n) k (s - 1) :=
      Submodule.sum_mem _ fun d hd ↦
        monomial_mem_restrictTotalDegree (Finset.mem_filter.mp hd).2 (p.coeff d)
    have hpHigh : pHigh ∈ idealOfVars (Fin n) k ^ s := Ideal.sum_mem _ fun d hd ↦ by
      have hflt := (Finset.mem_filter.mp hd).2
      exact (monomial_mem_pow_idealOfVars_iff s d
        (mem_support_iff.mp (Finset.mem_filter.mp hd).1)).mpr (by omega)
    have hsplit : pLow + pHigh = p :=
      (Finset.sum_filter_add_sum_filter_not p.support (fun d ↦ d.degree ≤ s - 1) _).trans
        p.as_sum.symm
    refine ⟨⟨pLow, hpLow⟩, ?_⟩
    change Ideal.Quotient.mk (idealOfVars (Fin n) k ^ s) pLow =
      Ideal.Quotient.mk (idealOfVars (Fin n) k ^ s) p
    rw [← hsplit, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hpHigh, add_zero]

/-- For every `n : ℕ` (including `n = 0`) and `1 ≤ s`, the quotient of `MvPolynomial (Fin n) k` by
`idealOfVars (Fin n) k ^ s` has `k`-dimension `Nat.choose (s - 1 + n) n`. -/
theorem finrank_quotient_idealOfVars_pow {k : Type*} [Field k] {n s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k (MvPolynomial (Fin n) k ⧸ idealOfVars (Fin n) k ^ s) =
      Nat.choose (s - 1 + n) n := by
  rw [← (quotientIdealOfVarsPowEquiv (k := k) (n := n) hs).finrank_eq,
    TauCeti.finrank_restrictTotalDegree (Fin n) k (s - 1), Fintype.card_fin]

private lemma finiteDimensional_quotient_of_pow_idealOfVars_le {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} {N : ℕ} (hN : idealOfVars (Fin n) k ^ N ≤ J) :
    FiniteDimensional k (MvPolynomial (Fin n) k ⧸ J) := by
  let M := max N 1
  have hM : idealOfVars (Fin n) k ^ M ≤ J := (Ideal.pow_le_pow_right (le_max_left N 1)).trans hN
  have : Module.Finite k (restrictTotalDegree (Fin n) k (M - 1)) :=
    Module.Finite.of_basis (basisRestrictTotalDegree (Fin n) k (M - 1))
  have : Module.Finite k (MvPolynomial (Fin n) k ⧸ idealOfVars (Fin n) k ^ M) :=
    Module.Finite.equiv (quotientIdealOfVarsPowEquiv (le_max_right N 1))
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ k hM).toLinearMap
    (Ideal.Quotient.factor_surjective hM)

/-- If `idealOfVars (Fin n) k ^ M ≤ J`, then every descended homogeneous piece of degree `i ≥ M`
in `MvPolynomial (Fin n) k ⧸ J` vanishes. -/
theorem quotientPiece_eq_bot_of_pow_idealOfVars_le {k : Type*} [CommRing k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} {M : ℕ} (hM : idealOfVars (Fin n) k ^ M ≤ J)
    {i : ℕ} (hi : M ≤ i) :
    TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J i = ⊥ :=
  TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff _ _ |>.mpr fun y hy ↦
    hM (Ideal.pow_le_pow_right hi
      (mem_pow_idealOfVars_of_isHomogeneous ((mem_homogeneousSubmodule i y).mp hy)))

/-- Every finite-dimensional quotient of `MvPolynomial (Fin n) k` over a field `k` is an Artinian
ring. -/
theorem isArtinianRing_quotient_of_finiteDimensional {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    [FiniteDimensional k (MvPolynomial (Fin n) k ⧸ J)] :
    IsArtinianRing (MvPolynomial (Fin n) k ⧸ J) :=
  IsArtinianRing.of_finite k (MvPolynomial (Fin n) k ⧸ J)

/-- For a homogeneous ideal `J` of `MvPolynomial (Fin n) k` over a field `k` (for any `n : ℕ`,
including `n = 0`), the quotient `MvPolynomial (Fin n) k ⧸ J` is Artinian if and only if it
contains some power of `idealOfVars (Fin n) k`. -/
theorem isArtinianRing_quotient_iff_exists_pow_idealOfVars_le {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k)) :
    IsArtinianRing (MvPolynomial (Fin n) k ⧸ J) ↔ ∃ N : ℕ, idealOfVars (Fin n) k ^ N ≤ J := by
  refine ⟨fun hArt ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
  · have hex : ∀ i : Fin n, ∃ d : ℕ, (X i : MvPolynomial (Fin n) k) ^ d ∈ J := fun i ↦ by
      let chain : ℕ →o (Ideal (MvPolynomial (Fin n) k ⧸ J))ᵒᵈ :=
        { toFun := fun m ↦ OrderDual.toDual (Ideal.span {Ideal.Quotient.mk J (X i) ^ m})
          monotone' := fun a b hab ↦ by
            change Ideal.span {Ideal.Quotient.mk J (X i) ^ b} ≤
              Ideal.span {Ideal.Quotient.mk J (X i) ^ a}
            obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
            rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, pow_add]
            exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)) }
      obtain ⟨d, hd⟩ := wellFoundedGT_iff_monotone_chain_condition.mp
        (hArt : WellFoundedGT (Ideal (MvPolynomial (Fin n) k ⧸ J))ᵒᵈ) chain
      have hmem : Ideal.Quotient.mk J (X i) ^ d ∈
          Ideal.span {Ideal.Quotient.mk J (X i) ^ (d + 1)} := by
        have heq : Ideal.span {Ideal.Quotient.mk J (X i) ^ d} =
            Ideal.span {Ideal.Quotient.mk J (X i) ^ (d + 1)} :=
          congrArg OrderDual.ofDual (hd (d + 1) (Nat.le_succ d))
        rw [← heq]; exact Ideal.subset_span (Set.mem_singleton _)
      obtain ⟨qbar, hqbar⟩ := Ideal.mem_span_singleton'.mp hmem
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective qbar
      have hdiff : (X i : MvPolynomial (Fin n) k) ^ d - q * X i ^ (d + 1) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_mul, map_pow, hqbar, sub_self]
      have hcomp := homogeneousComponent_mem_of_mem hJ hdiff d
      have hXpow : ((X i : MvPolynomial (Fin n) k) ^ d).IsHomogeneous d := by
        simpa only [smul_eq_mul, mul_one, one_mul] using (isHomogeneous_X k i).pow d
      have hXsucc : ((X i : MvPolynomial (Fin n) k) ^ (d + 1)).IsHomogeneous (d + 1) := by
        simpa only [smul_eq_mul, mul_one, one_mul] using (isHomogeneous_X k i).pow (d + 1)
      have hnotle : ¬ (d + 1 ≤ d) := by omega
      simp only [map_sub, homogeneousComponent_of_mem hXpow,
        hXsucc.homogeneousComponent_mul_right q d, hnotle, ↓reduceIte, sub_zero] at hcomp
      exact ⟨d, hcomp⟩
    choose d hd using hex
    refine ⟨(∑ i : Fin n, d i) + 1, ?_⟩
    rw [pow_idealOfVars_eq_span, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hdeg : ∑ i : Fin n, s i = (∑ i : Fin n, d i) + 1 := (Finsupp.degree_eq_sum s).symm.trans hs
    obtain ⟨i, hi⟩ : ∃ i : Fin n, d i ≤ s i := by
      by_contra! hlt
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hlt i).le; omega
    obtain ⟨t, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
    dsimp only
    rw [SetLike.mem_coe, show (monomial (Finsupp.single i (d i) + t) 1 : MvPolynomial (Fin n) k) =
      monomial t 1 * X i ^ d i by rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, add_comm]]
    exact J.mul_mem_left _ (hd i)
  · have := finiteDimensional_quotient_of_pow_idealOfVars_le hN
    exact IsArtinianRing.of_finite k (MvPolynomial (Fin n) k ⧸ J)

/-- Every Artinian quotient of `MvPolynomial (Fin n) k` by a homogeneous ideal `J` is
finite-dimensional over `k`. -/
theorem finiteDimensional_quotient_of_isArtinianRing {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] :
    FiniteDimensional k (MvPolynomial (Fin n) k ⧸ J) := by
  obtain ⟨N, hN⟩ := (isArtinianRing_quotient_iff_exists_pow_idealOfVars_le hJ).mp inferInstance
  exact finiteDimensional_quotient_of_pow_idealOfVars_le hN

/-- For a homogeneous ideal `J` of `MvPolynomial (Fin n) k`, the quotient is an Artinian ring if
and only if it is finite-dimensional over `k`. -/
theorem isArtinianRing_quotient_iff_finiteDimensional {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k)) :
    IsArtinianRing (MvPolynomial (Fin n) k ⧸ J) ↔
      FiniteDimensional k (MvPolynomial (Fin n) k ⧸ J) :=
  ⟨fun _ ↦ finiteDimensional_quotient_of_isArtinianRing hJ,
    fun _ ↦ IsArtinianRing.of_finite k (MvPolynomial (Fin n) k ⧸ J)⟩

/-- When all descended homogeneous pieces of `MvPolynomial (Fin n) k ⧸ J` vanish in degrees `≥ M`,
the `k`-dimension of `MvPolynomial (Fin n) k ⧸ J` is the finite sum of the piece dimensions below
`M`. -/
theorem finrank_quotient_eq_sum_quotientPiece {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k)) {M : ℕ}
    (hM : ∀ i ≥ M,
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J i = ⊥) :
    Module.finrank k (MvPolynomial (Fin n) k ⧸ J) =
      ∑ i ∈ Finset.range M,
        Module.finrank k
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J i) := by
  let V := TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J
  have hInt := TauCeti.GradedAlgebra.isInternal_quotientPiece (homogeneousSubmodule (Fin n) k) J hJ
  have hFinSet : {i : ℕ | V i ≠ ⊥}.Finite :=
    (Finset.finite_toSet (Finset.range M)).subset fun i hi ↦
      Finset.mem_coe.mpr <| Finset.mem_range.mpr <|
        by_contra fun hge ↦ hi (hM i (Nat.le_of_not_lt hge))
  have hsupp : (Function.support fun i ↦ Module.finrank k (V i)) ⊆ ↑(Finset.range M) :=
    fun i hi ↦ Finset.mem_coe.mpr <| Finset.mem_range.mpr <| by_contra fun hge ↦ by
      have : Subsingleton (V i) :=
        Submodule.subsingleton_iff_eq_bot.mpr (hM i (Nat.le_of_not_lt hge))
      exact hi Module.finrank_zero_of_subsingleton
  rw [← TauCeti.finsum_finrank_eq_finrank_of_isInternal hInt hFinSet,
    finsum_eq_sum_of_support_subset _ hsupp]

private lemma exists_ne_zero_idealOfVars_smul_eq_zero {k σ V : Type*} [Field k]
    [AddCommGroup V] [Module (MvPolynomial σ k) V] :
    ∀ {N : ℕ} {w : V}, w ≠ 0 → (∀ p ∈ idealOfVars σ k ^ N, p • w = 0) →
      ∃ v : V, v ≠ 0 ∧ ∀ m ∈ idealOfVars σ k, m • v = 0
  | 0, _, hw, h0 => False.elim <| hw <| by
      simpa only [one_smul] using h0 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  | N + 1, w, hw, hN => by
      by_cases hall : ∀ m ∈ idealOfVars σ k, m • w = 0
      · exact ⟨w, hw, hall⟩
      · push Not at hall; obtain ⟨m, hm, hmw⟩ := hall
        exact exists_ne_zero_idealOfVars_smul_eq_zero (N := N) hmw fun p hp ↦ by
          rw [smul_smul]; exact hN (p * m) (pow_succ (idealOfVars σ k) N ▸ Ideal.mul_mem_mul hp hm)

private lemma smul_eq_constantCoeff_smul_of_idealOfVars_ann {k σ V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Module (MvPolynomial σ k) V]
    [IsScalarTower k (MvPolynomial σ k) V] {v : V}
    (hv : ∀ m ∈ idealOfVars σ k, m • v = 0) (p : MvPolynomial σ k) :
    p • v = (constantCoeff p) • v := by
  have h0 : (p - C (constantCoeff p)) • v = 0 := hv _ <| by
    rw [← ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
  rw [sub_smul, sub_eq_zero] at h0
  rw [h0, ← algebraMap_eq, algebraMap_smul]

/-- Any finite-dimensional `k`-vector space `V` carrying a compatible `MvPolynomial σ k`-module
structure annihilated by some power of `idealOfVars σ k` has `MvPolynomial σ k`-module length equal
to `Module.finrank k V`. -/
theorem length_eq_finrank_of_pow_idealOfVars_smul_eq_bot {k σ V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Module (MvPolynomial σ k) V]
    [IsScalarTower k (MvPolynomial σ k) V] [FiniteDimensional k V]
    (hAnn : ∃ N : ℕ, (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) V) = ⊥) :
    Module.length (MvPolynomial σ k) V = (Module.finrank k V : ℕ∞) := by
  obtain ⟨N, hN⟩ := hAnn
  suffices ∀ d : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module k W] [Module (MvPolynomial σ k) W]
      [IsScalarTower k (MvPolynomial σ k) W] [FiniteDimensional k W],
      ((idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) W) = ⊥) →
      Module.finrank k W = d → Module.length (MvPolynomial σ k) W = (d : ℕ∞) from
    this (Module.finrank k V) V hN rfl
  intro d; induction d with
  | zero =>
    intro W _ _ _ _ _ _ hd
    have : Subsingleton W := Module.finrank_zero_iff.mp hd; simp
  | succ d ih =>
    intro W _ _ _ _ _ hNW hd
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := k) (M := W) (by omega)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    obtain ⟨v, hv0, hv_ann⟩ := exists_ne_zero_idealOfVars_smul_eq_zero hw₀ fun p hp ↦ by
      have hm : p • w₀ ∈ (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) W) :=
        Submodule.smul_mem_smul hp Submodule.mem_top
      rwa [hNW, Submodule.mem_bot] at hm
    let L : Submodule (MvPolynomial σ k) W := Submodule.span (MvPolynomial σ k) {v}
    have hL_mem : ∀ w : W, w ∈ L ↔ ∃ c : k, c • v = w := fun w ↦
      Submodule.mem_span_singleton.trans
        ⟨fun ⟨p, hp⟩ ↦ ⟨constantCoeff p,
          (smul_eq_constantCoeff_smul_of_idealOfVars_ann hv_ann p).symm.trans hp⟩,
        fun ⟨c, hc⟩ ↦ ⟨C c, by rwa [← algebraMap_eq, algebraMap_smul]⟩⟩
    have hL_rest : L.restrictScalars k = Submodule.span k {v} := by
      ext w; rw [Submodule.restrictScalars_mem, hL_mem, Submodule.mem_span_singleton]
    have hL_simple : IsSimpleModule (MvPolynomial σ k) ↥L := by
      let vL : ↥L := ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩
      have hvL0 : vL ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
      have : Nontrivial (Submodule (MvPolynomial σ k) ↥L) := ⟨⟨⊥, ⊤, fun h ↦ hvL0 <| by
        have hm : vL ∈ (⊥ : Submodule (MvPolynomial σ k) ↥L) := h ▸ Submodule.mem_top
        rwa [Submodule.mem_bot] at hm⟩⟩
      rw [isSimpleModule_iff]
      refine ⟨fun U ↦ ?_⟩
      by_cases hvU : vL ∈ U
      · refine Or.inr (eq_top_iff.mpr ?_)
        rintro ⟨w, hw⟩ _; obtain ⟨c, rfl⟩ := (hL_mem w).mp hw
        have heq : (⟨c • v, hw⟩ : ↥L) = C c • vL :=
          Subtype.ext (by rw [SetLike.val_smul, ← algebraMap_eq, algebraMap_smul])
        exact heq ▸ U.smul_mem (C c) hvU
      · refine Or.inl (eq_bot_iff.mpr ?_)
        rintro ⟨w, hw⟩ hwU; obtain ⟨c, rfl⟩ := (hL_mem w).mp hw
        by_cases hc : c = 0
        · subst hc; simp
        · refine False.elim (hvU ?_)
          have heq : vL = C c⁻¹ • (⟨c • v, hw⟩ : ↥L) := Subtype.ext <| by
            rw [SetLike.val_smul, ← algebraMap_eq, algebraMap_smul, inv_smul_smul₀ hc]
          exact heq ▸ U.smul_mem (C c⁻¹) hwU
    have hfinL : Module.finrank k ↥(L.restrictScalars k) = 1 :=
      hL_rest ▸ finrank_span_singleton hv0
    have hfinQ : Module.finrank k (W ⧸ L) = d := by
      have := Submodule.finrank_quotient_add_finrank (L.restrictScalars k)
      have := (Submodule.Quotient.restrictScalarsEquiv k L).finrank_eq; omega
    have hNQ : (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) (W ⧸ L)) = ⊥ :=
      eq_bot_iff.mpr <| Submodule.smul_le.mpr fun p hp q _ ↦ by
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective L q
        have hm : p • w ∈ (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) W) :=
          Submodule.smul_mem_smul hp Submodule.mem_top
        rw [hNW, Submodule.mem_bot] at hm
        rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, hm, Submodule.Quotient.mk_zero,
          Submodule.mem_bot]
    rw [Module.length_eq_add_of_exact L.subtype L.mkQ (Submodule.subtype_injective L)
      (Submodule.mkQ_surjective L) (LinearMap.exact_subtype_mkQ L),
      Module.length_eq_one_iff.mpr hL_simple, ih (W ⧸ L) hNQ hfinQ, Nat.cast_add, Nat.cast_one,
      add_comm]

private lemma length_quotient_eq_finrank_of_pow_idealOfVars_le {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} {N : ℕ} (hN : idealOfVars (Fin n) k ^ N ≤ J) :
    Module.length (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ J) =
      (Module.finrank k (MvPolynomial (Fin n) k ⧸ J) : ℕ∞) := by
  have := finiteDimensional_quotient_of_pow_idealOfVars_le hN
  refine length_eq_finrank_of_pow_idealOfVars_smul_eq_bot ⟨N, eq_bot_iff.mpr ?_⟩
  refine Submodule.smul_le.mpr fun p hp z _ ↦ ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Submodule.mem_bot]
  change Ideal.Quotient.mk J (p * q) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact J.mul_mem_right q (hN hp)

/-- For a homogeneous ideal `J` of `MvPolynomial (Fin n) k` with Artinian quotient, the
`MvPolynomial (Fin n) k`-module length of `MvPolynomial (Fin n) k ⧸ J` equals its `k`-vector-space
dimension. -/
theorem length_quotient_eq_finrank {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] :
    Module.length (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ J) =
      (Module.finrank k (MvPolynomial (Fin n) k ⧸ J) : ℕ∞) :=
  let ⟨_, hN⟩ := (isArtinianRing_quotient_iff_exists_pow_idealOfVars_le hJ).mp inferInstance
  length_quotient_eq_finrank_of_pow_idealOfVars_le hN

/-- For a homogeneous ideal `J` of `MvPolynomial (Fin n) k` with Artinian quotient, the module
length `Module.length (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ J)` is finite. -/
theorem length_quotient_ne_top {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] :
    Module.length (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ J) ≠ ⊤ := by
  rw [length_quotient_eq_finrank hJ]; exact ENat.natCast_ne_top _

/-- Unwrapping `(Module.length ...).toNat` for an Artinian homogeneous quotient of
`MvPolynomial (Fin n) k` recovers `Module.finrank k (MvPolynomial (Fin n) k ⧸ J)`. -/
theorem toNat_length_quotient_eq_finrank {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] :
    (Module.length (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ J)).toNat =
      Module.finrank k (MvPolynomial (Fin n) k ⧸ J) := by
  rw [length_quotient_eq_finrank hJ, ENat.toNat_natCast]

end MvPolynomial

end GradedArtinianQuotients

end

@[expose] public section

/-! ### 2. Samuel's Hilbert–Samuel polynomial theorem for graded Artinian ideals -/

section SamuelHilbertSamuel

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma isHomogeneous_pow_of_isHomogeneous {σ R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) :
    ∀ s : ℕ, (I ^ s).IsHomogeneous (homogeneousSubmodule σ R)
  | 0 => by rw [pow_zero, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top _
  | s + 1 => pow_succ I s ▸ (isHomogeneous_pow_of_isHomogeneous hI s).mul hI

/-- If `I` is a homogeneous ideal of `MvPolynomial (Fin n) k` with Artinian quotient, then
`MvPolynomial (Fin n) k ⧸ I ^ s` is an Artinian ring for every `s : ℕ`. -/
theorem isArtinianRing_quotient_pow {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] (s : ℕ) :
    IsArtinianRing (MvPolynomial (Fin n) k ⧸ I ^ s) := by
  obtain ⟨N, hN⟩ := (isArtinianRing_quotient_iff_exists_pow_idealOfVars_le hI).mp inferInstance
  have := finiteDimensional_quotient_of_pow_idealOfVars_le
    (pow_mul (idealOfVars (Fin n) k) N s ▸ Ideal.pow_right_mono hN s)
  exact IsArtinianRing.of_finite k (MvPolynomial (Fin n) k ⧸ I ^ s)

private lemma eq_rename_castSucc_aeval_add_X_last_mul {k : Type*} [CommRing k] {r : ℕ}
    (q : MvPolynomial (Fin (r + 1)) k) :
    ∃ t : MvPolynomial (Fin (r + 1)) k,
      q = rename Fin.castSucc (aeval (Fin.lastCases 0 X) q) + X (Fin.last r) * t := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add q₁ q₂ ih₁ ih₂ =>
    obtain ⟨t₁, ht₁⟩ := ih₁; obtain ⟨t₂, ht₂⟩ := ih₂
    exact ⟨t₁ + t₂, by rw [map_add, map_add]; (conv_lhs => rw [ht₁, ht₂]); ring⟩
  | mul_X q j ih =>
    obtain ⟨t, ht⟩ := ih
    refine Fin.lastCases ⟨q, by simp [map_mul, mul_comm]⟩ (fun i ↦ ⟨t * X (Fin.castSucc i), ?_⟩) j
    simp only [map_mul, aeval_X, Fin.lastCases_castSucc, rename_X]
    conv_lhs => rw [ht]
    ring

private lemma exists_polynomial_hilbertSeries_gradedModule_zero {k M : Type*} [Field k]
    [AddCommGroup M] [Module k M] [Module (MvPolynomial (Fin 0) k) M]
    [IsScalarTower k (MvPolynomial (Fin 0) k) M] (𝓜 : ℕ → Submodule k M)
    (hInt : DirectSum.IsInternal 𝓜) (hFG : Module.Finite (MvPolynomial (Fin 0) k) M) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun u ↦ (Module.finrank k (𝓜 u) : ℤ)) *
        (1 - PowerSeries.X : PowerSeries ℤ) ^ 0 = ↑P := by
  classical
  let _ : DirectSum.Decomposition 𝓜 := hInt.chooseDecomposition
  have hbot_vars : idealOfVars (Fin 0) k = ⊥ := by
    rw [idealOfVars, Set.range_eq_empty, Ideal.span_empty]
  have hsmul0 : ∀ (p : MvPolynomial (Fin 0) k) (x : M), p • x = (constantCoeff p) • x :=
    fun p _ ↦ smul_eq_constantCoeff_smul_of_idealOfVars_ann
      (fun m hm ↦ by rw [hbot_vars, Submodule.mem_bot] at hm; rw [hm, zero_smul]) p
  obtain ⟨S, hS⟩ := Module.finite_def.mp hFG
  let suppU : Finset ℕ := S.biUnion fun s ↦ (DirectSum.decompose 𝓜 s).support
  let B : ℕ := suppU.sup id + 1
  let Wk : Submodule k M := ⨆ u ∈ Finset.range B, 𝓜 u
  have hWk_top : Wk = ⊤ := top_unique fun x _ ↦ by
    have hx : x ∈ Submodule.span (MvPolynomial (Fin 0) k) (S : Set M) := hS ▸ Submodule.mem_top
    refine Submodule.span_induction (fun s hs ↦ ?_) Wk.zero_mem
      (fun _ _ _ _ hx hy ↦ Wk.add_mem hx hy)
      (fun p y _ hy ↦ by rw [hsmul0]; exact Wk.smul_mem _ hy) hx
    rw [← DirectSum.sum_support_decompose 𝓜 s]
    refine Wk.sum_mem fun u hu ↦ ?_
    have hle : u ≤ suppU.sup id := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨s, hs, hu⟩)
    exact Submodule.mem_iSup_of_mem u
      (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by omega))
        (DirectSum.decompose 𝓜 s u).property)
  have hvan : ∀ u ≥ B, 𝓜 u = ⊥ := fun u hu ↦ by
    have hdisj : Disjoint (𝓜 u) Wk := hInt.submodule_iSupIndep.disjoint_biSup
      (by simp only [Finset.mem_coe, Finset.mem_range]; omega)
    simpa only [hWk_top, disjoint_top] using hdisj
  refine ⟨∑ u ∈ Finset.range B, Polynomial.monomial u (Module.finrank k (𝓜 u) : ℤ), ?_⟩
  rw [pow_zero, mul_one]; ext u
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hu : u < B
  · rw [Finset.sum_eq_single u (fun b _ hbu ↦ by simp [hbu])
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hu)))]
    simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      have hne : b ≠ u := by rw [Finset.mem_range] at hb; omega
      simp [hne]]
    have : Subsingleton (𝓜 u) :=
      Submodule.subsingleton_iff_eq_bot.mpr (hvan u (Nat.le_of_not_lt hu))
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

private lemma moduleFinite_compHom_of_X_last_ann {k W : Type*} [CommRing k] {r : ℕ}
    [AddCommGroup W] [Module (MvPolynomial (Fin (r + 1)) k) W]
    [hWFG : Module.Finite (MvPolynomial (Fin (r + 1)) k) W]
    (hann : ∀ w : W, (X (Fin.last r) : MvPolynomial (Fin (r + 1)) k) • w = 0) :
    @Module.Finite (MvPolynomial (Fin r) k) W _ _
      (Module.compHom W (rename (R := k) Fin.castSucc).toRingHom) := by
  let _ : Module (MvPolynomial (Fin r) k) W :=
    Module.compHom W (rename (R := k) Fin.castSucc).toRingHom
  obtain ⟨S, hS⟩ := Module.finite_def.mp hWFG
  refine Module.finite_def.mpr ⟨S, top_unique fun w _ ↦ ?_⟩
  refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx)
    (Submodule.zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy) (fun q x _ hx ↦ ?_)
    (hS ▸ Submodule.mem_top : w ∈ Submodule.span (MvPolynomial (Fin (r + 1)) k) (S : Set W))
  obtain ⟨t, ht⟩ := eq_rename_castSucc_aeval_add_X_last_mul q
  have hsmul : q • x = (aeval (Fin.lastCases 0 (X (R := k))) q) • x := by
    change q • x = rename Fin.castSucc (aeval (Fin.lastCases 0 (X (R := k))) q) • x
    conv_lhs => rw [ht]
    rw [add_smul, mul_comm (X (Fin.last r)) t, mul_smul, hann x, smul_zero, add_zero]
  exact hsmul ▸ Submodule.smul_mem _ _ hx

private lemma exists_polynomial_hilbertSeries_gradedModule {k : Type*} [Field k] :
    ∀ (r : ℕ) (M : Type _) [AddCommGroup M] [Module k M] [Module (MvPolynomial (Fin r) k) M]
      [IsScalarTower k (MvPolynomial (Fin r) k) M] (𝓜 : ℕ → Submodule k M),
      DirectSum.IsInternal 𝓜 →
      (∀ d u : ℕ, ∀ p ∈ homogeneousSubmodule (Fin r) k d, ∀ x ∈ 𝓜 u, p • x ∈ 𝓜 (d + u)) →
      Module.Finite (MvPolynomial (Fin r) k) M →
      (∀ u : ℕ, FiniteDimensional k (𝓜 u)) →
      ∃ P : Polynomial ℤ,
        PowerSeries.mk (fun u ↦ (Module.finrank k (𝓜 u) : ℤ)) *
          (1 - PowerSeries.X : PowerSeries ℤ) ^ r = ↑P
  | 0, _, _, _, _, _, 𝓜, hInt, _, hFG, _ =>
    exists_polynomial_hilbertSeries_gradedModule_zero 𝓜 hInt hFG
  | r + 1, M, _, _, _, _, 𝓜, hInt, hSmul, hFG, hFin => by
    classical
    let R₁ := MvPolynomial (Fin (r + 1)) k; let R₀ := MvPolynomial (Fin r) k
    let φ : R₀ →ₐ[k] R₁ := rename Fin.castSucc
    let xr : R₁ := X (Fin.last r)
    have hxr : xr ∈ homogeneousSubmodule (Fin (r + 1)) k 1 :=
      (mem_homogeneousSubmodule 1 xr).mpr (isHomogeneous_X k (Fin.last r))
    let f : M →ₗ[R₁] M := LinearMap.lsmul R₁ M xr
    let _ : DirectSum.Decomposition 𝓜 := hInt.chooseDecomposition
    have hf_shift : ∀ (u : ℕ) (x : M), x ∈ 𝓜 u → f x ∈ 𝓜 (u + 1) := fun u x hx ↦ by
      simpa only [f, LinearMap.lsmul_apply, Nat.add_comm 1 u] using hSmul 1 u xr hxr x hx
    have hf_decomp : ∀ (u : ℕ) (x : M),
        f (DirectSum.decompose 𝓜 x u : M) = (DirectSum.decompose 𝓜 (f x) (u + 1) : M) :=
      fun u x ↦ DirectSum.map_decompose_shift 𝓜 𝓜 f.toAddMonoidHom (· + 1) Nat.succ_injective
        hf_shift u x
    have hf_decomp_zero : ∀ x : M, (DirectSum.decompose 𝓜 (f x) 0 : M) = 0 := fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn 𝓜 with
      | zero => simp
      | @homogeneous u y =>
        exact DirectSum.decompose_of_mem_ne 𝓜 (hf_shift u y y.property) (Nat.succ_ne_zero u)
      | add x y hx hy =>
        rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
          add_zero]
    let K : Submodule R₁ M := LinearMap.ker f
    let Im : Submodule R₁ M := LinearMap.range f
    let Q := M ⧸ Im
    let qk : M →ₗ[k] Q := (Im.restrictScalars k).mkQ
    let 𝓚 : ℕ → Submodule k K := fun u ↦ (𝓜 u).comap (K.restrictScalars k).subtype
    let 𝓠 : ℕ → Submodule k Q := fun u ↦ (𝓜 u).map qk
    have hK_int : DirectSum.IsInternal 𝓚 :=
      TauCeti.DirectSum.isInternal_comap 𝓜 𝓚 (K.restrictScalars k).subtype Subtype.val_injective
        (fun _ _ ↦ Iff.rfl) fun u z ↦ ⟨⟨_, by
          change f (DirectSum.decompose 𝓜 (z : M) u : M) = 0
          rw [hf_decomp u (z : M), LinearMap.mem_ker.mp z.property, DirectSum.decompose_zero,
            DirectSum.zero_apply, Submodule.coe_zero]⟩, rfl⟩
    have hQ_indep : iSupIndep 𝓠 := by
      refine hInt.submodule_iSupIndep.map_of_ker_inf_iSup_le qk fun m hm ↦ ?_
      have hmIm : m ∈ Im.restrictScalars k := Submodule.ker_mkQ (Im.restrictScalars k) ▸ hm.1
      obtain ⟨w, rfl⟩ := (hmIm : m ∈ Im)
      rw [← DirectSum.sum_support_decompose 𝓜 (f w)]
      refine Submodule.sum_mem _ fun v _ ↦ Submodule.mem_iSup_of_mem v ⟨?_,
        (DirectSum.decompose 𝓜 (f w) v).property⟩
      change Submodule.Quotient.mk (p := Im) (DirectSum.decompose 𝓜 (f w) v : M) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      cases v with
      | zero => rw [hf_decomp_zero w]; exact Im.zero_mem
      | succ u => rw [← hf_decomp u w]; exact ⟨(DirectSum.decompose 𝓜 w u : M), rfl⟩
    have hQ_int : DirectSum.IsInternal 𝓠 :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hQ_indep <| by
        rw [← Submodule.map_iSup, hInt.submodule_iSup_eq_top, Submodule.map_top,
          LinearMap.range_eq_top]; exact Submodule.mkQ_surjective _
    let instModK : Module R₀ K := Module.compHom K φ.toRingHom
    let instModQ : Module R₀ Q := Module.compHom Q φ.toRingHom
    have instTowerK : @IsScalarTower k R₀ K _ instModK.toSMul _ :=
      ⟨fun c p z ↦ by change φ (c • p) • z = c • (φ p • z); rw [map_smul, smul_assoc]⟩
    have instTowerQ : @IsScalarTower k R₀ Q _ instModQ.toSMul _ :=
      ⟨fun c p z ↦ by change φ (c • p) • z = c • (φ p • z); rw [map_smul, smul_assoc]⟩
    have _ : IsNoetherian R₁ M := isNoetherian_of_isNoetherianRing_of_finite R₁ M
    have _ : Module.Finite R₁ Q := Module.Finite.of_surjective Im.mkQ (Submodule.mkQ_surjective _)
    have hK_fg0 : @Module.Finite R₀ K _ _ instModK :=
      moduleFinite_compHom_of_X_last_ann fun z ↦ Subtype.ext (LinearMap.mem_ker.mp z.property)
    have hQ_fg0 : @Module.Finite R₀ Q _ _ instModQ :=
      moduleFinite_compHom_of_X_last_ann fun z ↦ by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective Im z
        exact (Submodule.Quotient.mk_eq_zero Im).mpr ⟨m, rfl⟩
    have hφ_hom : ∀ {d : ℕ} {p : R₀},
        p ∈ homogeneousSubmodule (Fin r) k d → φ p ∈ homogeneousSubmodule (Fin (r + 1)) k d :=
      fun hp ↦ (mem_homogeneousSubmodule _ _).mpr
        (((mem_homogeneousSubmodule _ _).mp hp).rename_isHomogeneous)
    have hK_smul : ∀ d u : ℕ, ∀ p ∈ homogeneousSubmodule (Fin r) k d,
        ∀ z ∈ 𝓚 u, @SMul.smul R₀ K instModK.toSMul p z ∈ 𝓚 (d + u) :=
      fun d u p hp z hz ↦ hSmul d u (φ p) (hφ_hom hp) z.val hz
    have hQ_smul : ∀ d u : ℕ, ∀ p ∈ homogeneousSubmodule (Fin r) k d,
        ∀ z ∈ 𝓠 u, @SMul.smul R₀ Q instModQ.toSMul p z ∈ 𝓠 (d + u) := by
      rintro d u p hp _ ⟨m, hm, rfl⟩
      exact ⟨φ p • m, hSmul d u (φ p) (hφ_hom hp) m hm, rfl⟩
    have hK_fin : ∀ u : ℕ, FiniteDimensional k (𝓚 u) := fun u ↦ by
      let emb : 𝓚 u →ₗ[k] 𝓜 u :=
        ((K.restrictScalars k).subtype.comp (𝓚 u).subtype).codRestrict (𝓜 u) fun z ↦ z.property
      refine FiniteDimensional.of_injective emb fun a b hab ↦ ?_
      have hval : (emb a : M) = (emb b : M) := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext hval)
    have hQ_fin : ∀ u : ℕ, FiniteDimensional k (𝓠 u) := fun u ↦ by
      have := hFin u; exact Module.Finite.map (𝓜 u) qk
    obtain ⟨PK, hPK⟩ := @exists_polynomial_hilbertSeries_gradedModule k _ r K _ _ instModK
      instTowerK 𝓚 hK_int hK_smul hK_fg0 hK_fin
    obtain ⟨PQ, hPQ⟩ := @exists_polynomial_hilbertSeries_gradedModule k _ r Q _ _ instModQ
      instTowerQ 𝓠 hQ_int hQ_smul hQ_fg0 hQ_fin
    let μ : ∀ u : ℕ, 𝓜 u →ₗ[k] 𝓜 (u + 1) := fun u ↦
      (f.restrictScalars k |>.comp (𝓜 u).subtype).codRestrict (𝓜 (u +
          1)) fun y ↦ hf_shift u y.val y.property
    have hfin_ker : ∀ u : ℕ, Module.finrank k (𝓚 u) = Module.finrank k (LinearMap.ker (μ u)) :=
      fun u ↦ LinearEquiv.finrank_eq
        { toFun := fun z ↦ ⟨⟨z.val.val, z.property⟩, Subtype.ext z.val.property⟩
          invFun := fun y ↦ ⟨⟨y.val.val, congrArg Subtype.val y.property⟩, y.val.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hfin_Q0 : Module.finrank k (𝓠 0) = Module.finrank k (𝓜 0) := by
      let g0 : 𝓜 0 →ₗ[k] Q := qk.comp (𝓜 0).subtype
      have hg0_inj : Function.Injective g0 := fun a b hab ↦ Subtype.ext <| by
        obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero Im).mp (sub_eq_zero.mpr hab)
        have hw' : f w = a.val - b.val := hw
        exact sub_eq_zero.mp <| by
          rw [← DirectSum.decompose_of_mem_same 𝓜
              (sub_mem a.property b.property), ← hw', hf_decomp_zero w]
      have hrng0 : LinearMap.range g0 = 𝓠 0 := by ext z; simp [g0, 𝓠]
      exact ((LinearEquiv.ofInjective g0 hg0_inj).trans
        (LinearEquiv.ofEq _ _ hrng0)).finrank_eq.symm
    have hfin_Qsucc : ∀ u : ℕ,
        Module.finrank k (𝓠 (u + 1)) =
          Module.finrank k (𝓜 (u + 1) ⧸ LinearMap.range (μ u)) := fun u ↦ by
      let g : 𝓜 (u + 1) →ₗ[k] Q := qk.comp (𝓜 (u + 1)).subtype
      have hrange_g : LinearMap.range g = 𝓠 (u + 1) := by ext z; simp [g, 𝓠]
      have hker_g : LinearMap.ker g = LinearMap.range (μ u) := by
        ext y; rw [LinearMap.mem_ker, LinearMap.mem_range]
        change Submodule.Quotient.mk (p := Im) y.val = 0 ↔ ∃ x : 𝓜 u, μ u x = y
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨fun ⟨w, hw⟩ ↦ ⟨DirectSum.decompose 𝓜 w u, Subtype.ext <| by
            change f (DirectSum.decompose 𝓜 w u : M) = y.val
            rw [hf_decomp u w, hw, DirectSum.decompose_of_mem_same 𝓜 y.property]⟩,
          fun ⟨x, hx⟩ ↦ ⟨x.val, congrArg Subtype.val hx⟩⟩
      have e1 := (LinearMap.quotKerEquivRange g).trans (LinearEquiv.ofEq _ _ hrange_g)
      rw [← e1.finrank_eq, (Submodule.quotEquivOfEq _ _ hker_g).finrank_eq]
    have hstep_series :
        PowerSeries.mk (fun u ↦ (Module.finrank k (𝓜 u) : ℤ)) * (1 - PowerSeries.X) =
          PowerSeries.mk (fun u ↦ (Module.finrank k (𝓠 u) : ℤ)) -
            PowerSeries.X * PowerSeries.mk (fun u ↦ (Module.finrank k (𝓚 u) : ℤ)) := by
      ext v; cases v with
      | zero => simp [hfin_Q0]
      | succ u =>
        have := hFin u; have := hFin (u + 1)
        have hrn1 := LinearMap.finrank_range_add_finrank_ker (μ u)
        have hrn2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (μ u))
        rw [← hfin_ker u] at hrn1; rw [← hfin_Qsucc u] at hrn2
        simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
          PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_X_mul]; omega
    refine ⟨PQ - Polynomial.X * PK, ?_⟩
    calc
      PowerSeries.mk (fun u ↦ (Module.finrank k (𝓜 u) : ℤ)) *
          (1 - PowerSeries.X : PowerSeries ℤ) ^ (r + 1)
          = (PowerSeries.mk (fun u ↦ (Module.finrank k (𝓜 u) : ℤ)) * (1 - PowerSeries.X)) *
              (1 - PowerSeries.X : PowerSeries ℤ) ^ r := by rw [pow_succ', mul_assoc]
      _ = PowerSeries.mk (fun u ↦ (Module.finrank k (𝓠 u) : ℤ)) *
            (1 - PowerSeries.X : PowerSeries ℤ) ^ r -
            PowerSeries.X * (PowerSeries.mk (fun u ↦ (Module.finrank k (𝓚 u) : ℤ)) *
              (1 - PowerSeries.X : PowerSeries ℤ) ^ r) := by rw [hstep_series]; ring
      _ = (PQ : PowerSeries ℤ) - PowerSeries.X * (PK : PowerSeries ℤ) := by rw [hPQ, hPK]
      _ = ((PQ - Polynomial.X * PK : Polynomial ℤ) : PowerSeries ℤ) := by
          simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X]

private lemma exists_polynomial_hilbertSeries_associatedGraded {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] :
    ∃ (r : ℕ) (P : Polynomial ℤ),
      PowerSeries.mk (fun u ↦ (Module.finrank k (I.GradedPiece u) : ℤ)) *
        (1 - PowerSeries.X : PowerSeries ℤ) ^ r = ↑P := by
  classical
  let R := MvPolynomial (Fin n) k
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  let rs : List R := S.toList
  let r := rs.length
  let a : Fin r → R := fun i ↦ rs.get i
  have ha_mem : ∀ i : Fin r, a i ∈ I := fun i ↦
    hS ▸ Ideal.subset_span (Finset.mem_toList.mp (List.get_mem rs i))
  have ha_span : I ≤ Ideal.span (Set.range a) := by
    rw [← hS]
    refine Ideal.span_mono fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hx)
    exact ⟨i, hi⟩
  have hFinPow : ∀ s : ℕ, FiniteDimensional k (R ⧸ I ^ s) := fun s ↦ by
    have := isArtinianRing_quotient_pow hI s
    exact finiteDimensional_quotient_of_isArtinianRing (isHomogeneous_pow_of_isHomogeneous hI s)
  have hFinPieceI : ∀ u : ℕ, FiniteDimensional k (I.GradedPiece u) := fun u ↦ by
    let F := I.adicFiltration R
    have hinj : Function.Injective
        ((F.gradedToLComponent u).restrictScalars k ∘ₗ
          (I.adicFiltrationGradedPieceEquiv u).symm.toLinearMap.restrictScalars k) :=
      (F.gradedToLComponent_injective u).comp (I.adicFiltrationGradedPieceEquiv u).symm.injective
    have _ : FiniteDimensional k (F.LComponent u) := by
      change FiniteDimensional k (R ⧸ (I.adicFiltration R).N (u + 1))
      rw [I.adicFiltration_ring_N (u + 1)]; exact hFinPow (u + 1)
    exact FiniteDimensional.of_injective _ hinj
  have hFinI0 : FiniteDimensional k (R ⧸ I) := finiteDimensional_quotient_of_isArtinianRing hI
  let G := I.AssociatedGraded
  let A := (I.adicFiltration R).AssociatedGraded
  let eAG : A ≃ₗ[R] G := I.adicFiltrationAssociatedGradedEquiv
  let φAG := Ideal.AssociatedGraded.mvPolynomialHom I ha_mem
  let ψ : MvPolynomial (Fin r) k →+* G :=
    φAG.toRingHom.comp (MvPolynomial.map (algebraMap k (R ⧸ I)))
  have heAG_smul : ∀ (c : k) (x : A), eAG (c • x) = ψ (C c) * eAG x := fun c x ↦ by
    have hCc : ψ (C c) = Ideal.AssociatedGraded.mk I 0 ⟨algebraMap k R c, I.mem_pow_zero _⟩ := by
      change φAG (MvPolynomial.map (algebraMap k (R ⧸ I)) (C c)) = _
      rw [map_C, ← algebraMap_eq, AlgHom.commutes,
        show algebraMap k (R ⧸ I) c = Ideal.Quotient.mk I (algebraMap k R c) from rfl,
        Ideal.AssociatedGraded.algebraMap_quotient_mk,
        ← Ideal.AssociatedGraded.mk_zero ⟨algebraMap k R c, I.mem_pow_zero _⟩]
    rw [hCc]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of u z =>
      have h1 : c • DirectSum.of (I.adicFiltration R).GradedPiece u z =
          DirectSum.of (I.adicFiltration R).GradedPiece u (c • z) := by
        rw [← DirectSum.lof_eq_of k, ← map_smul, DirectSum.lof_eq_of]
      have he_of : ∀ (v : ℕ) (w : (I.adicFiltration R).GradedPiece v),
          eAG (DirectSum.of _ v w) =
            DirectSum.of I.GradedPiece v (I.adicFiltrationGradedPieceEquiv v w) := fun v w ↦ by
        rw [← DirectSum.lof_eq_of R, I.adicFiltrationAssociatedGradedEquiv_lof, DirectSum.lof_eq_of]
      rw [h1, he_of, he_of]
      have hlin : I.adicFiltrationGradedPieceEquiv u (c • z) =
          c • I.adicFiltrationGradedPieceEquiv u z :=
        ((I.adicFiltrationGradedPieceEquiv u).restrictScalars k).map_smul c z
      rw [hlin]
      induction hk : I.adicFiltrationGradedPieceEquiv u z using
          Submodule.Quotient.induction_on with | _ x =>
      conv_rhs =>
        rw [← Ideal.AssociatedGraded.mk_apply, Ideal.AssociatedGraded.mk_mul_mk,
          Ideal.AssociatedGraded.mk_congr (Nat.zero_add u), Ideal.AssociatedGraded.mk_apply]
      refine congrArg (DirectSum.of I.GradedPiece u) ?_
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Algebra.smul_def c (x : R)))
    | add _ _ hx₁ hx₂ => rw [smul_add, map_add, map_add, mul_add, hx₁, hx₂]
  let instModA : Module (MvPolynomial (Fin r) k) A :=
    { smul := fun p x ↦ eAG.symm (ψ p * eAG x)
      one_smul := fun x ↦ by change eAG.symm (ψ 1 * eAG x) = x; simp
      mul_smul := fun p q x ↦ by
        change eAG.symm (ψ (p * q) * eAG x) = eAG.symm (ψ p * eAG (eAG.symm (ψ q * eAG x)))
        simp [map_mul, mul_assoc]
      smul_zero := fun p ↦ by change eAG.symm (ψ p * eAG 0) = 0; simp
      smul_add := fun p x y ↦ by
        change eAG.symm (ψ p * eAG (x + y)) = eAG.symm (ψ p * eAG x) + eAG.symm (ψ p * eAG y)
        simp [mul_add]
      add_smul := fun p q x ↦ by
        change eAG.symm (ψ (p + q) * eAG x) = eAG.symm (ψ p * eAG x) + eAG.symm (ψ q * eAG x)
        simp [map_add, add_mul]
      zero_smul := fun x ↦ by change eAG.symm (ψ 0 * eAG x) = 0; simp }
  have instTowerA : @IsScalarTower k (MvPolynomial (Fin r) k) A _ instModA.toSMul _ :=
    ⟨fun c p x ↦ eAG.injective <| by
      change eAG (eAG.symm (ψ (c • p) * eAG x)) = eAG (c • eAG.symm (ψ p * eAG x))
      rw [eAG.apply_symm_apply, heAG_smul, eAG.apply_symm_apply, smul_eq_C_mul, map_mul,
        mul_assoc]⟩
  let 𝓜 : ℕ → Submodule k A := DirectSum.summand k (I.adicFiltration R).GradedPiece
  have hSmul : ∀ d u : ℕ, ∀ p ∈ homogeneousSubmodule (Fin r) k d,
      ∀ z ∈ 𝓜 u, @SMul.smul (MvPolynomial (Fin r) k) A instModA.toSMul p z ∈ 𝓜 (d + u) :=
    fun d u p hp z hz ↦ by
      have hψp : ψ p = DirectSum.of I.GradedPiece d (ψ p d) :=
        Ideal.AssociatedGraded.mvPolynomialHom_of_isHomogeneous ha_mem
          (((mem_homogeneousSubmodule d p).mp hp).map (algebraMap k (R ⧸ I)))
      obtain ⟨w, rfl⟩ := DirectSum.mem_summand.mp hz
      change eAG.symm (ψ p * eAG (DirectSum.of _ u w)) ∈ 𝓜 (d + u)
      have hew : eAG (DirectSum.of _ u w) =
          DirectSum.of I.GradedPiece u (I.adicFiltrationGradedPieceEquiv u w) := by
        rw [← DirectSum.lof_eq_of R, I.adicFiltrationAssociatedGradedEquiv_lof, DirectSum.lof_eq_of]
      rw [hψp, hew, DirectSum.of_mul_of, ← DirectSum.lof_eq_of R,
        I.adicFiltrationAssociatedGradedEquiv_symm_lof, DirectSum.lof_eq_of]
      exact DirectSum.of_mem_summand (d + u) _
  have hFG : @Module.Finite (MvPolynomial (Fin r) k) A _ _ instModA := by
    let _ : Module (MvPolynomial (Fin r) k) A := instModA
    obtain ⟨B, hB⟩ := Module.finite_def.mp hFinI0
    let gen : Finset A := B.image fun b ↦ eAG.symm (algebraMap (R ⧸ I) G b)
    refine Module.finite_def.mpr ⟨gen, top_unique fun x hx ↦ ?_⟩
    obtain ⟨P, hP⟩ := Ideal.AssociatedGraded.mvPolynomialHom_surjective ha_mem ha_span (eAG x)
    rw [← eAG.symm_apply_apply x, ← hP]; clear hx hP
    induction P using MvPolynomial.induction_on' with
    | monomial α a =>
      refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add]; exact add_mem h₁ h₂)
        (fun c a₀ _ ha₀ ↦ ?_) (hB ▸ Submodule.mem_top : a ∈ Submodule.span k (B : Set (R ⧸ I)))
      · have hsplit : (monomial α b : MvPolynomial (Fin r) (R ⧸ I)) =
            MvPolynomial.map (algebraMap k (R ⧸ I)) (monomial α 1) * C b := by
          rw [mul_comm, map_monomial, map_one, C_mul_monomial, mul_one]
        have hCb : φAG (C b) = algebraMap (R ⧸ I) G b := by
          rw [← algebraMap_eq, AlgHom.commutes]
        rw [hsplit, map_mul, hCb]
        have hact : eAG.symm (ψ (monomial α 1) * algebraMap (R ⧸ I) G b) =
            (monomial α (1 : k)) • eAG.symm (algebraMap (R ⧸ I) G b) := by
          change eAG.symm _ = eAG.symm (ψ (monomial α 1) * eAG (eAG.symm _))
          rw [eAG.apply_symm_apply]
        exact hact ▸ Submodule.smul_mem _ (monomial α (1 : k))
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb)))
      · have hsc : (monomial α (c • a₀) : MvPolynomial (Fin r) (R ⧸ I)) =
            MvPolynomial.map (algebraMap k (R ⧸ I)) (C c) * monomial α a₀ := by
          rw [map_C, C_mul_monomial, Algebra.smul_def]
        rw [hsc, map_mul]
        have hact : eAG.symm (ψ (C c) * φAG (monomial α a₀)) =
            (C c : MvPolynomial (Fin r) k) • eAG.symm (φAG (monomial α a₀)) := by
          change eAG.symm _ = eAG.symm (ψ (C c) * eAG (eAG.symm _))
          rw [eAG.apply_symm_apply]
        exact hact ▸ Submodule.smul_mem _ (C c) ha₀
    | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  let fSum : ∀ u : ℕ, I.GradedPiece u →ₗ[k] 𝓜 u := fun u ↦
    ((DirectSum.lof k ℕ (I.adicFiltration R).GradedPiece u).comp
      ((I.adicFiltrationGradedPieceEquiv u).symm.toLinearMap.restrictScalars k)).codRestrict
      (𝓜 u) fun z ↦ DirectSum.lof_mem_summand u _
  have hfSum_bij : ∀ u : ℕ, Function.Bijective (fSum u) := fun u ↦
    ⟨fun a b hab ↦ (I.adicFiltrationGradedPieceEquiv u).symm.injective
        (DirectSum.of_injective u (congrArg Subtype.val hab :)),
      fun ⟨y, hy⟩ ↦ let ⟨w, hw⟩ := DirectSum.mem_summand.mp hy
        ⟨I.adicFiltrationGradedPieceEquiv u w, Subtype.ext <| by
          change DirectSum.of _ u ((I.adicFiltrationGradedPieceEquiv u).symm _) = y
          simpa using hw⟩⟩
  let eSum : ∀ u : ℕ, I.GradedPiece u ≃ₗ[k] 𝓜 u := fun u ↦
    LinearEquiv.ofBijective (fSum u) (hfSum_bij u)
  have hFin𝓜 : ∀ u : ℕ, Module.Finite k (𝓜 u) := fun u ↦
    have := hFinPieceI u
    Module.Finite.of_surjective (fSum u) (hfSum_bij u).2
  obtain ⟨P, hP⟩ := @exists_polynomial_hilbertSeries_gradedModule k _ r A
    (inferInstance : AddCommGroup A) (inferInstance : Module k A) instModA instTowerA 𝓜
    DirectSum.isInternal_summand hSmul hFG hFin𝓜
  have hfin_eq : ∀ u : ℕ, Module.finrank k (𝓜 u) = Module.finrank k (I.GradedPiece u) :=
    fun u ↦ (eSum u).finrank_eq.symm
  simp_rw [hfin_eq] at hP; exact ⟨r, P, hP⟩

private lemma exists_hilbertBinomEval_of_mul_one_sub_pow_eq :
    ∀ {r : ℕ} {a : ℕ → ℤ} {P : Polynomial ℤ},
      PowerSeries.mk a * (1 - PowerSeries.X : PowerSeries ℤ) ^ (r + 1) = ↑P →
      ∃ (e : ℕ → ℤ) (U₀ : ℕ), ∀ u ≥ U₀, a u = Ideal.Filtration.hilbertBinomEval r e u
  | 0, a, P, hP => by
    have hstep : ∀ u ≥ P.natDegree + 1, a (u + 1) = a u := fun u hu ↦ by
      have hc := congrArg (PowerSeries.coeff (u + 1)) hP
      rw [pow_one, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mk, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hc
      omega
    refine ⟨fun _ ↦ a (P.natDegree + 1), P.natDegree + 1, fun u hu ↦ ?_⟩
    rw [Ideal.Filtration.hilbertBinomEval_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu; clear hu
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc]
      exact (hstep (P.natDegree + 1 + m) (Nat.le_add_right _ m)).trans ih
  | r + 1, a, P, hP => by
    let b : ℕ → ℤ := fun u ↦ PowerSeries.coeff u (PowerSeries.mk a * (1 - PowerSeries.X))
    have hb_mk : PowerSeries.mk b = PowerSeries.mk a * (1 - PowerSeries.X) := by ext u; simp [b]
    have hbP : PowerSeries.mk b * (1 - PowerSeries.X : PowerSeries ℤ) ^ (r + 1) = ↑P := by
      rw [hb_mk, mul_assoc, ← pow_succ']; exact hP
    obtain ⟨e₀, U₀, hU₀⟩ := exists_hilbertBinomEval_of_mul_one_sub_pow_eq hbP
    let S : ℤ := ∑ i ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ i * e₀ i * (Nat.choose (U₀ + (r + 1) - i) (r + 1 - i) : ℤ)
    let e : ℕ → ℤ := fun i ↦ if i ≤ r then e₀ i else (-1 : ℤ) ^ (r + 1) * (a U₀ - S)
    have he_le : ∀ i ≤ r, e i = e₀ i := fun i hi ↦ by simp [e, hi]
    refine ⟨e, U₀, fun u hu ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu; clear hu
    induction m with
    | zero =>
      rw [Nat.add_zero, Ideal.Filtration.hilbertBinomEval_succ_apply]
      have hsum : (∑ i ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (U₀ + (r + 1) - i) (r + 1 - i) : ℤ)) = S :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [he_le i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      have he_top : e (r + 1) = (-1 : ℤ) ^ (r + 1) * (a U₀ - S) := by simp [e]
      rw [hsum, he_top, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
        add_sub_cancel]
    | succ m ih =>
      rw [← add_assoc]
      have hdiff_a : a (U₀ + m + 1) - a (U₀ + m) = b (U₀ + m + 1) := by
        simp [b, mul_sub, PowerSeries.coeff_succ_mul_X]
      have hdiff_h := Ideal.Filtration.hilbertBinomEval_succ_sub r e (U₀ + m)
      have hb_eval : b (U₀ + m + 1) = Ideal.Filtration.hilbertBinomEval r e (U₀ + m + 1) :=
        (hU₀ (U₀ + m + 1) (by omega)).trans
          (Ideal.Filtration.hilbertBinomEval_congr (fun i hi ↦ (he_le i hi).symm) _)
      linarith

private lemma choose_le_add_one_pow : ∀ (l m : ℕ), Nat.choose m l ≤ (m + 1) ^ l
  | 0, _ => by simp
  | l + 1, 0 => by simp
  | l + 1, m + 1 => calc
      Nat.choose (m + 1) (l + 1)
          ≤ Nat.choose (m + 1) (l + 1) * (l + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos l)
      _ = (m + 1) * Nat.choose m l := (Nat.add_one_mul_choose_eq m l).symm
      _ ≤ (m + 2) * (m + 1) ^ l := Nat.mul_le_mul (by omega) (choose_le_add_one_pow l m)
      _ ≤ (m + 2) * (m + 2) ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) l)
      _ = (m + 1 + 1) ^ (l + 1) := (pow_succ' _ _).symm

private lemma add_one_pow_le_factorial_mul_choose :
    ∀ (m u : ℕ), (u + 1) ^ m ≤ m.factorial * Nat.choose (u + m) m
  | 0, _ => by simp
  | m + 1, u => calc
      (u + 1) ^ (m + 1) = (u + 1) * (u + 1) ^ m := pow_succ' (u + 1) m
      _ ≤ (u + m + 1) * (m.factorial * Nat.choose (u + m) m) :=
          Nat.mul_le_mul (by omega) (add_one_pow_le_factorial_mul_choose m u)
      _ = m.factorial * ((u + m + 1) * Nat.choose (u + m) m) := by ring
      _ = (m + 1).factorial * Nat.choose (u + (m + 1)) (m + 1) := by
          rw [Nat.add_one_mul_choose_eq (u + m) m, Nat.factorial_succ,
            show u + (m + 1) = u + m + 1 by omega]; ring

private lemma not_eventually_choose_add_succ_le_pow (d C U₀ : ℕ) :
    ¬ ∀ u ≥ U₀, (Nat.choose (u + d + 1) (d + 1) : ℤ) ≤ (C : ℤ) * ((u + d + 2 : ℕ) : ℤ) ^ d := by
  intro h
  let K : ℕ := (d + 1).factorial * C * 2 ^ d
  let u : ℕ := max U₀ (max (d + 1) K)
  have hud : d + 1 ≤ u := le_trans (le_max_left _ _) (le_max_right _ _)
  have huK : K < u + 1 := Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))
  have hnat : Nat.choose (u + d + 1) (d + 1) ≤ C * (u + d + 2) ^ d :=
    by exact_mod_cast h u (le_max_left _ _)
  have hpow : (u + d + 2) ^ d ≤ 2 ^ d * (u + 1) ^ d :=
    (Nat.pow_le_pow_left (by omega : u + d + 2 ≤ 2 * (u + 1)) d).trans_eq (mul_pow 2 (u + 1) d)
  have hlow : (u + 1) ^ (d + 1) ≤ K * (u + 1) ^ d := calc
    (u + 1) ^ (d + 1)
        ≤ (d + 1).factorial * Nat.choose (u + (d + 1)) (d + 1) :=
          add_one_pow_le_factorial_mul_choose (d + 1) u
    _ = (d + 1).factorial * Nat.choose (u + d + 1) (d + 1) := by
          rw [show u + (d + 1) = u + d + 1 by omega]
    _ ≤ (d + 1).factorial * (C * (u + d + 2) ^ d) := Nat.mul_le_mul_left _ hnat
    _ ≤ (d + 1).factorial * (C * (2 ^ d * (u + 1) ^ d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    _ = K * (u + 1) ^ d := by dsimp only [K]; ring
  have hstrict : K * (u + 1) ^ d < (u + 1) ^ (d + 1) :=
    pow_succ' (u + 1) d ▸ Nat.mul_lt_mul_of_pos_right huK (Nat.pow_pos (Nat.succ_pos u))
  omega

private lemma hilbertBinomEval_succ_head (d : ℕ) (c : ℕ → ℤ) (u : ℕ) :
    Ideal.Filtration.hilbertBinomEval (d + 1) c u =
      c 0 * (Nat.choose (u + d + 1) (d + 1) : ℤ) -
        Ideal.Filtration.hilbertBinomEval d (fun j ↦ c (j + 1)) u := by
  rw [Ideal.Filtration.hilbertBinomEval_def, Finset.sum_range_succ',
    Ideal.Filtration.hilbertBinomEval_def]
  simp only [pow_zero, one_mul, Nat.sub_zero, show u + (d + 1) = u + d + 1 by omega]
  have hsum : (∑ k ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (k + 1) * c (k + 1) * (Nat.choose (u + d + 1 - (k + 1)) (d + 1 - (k + 1)) : ℤ)) =
      - ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * c (k + 1) * (Nat.choose (u + d - k) (d - k) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', show u + d + 1 - (k + 1) = u + d - k by omega,
      show d + 1 - (k + 1) = d - k by omega]; ring
  rw [hsum]; ring

private lemma abs_hilbertBinomEval_le (d : ℕ) (c : ℕ → ℤ) (u : ℕ) :
    |Ideal.Filtration.hilbertBinomEval d c u| ≤
      ((∑ j ∈ Finset.range (d + 1), (c j).natAbs : ℕ) : ℤ) * ((u + d + 2 : ℕ) : ℤ) ^ d := by
  rw [Ideal.Filtration.hilbertBinomEval_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  push_cast; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Int.abs_eq_natAbs,
    abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hch : Nat.choose (u + d - j) (d - j) ≤ (u + d + 2) ^ d :=
    ((choose_le_add_one_pow (d - j) (u + d - j)).trans
      (Nat.pow_le_pow_left (by omega) (d - j))).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact_mod_cast hch

private lemma adic_hilbertSeries_mul_one_sub_X {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] :
    PowerSeries.mk (fun u ↦ (Module.finrank k (MvPolynomial (Fin n) k ⧸ I ^ (u + 1)) : ℤ)) *
      (1 - PowerSeries.X) =
      PowerSeries.mk (fun u ↦ (Module.finrank k (I.GradedPiece u) : ℤ)) := by
  let R := MvPolynomial (Fin n) k; let F := I.adicFiltration R
  ext v; cases v with
  | zero =>
    simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_zero_mul_X,
      sub_zero]
    have h0 : Module.finrank k (R ⧸ I ^ 1) = Module.finrank k (I.GradedPiece 0) :=
      ((Submodule.quotEquivOfEq (I ^ 1) I (pow_one I)).restrictScalars k).finrank_eq.trans
        ((I.gradedPieceZeroEquiv.restrictScalars k).finrank_eq).symm
    exact_mod_cast h0
  | succ u =>
    simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X]
    have := isArtinianRing_quotient_pow hI (u + 2)
    have _ : FiniteDimensional k (F.LComponent (u + 1)) := by
      change FiniteDimensional k (R ⧸ F.N (u + 2))
      rw [I.adicFiltration_ring_N (u + 2)]
      exact finiteDimensional_quotient_of_isArtinianRing
        (isHomogeneous_pow_of_isHomogeneous hI (u + 2))
    let ιk : F.GradedPiece (u + 1) →ₗ[k] F.LComponent (u + 1) :=
      (F.gradedToLComponent (u + 1)).restrictScalars k
    let πk : F.LComponent (u + 1) →ₗ[k] R ⧸ F.N (u + 1) := (F.lProj (u + 1)).restrictScalars k
    have hexk : LinearMap.range ιk = LinearMap.ker πk :=
      Submodule.ext fun z ↦ SetLike.ext_iff.mp (F.range_gradedToLComponent_eq_ker_lProj (u + 1)) z
    have hker_quot := Submodule.finrank_quotient_add_finrank (LinearMap.ker πk)
    have hquot_eq : Module.finrank k (F.LComponent (u + 1) ⧸ LinearMap.ker πk) =
        Module.finrank k (R ⧸ I ^ (u + 1)) := by
      have hrng : LinearMap.range πk = ⊤ :=
        LinearMap.range_eq_top.mpr (F.lProj_surjective (u + 1))
      have heq1 := ((LinearMap.quotKerEquivRange πk).trans (LinearEquiv.ofTop _ hrng)).finrank_eq
      have eqN := I.adicFiltration_ring_N (u + 1)
      exact heq1.trans ((Submodule.quotEquivOfEq _ _ eqN).restrictScalars k).finrank_eq
    have hrng_eq : Module.finrank k (LinearMap.range ιk) =
        Module.finrank k (I.GradedPiece (u + 1)) :=
      (LinearEquiv.ofInjective ιk (F.gradedToLComponent_injective (u + 1))).symm.finrank_eq.trans
        ((I.adicFiltrationGradedPieceEquiv (u + 1)).restrictScalars k).finrank_eq
    have hL_eq : Module.finrank k (F.LComponent (u + 1)) = Module.finrank k (R ⧸ I ^ (u + 2)) :=
      ((Submodule.quotEquivOfEq _ _ (I.adicFiltration_ring_N (u + 2))).restrictScalars k).finrank_eq
    rw [hquot_eq, ← hexk, hrng_eq, hL_eq] at hker_quot
    change (Module.finrank k (R ⧸ I ^ (u + 2)) : ℤ) -
        (Module.finrank k (R ⧸ I ^ (u + 1)) : ℤ) =
      (Module.finrank k (I.GradedPiece (u + 1)) : ℤ)
    omega

private lemma exists_hilbertBinomEval_of_bound {a : ℕ → ℤ} {n B₀ : ℕ}
    (ha_nonneg : ∀ u : ℕ, 0 ≤ a u)
    (ha_upper : ∀ u : ℕ, a u ≤ (B₀ : ℤ) * ((u + n + 2 : ℕ) : ℤ) ^ n) :
    ∀ m : ℕ,
      (∃ (c : ℕ → ℤ) (V₀ : ℕ), ∀ u ≥ V₀, a u = Ideal.Filtration.hilbertBinomEval (n + m) c u) →
      ∃ (e : ℕ → ℤ) (W₀ : ℕ), ∀ u ≥ W₀, a u = Ideal.Filtration.hilbertBinomEval n e u
  | 0, ⟨c, V₀, hV₀⟩ => ⟨c, V₀, hV₀⟩
  | m + 1, ⟨c, V₀, hV₀⟩ => by
    let d := n + m
    have hc0 : c 0 = 0 := by
      by_contra hne
      have habs_pos : 1 ≤ |c 0| := Int.one_le_abs hne
      let B₁ : ℕ := ∑ j ∈ Finset.range (d + 1), (c (j + 1)).natAbs
      let C : ℕ := B₀ + B₁
      refine not_eventually_choose_add_succ_le_pow d C V₀ fun u hu ↦ ?_
      have hau := hV₀ u hu
      rw [show n + (m + 1) = d + 1 by omega, hilbertBinomEval_succ_head d c u] at hau
      have h1 : |c 0| * (Nat.choose (u + d + 1) (d + 1) : ℤ) ≤
          a u + |Ideal.Filtration.hilbertBinomEval d (fun j ↦ c (j + 1)) u| := by
        have heq : c 0 * (Nat.choose (u + d + 1) (d + 1) : ℤ) =
            a u + Ideal.Filtration.hilbertBinomEval d (fun j ↦ c (j + 1)) u := by linarith
        have habs := abs_add_le (a u) (Ideal.Filtration.hilbertBinomEval d (fun j ↦ c (j + 1)) u)
        have hch_abs : |(Nat.choose (u + d + 1) (d + 1) : ℤ)| =
            (Nat.choose (u + d + 1) (d + 1) : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [← heq, abs_mul, hch_abs, abs_of_nonneg (ha_nonneg u)] at habs
        exact habs
      have hch_le : (Nat.choose (u + d + 1) (d + 1) : ℤ) ≤
          |c 0| * (Nat.choose (u + d + 1) (d + 1) : ℤ) := by
        nlinarith [Nat.cast_nonneg (α := ℤ) (Nat.choose (u + d + 1) (d + 1))]
      have hau_le : a u ≤ (B₀ : ℤ) * ((u + d + 2 : ℕ) : ℤ) ^ d := by
        refine (ha_upper u).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have hpow_nat : (u + n + 2) ^ n ≤ (u + d + 2) ^ d :=
          (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hpow_nat
      calc
        (Nat.choose (u + d + 1) (d + 1) : ℤ)
            ≤ a u + |Ideal.Filtration.hilbertBinomEval d (fun j ↦ c (j + 1)) u| := hch_le.trans h1
        _ ≤ (B₀ : ℤ) * ((u + d + 2 : ℕ) : ℤ) ^ d + (B₁ : ℤ) * ((u + d + 2 : ℕ) : ℤ) ^ d :=
            add_le_add hau_le (abs_hilbertBinomEval_le d (fun j ↦ c (j + 1)) u)
        _ = (C : ℤ) * ((u + d + 2 : ℕ) : ℤ) ^ d := by push_cast [C]; ring
    refine exists_hilbertBinomEval_of_bound ha_nonneg ha_upper m ⟨fun j ↦ - c (j + 1), V₀,
      fun u hu ↦ ?_⟩
    have hau := hV₀ u hu
    rw [show n + (m + 1) = d + 1 by omega, hilbertBinomEval_succ_head d c u, hc0, zero_mul,
      zero_sub] at hau
    rw [hau, Ideal.Filtration.hilbertBinomEval_def, Ideal.Filtration.hilbertBinomEval_def,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Pierre Samuel's Hilbert–Samuel polynomial theorem for graded Artinian ideals**: over any field
`k` and for any `n : ℕ`, if `I` is a homogeneous ideal of `MvPolynomial (Fin n) k` with Artinian
quotient, then the `I`-adic filtration on `MvPolynomial (Fin n) k` admits degree-`n` binomial
Hilbert coefficients. -/
theorem exists_hasHilbertCoeffs_adicFiltration {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] :
    ∃ e : ℕ → ℤ, (I.adicFiltration (MvPolynomial (Fin n) k)).HasHilbertCoeffs n e := by
  obtain ⟨N₀, hN₀⟩ := (isArtinianRing_quotient_iff_exists_pow_idealOfVars_le hI).mp inferInstance
  let N := max N₀ 1
  have hN : idealOfVars (Fin n) k ^ N ≤ I := (Ideal.pow_le_pow_right (le_max_left N₀ 1)).trans hN₀
  have hNs : ∀ u : ℕ, idealOfVars (Fin n) k ^ (N * (u + 1)) ≤ I ^ (u + 1) := fun u ↦
    pow_mul (idealOfVars (Fin n) k) N (u + 1) ▸ Ideal.pow_right_mono hN (u + 1)
  have hlen_pow : ∀ u : ℕ,
      Module.length (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin n) k ⧸ (I.adicFiltration (MvPolynomial (Fin n) k)).N (u + 1)) =
      (Module.finrank k (MvPolynomial (Fin n) k ⧸ I ^ (u + 1)) : ℕ∞) := fun u ↦ by
    rw [I.adicFiltration_ring_N (u + 1)]
    exact length_quotient_eq_finrank_of_pow_idealOfVars_le (hNs u)
  obtain ⟨r₀, P₀, hP₀⟩ := exists_polynomial_hilbertSeries_associatedGraded hI
  let r := max r₀ n
  let P₁ : Polynomial ℤ := P₀ * (1 - Polynomial.X : Polynomial ℤ) ^ (r - r₀)
  have haP :
      PowerSeries.mk (fun u ↦ (Module.finrank k (MvPolynomial (Fin n) k ⧸ I ^ (u + 1)) : ℤ)) *
        (1 - PowerSeries.X : PowerSeries ℤ) ^ (r + 1) = ↑P₁ := by
    calc
      PowerSeries.mk (fun u ↦ (Module.finrank k (MvPolynomial (Fin n) k ⧸ I ^ (u + 1)) : ℤ)) *
          (1 - PowerSeries.X : PowerSeries ℤ) ^ (r + 1)
          = (PowerSeries.mk
                (fun u ↦ (Module.finrank k (MvPolynomial (Fin n) k ⧸ I ^ (u + 1)) : ℤ)) *
              (1 - PowerSeries.X)) *
              (1 - PowerSeries.X : PowerSeries ℤ) ^ r₀ *
              (1 - PowerSeries.X : PowerSeries ℤ) ^ (r - r₀) := by
            rw [mul_assoc _ (1 - PowerSeries.X), ← pow_succ', mul_assoc, ← pow_add,
              show r₀ + 1 + (r - r₀) = r + 1 by omega]
      _ = (P₀ : PowerSeries ℤ) * (1 - PowerSeries.X : PowerSeries ℤ) ^ (r - r₀) := by
          rw [adic_hilbertSeries_mul_one_sub_X hI, hP₀]
      _ = ↑P₁ := by
          simp only [P₁, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
            Polynomial.coe_one, Polynomial.coe_X]
  obtain ⟨e_r, U₀, hU₀⟩ := exists_hilbertBinomEval_of_mul_one_sub_pow_eq haP
  have ha_upper : ∀ u : ℕ,
      (Module.finrank k (MvPolynomial (Fin n) k ⧸ I ^ (u + 1)) : ℤ) ≤
        (((N + n) ^ n : ℕ) : ℤ) * ((u + n + 2 : ℕ) : ℤ) ^ n := fun u ↦ by
    have := finiteDimensional_quotient_of_pow_idealOfVars_le (le_rfl :
      idealOfVars (Fin n) k ^ (N * (u + 1)) ≤ idealOfVars (Fin n) k ^ (N * (u + 1)))
    have hdim_le := LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.factorₐ k (hNs u)).toLinearMap)
      (Ideal.Quotient.factor_surjective (hNs u))
    have hNpos : 1 ≤ N * (u + 1) :=
      Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) (Nat.succ_pos u)
    rw [finrank_quotient_idealOfVars_pow hNpos] at hdim_le
    have hbase : N * (u + 1) - 1 + n + 1 ≤ (N + n) * (u + n + 2) := by
      rw [show N * (u + 1) - 1 + n + 1 = N * (u + 1) + n by omega]
      calc N * (u + 1) + n ≤ N * (u + n + 2) + n * (u + n + 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left N (by omega))
              (Nat.le_mul_of_pos_right n (by omega))
        _ = (N + n) * (u + n + 2) := (Nat.add_mul N n _).symm
    have hch : Nat.choose (N * (u + 1) - 1 + n) n ≤ (N + n) ^ n * (u + n + 2) ^ n :=
      ((choose_le_add_one_pow n _).trans (Nat.pow_le_pow_left hbase n)).trans_eq (mul_pow _ _ _)
    exact_mod_cast hdim_le.trans hch
  obtain ⟨e, W₀, hW₀⟩ := exists_hilbertBinomEval_of_bound (fun _ ↦ Nat.cast_nonneg _) ha_upper
    (r - n) ⟨e_r, U₀, fun u hu ↦ by rw [show n + (r - n) = r by omega]; exact hU₀ u hu⟩
  exact ⟨e, Ideal.Filtration.hasHilbertCoeffs_iff _ _ _ |>.mpr
    ⟨fun u ↦ hlen_pow u ▸ ENat.natCast_ne_top _, W₀, fun u hu ↦ by
      rw [hlen_pow u, ENat.toNat_natCast]; exact hW₀ u hu⟩⟩

/-- For a homogeneous ideal `I` of `MvPolynomial (Fin n) k` with Artinian quotient, the canonical
coefficient sequence `(I.adicFiltration (MvPolynomial (Fin n) k)).hilbertCoeff n` satisfies
`HasHilbertCoeffs n`. -/
theorem hasHilbertCoeffs_adicFiltration {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] :
    (I.adicFiltration (MvPolynomial (Fin n) k)).HasHilbertCoeffs n
      ((I.adicFiltration (MvPolynomial (Fin n) k)).hilbertCoeff n) :=
  let ⟨_, he⟩ := exists_hasHilbertCoeffs_adicFiltration hI
  he.congr_coeff fun _ hi ↦ (he.hilbertCoeff_eq hi).symm

/-- **Multiplicity positivity**: for a proper homogeneous ideal `I ≠ ⊤` of `MvPolynomial (Fin n) k`
with Artinian quotient, the Hilbert–Samuel multiplicity `e_0(I)` satisfies `1 ≤ e_0(I)`. -/
theorem hilbertCoeff_zero_adicFiltration_pos {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] (hne : I ≠ ⊤) :
    1 ≤ (I.adicFiltration (MvPolynomial (Fin n) k)).hilbertCoeff n 0 := by
  let R := MvPolynomial (Fin n) k; let F := I.adicFiltration R
  obtain ⟨U₀, hU₀⟩ := (hasHilbertCoeffs_adicFiltration hI).exists_natCast_toNat_eq
  have hI_le_vars : I ≤ idealOfVars (Fin n) k := fun p hp ↦ by
    rw [← ker_constantCoeff, RingHom.mem_ker]; by_contra hc
    have h0 : C (constantCoeff p) ∈ I :=
      constantCoeff_eq p ▸ homogeneousComponent_zero p ▸ homogeneousComponent_mem_of_mem hI hp 0
    have h1 : (1 : R) ∈ I := by
      have hmul := I.mul_mem_left (C (constantCoeff p)⁻¹) h0
      rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at hmul
    exact hne (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
  have hlow : ∀ u : ℕ, (Nat.choose (u + n) n : ℤ) ≤
      ((Module.length R (R ⧸ F.N (u + 1))).toNat : ℤ) := fun u ↦ by
    have := isArtinianRing_quotient_pow hI (u + 1)
    have hhom_pow := isHomogeneous_pow_of_isHomogeneous hI (u + 1)
    rw [I.adicFiltration_ring_N (u + 1), toNat_length_quotient_eq_finrank hhom_pow]
    have hpow_le := Ideal.pow_right_mono hI_le_vars (u + 1)
    have := finiteDimensional_quotient_of_isArtinianRing hhom_pow
    have hdim := LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.factorₐ k hpow_le).toLinearMap)
      (Ideal.Quotient.factor_surjective hpow_le)
    rw [finrank_quotient_idealOfVars_pow (Nat.succ_pos u), Nat.succ_sub_one] at hdim
    exact_mod_cast hdim
  cases n with
  | zero =>
    simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one,
      Ideal.Filtration.hilbertBinomEval_zero] using (hlow U₀).trans_eq (hU₀ U₀ le_rfl)
  | succ d =>
    by_contra hle0; push Not at hle0
    let c := (I.adicFiltration (MvPolynomial (Fin (d + 1)) k)).hilbertCoeff (d + 1)
    have hc_le0 : c 0 ≤ 0 := by change (I.adicFiltration _).hilbertCoeff (d + 1) 0 ≤ 0; omega
    let B₁ : ℕ := ∑ j ∈ Finset.range (d + 1), (c (j + 1)).natAbs
    refine not_eventually_choose_add_succ_le_pow d B₁ U₀ fun u hu ↦ ?_
    have heval := (hU₀ u hu).trans (hilbertBinomEval_succ_head d c u)
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hc_le0
      (Nat.cast_nonneg (α := ℤ) (Nat.choose (u + d + 1) (d + 1)))
    have hbound1 : (Nat.choose (u + d + 1) (d + 1) : ℤ) ≤
        |Ideal.Filtration.hilbertBinomEval d (fun j ↦ c (j + 1)) u| := by
      have hlu := hlow u; rw [show u + (d + 1) = u + d + 1 by omega] at hlu
      have := neg_le_abs (Ideal.Filtration.hilbertBinomEval d (fun j ↦ c (j + 1)) u); linarith
    exact hbound1.trans (abs_hilbertBinomEval_le d (fun j ↦ c (j + 1)) u)

end MvPolynomial

end SamuelHilbertSamuel

/-! ### 3. Veronese square Hilbert–Samuel polynomial and Hilbert coefficients -/

section VeroneseSquare

namespace Ideal.Filtration

/-- Closed-form Hilbert coefficient sequence
`v_{n, j} = if 2 * j ≤ n then Nat.choose (n - j) j * 2 ^ (n - 2 * j) else 0` of the Veronese
square `idealOfVars (Fin n) k ^ 2`. -/
def veroneseHilbertCoeff (n j : ℕ) : ℤ :=
  if 2 * j ≤ n then (Nat.choose (n - j) j : ℤ) * (2 : ℤ) ^ (n - 2 * j) else 0

/-- Definitional unfolding of `Ideal.Filtration.veroneseHilbertCoeff`. -/
lemma veroneseHilbertCoeff_def (n j : ℕ) :
    veroneseHilbertCoeff n j =
      if 2 * j ≤ n then (Nat.choose (n - j) j : ℤ) * (2 : ℤ) ^ (n - 2 * j) else 0 := (rfl)

@[simp, grind =]
theorem veroneseHilbertCoeff_of_le {n j : ℕ} (h : 2 * j ≤ n) :
    veroneseHilbertCoeff n j = (Nat.choose (n - j) j : ℤ) * (2 : ℤ) ^ (n - 2 * j) := by
  rw [veroneseHilbertCoeff_def, ite_eq_left_iff]; exact fun hnot ↦ absurd h hnot

@[simp, grind =]
theorem veroneseHilbertCoeff_of_gt {n j : ℕ} (h : n < 2 * j) :
    veroneseHilbertCoeff n j = 0 := by
  rw [veroneseHilbertCoeff_def, ite_eq_right_iff]; intro hle; omega

private lemma veroneseHilbertCoeff_succ_succ_zero (n : ℕ) :
    veroneseHilbertCoeff (n + 2) 0 = 2 * veroneseHilbertCoeff (n + 1) 0 := by simp [pow_succ']

private lemma veroneseHilbertCoeff_succ_succ (n k : ℕ) :
    veroneseHilbertCoeff (n + 2) (k + 1) =
      2 * veroneseHilbertCoeff (n + 1) (k + 1) + veroneseHilbertCoeff n k := by
  by_cases hk : 2 * k ≤ n
  · rw [veroneseHilbertCoeff_of_le (by omega), veroneseHilbertCoeff_of_le hk,
      show n + 2 - (k + 1) = (n - k) + 1 by omega, show n + 2 - 2 * (k + 1) = n - 2 * k by omega,
      Nat.choose_succ_succ (n - k) k, Nat.cast_add, add_mul, add_comm]
    congr 1
    by_cases hk1 : 2 * (k + 1) ≤ n + 1
    · rw [veroneseHilbertCoeff_of_le hk1, show n + 1 - (k + 1) = n - k by omega,
        show n - 2 * k = (n + 1 - 2 * (k + 1)) + 1 by omega, pow_succ']; ring
    · rw [veroneseHilbertCoeff_of_gt (Nat.lt_of_not_ge hk1), show n - k = k by omega,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, zero_mul, mul_zero]
  · rw [veroneseHilbertCoeff_of_gt (by omega), veroneseHilbertCoeff_of_gt (by omega),
      veroneseHilbertCoeff_of_gt (Nat.lt_of_not_ge hk)]; ring

private lemma hilbertBinomEval_veroneseHilbertCoeff_step (n v : ℕ) :
    hilbertBinomEval (n + 1) (veroneseHilbertCoeff (n + 2)) v =
      2 * hilbertBinomEval (n + 1) (veroneseHilbertCoeff (n + 1)) v -
        hilbertBinomEval n (veroneseHilbertCoeff n) v := by
  conv_lhs => rw [hilbertBinomEval_def, Finset.sum_range_succ']
  conv_rhs => rw [hilbertBinomEval_def, Finset.sum_range_succ', hilbertBinomEval_def]
  rw [veroneseHilbertCoeff_succ_succ_zero]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (k + 1) * veroneseHilbertCoeff (n + 2) (k + 1) *
        (Nat.choose (v + (n + 1) - (k + 1)) (n + 1 - (k + 1)) : ℤ)) =
      2 * (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (k + 1) * veroneseHilbertCoeff (n + 1) (k + 1) *
          (Nat.choose (v + (n + 1) - (k + 1)) (n + 1 - (k + 1)) : ℤ)) -
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * veroneseHilbertCoeff n k * (Nat.choose (v + n - k) (n - k) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [veroneseHilbertCoeff_succ_succ n k, pow_succ',
      show v + (n + 1) - (k + 1) = v + n - k by omega,
      show n + 1 - (k + 1) = n - k by omega]; ring
  rw [hsum]; ring

private lemma hilbertBinomEval_veroneseHilbertCoeff_zero :
    ∀ n : ℕ, hilbertBinomEval n (veroneseHilbertCoeff n) 0 = (n : ℤ) + 1
  | 0 => by simp
  | 1 => by rw [hilbertBinomEval_def, Finset.sum_range_succ, Finset.sum_range_one]; simp
  | n + 2 => by
    have hsplit : hilbertBinomEval (n + 2) (veroneseHilbertCoeff (n + 2)) 0 =
        hilbertBinomEval (n + 1) (veroneseHilbertCoeff (n + 2)) 0 := by
      rw [hilbertBinomEval_succ_apply (n + 1) (veroneseHilbertCoeff (n + 2)) 0,
        veroneseHilbertCoeff_of_gt (by omega : n + 2 < 2 * (n + 2)), mul_zero, add_zero,
        hilbertBinomEval_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Nat.zero_add, Nat.zero_add, Nat.choose_self, Nat.choose_self]
    rw [hsplit, hilbertBinomEval_veroneseHilbertCoeff_step n 0,
      hilbertBinomEval_veroneseHilbertCoeff_zero (n + 1),
      hilbertBinomEval_veroneseHilbertCoeff_zero n]
    push_cast; ring

private lemma choose_two_mul_add_one_add_eq :
    ∀ (n u : ℕ),
      (Nat.choose (2 * u + 1 + n) n : ℤ) = hilbertBinomEval n (veroneseHilbertCoeff n) u
  | 0, _ => by simp
  | 1, u => by
    rw [hilbertBinomEval_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, veroneseHilbertCoeff_of_le (by omega : 2 * 0 ≤ 1), Nat.sub_zero,
      Nat.choose_zero_right, pow_one, Nat.choose_one_right,
      veroneseHilbertCoeff_of_gt (by omega : 1 < 2 * 1), mul_zero, zero_mul, add_zero]
    push_cast; ring
  | n + 2, 0 => by
    rw [hilbertBinomEval_veroneseHilbertCoeff_zero (n + 2), Nat.mul_zero, Nat.zero_add,
      Nat.add_comm 1 (n + 2), Nat.choose_succ_self_right]
    push_cast; ring
  | n + 2, u + 1 => by
    let M : ℕ := 2 * u + 3 + n
    have hp1 : (M + 2).choose (n + 2) = (M + 1).choose (n + 1) + (M + 1).choose (n + 2) :=
      Nat.choose_succ_succ (M + 1) (n + 1)
    have hp2 : (M + 1).choose (n + 2) = M.choose (n + 1) + M.choose (n + 2) :=
      Nat.choose_succ_succ M (n + 1)
    have hp3 : (M + 1).choose (n + 1) = M.choose n + M.choose (n + 1) := Nat.choose_succ_succ M n
    have hrec_lhs : (Nat.choose (2 * (u + 1) + 1 + (n + 2)) (n + 2) : ℤ) =
        (Nat.choose (2 * u + 1 + (n + 2)) (n + 2) : ℤ) +
          2 * (Nat.choose (2 * (u + 1) + 1 + (n + 1)) (n + 1) : ℤ) -
          (Nat.choose (2 * (u + 1) + 1 + n) n : ℤ) := by
      rw [show 2 * (u + 1) + 1 + (n + 2) = M + 2 by omega, show 2 * u + 1 + (n + 2) = M by omega,
        show 2 * (u + 1) + 1 + (n + 1) = M + 1 by omega, show 2 * (u + 1) + 1 + n = M by omega]
      omega
    have hdiff := hilbertBinomEval_succ_sub (n + 1) (veroneseHilbertCoeff (n + 2)) u
    rw [hilbertBinomEval_veroneseHilbertCoeff_step n (u + 1)] at hdiff
    rw [hrec_lhs, choose_two_mul_add_one_add_eq (n + 2) u,
      choose_two_mul_add_one_add_eq (n + 1) (u + 1), choose_two_mul_add_one_add_eq n (u + 1)]
    linarith

/-- Binomial Hilbert polynomial expansion of `(Nat.choose (2 * s - 1 + n) n : ℤ)` for all `n : ℕ`
and `1 ≤ s`. -/
theorem choose_two_mul_sub_one_add_eq_hilbertBinomEval (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose (2 * s - 1 + n) n : ℤ) =
      hilbertBinomEval n (veroneseHilbertCoeff n) (s - 1) := by
  rw [show 2 * s - 1 + n = 2 * (s - 1) + 1 + n by omega]
  exact choose_two_mul_add_one_add_eq n (s - 1)

/-- Explicit summation expansion of `(Nat.choose (2 * s - 1 + n) n : ℤ)` over `0 ≤ j ≤ n / 2` for
all `n : ℕ` and `1 ≤ s`. -/
theorem choose_two_mul_sub_one_add_eq_sum (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose (2 * s - 1 + n) n : ℤ) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (n - 2 * j) * (Nat.choose (n - j) j : ℤ) *
          (Nat.choose (s + n - j - 1) (n - j) : ℤ) := by
  rw [choose_two_mul_sub_one_add_eq_hilbertBinomEval n hs, hilbertBinomEval_def]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self n 2)))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : 2 * j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [veroneseHilbertCoeff_of_le hj_le, show s - 1 + n - j = s + n - j - 1 by omega]; ring
  · intro j _ hjnot
    rw [veroneseHilbertCoeff_of_gt (by rw [Finset.mem_range] at hjnot; omega), mul_zero, zero_mul]

end Ideal.Filtration

namespace MvPolynomial

/-- Over any field `k` and for every `n : ℕ` (including `n = 0`), the `(idealOfVars (Fin n) k ^ 2)`-
adic filtration on `MvPolynomial (Fin n) k` has degree-`n` binomial Hilbert coefficients given by
`Ideal.Filtration.veroneseHilbertCoeff n`. -/
theorem hasHilbertCoeffs_adicFiltration_idealOfVars_sq (k : Type*) [Field k] (n : ℕ) :
    ((idealOfVars (Fin n) k ^ 2).adicFiltration (MvPolynomial (Fin n) k)).HasHilbertCoeffs n
      (Ideal.Filtration.veroneseHilbertCoeff n) := by
  have hlen : ∀ u : ℕ,
      Module.length (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin n) k ⧸
          ((idealOfVars (Fin n) k ^ 2).adicFiltration (MvPolynomial (Fin n) k)).N (u + 1)) =
      (Nat.choose (2 * (u + 1) - 1 + n) n : ℕ∞) := fun u ↦ by
    rw [(idealOfVars (Fin n) k ^ 2).adicFiltration_ring_N (u + 1), ← pow_mul,
      length_quotient_eq_finrank_of_pow_idealOfVars_le le_rfl,
      finrank_quotient_idealOfVars_pow (by omega : 1 ≤ 2 * (u + 1))]
  refine Ideal.Filtration.hasHilbertCoeffs_iff _ _ _ |>.mpr ⟨fun u ↦ ?_, 0, fun u _ ↦ ?_⟩
  · rw [hlen u]; exact ENat.natCast_ne_top _
  · rw [hlen u, ENat.toNat_natCast,
      Ideal.Filtration.choose_two_mul_sub_one_add_eq_hilbertBinomEval n (Nat.succ_pos u),
      Nat.succ_sub_one]

/-- Exact evaluation of the `j`-th Hilbert coefficient (`j ≤ n`) of the
`(idealOfVars (Fin n) k ^ 2)`-adic filtration on `MvPolynomial (Fin n) k`. -/
@[simp]
theorem hilbertCoeff_adicFiltration_idealOfVars_sq {k : Type*} [Field k] {n j : ℕ} (hj : j ≤ n) :
    ((idealOfVars (Fin n) k ^ 2).adicFiltration (MvPolynomial (Fin n) k)).hilbertCoeff n j =
      Ideal.Filtration.veroneseHilbertCoeff n j :=
  (hasHilbertCoeffs_adicFiltration_idealOfVars_sq k n).hilbertCoeff_eq hj

end MvPolynomial

end VeroneseSquare

/-! ### 4. Concrete `[Nontrivial]` benchmark and sharpness witnesses over `ℚ` -/

section RationalWitnesses

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over `ℚ` in `n = 4` variables, the Artinian Veronese-square quotient
`MvPolynomial (Fin 4) ℚ ⧸ idealOfVars (Fin 4) ℚ ^ 2` is nontrivial. -/
theorem nontrivial_quotient_idealOfVars_sq_fin_four_rat :
    Nontrivial (MvPolynomial (Fin 4) ℚ ⧸ idealOfVars (Fin 4) ℚ ^ 2) := by
  have hfin : Module.finrank ℚ (MvPolynomial (Fin 4) ℚ ⧸ idealOfVars (Fin 4) ℚ ^ 2) = 5 := by
    rw [finrank_quotient_idealOfVars_pow (by decide : 1 ≤ 2)]; decide
  exact Module.nontrivial_of_finrank_pos (by rw [hfin]; decide)

/-- Over `ℚ` in `n = 4` variables, `MvPolynomial (Fin 4) ℚ ⧸ idealOfVars (Fin 4) ℚ ^ 2` has exact
module length `5`. -/
theorem length_quotient_idealOfVars_sq_fin_four_rat :
    Module.length (MvPolynomial (Fin 4) ℚ)
      (MvPolynomial (Fin 4) ℚ ⧸ idealOfVars (Fin 4) ℚ ^ 2) = 5 := by
  rw [length_quotient_eq_finrank_of_pow_idealOfVars_le le_rfl,
    finrank_quotient_idealOfVars_pow (by decide : 1 ≤ 2)]
  decide

/-- Explicit Hilbert coefficients `(e_0, e_1, e_2, e_3, e_4) = (16, 12, 1, 0, 0)` of the Veronese
square `idealOfVars (Fin 4) ℚ ^ 2` on `MvPolynomial (Fin 4) ℚ`. -/
theorem hilbertCoeff_idealOfVars_sq_fin_four_rat :
    let F := (idealOfVars (Fin 4) ℚ ^ 2).adicFiltration (MvPolynomial (Fin 4) ℚ)
    F.hilbertCoeff 4 0 = 16 ∧ F.hilbertCoeff 4 1 = 12 ∧ F.hilbertCoeff 4 2 = 1 ∧
      F.hilbertCoeff 4 3 = 0 ∧ F.hilbertCoeff 4 4 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hilbertCoeff_adicFiltration_idealOfVars_sq (by decide)]; decide

/-- In `MvPolynomial (Fin 2) ℚ`, the homogeneous principal ideal `(X 0)` defines a nontrivial
quotient. -/
theorem nontrivial_quotient_span_X_zero_fin_two_rat :
    Nontrivial (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top :
    (1 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)})
  have hev := congrArg (eval (0 : Fin 2 → ℚ)) hq
  simp at hev

/-- Sharpness witness: in `MvPolynomial (Fin 2) ℚ`, the proper homogeneous ideal `(X 0)` does not
have an Artinian quotient. -/
theorem not_isArtinianRing_quotient_span_X_zero_fin_two_rat :
    ¬ IsArtinianRing (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)}) := by
  have hhom : (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)}).IsHomogeneous
      (homogeneousSubmodule (Fin 2) ℚ) :=
    Ideal.homogeneous_span _ _ fun _ ha ↦
      Set.mem_singleton_iff.mp ha ▸ ⟨1, isHomogeneous_X ℚ 0⟩
  rw [isArtinianRing_quotient_iff_exists_pow_idealOfVars_le hhom]
  rintro ⟨N, hN⟩
  have hX1 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ N ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)} :=
    hN (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (1 : Fin 2))) N)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hX1
  have hev := congrArg (eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)) hq
  simp at hev

end MvPolynomial

end RationalWitnesses
