/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Data.Finsupp.MonomialOrder.Refinement
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Homogeneous Initial Ideals, Macaulay's Theorem, Radicality, and Regularity

This module develops Gröbner-basis and initial-ideal theory for homogeneous ideals in
`MvPolynomial σ R` under an *arbitrary* (not necessarily degree-compatible) `MonomialOrder σ`,
together with radicality from squarefree initial ideals and weak regularity from pairwise coprime
leading monomials:

1. **Homogeneity and monomiality of initial ideals:** `MonomialOrder.isHomogeneous_initialIdeal`
   and `MonomialOrder.isMonomialIdeal_initialIdeal_of_field`.
2. **Homogeneous normal forms:** `MonomialOrder.IsGroebnerBasis.normalForm_homogeneousComponent`,
   `MonomialOrder.IsGroebnerBasis.normalForm_isHomogeneous`,
   `MonomialOrder.IsGroebnerBasis.totalDegree_normalForm_le`, and
   `MonomialOrder.exists_mem_restrictSupport_totalDegree_le_of_isHomogeneous`.
3. **Macaulay's Hilbert-series and Krull-dimension theorems for homogeneous ideals:**
   `MonomialOrder.finrank_quotientPiece_initialIdeal_eq`,
   `MonomialOrder.hilbertSeries_quotient_initialIdeal_eq`, and
   `MonomialOrder.ringKrullDim_quotient_initialIdeal_eq_of_isHomogeneous` (valid for *every*
   monomial order on a finite variable set over a field).
4. **Radicality from a squarefree initial ideal:**
   `MonomialOrder.isRadical_of_isSquarefreeMonomialIdeal_initialIdeal`.
5. **Weak regular sequences from pairwise coprime leading monomials:**
   `MvPolynomial.isWeaklyRegular_of_pairwise_disjoint_degree_support`.
6. **Concrete witnesses** over `ℚ` in `Fin 3`: Krull-dimension equality for a homogeneous ideal
   under the non-degree-compatible `lex` order, radicality via a squarefree `lex` initial ideal,
   and a weakly regular sequence of quadratic/linear forms with pairwise coprime leading monomials
   under a non-uniform weight refinement `MonomialOrder.weightRefinement degLex w`.

## Main declarations

- `MonomialOrder.isHomogeneous_initialIdeal`,
  `MonomialOrder.isMonomialIdeal_initialIdeal_of_field`
- `MonomialOrder.IsGroebnerBasis.normalForm_homogeneousComponent`,
  `MonomialOrder.IsGroebnerBasis.normalForm_isHomogeneous`,
  `MonomialOrder.IsGroebnerBasis.totalDegree_normalForm_le`,
  `MonomialOrder.exists_mem_restrictSupport_totalDegree_le_of_isHomogeneous`
- `MonomialOrder.finrank_quotientPiece_initialIdeal_eq`,
  `MonomialOrder.hilbertSeries_quotient_initialIdeal_eq`,
  `MonomialOrder.ringKrullDim_quotient_initialIdeal_eq_of_isHomogeneous`
- `MonomialOrder.isRadical_of_isSquarefreeMonomialIdeal_initialIdeal`
- `MvPolynomial.isWeaklyRegular_of_pairwise_disjoint_degree_support`
- Witnesses: `MonomialOrder.ringKrullDim_quotient_initialIdeal_lex_witness`,
  `MonomialOrder.isRadical_lex_squarefree_witness`,
  `MvPolynomial.isWeaklyRegular_weightedDegLex_witness`

## References

* Mohammad Farrokhi Derakhshandeh Ghouchan, Ali Akbar Yazdan Pour, *Gröbner basis and Krull
  dimension of Lovász-Saks-Sherijver ideal associated to a tree*, arXiv:2305.18587 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped MonomialOrder

namespace MonomialOrder

/-! ### 1. Homogeneity and monomiality of initial ideals -/

section HomogMonomial

private lemma weightedHomogeneousComponent_one_eq {σ R : Type*} [CommSemiring R]
    (d : ℕ) (f : MvPolynomial σ R) :
    weightedHomogeneousComponent (1 : σ → ℕ) d f = homogeneousComponent d f := by
  ext α
  rw [coeff_weightedHomogeneousComponent, coeff_homogeneousComponent]
  simp [Finsupp.degree_eq_weight_one, Pi.one_def]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The initial ideal of any ideal is homogeneous with respect to the standard total-degree
grading `homogeneousSubmodule σ R`. -/
theorem isHomogeneous_initialIdeal {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ R)) :
    (m.initialIdeal I).IsHomogeneous (homogeneousSubmodule σ R) := by
  let _ := MvPolynomial.weightedGradedAlgebra R (1 : σ → ℕ)
  have hspan : (m.initialIdeal I).IsHomogeneous (weightedHomogeneousSubmodule R (1 : σ → ℕ)) := by
    rw [initialIdeal_def]
    exact m.isHomogeneous_span_leadingTerm (1 : σ → ℕ) I
  intro d p hp
  have hmem := weightedHomogeneousComponent_mem_of_mem R (1 : σ → ℕ) hspan hp d
  rw [weightedHomogeneousComponent_one_eq] at hmem
  exact (decomposition.decompose'_apply p d).symm ▸ hmem

/-- Over a field `K`, the initial ideal `m.initialIdeal I` is a monomial ideal. -/
theorem isMonomialIdeal_initialIdeal_of_field {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) :
    IsMonomialIdeal (m.initialIdeal I) := by
  rw [initialIdeal_eq_span_monomial]
  exact isMonomialIdeal_span_monomial_image _

end HomogMonomial

/-! ### 2. Normal forms of homogeneous ideals -/

section HomogeneousNormalForm

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {G : Set (MvPolynomial σ R)}
  {I : Ideal (MvPolynomial σ R)}

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a homogeneous ideal `I`, taking normal form modulo a Gröbner basis `G` commutes with
projection onto the degree-`d` homogeneous component, for any monomial order `m`. -/
theorem IsGroebnerBasis.normalForm_homogeneousComponent
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) (d : ℕ) (f : MvPolynomial σ R) :
    h.normalForm hG (homogeneousComponent d f) = homogeneousComponent d (h.normalForm hG f) := by
  let _ := MvPolynomial.weightedGradedAlgebra R (1 : σ → ℕ)
  have hIw : I.IsHomogeneous (weightedHomogeneousSubmodule R (1 : σ → ℕ)) := by
    intro n p hp
    have hmem := homogeneousComponent_mem_of_mem hI hp n
    rw [← weightedHomogeneousComponent_one_eq] at hmem
    exact (weightedDecomposition.decompose'_apply R (1 : σ → ℕ) p n).symm ▸ hmem
  rw [← weightedHomogeneousComponent_one_eq, ← weightedHomogeneousComponent_one_eq]
  exact h.normalForm_weightedHomogeneousComponent hG hIw d f

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a homogeneous ideal `I`, the normal form of a degree-`d` homogeneous polynomial is again
homogeneous of degree `d`, under any monomial order `m`. -/
theorem IsGroebnerBasis.normalForm_isHomogeneous
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) {d : ℕ} {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) :
    (h.normalForm hG f).IsHomogeneous d := by
  rw [← homogeneousComponent_eq_self hf, h.normalForm_homogeneousComponent hG hI d f]
  exact homogeneousComponent_isHomogeneous d _

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a homogeneous ideal `I`, taking normal form modulo a Gröbner basis never increases total
degree, even when `m` is not degree-compatible. -/
theorem IsGroebnerBasis.totalDegree_normalForm_le
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) (f : MvPolynomial σ R) :
    (h.normalForm hG f).totalDegree ≤ f.totalDegree := by
  have hsum : h.normalForm hG f =
      ∑ d ∈ Finset.range (f.totalDegree + 1), h.normalForm hG (homogeneousComponent d f) := by
    rw [← map_sum, sum_homogeneousComponent]
  rw [hsum]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  have hhom : (h.normalForm hG (homogeneousComponent d f)).IsHomogeneous d :=
    h.normalForm_isHomogeneous hG hI (homogeneousComponent_isHomogeneous d f)
  exact hhom.totalDegree_le.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over a field `K`, for any homogeneous ideal `I` and *any* monomial order `m`, every polynomial
`f` is congruent modulo `I` to a polynomial supported on `m.standardMonomials I` of total degree at
most `f.totalDegree`. -/
theorem exists_mem_restrictSupport_totalDegree_le_of_isHomogeneous {K : Type*} [Field K]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) (f : MvPolynomial σ K) :
    ∃ r ∈ restrictSupport K (m.standardMonomials I), r.totalDegree ≤ f.totalDegree ∧ f - r ∈ I := by
  have hG := m.isGroebnerBasis_self I
  have hu : ∀ g ∈ (I : Set (MvPolynomial σ K)), g ≠ 0 → IsUnit (m.leadingCoeff g) :=
    fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0
  exact ⟨hG.normalForm hu f, hG.normalForm_mem_restrictSupport hu f,
    hG.totalDegree_normalForm_le hu hI f, hG.sub_normalForm_mem hu f⟩

end HomogeneousNormalForm

/-! ### 3. Macaulay's Hilbert-series and Krull-dimension theorems for homogeneous ideals -/

section MacaulayHomogeneous

variable {σ K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over a field `K`, for any homogeneous ideal `I` and any monomial order `m`, every graded piece
of `K[σ] ⧸ m.initialIdeal I` has the same `K`-dimension as the corresponding graded piece of
`K[σ] ⧸ I`. -/
theorem finrank_quotientPiece_initialIdeal_eq (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) (n : ℕ) :
    Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (m.initialIdeal I) n) =
      Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I n) := by
  let _ := MvPolynomial.weightedGradedAlgebra K (1 : σ → ℕ)
  have hIw : I.IsHomogeneous (weightedHomogeneousSubmodule K (1 : σ → ℕ)) := by
    intro d p hp
    have hmem := homogeneousComponent_mem_of_mem hI hp d
    rw [← weightedHomogeneousComponent_one_eq] at hmem
    exact (weightedDecomposition.decompose'_apply K (1 : σ → ℕ) p d).symm ▸ hmem
  rw [TauCeti.GradedAlgebra.quotientPiece_def, TauCeti.GradedAlgebra.quotientPiece_def,
    initialIdeal_def, ← weightedHomogeneousSubmodule_one σ K n]
  exact m.finrank_map_weightedHomogeneousSubmodule_span_leadingTerm hIw n

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Macaulay's Hilbert-series theorem.** Over a field `K`, for any homogeneous ideal `I` and any
monomial order `m`, `K[σ] ⧸ m.initialIdeal I` and `K[σ] ⧸ I` have identical Hilbert series. -/
theorem hilbertSeries_quotient_initialIdeal_eq (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (m.initialIdeal I)) =
      GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I) := by
  ext n
  simp only [GradedAlgebra.coeff_hilbertSeries, finrank_quotientPiece_initialIdeal_eq m hI n]

private theorem pow_le_descFactorial_add (D s : ℕ) : (D + 1) ^ s ≤ (D + s).descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show D + (s + 1) = (D + s) + 1 by omega, Nat.succ_descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

private theorem le_of_forall_choose_le {s d C c : ℕ} (hc : 1 ≤ c)
    (h : ∀ D : ℕ, (D + s).choose s ≤ C * (c * D + 1) ^ d) : s ≤ d := by
  by_contra hlt
  have hds : d + 1 ≤ s := by omega
  let B : ℕ := s.factorial * C * c ^ d
  have hstep : ∀ D : ℕ, D + 1 ≤ B := fun D ↦ by
    have h1 : (D + 1) ^ s ≤ s.factorial * (D + s).choose s := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact pow_le_descFactorial_add D s
    have h4 : (c * D + 1) ^ d ≤ c ^ d * (D + 1) ^ d :=
      (Nat.pow_le_pow_left (by rw [mul_add, mul_one]; exact Nat.add_le_add_left hc _) d).trans_eq
        (mul_pow c (D + 1) d)
    have h6 : (D + 1) * (D + 1) ^ d ≤ B * (D + 1) ^ d := calc
      (D + 1) * (D + 1) ^ d = (D + 1) ^ (d + 1) := (pow_succ' _ _).symm
      _ ≤ (D + 1) ^ s := Nat.pow_le_pow_right (Nat.succ_pos D) hds
      _ ≤ s.factorial * (D + s).choose s := h1
      _ ≤ s.factorial * (C * (c * D + 1) ^ d) := Nat.mul_le_mul_left _ (h D)
      _ ≤ s.factorial * (C * (c ^ d * (D + 1) ^ d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = B * (D + 1) ^ d := by simp [B, mul_assoc]
    exact Nat.le_of_mul_le_mul_right h6 (pow_pos (Nat.succ_pos D) d)
  have := hstep B; omega

private theorem totalDegree_aeval_le {s : ℕ} (h : Fin s → MvPolynomial σ K) {c D : ℕ}
    (hc : ∀ i, (h i).totalDegree ≤ c) {p : MvPolynomial (Fin s) K}
    (hp : p.totalDegree ≤ D) : (aeval h p).totalDegree ≤ c * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun β hβ ↦ ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  calc (∏ i ∈ β.support, h i ^ β i).totalDegree
      ≤ ∑ i ∈ β.support, (h i ^ β i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ β.support, β i * (h i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i ∈ β.support, β i * c := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hc i)
    _ = c * β.degree := by rw [← Finset.sum_mul, mul_comm, Finsupp.degree_apply]
    _ ≤ c * p.totalDegree := Nat.mul_le_mul_left c <|
        Finset.le_sup (f := fun e : Fin s →₀ ℕ ↦ e.sum fun _ k ↦ k) hβ
    _ ≤ c * D := Nat.mul_le_mul_left c hp

private theorem exists_card_standardMonomials_le [Fintype σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) (d : ℕ)
    (hd : ∀ S : Finset σ,
      (∀ α : σ →₀ ℕ, (α.support : Set σ) ⊆ S → monomial α (1 : K) ∉ m.initialIdeal I) →
      S.card ≤ d) :
    ∃ M : ℕ, ∀ D : ℕ,
      Nat.card ↥{α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree ≤ D} ≤
        2 ^ Fintype.card σ * (M + 1) ^ Fintype.card σ * (D + 1) ^ d := by
  classical
  obtain ⟨G, hG⟩ := m.exists_finset_isGroebnerBasis I
  let M : ℕ := (G.erase 0).sup fun g ↦ Finset.univ.sup fun i : σ ↦ m.degree g i
  refine ⟨M, fun D ↦ ?_⟩
  let box (S : Finset σ) : Finset (σ → ℕ) :=
    Fintype.piFinset fun i : σ ↦ if i ∈ S then Finset.range (D + 1) else Finset.range (M + 1)
  let goodS : Finset (Finset σ) := Finset.univ.filter fun S : Finset σ ↦
    ∀ α : σ →₀ ℕ, (α.support : Set σ) ⊆ S → monomial α (1 : K) ∉ m.initialIdeal I
  let big : Finset (σ → ℕ) := goodS.biUnion box
  have hinj : ∀ α : {α : σ →₀ ℕ // α ∈ m.standardMonomials I ∧ α.degree ≤ D},
      (α.val : σ → ℕ) ∈ big := by
    rintro ⟨α, hαstd, hαdeg⟩
    let S : Finset σ := Finset.univ.filter (fun i : σ ↦ M < α i)
    have hS : S ∈ goodS := Finset.mem_filter.2 ⟨Finset.mem_univ S, fun β hβ hmem ↦ by
      obtain ⟨f, hfI, hf0, hfβ⟩ := monomial_mem_initialIdeal_iff.1 hmem
      obtain ⟨g, hgG, hg0, hgf⟩ := hG.exists_degree_le_degree hfI hf0
      have hgα : m.degree g ≤ α := fun i ↦ by
        by_cases hgi : m.degree g i = 0
        · exact hgi ▸ Nat.zero_le _
        · have hiS := hβ (Finsupp.support_mono (hgf.trans hfβ) (Finsupp.mem_support_iff.2 hgi))
          have hgM : m.degree g i ≤ M :=
            (Finset.le_sup (f := fun i : σ ↦ m.degree g i) (Finset.mem_univ i)).trans
              (Finset.le_sup (f := fun g ↦ Finset.univ.sup fun i : σ ↦ m.degree g i)
                (Finset.mem_erase.2 ⟨hg0, hgG⟩))
          exact hgM.trans (Finset.mem_filter.1 hiS).2.le
      exact (mem_standardMonomials_iff.1 hαstd) g (hG.subset hgG) hg0 hgα⟩
    refine Finset.mem_biUnion.2 ⟨S, hS, Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    split_ifs with hi
    · have hle : α i ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (hle.trans hαdeg))
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le <| Nat.le_of_not_lt fun hlt ↦
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩))
  let f : {α : σ →₀ ℕ // α ∈ m.standardMonomials I ∧ α.degree ≤ D} → big :=
    fun α ↦ ⟨fun i ↦ α.val i, hinj α⟩
  have hf_inj : Function.Injective f := fun _ _ hab ↦
    Subtype.ext (Finsupp.ext fun i ↦ congr_fun (congr_arg Subtype.val hab) i)
  have hbox : ∀ S ∈ goodS, (box S).card ≤ (M + 1) ^ Fintype.card σ * (D + 1) ^ d := by
    intro S hS; rw [Fintype.card_piFinset]
    have hprod : ∏ i : σ, (if i ∈ S then Finset.range (D + 1) else Finset.range (M + 1)).card =
        ∏ i : σ, if i ∈ S then D + 1 else M + 1 :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      show (Finset.univ.filter (fun i : σ ↦ i ∈ S)).card = S.card by simp, mul_comm]
    have h2 : (Finset.univ.filter (fun i : σ ↦ i ∉ S)).card ≤ Fintype.card σ :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos M) h2)
      (Nat.pow_le_pow_right (Nat.succ_pos D) (hd S (Finset.mem_filter.1 hS).2))
  calc Nat.card ↥{α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree ≤ D}
      ≤ big.card := (Nat.card_le_card_of_injective f hf_inj).trans_eq (by simp)
    _ ≤ ∑ S ∈ goodS, (box S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ goodS, (M + 1) ^ Fintype.card σ * (D + 1) ^ d := Finset.sum_le_sum hbox
    _ = goodS.card * ((M + 1) ^ Fintype.card σ * (D + 1) ^ d) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Finset.univ : Finset (Finset σ)).card * ((M + 1) ^ Fintype.card σ * (D + 1) ^ d) :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = 2 ^ Fintype.card σ * (M + 1) ^ Fintype.card σ * (D + 1) ^ d := by
        rw [Finset.card_univ, Fintype.card_finset, mul_assoc]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Macaulay's Krull-dimension theorem for homogeneous ideals.** Over a field `K` in finitely
many variables, for *any* monomial order `m` (not necessarily degree-compatible) and any
homogeneous ideal `I`, `dim (K[σ] ⧸ m.initialIdeal I) = dim (K[σ] ⧸ I)`. -/
theorem ringKrullDim_quotient_initialIdeal_eq_of_isHomogeneous [Finite σ] (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    ringKrullDim (MvPolynomial σ K ⧸ m.initialIdeal I) =
      ringKrullDim (MvPolynomial σ K ⧸ I) := by
  refine le_antisymm (ringKrullDim_quotient_initialIdeal_le m I) ?_
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  by_cases htop : I = ⊤
  · subst htop; rw [initialIdeal_top]
  have : Nontrivial (MvPolynomial σ K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr htop
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ I)
  have hdimI : ringKrullDim (MvPolynomial σ K ⧸ I) = (s : WithBot ℕ∞) := by
    simpa using TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      g.toRingHom hginj hgint
  let avoiding : Finset (Finset σ) := Finset.univ.filter fun S : Finset σ ↦
    ∀ α : σ →₀ ℕ, (α.support : Set σ) ⊆ S → monomial α (1 : K) ∉ m.initialIdeal I
  have hempty : (∅ : Finset σ) ∈ avoiding :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun α hα hmem ↦ by
      have hα0 : α = 0 := Finsupp.ext fun i ↦ by
        by_contra hne; simpa using hα (Finsupp.mem_support_iff.2 hne)
      rw [hα0, monomial_zero', map_one] at hmem
      exact htop (initialIdeal_eq_top_iff.1 ((Ideal.eq_top_iff_one _).2 hmem))⟩
  let d : ℕ := avoiding.sup Finset.card
  have hdim_in : ringKrullDim (MvPolynomial σ K ⧸ m.initialIdeal I) = (d : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_initialIdeal_eq_iSup]
    refine le_antisymm (iSup₂_le fun S hS ↦ ?_) ?_
    · exact_mod_cast (Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩))
    · obtain ⟨S, hSm, hScard⟩ := Finset.exists_mem_eq_sup avoiding ⟨∅, hempty⟩ Finset.card
      dsimp only [d]; rw [hScard]; exact le_iSup₂_of_le S (Finset.mem_filter.1 hSm).2 le_rfl
  rw [hdimI, hdim_in]
  suffices hsd : s ≤ d by exact_mod_cast hsd
  choose h hh using fun i : Fin s ↦ Ideal.Quotient.mk_surjective (I := I) (g (X i))
  have hcomp : ∀ p : MvPolynomial (Fin s) K, Ideal.Quotient.mk I (aeval h p) = g p := by
    have heq : (Ideal.Quotient.mkₐ K I).comp (aeval h) = g := by ext i; simpa using hh i
    exact fun p ↦ congr_arg (fun f : MvPolynomial (Fin s) K →ₐ[K] _ ↦ f p) heq
  let c : ℕ := max 1 (Finset.univ.sup fun i : Fin s ↦ (h i).totalDegree)
  have hhc : ∀ i : Fin s, (h i).totalDegree ≤ c := fun i ↦
    (Finset.le_sup (f := fun i : Fin s ↦ (h i).totalDegree) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  obtain ⟨M, hM⟩ := exists_card_standardMonomials_le m I d fun S hS ↦
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
  have hc1 : 1 ≤ c := le_max_left _ _
  refine le_of_forall_choose_le (C := 2 ^ Fintype.card σ * (M + 1) ^ Fintype.card σ)
    (c := c) hc1 fun D ↦ ?_
  let S_std : Set (σ →₀ ℕ) := {α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree ≤ c * D}
  let W : Submodule K (MvPolynomial σ K) := restrictSupport K S_std
  have hSfin : ({α : σ →₀ ℕ | α.degree ≤ c * D}).Finite := by
    have : {α : σ →₀ ℕ | α.degree ≤ c * D} = ↑((Finset.range (c * D + 1)).biUnion
        ((Finset.univ : Finset σ).finsuppAntidiag ·)) := by
      ext α; simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    rw [this]; exact Finset.finite_toSet _
  have : Finite ↥S_std := (hSfin.subset (show S_std ⊆ {α | α.degree ≤ c * D} from
    fun _ h ↦ h.2)).to_subtype
  have : Module.Finite K W := Module.Finite.of_basis (basisRestrictSupport K _)
  have : Module.Finite K (W.map (Ideal.Quotient.mkₐ K I).toLinearMap) := Module.Finite.map _ _
  have hmap_mem : ∀ p : restrictTotalDegree (Fin s) K D,
      g p.val ∈ W.map (Ideal.Quotient.mkₐ K I).toLinearMap := fun p ↦ by
    let f := aeval h p.val
    have hfD : f.totalDegree ≤ c * D :=
      totalDegree_aeval_le h hhc ((mem_restrictTotalDegree (Fin s) D p.val).1 p.property)
    obtain ⟨r, hrstd, hrdeg, hfr⟩ :=
      exists_mem_restrictSupport_totalDegree_le_of_isHomogeneous m hI f
    refine ⟨r, (mem_restrictSupport_iff K).2 fun α hα ↦ ⟨(mem_restrictSupport_iff K).1 hrstd hα,
      (Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.sum fun _ k ↦ k) hα).trans (hrdeg.trans hfD)⟩,
      (Ideal.Quotient.eq.2 hfr).symm.trans (hcomp p.val)⟩
  let emb : restrictTotalDegree (Fin s) K D →ₗ[K] W.map (Ideal.Quotient.mkₐ K I).toLinearMap :=
    { toFun := fun p ↦ ⟨g p.val, hmap_mem p⟩
      map_add' := fun p q ↦ Subtype.ext (map_add g p.val q.val)
      map_smul' := fun r p ↦ Subtype.ext (map_smul g r p.val) }
  have hemb_inj : Function.Injective emb := fun _ _ hpq ↦
    Subtype.ext (hginj (congr_arg Subtype.val hpq))
  calc (D + s).choose s = Module.finrank K (restrictTotalDegree (Fin s) K D) := by
        rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
    _ ≤ Module.finrank K (W.map (Ideal.Quotient.mkₐ K I).toLinearMap) :=
        LinearMap.finrank_le_finrank_of_injective hemb_inj
    _ ≤ Nat.card ↥S_std := (Submodule.finrank_map_le _ _).trans_eq
        (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _))
    _ ≤ 2 ^ Fintype.card σ * (M + 1) ^ Fintype.card σ * (c * D + 1) ^ d := hM (c * D)

end MacaulayHomogeneous

/-! ### 4. Radicality from a squarefree initial ideal -/

section SquarefreeRadical

/-- If the initial ideal `m.initialIdeal I` over a field `K` is a squarefree monomial ideal, then
`I` is a radical ideal. -/
theorem isRadical_of_isSquarefreeMonomialIdeal_initialIdeal {σ K : Type*} [Field K]
    {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
    (hsf : IsSquarefreeMonomialIdeal (m.initialIdeal I)) : I.IsRadical := by
  have hrad : (m.initialIdeal I).IsRadical := hsf.isRadical
  have hG := m.isGroebnerBasis_self I
  have hu : ∀ g ∈ (I : Set (MvPolynomial σ K)), g ≠ 0 → IsUnit (m.leadingCoeff g) :=
    fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0
  intro f ⟨n, hfn⟩
  set r := hG.normalForm hu f
  have hfr : f - r ∈ I := hG.sub_normalForm_mem hu f
  have hrn : r ^ n ∈ I := by
    have hmk : Ideal.Quotient.mk I r = Ideal.Quotient.mk I f := hG.mk_normalForm hu f
    have hpow : Ideal.Quotient.mk I (r ^ n) = Ideal.Quotient.mk I (f ^ n) := by
      rw [map_pow, map_pow, hmk]
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hfn] at hpow
    exact Ideal.Quotient.eq_zero_iff_mem.1 hpow
  by_cases hr0 : r = 0
  · simpa [hr0] using hfr
  · exfalso
    have hlt_pow : m.leadingTerm (r ^ n) ∈ m.initialIdeal I :=
      leadingTerm_mem_initialIdeal hrn
    have hpow_lt : (m.leadingTerm r) ^ n ∈ m.initialIdeal I := by
      rwa [m.leadingTerm_pow] at hlt_pow
    have hlt_mem : m.leadingTerm r ∈ m.initialIdeal I := hrad ⟨n, hpow_lt⟩
    have hmon_mem : monomial (m.degree r) (1 : K) ∈ m.initialIdeal I := by
      have hc : m.leadingCoeff r ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hr0
      have heq : C (m.leadingCoeff r)⁻¹ * m.leadingTerm r = monomial (m.degree r) (1 : K) := by
        rw [leadingTerm, C_mul_monomial, inv_mul_cancel₀ hc]
      exact heq ▸ Ideal.mul_mem_left _ _ hlt_mem
    have hstd : m.degree r ∈ m.standardMonomials I :=
      (mem_restrictSupport_iff K).1 (hG.normalForm_mem_restrictSupport hu f)
        (m.degree_mem_support hr0)
    exact (mem_standardMonomials_iff_monomial_notMem_initialIdeal.1 hstd) hmon_mem

end SquarefreeRadical

end MonomialOrder

/-! ### 5. Regular sequences from pairwise coprime leading monomials -/

namespace MvPolynomial

private lemma isUnit_of_degree_eq_zero {σ R : Type*} [CommRing R] (m : MonomialOrder σ)
    {g : MvPolynomial σ R} (h0 : m.degree g = 0) (hu : IsUnit (m.leadingCoeff g)) :
    IsUnit g := by
  have hg : g = C (m.leadingCoeff g) := by
    classical
    ext α
    rw [coeff_C]
    split_ifs with hα
    · subst hα; rw [MonomialOrder.leadingCoeff, h0]
    · by_contra hne
      have hle : m.toSyn α ≤ m.toSyn 0 := h0 ▸ m.le_degree (mem_support_iff.2 hne)
      exact hα (m.toSyn.injective (le_antisymm hle (by simp)))
  rw [hg]
  exact hu.map C

private lemma isSMulRegular_quotient_of_disjoint_degree_support {σ R : Type*} [CommRing R]
    (m : MonomialOrder σ) {fs : List (MvPolynomial σ R)}
    {g : MvPolynomial σ R}
    (hfs_unit : ∀ f ∈ fs, f ≠ 0 ∧ IsUnit (m.leadingCoeff f))
    (hfs_disj : fs.Pairwise fun f₁ f₂ ↦ Disjoint (m.degree f₁).support (m.degree f₂).support)
    (hg_unit : g ≠ 0 ∧ IsUnit (m.leadingCoeff g))
    (hg_disj : ∀ f ∈ fs, Disjoint (m.degree f).support (m.degree g).support) :
    IsSMulRegular (MvPolynomial σ R ⧸
      ((Ideal.ofList fs • ⊤ : Submodule (MvPolynomial σ R) (MvPolynomial σ R)))) g := by
  classical
  set I : Ideal (MvPolynomial σ R) := Ideal.ofList fs
  have hIeq : (I • ⊤ : Submodule (MvPolynomial σ R) (MvPolynomial σ R)) = I := by
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self]
  rw [hIeq]
  -- If some `f ∈ fs` has degree `0`, it is a unit, so `I = ⊤` and the quotient is subsingleton.
  by_cases hunit_fs : ∃ f ∈ fs, m.degree f = 0
  · obtain ⟨f, hffs, hf0⟩ := hunit_fs
    have hfU : IsUnit f := isUnit_of_degree_eq_zero m hf0 (hfs_unit f hffs).2
    have hItop : I = ⊤ := (Ideal.eq_top_iff_one I).2 <| by
      have hfI : f ∈ I := by
        rw [show I = Ideal.span {x | x ∈ fs} from Ideal.ofList_eq_span fs]
        exact Ideal.subset_span hffs
      exact Ideal.eq_top_of_isUnit_mem I hfI hfU ▸ Submodule.mem_top
    have : Subsingleton (MvPolynomial σ R ⧸ I) := Ideal.Quotient.subsingleton_iff.2 hItop
    intro x y _
    exact Subsingleton.elim x y
  push Not at hunit_fs
  -- If `m.degree g = 0`, then `g` is a unit, hence regular on every module.
  by_cases hg0 : m.degree g = 0
  · exact (isUnit_of_degree_eq_zero m hg0 hg_unit.2).isSMulRegular _
  -- Now every `f ∈ fs` has nonzero degree, so the elements of `fs` are pairwise disjoint in
  -- leading-monomial support as a set, and `G = {f | f ∈ fs}` is a Gröbner basis of `I`.
  set G : Set (MvPolynomial σ R) := {f | f ∈ fs}
  have hG_disj : G.Pairwise fun f₁ f₂ ↦ Disjoint (m.degree f₁).support (m.degree f₂).support := by
    intro f₁ hf₁ f₂ hf₂ hne
    have hmem : ∀ {l : List (MvPolynomial σ R)},
        l.Pairwise (fun a b ↦ Disjoint (m.degree a).support (m.degree b).support) →
        ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → Disjoint (m.degree a).support (m.degree b).support := by
      intro l hl
      induction hl with
      | nil => intro _ _ h; cases h
      | @cons x xs hx hxs ih =>
        intro a b ha hb hab
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hx b hb
        · exact (hx a ha).symm
        · exact ih ha hb hab
    exact hmem hfs_disj hf₁ hf₂ hne
  have hG_unit : ∀ f ∈ G, f ≠ 0 → IsUnit (m.leadingCoeff f) := fun f hf _ ↦ (hfs_unit f hf).2
  have hG_gb : m.IsGroebnerBasis G I := by
    rw [show I = Ideal.span G from Ideal.ofList_eq_span fs]
    exact MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support hG_unit hG_disj
  -- Show `IsSMulRegular (K[σ] ⧸ I) g` via linearity: if `g * p ∈ I`, then `p ∈ I`.
  intro x y hxy
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsub : g * (p - q) ∈ I := by
    have hzero : Ideal.Quotient.mk I (g * (p - q)) = 0 := by
      rw [map_mul, map_sub, mul_sub]
      exact sub_eq_zero.2 hxy
    exact Ideal.Quotient.eq_zero_iff_mem.1 hzero
  suffices hpq : p - q ∈ I by
    exact Ideal.Quotient.eq.2 hpq
  set r := hG_gb.normalForm hG_unit (p - q)
  have hgr : g * r ∈ I := by
    have hdiff : (p - q) - r ∈ I := hG_gb.sub_normalForm_mem hG_unit (p - q)
    have h1 : g * ((p - q) - r) ∈ I := Ideal.mul_mem_left I g hdiff
    have h2 : g * r = g * (p - q) - g * ((p - q) - r) := by ring
    rw [h2]
    exact I.sub_mem hsub h1
  by_contra hnot
  have hr0 : r ≠ 0 := fun hr ↦ hnot ((hG_gb.normalForm_eq_zero_iff hG_unit).1 hr)
  have hgr0 : g * r ≠ 0 := by
    have hreg : m.leadingCoeff g ∈ nonZeroDivisors R := hg_unit.2.mem_nonZeroDivisors
    have hdeg_gr : m.withBotDegree (g * r) = m.withBotDegree g + m.withBotDegree r :=
      m.withBotDegree_mul_of_left_mem_nonZeroDivisors hreg
    intro hzero
    rw [hzero, m.withBotDegree_zero, (m.withBotDegree_eq_coe_degree_iff g).2 hg_unit.1,
      (m.withBotDegree_eq_coe_degree_iff r).2 hr0, ← WithBot.coe_add] at hdeg_gr
    exact WithBot.bot_ne_coe hdeg_gr
  have hdeg_mul : m.degree (g * r) = m.degree g + m.degree r := by
    have hreg : m.leadingCoeff g ∈ nonZeroDivisors R := hg_unit.2.mem_nonZeroDivisors
    have hwb := m.withBotDegree_mul_of_left_mem_nonZeroDivisors (g := r) hreg
    rw [(m.withBotDegree_eq_coe_degree_iff (g * r)).2 hgr0,
      (m.withBotDegree_eq_coe_degree_iff g).2 hg_unit.1,
      (m.withBotDegree_eq_coe_degree_iff r).2 hr0, ← WithBot.coe_add] at hwb
    exact WithBot.coe_injective hwb
  obtain ⟨f, hfG, hf0, hfle⟩ := hG_gb.exists_degree_le_degree hgr hgr0
  rw [hdeg_mul] at hfle
  have hfle_r : m.degree f ≤ m.degree r := fun i ↦ by
    by_cases hfi : i ∈ (m.degree f).support
    · have hgi : (m.degree g) i = 0 :=
        Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 (hg_disj f hfG) hfi)
      have hi := hfle i
      simp only [add_apply, hgi, zero_add] at hi
      exact hi
    · rw [Finsupp.notMem_support_iff.1 hfi]; exact Nat.zero_le _
  have hr_std : m.degree r ∈ m.standardMonomials I :=
    (mem_restrictSupport_iff R).1 (hG_gb.normalForm_mem_restrictSupport hG_unit (p - q))
      (m.degree_mem_support hr0)
  exact (MonomialOrder.mem_standardMonomials_iff.1 hr_std) f (hG_gb.subset hfG) hf0 hfle_r

/-- **Regular sequences from pairwise coprime leading monomials.** Over any commutative ring `R`
and any monomial order `m`, a list `fs` of nonzero polynomials with unit leading coefficients and
pairwise disjoint leading-monomial supports forms a weakly regular sequence in
`MvPolynomial σ R`. -/
theorem isWeaklyRegular_of_pairwise_disjoint_degree_support {σ R : Type*} [CommRing R]
    (m : MonomialOrder σ) {fs : List (MvPolynomial σ R)}
    (hunit : ∀ f ∈ fs, f ≠ 0 ∧ IsUnit (m.leadingCoeff f))
    (hdisj : fs.Pairwise fun f g ↦ Disjoint (m.degree f).support (m.degree g).support) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R) fs := by
  induction fs using List.reverseRecOn with
  | nil => exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | append_singleton init g ih =>
    rw [RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    have hinit_unit : ∀ f ∈ init, f ≠ 0 ∧ IsUnit (m.leadingCoeff f) :=
      fun f hf ↦ hunit f (List.mem_append_left _ hf)
    have hinit_disj : init.Pairwise fun f₁ f₂ ↦
        Disjoint (m.degree f₁).support (m.degree f₂).support :=
      (List.pairwise_append.1 hdisj).1
    have hg_unit : g ≠ 0 ∧ IsUnit (m.leadingCoeff g) :=
      hunit g (List.mem_append_right _ (List.mem_singleton_self g))
    have hg_disj : ∀ f ∈ init, Disjoint (m.degree f).support (m.degree g).support :=
      fun f hf ↦ (List.pairwise_append.1 hdisj).2.2 f hf g (List.mem_singleton_self g)
    exact ⟨ih hinit_unit hinit_disj,
      isSMulRegular_quotient_of_disjoint_degree_support m hinit_unit hinit_disj hg_unit hg_disj⟩

end MvPolynomial

/-! ### 6. Concrete non-degenerate witnesses over `ℚ` -/

section Witnesses

namespace MonomialOrder

private theorem lex_leadingTerm_X0_sub_X1_fin3 :
    (lex : MonomialOrder (Fin 3)).leadingTerm
      ((X 0 : MvPolynomial (Fin 3) ℚ) - X 1) = X 0 := by
  have hlt : Finsupp.single (1 : Fin 3) 1 ≺[lex] Finsupp.single (0 : Fin 3) 1 := by
    rw [lex_lt_iff, Finsupp.Lex.lt_iff]
    exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
  have hdeg : (lex : MonomialOrder (Fin 3)).degree
      ((X 0 : MvPolynomial (Fin 3) ℚ) - X 1) = Finsupp.single 0 1 := by
    rw [sub_eq_add_neg, degree_add_of_lt (by simp only [degree_neg, degree_X]; exact hlt)]
    simp [degree_X]
  have hne : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single (1 : Fin 3) 1 := fun h ↦ by
    have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
  rw [leadingTerm, hdeg, leadingCoeff, hdeg]
  have hcoeff : ((X 0 : MvPolynomial (Fin 3) ℚ) - X 1).coeff (Finsupp.single 0 1) = 1 := by
    simp [coeff_X, hne]
  rw [hcoeff]; rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Witness 1 (Macaulay Krull-dimension equality under a non-degree-compatible order): for the
homogeneous ideal `I = ⟨x₀ - x₁⟩ ⊆ ℚ[x₀, x₁, x₂]` and the non-degree-compatible order `lex`,
`dim (ℚ[x₀, x₁, x₂] ⧸ in_lex(I)) = dim (ℚ[x₀, x₁, x₂] ⧸ I) = 2`. -/
theorem ringKrullDim_quotient_initialIdeal_lex_witness :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) - X 1}
    ringKrullDim (MvPolynomial (Fin 3) ℚ ⧸ (lex : MonomialOrder (Fin 3)).initialIdeal I) = 2 ∧
      ringKrullDim (MvPolynomial (Fin 3) ℚ ⧸ I) = 2 := by
  intro I
  have hI : I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℚ) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ rfl
    exact ⟨1, (isHomogeneous_X ℚ 0).sub (isHomogeneous_X ℚ 1)⟩
  have hin : ringKrullDim
      (MvPolynomial (Fin 3) ℚ ⧸ (lex : MonomialOrder (Fin 3)).initialIdeal I) = 2 := by
    dsimp only [I]
    rw [initialIdeal_span_singleton, lex_leadingTerm_X0_sub_X1_fin3]
    have hset : ({(X 0 : MvPolynomial (Fin 3) ℚ)} : Set (MvPolynomial (Fin 3) ℚ)) =
        (X '' ((({1, 2} : Finset (Fin 3)) : Set (Fin 3))ᶜ) : Set (MvPolynomial (Fin 3) ℚ)) := by
      ext p
      simp only [Set.mem_singleton_iff, Set.mem_image, Set.mem_compl_iff, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨0, by decide, rfl⟩,
        by rintro ⟨i, hi, rfl⟩; fin_cases i <;> [rfl; exact (hi (Or.inl rfl)).elim;
          exact (hi (Or.inr rfl)).elim]⟩
    rw [hset, MvPolynomial.ringKrullDim_quotient_span_X_compl]
    norm_num
  exact ⟨hin, (ringKrullDim_quotient_initialIdeal_eq_of_isHomogeneous lex hI).symm.trans hin⟩

/-- Witness 2 (Radicality from a squarefree initial ideal under `lex`): the principal ideal
`⟨x₀ x₂ - x₁²⟩ ⊆ ℚ[x₀, x₁, x₂]` has `lex`-initial ideal `⟨x₀ x₂⟩`, which is squarefree, hence
`⟨x₀ x₂ - x₁²⟩` is radical. -/
theorem isRadical_lex_squarefree_witness :
    (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) * X 2 - X 1 ^ 2} :
      Ideal (MvPolynomial (Fin 3) ℚ)).IsRadical := by
  set p : MvPolynomial (Fin 3) ℚ := X 0 * X 2 - X 1 ^ 2
  have hlt : (lex : MonomialOrder (Fin 3)).degree (X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) ≺[lex]
      (lex : MonomialOrder (Fin 3)).degree ((X 0 : MvPolynomial (Fin 3) ℚ) * X 2) := by
    rw [lex.degree_pow, lex.degree_mul (X_ne_zero 0) (X_ne_zero 2), lex.degree_X, lex.degree_X,
      lex.degree_X, lex_lt_iff, Finsupp.Lex.lt_iff]
    exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
  have hdeg : (lex : MonomialOrder (Fin 3)).degree p =
      Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 := by
    dsimp only [p]
    rw [sub_eq_add_neg, lex.degree_add_of_lt (by rwa [lex.degree_neg]),
      lex.degree_mul (X_ne_zero 0) (X_ne_zero 2), lex.degree_X, lex.degree_X]
  have hmonic : (lex : MonomialOrder (Fin 3)).Monic p := by
    dsimp only [p]
    rw [sub_eq_add_neg]
    have hm1 : (lex : MonomialOrder (Fin 3)).Monic ((X 0 : MvPolynomial (Fin 3) ℚ) * X 2) :=
      lex.monic_X.mul lex.monic_X
    exact hm1.add_of_lt (by rwa [lex.degree_neg])
  have hlt_p : (lex : MonomialOrder (Fin 3)).leadingTerm p =
      squarefreeMonomial ℚ ({0, 2} : Finset (Fin 3)) := by
    rw [leadingTerm, hmonic.leadingCoeff_eq_one, hdeg, squarefreeMonomial_eq_monomial]
    congr 1
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  refine isRadical_of_isSquarefreeMonomialIdeal_initialIdeal (m := lex) ?_
  rw [initialIdeal_span_singleton, hlt_p]
  simpa only [Set.image_singleton] using
    isSquarefreeMonomialIdeal_span_image (R := ℚ) ({({0, 2} : Finset (Fin 3))} : Set _)

end MonomialOrder

namespace MvPolynomial

/-- Witness 3 (Weakly regular sequence via pairwise coprime leading monomials under a non-uniform
weight refinement of `degLex`): for weight `w = ![3, 2, 1]` on `Fin 3`, the polynomials
`x₀ + x₁ + x₂`, `x₁² + x₂³`, and `x₂` have leading monomials `x₀`, `x₁²`, and `x₂` with pairwise
disjoint supports under `MonomialOrder.weightRefinement MonomialOrder.degLex w`, hence form a
weakly regular sequence in `ℚ[x₀, x₁, x₂]`. -/
theorem isWeaklyRegular_weightedDegLex_witness :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 3) ℚ)
      [(X 0 : MvPolynomial (Fin 3) ℚ) + X 1 + X 2, X 1 ^ 2 + X 2 ^ 3, X 2] := by
  let w : Fin 3 → ℕ := ![3, 2, 1]
  let m : MonomialOrder (Fin 3) := MonomialOrder.weightRefinement MonomialOrder.degLex w
  have hw01 : Finsupp.single (1 : Fin 3) 1 ≺[m] Finsupp.single 0 1 := by
    rw [MonomialOrder.weightRefinement_lt_iff]
    exact Or.inl (by simp [w, Finsupp.weight_apply])
  have hw02 : Finsupp.single (2 : Fin 3) 1 ≺[m] Finsupp.single 0 1 := by
    rw [MonomialOrder.weightRefinement_lt_iff]
    exact Or.inl (by simp [w, Finsupp.weight_apply])
  have hw21 : 3 • Finsupp.single (2 : Fin 3) 1 ≺[m] 2 • Finsupp.single 1 1 := by
    rw [MonomialOrder.weightRefinement_lt_iff]
    exact Or.inl (by simp [w, Finsupp.weight_apply])
  have hdeg1 : m.degree (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 0 1 := by
    have h01 : m.degree (X 0 + X 1 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 0 1 := by
      rw [m.degree_add_of_lt (by simpa [m.degree_X] using hw01), m.degree_X]
    rw [m.degree_add_of_lt (by rw [h01, m.degree_X]; exact hw02), h01]
  have hmon1 : m.Monic (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℚ) := by
    have h01 : m.Monic (X 0 + X 1 : MvPolynomial (Fin 3) ℚ) :=
      m.monic_X.add_of_lt (by simpa [m.degree_X] using hw01)
    have hd01 : m.degree (X 0 + X 1 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 0 1 := by
      rw [m.degree_add_of_lt (by simpa [m.degree_X] using hw01), m.degree_X]
    exact h01.add_of_lt (by rw [hd01, m.degree_X]; exact hw02)
  have hdeg2 : m.degree (X 1 ^ 2 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) =
      2 • Finsupp.single 1 1 := by
    rw [m.degree_add_of_lt (by simpa [m.degree_pow, m.degree_X] using hw21),
      m.degree_pow, m.degree_X]
  have hmon2 : m.Monic (X 1 ^ 2 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) :=
    (m.monic_X.pow).add_of_lt (by simpa [m.degree_pow, m.degree_X] using hw21)
  have hdeg3 : m.degree (X 2 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 2 1 := m.degree_X
  refine isWeaklyRegular_of_pairwise_disjoint_degree_support m ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨hmon1.ne_zero, by simp [hmon1.leadingCoeff_eq_one]⟩
    · exact ⟨hmon2.ne_zero, by simp [hmon2.leadingCoeff_eq_one]⟩
    · exact ⟨X_ne_zero 2, by simp⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    rw [hdeg1, hdeg2, hdeg3]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp

end MvPolynomial

end Witnesses

end
