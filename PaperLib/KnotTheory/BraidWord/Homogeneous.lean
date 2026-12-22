module

public import PaperLib.KnotTheory.Braid.RibbonFramed
public import PaperLib.KnotTheory.JonesPolynomial.ConnectedSum
public import PaperLib.KnotTheory.JonesPolynomial.DegreeBounds
public import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Polynomial.Conway

/-!
# Matrix Conway Leading Terms, Self-Linking Numbers, and Homogeneous Braids

This module proves the degree bound and top-degree determinant coefficient of the canonical matrix
Conway polynomial over commutative rings, develops the algebraic self-linking number on braid words
and its compatibility with Markov braids (`PaperLib.KnotTheory.Braid.RibbonFramed`) along with
connected-sum and disjoint-union laws, defines
negative, homogeneous, and alternating braid words, and proves Stallings's unimodularity and Conway
degree and monicity theorems for homogeneous and positive closed braids.

## Main declarations

- `Matrix.coeff_seifertConwayDeterminant_of_gt`, `Matrix.coeff_seifertConwayDeterminant_card`,
  `Matrix.coeff_conwayPolynomial_of_gt`, `Matrix.natDegree_conwayPolynomial_le`,
  `Matrix.degree_conwayPolynomial_le`, `Matrix.coeff_conwayPolynomial_card`,
  `Matrix.conwayPolynomial_ne_zero_of_det_ne_zero`,
  `Matrix.natDegree_conwayPolynomial_of_det_ne_zero`,
  `Matrix.degree_conwayPolynomial_of_det_ne_zero`,
  `Matrix.leadingCoeff_conwayPolynomial_of_det_ne_zero`,
  `Matrix.isUnit_leadingCoeff_conwayPolynomial_of_isUnit_det`: degree bound `≤ |I|` and
  degree-`|I|` coefficient `(-1)^|I| * det V` of `Matrix.conwayPolynomial`.
- `TauCeti.BraidWord.selfLinking`, `TauCeti.MarkovBraid.selfLinking_toBraid`: algebraic
  self-linking number `wr(ŵ) - n` on braid words with word invariance, mirror, stabilization,
  connected-sum, and disjoint-union laws, plus Markov-braid connected-sum and disjoint-union laws.
- `TauCeti.BraidWord.IsNegative`, `TauCeti.BraidWord.IsHomogeneous`,
  `TauCeti.BraidWord.IsAlternating`: negative, homogeneous, and alternating braid-word predicates,
  permanence laws, and nontrivial witnesses on `BraidWord 2` and `BraidWord 3`.
- `TauCeti.BraidWord.StallingsLoop`, `TauCeti.BraidWord.StallingsLoop.equiv`,
  `TauCeti.BraidWord.StallingsLoop.instLinearOrder`: Stallings's level-first linear order `≺` on
  `w.seifertLoops`.
- `TauCeti.BraidWord.IsHomogeneous.isLowerTriangular_submatrix_seifertMatrix`,
  `TauCeti.BraidWord.IsHomogeneous.det_seifertMatrix`,
  `TauCeti.BraidWord.IsHomogeneous.isUnit_seifertMatrix`,
  `TauCeti.BraidWord.IsHomogeneous.natDegree_conwayPolynomial_seifertMatrix`,
  `TauCeti.BraidWord.IsPositive.monic_conwayPolynomial_seifertMatrix`: Stallings lower
  triangularity, unimodularity over `ℤ`, exact Conway degree, and monicity for positive braids.
-/

public section

open scoped Finset LaurentPolynomial Matrix Polynomial

/-! ### 1. Degree Bound and Top-Degree Coefficient of Matrix Conway Polynomials -/

namespace Matrix
section ConwayLeading
open LaurentPolynomial

variable {R : Type*} [CommRing R]
private theorem neg_one_pow_mul_self (m : ℕ) : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private theorem coeff_T_neg_sub_T_pow_of_le {k : ℕ} {d : ℤ} (hd : (k : ℤ) ≤ d) :
    ((T (-1) - T 1 : R[T;T⁻¹]) ^ k).coeff d = if d = k then (-1 : R) ^ k else 0 := by
  have hsub : (T (-1) - T 1 : R[T;T⁻¹]) = C (-1 : R) * (T 1 + C (-1 : R) * T (-1) + C 0) := by
    simp only [map_neg, map_one, map_zero, add_zero]; ring
  rw [hsub, mul_pow, ← map_pow, coeff_C_mul,
    coeff_pow_T_add_C_mul_T_neg_add_C_of_le (-1 : R) 0 k d hd]
  split_ifs <;> simp

private theorem coeff_T_neg_sub_T_pow_of_lt {k m : ℕ} (hm : k < m) :
    ((T (-1) - T 1 : R[T;T⁻¹]) ^ k).coeff (m : ℤ) = 0 := by
  rw [coeff_T_neg_sub_T_pow_of_le (by exact_mod_cast hm.le)]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (Int.ofNat.inj h) hm.ne'

private theorem coeff_T_neg_sub_T_pow_self (m : ℕ) :
    ((T (-1) - T 1 : R[T;T⁻¹]) ^ m).coeff (m : ℤ) = (-1 : R) ^ m := by
  rw [coeff_T_neg_sub_T_pow_of_le le_rfl, ite_eq_left rfl]

private theorem coeff_prod_T_sub_T_of_gt {α : Type*} (s : Finset α) (a b : α → R) :
    ∀ {d : ℤ}, (#s : ℤ) < d →
      (∏ i ∈ s, (T 1 * C (a i) - T (-1) * C (b i) : R[T;T⁻¹])).coeff d = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d hd; rw [Finset.prod_empty, coeff_one]
    exact ite_eq_right_iff.mpr (by simp at hd; omega)
  | insert x s hx ih =>
    intro d hd; rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one] at hd
    rw [Finset.prod_insert hx, sub_mul, mul_comm (T 1) (C (a x)), mul_assoc,
      mul_comm (T (-1)) (C (b x)), mul_assoc, AddMonoidAlgebra.coeff_sub, sub_apply,
      coeff_C_mul, T_mul, coeff_mul_T, coeff_C_mul, T_mul, coeff_mul_T, ih (by omega),
      ih (by omega), mul_zero, mul_zero, sub_zero]

private theorem coeff_prod_T_sub_T_card {α : Type*} (s : Finset α) (a b : α → R) :
    (∏ i ∈ s, (T 1 * C (a i) - T (-1) * C (b i) : R[T;T⁻¹])).coeff (#s : ℤ) = ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, Finset.prod_insert hx,
      Finset.prod_insert hx, sub_mul, mul_comm (T 1) (C (a x)), mul_assoc,
      mul_comm (T (-1)) (C (b x)), mul_assoc, AddMonoidAlgebra.coeff_sub, sub_apply,
      coeff_C_mul, T_mul, coeff_mul_T, coeff_C_mul, T_mul, coeff_mul_T, add_sub_cancel_right, ih,
      coeff_prod_T_sub_T_of_gt s a b (by omega), mul_zero, sub_zero]

private theorem coeff_units_zsmul (u : ℤˣ) (f : R[T;T⁻¹]) (d : ℤ) :
    (u • f).coeff d = u • f.coeff d := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section ExplicitMatrix
variable (V : Matrix ι ι R)
/-- Every Laurent exponent above `Fintype.card ι` vanishes in `V.seifertConwayDeterminant`. -/
theorem coeff_seifertConwayDeterminant_of_gt {m : ℤ} (hm : (Fintype.card ι : ℤ) < m) :
    V.seifertConwayDeterminant.coeff m = 0 := by
  rw [seifertConwayDeterminant_def, Matrix.det_apply, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [coeff_units_zsmul]; simp only [seifertConwayMatrix_apply]
  rw [coeff_prod_T_sub_T_of_gt Finset.univ (fun i ↦ V (σ i) i) (fun i ↦ V i (σ i))
    (by simpa only [Finset.card_univ] using hm), smul_zero]

/-- The degree-`Fintype.card ι` Laurent coefficient of `V.seifertConwayDeterminant` is `V.det`. -/
theorem coeff_seifertConwayDeterminant_card :
    V.seifertConwayDeterminant.coeff (Fintype.card ι : ℤ) = V.det := by
  rw [seifertConwayDeterminant_def, Matrix.det_apply, Matrix.det_apply,
    AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [coeff_units_zsmul]; simp only [seifertConwayMatrix_apply]
  rw [← Finset.card_univ,
    coeff_prod_T_sub_T_card Finset.univ (fun i ↦ V (σ i) i) (fun i ↦ V i (σ i))]

private theorem coeff_conwayPolynomial_of_gt_aux :
    ∀ (d m : ℕ), V.conwayPolynomial.natDegree < m + d → Fintype.card ι < m →
      V.conwayPolynomial.coeff m = 0
  | 0, m, hdeg, _ => Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa only [add_zero] using hdeg)
  | d + 1, m, hdeg, hm => by
    by_cases hlt : V.conwayPolynomial.natDegree < m
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · have hle : m ≤ V.conwayPolynomial.natDegree := not_lt.mp hlt
      have heval := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (m : ℤ)) V.eval₂_C_conwayPolynomial
      rw [V.coeff_seifertConwayDeterminant_of_gt (Nat.cast_lt.mpr hm),
        Polynomial.eval₂_eq_sum_range, AddMonoidAlgebra.coeff_sum, sum_apply] at heval
      rw [Finset.sum_eq_single m] at heval
      · rw [coeff_C_mul, coeff_T_neg_sub_T_pow_self] at heval
        calc V.conwayPolynomial.coeff m
            = V.conwayPolynomial.coeff m * ((-1 : R) ^ m * (-1 : R) ^ m) := by
              rw [neg_one_pow_mul_self, mul_one]
          _ = 0 := by rw [← mul_assoc, heval, zero_mul]
      · intro k _ hkm
        rcases lt_or_gt_of_ne hkm with hlt_k | hgt_k
        · rw [coeff_C_mul, coeff_T_neg_sub_T_pow_of_lt hlt_k, mul_zero]
        · have hk0 := coeff_conwayPolynomial_of_gt_aux d k (by omega) (hm.trans hgt_k)
          rw [hk0, map_zero, zero_mul, AddMonoidAlgebra.coeff_zero, zero_apply]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem

/-- Every coefficient of `V.conwayPolynomial` strictly above degree `Fintype.card ι` vanishes. -/
theorem coeff_conwayPolynomial_of_gt {m : ℕ} (hm : Fintype.card ι < m) :
    V.conwayPolynomial.coeff m = 0 :=
  coeff_conwayPolynomial_of_gt_aux V (V.conwayPolynomial.natDegree + 1) m (by omega) hm

/-- The `natDegree` of `V.conwayPolynomial` is at most `Fintype.card ι`. -/
theorem natDegree_conwayPolynomial_le : V.conwayPolynomial.natDegree ≤ Fintype.card ι :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ V.coeff_conwayPolynomial_of_gt hm

/-- The `degree` of `V.conwayPolynomial` is at most `Fintype.card ι`. -/
theorem degree_conwayPolynomial_le : V.conwayPolynomial.degree ≤ Fintype.card ι :=
  Polynomial.degree_le_of_natDegree_le V.natDegree_conwayPolynomial_le

/-- The degree-`Fintype.card ι` coefficient of `V.conwayPolynomial` is
`(-1) ^ Fintype.card ι * V.det`. -/
theorem coeff_conwayPolynomial_card :
    V.conwayPolynomial.coeff (Fintype.card ι) = (-1 : R) ^ Fintype.card ι * V.det := by
  set N := Fintype.card ι
  have heval := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (N : ℤ)) V.eval₂_C_conwayPolynomial
  rw [V.coeff_seifertConwayDeterminant_card,
    Polynomial.eval₂_eq_sum_range' C (Nat.lt_succ_of_le V.natDegree_conwayPolynomial_le),
    AddMonoidAlgebra.coeff_sum, sum_apply] at heval
  rw [Finset.sum_eq_single N] at heval
  · rw [coeff_C_mul, coeff_T_neg_sub_T_pow_self] at heval
    calc V.conwayPolynomial.coeff N
        = (-1 : R) ^ N * (-1 : R) ^ N * V.conwayPolynomial.coeff N := by
          rw [neg_one_pow_mul_self, one_mul]
      _ = (-1 : R) ^ N * (V.conwayPolynomial.coeff N * (-1 : R) ^ N) := by ring
      _ = (-1 : R) ^ N * V.det := by rw [heval]
  · intro k hk hkN
    have hlt : k < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkN
    rw [coeff_C_mul, coeff_T_neg_sub_T_pow_of_lt hlt, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hmem

end ExplicitMatrix

section ImplicitMatrix
variable {V : Matrix ι ι R}
private theorem coeff_conwayPolynomial_card_ne_zero_of_det_ne_zero (hV : V.det ≠ 0) :
    V.conwayPolynomial.coeff (Fintype.card ι) ≠ 0 := by
  intro hzero; rw [V.coeff_conwayPolynomial_card] at hzero; apply hV
  calc V.det = (-1 : R) ^ Fintype.card ι * ((-1 : R) ^ Fintype.card ι * V.det) := by
        rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    _ = 0 := by rw [hzero, mul_zero]

/-- If `V.det ≠ 0`, then `V.conwayPolynomial` is nonzero. -/
theorem conwayPolynomial_ne_zero_of_det_ne_zero (hV : V.det ≠ 0) : V.conwayPolynomial ≠ 0 :=
  fun hp ↦ coeff_conwayPolynomial_card_ne_zero_of_det_ne_zero hV (by rw [hp, Polynomial.coeff_zero])

/-- If `V.det ≠ 0`, then `V.conwayPolynomial` has exact `natDegree` equal to `Fintype.card ι`. -/
theorem natDegree_conwayPolynomial_of_det_ne_zero (hV : V.det ≠ 0) :
    V.conwayPolynomial.natDegree = Fintype.card ι :=
  le_antisymm V.natDegree_conwayPolynomial_le
    (Polynomial.le_natDegree_of_ne_zero (coeff_conwayPolynomial_card_ne_zero_of_det_ne_zero hV))

/-- If `V.det ≠ 0`, then `V.conwayPolynomial` has exact `degree` equal to `Fintype.card ι`. -/
theorem degree_conwayPolynomial_of_det_ne_zero (hV : V.det ≠ 0) :
    V.conwayPolynomial.degree = Fintype.card ι := by
  rw [Polynomial.degree_eq_natDegree (conwayPolynomial_ne_zero_of_det_ne_zero hV),
    natDegree_conwayPolynomial_of_det_ne_zero hV]

/-- If `V.det ≠ 0`, then `V.conwayPolynomial.leadingCoeff = (-1) ^ Fintype.card ι * V.det`. -/
theorem leadingCoeff_conwayPolynomial_of_det_ne_zero (hV : V.det ≠ 0) :
    V.conwayPolynomial.leadingCoeff = (-1 : R) ^ Fintype.card ι * V.det := by
  rw [Polynomial.leadingCoeff, natDegree_conwayPolynomial_of_det_ne_zero hV,
    V.coeff_conwayPolynomial_card]

/-- Over any commutative ring, if `IsUnit V.det`, then `IsUnit V.conwayPolynomial.leadingCoeff`. -/
theorem isUnit_leadingCoeff_conwayPolynomial_of_isUnit_det (hV : IsUnit V.det) :
    IsUnit V.conwayPolynomial.leadingCoeff := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact @isUnit_of_subsingleton _ _ hsub _
  · rw [leadingCoeff_conwayPolynomial_of_det_ne_zero hV.ne_zero]
    exact ((isUnit_one.neg).pow (Fintype.card ι)).mul hV

end ImplicitMatrix
end ConwayLeading
end Matrix

/-! ### 2. Self-Linking Numbers on Braid Words and Markov Braids -/

namespace TauCeti
namespace BraidWord
open BraidGroup

section SelfLinking
variable {n : ℕ}
/-- The **algebraic self-linking number** `sl(w) = wr(ŵ) - n` of a braid word on `n` strands. -/
def selfLinking (w : BraidWord n) : ℤ := w.closure.writhe - n

/-- Defining equation for `TauCeti.BraidWord.selfLinking`. -/
theorem selfLinking_def (w : BraidWord n) : w.selfLinking = w.closure.writhe - n := (rfl)

/-- The empty braid word on `n` strands has algebraic self-linking number `-n`. -/
@[simp, grind =] theorem selfLinking_nil : selfLinking ([] : BraidWord n) = -(n : ℤ) := by
  rw [selfLinking_def, writhe_closure, toBraid_nil, map_one, toAdd_one, zero_sub]

/-- The self-linking number of `w` equals the Artin exponent sum of `w.toBraid` minus `n`. -/
theorem selfLinking_eq_exponentSum_sub (w : BraidWord n) :
    w.selfLinking = Multiplicative.toAdd (ArtinGroup.exponentSum _ w.toBraid) - n := by
  rw [selfLinking_def, writhe_closure]

/-- Braid words on `n` strands representing the same Artin braid have equal self-linking numbers. -/
theorem selfLinking_eq_of_toBraid_eq {w w' : BraidWord n} (h : w.toBraid = w'.toBraid) :
    w.selfLinking = w'.selfLinking := by
  rw [selfLinking_eq_exponentSum_sub, selfLinking_eq_exponentSum_sub, h]

/-- Braid-word equivalence preserves the algebraic self-linking number. -/
theorem WordEquiv.selfLinking_eq {w w' : BraidWord n} (h : WordEquiv w w') :
    w.selfLinking = w'.selfLinking := selfLinking_eq_of_toBraid_eq h.toBraid_eq

/-- Cyclic rotation of a braid word preserves its algebraic self-linking number. -/
@[simp, grind =] theorem selfLinking_rotate (w : BraidWord n) (k : ℕ) :
    selfLinking (n := n) (w.rotate k) = w.selfLinking := by
  rw [selfLinking_eq_exponentSum_sub, selfLinking_eq_exponentSum_sub, exponentSum_toBraid,
    exponentSum_toBraid, toAdd_ofAdd, toAdd_ofAdd,
    ((List.rotate_perm w k).map (fun x : Fin (n - 1) × ℤˣ ↦ (x.2 : ℤ))).sum_eq]

/-- Reversing the letter order of a braid word preserves its algebraic self-linking number. -/
@[simp, grind =] theorem selfLinking_reverse (w : BraidWord n) :
    selfLinking (n := n) w.reverse = w.selfLinking := by
  rw [selfLinking_eq_exponentSum_sub, selfLinking_eq_exponentSum_sub, toBraid_reverse,
    BraidGroup.exponentSum_reverse]

/-- Mirroring a braid word negates its writhe, so `sl(w*) = -sl(w) - 2n`. -/
theorem selfLinking_mirror (w : BraidWord n) : w.mirror.selfLinking = -w.selfLinking - 2 * n := by
  rw [selfLinking_eq_exponentSum_sub, selfLinking_eq_exponentSum_sub, toBraid_mirror,
    BraidGroup.exponentSum_mirror, toAdd_inv]; ring

/-- Mirror symmetry of the self-linking number on `n` strands: `sl(w*) + sl(w) = -2n`. -/
theorem selfLinking_mirror_add_selfLinking (w : BraidWord n) :
    w.mirror.selfLinking + w.selfLinking = -2 * (n : ℤ) := by rw [selfLinking_mirror]; ring

/-- Adjoining an uncrossed top strand decreases the self-linking number by `1`. -/
@[simp, grind =] theorem selfLinking_strandIncl (w : BraidWord (n + 1)) :
    w.strandIncl.selfLinking = w.selfLinking - 1 := by
  rw [selfLinking_eq_exponentSum_sub, selfLinking_eq_exponentSum_sub, toBraid_strandIncl,
    BraidGroup.exponentSum_strandIncl]; push_cast; ring

/-- Markov stabilization with sign `ε ∈ {±1}` shifts the self-linking number by `ε - 1`. -/
theorem selfLinking_stabilize (w : BraidWord (n + 1)) (ε : ℤˣ) :
    (w.stabilize ε).selfLinking = w.selfLinking + ((ε : ℤ) - 1) := by
  rw [selfLinking_eq_exponentSum_sub, selfLinking_eq_exponentSum_sub, toBraid_stabilize, map_mul,
    BraidGroup.exponentSum_strandIncl, map_zpow, BraidGroup.exponentSum_sigma, toAdd_mul,
    toAdd_zpow, toAdd_ofAdd]; push_cast; ring

/-- Positive Markov stabilization preserves the algebraic self-linking number. -/
@[simp, grind =] theorem selfLinking_stabilize_one (w : BraidWord (n + 1)) :
    (w.stabilize 1).selfLinking = w.selfLinking := by
  rw [selfLinking_stabilize, Units.val_one, sub_self, add_zero]

/-- Negative Markov stabilization decreases the algebraic self-linking number by `2`. -/
@[simp, grind =] theorem selfLinking_stabilize_neg_one (w : BraidWord (n + 1)) :
    (w.stabilize (-1)).selfLinking = w.selfLinking - 2 := by
  rw [selfLinking_stabilize, Units.val_neg, Units.val_one]; ring

/-- Shared-strand connected sum law: `sl(w₁ # w₂) = sl(w₁) + sl(w₂) + 1`. -/
@[simp, grind =] theorem selfLinking_connectedSum {m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    (w₁.connectedSum w₂).selfLinking = w₁.selfLinking + w₂.selfLinking + 1 := by
  rw [selfLinking_eq_exponentSum_sub, selfLinking_eq_exponentSum_sub,
    selfLinking_eq_exponentSum_sub, toBraid_connectedSum, map_mul, BraidGroup.exponentSum_castAdd,
    BraidGroup.exponentSum_natAdd, toAdd_mul]; push_cast; ring

/-- Split disjoint union law: `sl(w₁ ⊔ w₂) = sl(w₁) + sl(w₂)`. -/
@[simp, grind =] theorem selfLinking_disjointUnion {m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    (w₁.disjointUnion w₂).selfLinking = w₁.selfLinking + w₂.selfLinking := by
  rw [disjointUnion_def, selfLinking_connectedSum, selfLinking_strandIncl]; ring

/-- For a positive braid word `w` on `n` strands, `sl(w) = ℓ(w) - n`. -/
theorem IsPositive.selfLinking {w : BraidWord n} (hw : w.IsPositive) :
    w.selfLinking = (w.length : ℤ) - n := by rw [selfLinking_def, hw.writhe_closure]

end SelfLinking
end BraidWord

namespace MarkovBraid
open BraidGroup BraidWord PaperLib.MarkovBraid

/-- Evaluating `MarkovBraid.selfLinking` on `⟨n, w.toBraid⟩` recovers `w.selfLinking`. -/
@[grind =] theorem selfLinking_toBraid {n : ℕ} (w : BraidWord (n + 1)) :
    selfLinking ⟨n, w.toBraid⟩ = w.selfLinking := by
  rw [selfLinking_mk, PaperLib.BraidGroup.writhe_def, BraidWord.selfLinking_eq_exponentSum_sub]
  push_cast; rfl

/-- The trivial `(n + 1)`-strand Markov braid has algebraic self-linking number `-(n + 1)`. -/
@[grind =] theorem selfLinking_one (n : ℕ) : selfLinking ⟨n, 1⟩ = -(n + 1 : ℤ) := by
  rw [selfLinking_mk, PaperLib.BraidGroup.writhe_one, zero_sub]

/-- Mirror symmetry of the self-linking number for Markov braids: `sl(β*) + sl(β) = -2(n + 1)`. -/
theorem selfLinking_mirror_add_selfLinking (β : MarkovBraid) :
    selfLinking β.mirror + selfLinking β = -2 * (β.predStrands + 1 : ℤ) := by
  rw [PaperLib.MarkovBraid.selfLinking_mirror, PaperLib.MarkovBraid.selfLinking_def, strands_def]
  push_cast; ring

/-- Adjoining an uncrossed top strand to a Markov braid decreases its self-linking number by `1`. -/
@[grind =] theorem selfLinking_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    selfLinking ⟨n + 1, BraidGroup.strandIncl b⟩ = selfLinking ⟨n, b⟩ - 1 := by
  rw [selfLinking_mk, selfLinking_mk, PaperLib.BraidGroup.writhe_strandIncl]; push_cast; ring

/-- Shared-strand connected sum law for Markov braids: `sl(β₁ # β₂) = sl(β₁) + sl(β₂) + 1`. -/
@[simp, grind =] theorem selfLinking_connectedSum (β₁ β₂ : MarkovBraid) :
    selfLinking (β₁.connectedSum β₂) = selfLinking β₁ + selfLinking β₂ + 1 := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  simp only [connectedSum_mk, selfLinking_mk, PaperLib.BraidGroup.writhe_mul,
    PaperLib.BraidGroup.writhe_castAdd, PaperLib.BraidGroup.writhe_natAdd]; push_cast; ring

/-- Split disjoint union law for Markov braids: `sl(β₁ ⊔ β₂) = sl(β₁) + sl(β₂)`. -/
@[simp, grind =] theorem selfLinking_disjointUnion (β₁ β₂ : MarkovBraid) :
    selfLinking (β₁.disjointUnion β₂) = selfLinking β₁ + selfLinking β₂ := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  simp only [disjointUnion_mk, selfLinking_mk, PaperLib.BraidGroup.writhe_mul,
    PaperLib.BraidGroup.writhe_castAdd, PaperLib.BraidGroup.writhe_strandIncl,
    PaperLib.BraidGroup.writhe_natAdd]; push_cast; ring

end MarkovBraid

namespace BraidWord

/-- On `n + 1` strands, `w.selfLinking` agrees with `MarkovBraid.selfLinking ⟨n, w.toBraid⟩`. -/
theorem selfLinking_eq_markov_selfLinking {n : ℕ} (w : BraidWord (n + 1)) :
    w.selfLinking = PaperLib.MarkovBraid.selfLinking ⟨n, w.toBraid⟩ :=
  (MarkovBraid.selfLinking_toBraid w).symm

/-! ### 3. Negative, Homogeneous, and Alternating Braid Words -/

section Predicates
variable {n : ℕ}
/-- A braid word is **negative** if every letter in the word has crossing sign `-1`. -/
def IsNegative (w : BraidWord n) : Prop := ∀ x ∈ w, x.2 = -1

/-- Definitional equation of `TauCeti.BraidWord.IsNegative`. -/
theorem isNegative_def (w : BraidWord n) : w.IsNegative = ∀ x ∈ w, x.2 = -1 := (rfl)

/-- Characterization of negative braid words. -/
@[grind =] theorem isNegative_iff {w : BraidWord n} : w.IsNegative ↔ ∀ x ∈ w, x.2 = -1 := Iff.rfl

/-- The empty braid word is negative. -/
@[simp, grind =] theorem isNegative_nil : IsNegative ([] : BraidWord n) := by simp [isNegative_iff]

/-- A cons word `x :: w` is negative if and only if `x.2 = -1` and `w` is negative. -/
@[simp, grind =] theorem isNegative_cons (x : Fin (n - 1) × ℤˣ) (w : BraidWord n) :
    IsNegative (x :: w) ↔ x.2 = -1 ∧ w.IsNegative := by simp [isNegative_iff]

/-- A concatenation `u ++ v` is negative if and only if both `u` and `v` are negative. -/
@[simp, grind =] theorem isNegative_append (u v : BraidWord n) :
    IsNegative (u ++ v) ↔ u.IsNegative ∧ v.IsNegative := by
  simp only [isNegative_iff, List.mem_append, or_imp, forall_and]

/-- Reversing letter order preserves and reflects negativity of braid words. -/
@[simp, grind =] theorem isNegative_reverse_iff (w : BraidWord n) :
    IsNegative w.reverse ↔ w.IsNegative := by simp [isNegative_iff]

/-- Cyclic rotation preserves and reflects negativity of braid words. -/
@[simp, grind =] theorem isNegative_rotate_iff (w : BraidWord n) (k : ℕ) :
    IsNegative (w.rotate k) ↔ w.IsNegative := by simp only [isNegative_iff, List.mem_rotate]

/-- Strand inclusion preserves and reflects negativity of braid words. -/
@[simp, grind =] theorem isNegative_strandIncl_iff {k : ℕ} (w : BraidWord (k + 1)) :
    w.strandIncl.IsNegative ↔ w.IsNegative := by
  simp only [isNegative_iff, strandIncl_def, List.mem_map]
  exact ⟨fun h x hx ↦ h (x.1.castSucc, x.2) ⟨x, hx, rfl⟩, by rintro h _ ⟨y, hy, rfl⟩; exact h y hy⟩

/-- A braid word is negative if and only if its mirror image is positive. -/
theorem isNegative_iff_isPositive_mirror {w : BraidWord n} :
    w.IsNegative ↔ w.mirror.IsPositive := by
  simp only [isNegative_iff, isPositive_iff, mirror_def, List.mem_map]
  refine ⟨by rintro h _ ⟨y, hy, rfl⟩; rw [h y hy, neg_neg], fun h x hx ↦ ?_⟩
  exact neg_eq_iff_eq_neg.mp (h (x.1, -x.2) ⟨x, hx, rfl⟩)

/-- The mirror image of a braid word is positive if and only if the word is negative. -/
@[simp, grind =] theorem isPositive_mirror_iff (w : BraidWord n) :
    w.mirror.IsPositive ↔ w.IsNegative := isNegative_iff_isPositive_mirror.symm

/-- The mirror image of a braid word is negative if and only if the word is positive. -/
@[simp, grind =] theorem isNegative_mirror_iff (w : BraidWord n) :
    w.mirror.IsNegative ↔ w.IsPositive := by rw [isNegative_iff_isPositive_mirror, mirror_mirror]

/-- For a negative braid word `w` on `n` strands, `sl(w) = -ℓ(w) - n`. -/
theorem IsNegative.selfLinking {w : BraidWord n} (hw : w.IsNegative) :
    w.selfLinking = -(w.length : ℤ) - n := by
  have hm : w.mirror.IsPositive := isNegative_iff_isPositive_mirror.mp hw
  have hsum := w.selfLinking_mirror_add_selfLinking
  rw [hm.selfLinking, length_mirror] at hsum; omega

/-- The single negative crossing `[(0, -1)]` on two strands is a negative braid word. -/
theorem isNegative_single_neg : IsNegative ([(0, -1)] : BraidWord 2) := by simp [isNegative_iff]

/-- The single positive crossing `[(0, 1)]` on two strands is not a negative braid word. -/
theorem not_isNegative_single_pos : ¬ IsNegative ([(0, 1)] : BraidWord 2) := by
  simp [isNegative_iff]

/-- A braid word is **homogeneous** (in the sense of Stallings) if any two letters on the same
level carry the same crossing sign. -/
def IsHomogeneous (w : BraidWord n) : Prop := ∀ x ∈ w, ∀ y ∈ w, x.1 = y.1 → x.2 = y.2

/-- Definitional equation of `TauCeti.BraidWord.IsHomogeneous`. -/
theorem isHomogeneous_def (w : BraidWord n) :
    w.IsHomogeneous = ∀ x ∈ w, ∀ y ∈ w, x.1 = y.1 → x.2 = y.2 := (rfl)

/-- Characterization of homogeneous braid words. -/
@[grind =] theorem isHomogeneous_iff {w : BraidWord n} :
    w.IsHomogeneous ↔ ∀ x ∈ w, ∀ y ∈ w, x.1 = y.1 → x.2 = y.2 := Iff.rfl

/-- The empty braid word is homogeneous. -/
@[simp] theorem isHomogeneous_nil : IsHomogeneous ([] : BraidWord n) := by simp [isHomogeneous_iff]

/-- A cons word `x :: w` is homogeneous iff every letter in `w` at level `x.1` has sign `x.2` and
`w` is homogeneous. -/
@[grind =] theorem isHomogeneous_cons (x : Fin (n - 1) × ℤˣ) (w : BraidWord n) :
    IsHomogeneous (x :: w) ↔ (∀ y ∈ w, y.1 = x.1 → y.2 = x.2) ∧ w.IsHomogeneous := by
  simp only [isHomogeneous_iff, List.mem_cons]
  refine ⟨fun h ↦ ⟨fun y hy hyx ↦ h y (Or.inr hy) x (Or.inl rfl) hyx,
    fun a ha b hb hab ↦ h a (Or.inr ha) b (Or.inr hb) hab⟩, ?_⟩
  rintro ⟨hxw, hw⟩ a (rfl | ha) b (rfl | hb) hab
  · rfl
  · exact (hxw b hb hab.symm).symm
  · exact hxw a ha hab
  · exact hw a ha b hb hab

/-- Characterization of homogeneity for a concatenated braid word `u ++ v`. -/
theorem isHomogeneous_append (u v : BraidWord n) :
    IsHomogeneous (u ++ v) ↔
      u.IsHomogeneous ∧ v.IsHomogeneous ∧ ∀ x ∈ u, ∀ y ∈ v, x.1 = y.1 → x.2 = y.2 := by
  simp only [isHomogeneous_iff, List.mem_append]
  refine ⟨fun h ↦ ⟨fun x hx y hy ↦ h x (Or.inl hx) y (Or.inl hy),
    fun x hx y hy ↦ h x (Or.inr hx) y (Or.inr hy),
    fun x hx y hy ↦ h x (Or.inl hx) y (Or.inr hy)⟩, ?_⟩
  rintro ⟨hu, hv, huv⟩ x (hx | hx) y (hy | hy) hxy
  · exact hu x hx y hy hxy
  · exact huv x hx y hy hxy
  · exact (huv y hy x hx hxy.symm).symm
  · exact hv x hx y hy hxy

/-- The figure-eight braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands is homogeneous. -/
theorem isHomogeneous_figureEight :
    IsHomogeneous ([(0, 1), (1, -1), (0, 1), (1, -1)] : BraidWord 3) := by
  rw [isHomogeneous_iff]; decide

/-- The canceling pair `σ₀ σ₀⁻¹` on two strands is not homogeneous. -/
theorem not_isHomogeneous_canceling_pair :
    ¬ IsHomogeneous ([(0, 1), (0, -1)] : BraidWord 2) := by rw [isHomogeneous_iff]; decide

/-- A braid word is **alternating** if there exists `η ∈ {±1}` such that every letter `(i, ε)` in
`w` satisfies `ε = (-1)^i * η`. -/
def IsAlternating (w : BraidWord n) : Prop := ∃ η : ℤˣ, ∀ x ∈ w, x.2 = (-1) ^ (x.1 : ℕ) * η

/-- Definitional equation of `TauCeti.BraidWord.IsAlternating`. -/
theorem isAlternating_def (w : BraidWord n) :
    w.IsAlternating = ∃ η : ℤˣ, ∀ x ∈ w, x.2 = (-1) ^ (x.1 : ℕ) * η := (rfl)

/-- Characterization of alternating braid words. -/
@[grind =] theorem isAlternating_iff {w : BraidWord n} :
    w.IsAlternating ↔ ∃ η : ℤˣ, ∀ x ∈ w, x.2 = (-1) ^ (x.1 : ℕ) * η := Iff.rfl

/-- The empty braid word is alternating. -/
@[simp] theorem isAlternating_nil : IsAlternating ([] : BraidWord n) := ⟨1, by simp⟩

/-- A cons word `x :: w` is alternating iff every letter in `w` matches the alternating sign
determined by `x`. -/
@[grind =] theorem isAlternating_cons (x : Fin (n - 1) × ℤˣ) (w : BraidWord n) :
    IsAlternating (x :: w) ↔ ∀ y ∈ w, y.2 = (-1) ^ (y.1 : ℕ) * ((-1) ^ (x.1 : ℕ) * x.2) := by
  have hsq (k : ℕ) : ((-1 : ℤˣ) ^ k) * ((-1 : ℤˣ) ^ k) = 1 := by
    rw [← mul_pow, show (-1 : ℤˣ) * -1 = 1 by decide, one_pow]
  simp only [isAlternating_iff, List.mem_cons, forall_eq_or_imp]
  refine ⟨fun ⟨η, hx, hw⟩ y hy ↦ ?_,
    fun hw ↦ ⟨(-1) ^ (x.1 : ℕ) * x.2, by rw [← mul_assoc, hsq, one_mul], hw⟩⟩
  rw [hw y hy, hx, ← mul_assoc ((-1 : ℤˣ) ^ (x.1 : ℕ)), hsq, one_mul]

/-- Characterization of alternating braid words under concatenation. -/
theorem isAlternating_append (u v : BraidWord n) :
    IsAlternating (u ++ v) ↔
      ∃ η : ℤˣ, (∀ x ∈ u, x.2 = (-1) ^ (x.1 : ℕ) * η) ∧
        (∀ y ∈ v, y.2 = (-1) ^ (y.1 : ℕ) * η) := by
  simp only [isAlternating_iff, List.mem_append, or_imp, forall_and]

/-- Mirror reflection preserves and reflects the alternating property of braid words. -/
@[simp, grind =]
theorem isAlternating_mirror_iff (w : BraidWord n) : w.mirror.IsAlternating ↔ w.IsAlternating := by
  simp only [isAlternating_iff, mirror_def, List.mem_map]
  constructor
  · rintro ⟨η, hη⟩; refine ⟨-η, fun x hx ↦ ?_⟩
    have hm := hη (x.1, -x.2) ⟨x, hx, rfl⟩; rw [mul_neg, ← hm, neg_neg]
  · rintro ⟨η, hη⟩; refine ⟨-η, ?_⟩; rintro _ ⟨y, hy, rfl⟩; rw [hη y hy, mul_neg]

/-- Reversing letter order preserves and reflects the alternating property of braid words. -/
@[simp, grind =] theorem isAlternating_reverse_iff (w : BraidWord n) :
    IsAlternating w.reverse ↔ w.IsAlternating := by simp [isAlternating_iff]

/-- Cyclic rotation preserves and reflects the alternating property of braid words. -/
@[simp, grind =] theorem isAlternating_rotate_iff (w : BraidWord n) (k : ℕ) :
    IsAlternating (w.rotate k) ↔ w.IsAlternating := by
  simp only [isAlternating_iff, List.mem_rotate]

/-- Strand inclusion preserves and reflects the alternating property of braid words. -/
@[simp, grind =] theorem isAlternating_strandIncl_iff {k : ℕ} (w : BraidWord (k + 1)) :
    w.strandIncl.IsAlternating ↔ w.IsAlternating := by
  simp only [isAlternating_iff, strandIncl_def, List.mem_map]
  refine ⟨fun ⟨η, hη⟩ ↦ ⟨η, fun x hx ↦ hη (x.1.castSucc, x.2) ⟨x, hx, rfl⟩⟩, fun ⟨η, hη⟩ ↦ ⟨η, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩; simpa only [Fin.val_castSucc] using hη y hy

/-- The figure-eight braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands is alternating (with `η = 1`). -/
theorem isAlternating_figureEight :
    IsAlternating ([(0, 1), (1, -1), (0, 1), (1, -1)] : BraidWord 3) := ⟨1, by decide⟩

/-- The positive three-strand word `σ₀ σ₁` is homogeneous and positive, but not alternating. -/
theorem not_isAlternating_pos_three_strand : ¬ IsAlternating ([(0, 1), (1, 1)] : BraidWord 3) := by
  rintro ⟨η, hη⟩
  have h0 := hη (0, 1) (by simp); have h1 := hη (1, 1) (by simp)
  rcases Int.units_eq_one_or η with rfl | rfl <;> revert h0 h1 <;> decide

/-! ### 4. Closure Properties of Homogeneous Braid Words -/

/-- Every positive braid word is homogeneous. -/
theorem IsPositive.isHomogeneous {w : BraidWord n} (hw : w.IsPositive) : w.IsHomogeneous :=
  fun x hx y hy _ ↦ ((isPositive_iff.mp hw) x hx).trans ((isPositive_iff.mp hw) y hy).symm

/-- Every negative braid word is homogeneous. -/
theorem IsNegative.isHomogeneous {w : BraidWord n} (hw : w.IsNegative) : w.IsHomogeneous :=
  fun x hx y hy _ ↦ (hw x hx).trans (hw y hy).symm

/-- Every alternating braid word is homogeneous. -/
theorem IsAlternating.isHomogeneous {w : BraidWord n} (hw : w.IsAlternating) :
    w.IsHomogeneous := by obtain ⟨η, hη⟩ := hw; intro x hx y hy hxy; rw [hη x hx, hη y hy, hxy]

/-- Mirror reflection preserves homogeneity of braid words. -/
theorem IsHomogeneous.mirror {w : BraidWord n} (hw : w.IsHomogeneous) : w.mirror.IsHomogeneous := by
  rw [isHomogeneous_iff, mirror_def]; intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact congrArg Neg.neg (hw x hx y hy hab)

/-- Mirroring preserves and reflects homogeneity of braid words. -/
@[simp, grind =]
theorem isHomogeneous_mirror_iff (w : BraidWord n) : w.mirror.IsHomogeneous ↔ w.IsHomogeneous :=
  ⟨fun h ↦ by simpa only [mirror_mirror] using h.mirror, IsHomogeneous.mirror⟩

/-- Word reversal preserves homogeneity of braid words. -/
theorem IsHomogeneous.reverse {w : BraidWord n} (hw : w.IsHomogeneous) : IsHomogeneous w.reverse :=
  fun x hx y hy hxy ↦ hw x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy) hxy

/-- Word reversal preserves and reflects homogeneity of braid words. -/
@[simp, grind =] theorem isHomogeneous_reverse_iff (w : BraidWord n) :
    IsHomogeneous w.reverse ↔ w.IsHomogeneous :=
  ⟨fun h ↦ by simpa only [List.reverse_reverse] using h.reverse, IsHomogeneous.reverse⟩

/-- Cyclic rotation preserves homogeneity of braid words. -/
theorem IsHomogeneous.rotate {w : BraidWord n} (hw : w.IsHomogeneous) (k : ℕ) :
    IsHomogeneous (w.rotate k) :=
  fun x hx y hy hxy ↦ hw x (List.mem_rotate.mp hx) y (List.mem_rotate.mp hy) hxy

/-- Cyclic rotation preserves and reflects homogeneity of braid words. -/
@[simp, grind =] theorem isHomogeneous_rotate_iff (w : BraidWord n) (k : ℕ) :
    IsHomogeneous (w.rotate k) ↔ w.IsHomogeneous := by
  simp only [isHomogeneous_iff, List.mem_rotate]

/-- Strand inclusion preserves homogeneity on `k + 1` strands. -/
theorem IsHomogeneous.strandIncl {k : ℕ} {w : BraidWord (k + 1)} (hw : w.IsHomogeneous) :
    w.strandIncl.IsHomogeneous := by
  rw [isHomogeneous_iff, strandIncl_def]; intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact hw x hx y hy (Fin.castSucc_injective k hab)

/-- Strand inclusion preserves and reflects homogeneity on `k + 1` strands. -/
@[simp, grind =] theorem isHomogeneous_strandIncl_iff {k : ℕ} (w : BraidWord (k + 1)) :
    w.strandIncl.IsHomogeneous ↔ w.IsHomogeneous := by
  refine ⟨fun h x hx y hy hxy ↦ ?_, IsHomogeneous.strandIncl⟩
  rw [isHomogeneous_iff, strandIncl_def] at h
  exact h (x.1.castSucc, x.2) (List.mem_map_of_mem hx)
    (y.1.castSucc, y.2) (List.mem_map_of_mem hy) (congrArg Fin.castSucc hxy)

/-- Shared-strand connected sum of braid words is homogeneous iff both summands are homogeneous. -/
@[simp, grind =] theorem isHomogeneous_connectedSum_iff {k m : ℕ} (w₁ : BraidWord (k + 1))
    (w₂ : BraidWord (m + 1)) :
    (w₁.connectedSum w₂).IsHomogeneous ↔ w₁.IsHomogeneous ∧ w₂.IsHomogeneous := by
  rw [connectedSum_def, isHomogeneous_append]
  have hdisj :
      ∀ x ∈ w₁.map (fun x : Fin k × ℤˣ ↦ (Fin.castAdd m x.1, x.2)),
        ∀ y ∈ w₂.map (fun x : Fin m × ℤˣ ↦ (Fin.natAdd k x.1, x.2)),
          x.1 = y.1 → x.2 = y.2 := by
    intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
    have hval := congrArg Fin.val hab; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    exact absurd hval (by have := x.1.isLt; omega)
  refine ⟨fun ⟨ha, hb, _⟩ ↦ ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_, hdisj⟩⟩
  · exact ha (Fin.castAdd m x.1, x.2) (List.mem_map_of_mem hx)
      (Fin.castAdd m y.1, y.2) (List.mem_map_of_mem hy) (congrArg (Fin.castAdd m) hxy)
  · exact hb (Fin.natAdd k x.1, x.2) (List.mem_map_of_mem hx)
      (Fin.natAdd k y.1, y.2) (List.mem_map_of_mem hy) (congrArg (Fin.natAdd k) hxy)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact h₁ x hx y hy (Fin.castAdd_injective k m hab)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact h₂ x hx y hy (Fin.natAdd_injective m k hab)

/-- Connected sum of homogeneous braid words is homogeneous. -/
theorem IsHomogeneous.connectedSum {k m : ℕ} {w₁ : BraidWord (k + 1)} {w₂ : BraidWord (m + 1)}
    (h₁ : w₁.IsHomogeneous) (h₂ : w₂.IsHomogeneous) : (w₁.connectedSum w₂).IsHomogeneous :=
  (isHomogeneous_connectedSum_iff w₁ w₂).mpr ⟨h₁, h₂⟩

/-- Disjoint union of braid words is homogeneous if and only if both summands are homogeneous. -/
@[simp, grind =] theorem isHomogeneous_disjointUnion_iff {k m : ℕ} (w₁ : BraidWord (k + 1))
    (w₂ : BraidWord (m + 1)) :
    (w₁.disjointUnion w₂).IsHomogeneous ↔ w₁.IsHomogeneous ∧ w₂.IsHomogeneous := by
  rw [disjointUnion_def, isHomogeneous_connectedSum_iff, isHomogeneous_strandIncl_iff]

/-- Disjoint union of homogeneous braid words is homogeneous. -/
theorem IsHomogeneous.disjointUnion {k m : ℕ} {w₁ : BraidWord (k + 1)} {w₂ : BraidWord (m + 1)}
    (h₁ : w₁.IsHomogeneous) (h₂ : w₂.IsHomogeneous) : (w₁.disjointUnion w₂).IsHomogeneous :=
  (isHomogeneous_disjointUnion_iff w₁ w₂).mpr ⟨h₁, h₂⟩

/-- Markov stabilization preserves and reflects homogeneity of braid words. -/
@[simp, grind =] theorem isHomogeneous_stabilize_iff {k : ℕ} (w : BraidWord (k + 1)) (ε : ℤˣ) :
    (w.stabilize ε).IsHomogeneous ↔ w.IsHomogeneous := by
  rw [stabilize_def, isHomogeneous_append, isHomogeneous_strandIncl_iff]
  have hsingle : IsHomogeneous ([(Fin.last k, ε)] : BraidWord (k + 2)) := by
    simp [isHomogeneous_iff]
  have hdisj : ∀ x ∈ w.strandIncl, ∀ y ∈ ([(Fin.last k, ε)] : BraidWord (k + 2)),
      x.1 = y.1 → x.2 = y.2 := by
    rw [strandIncl_def]; intro a ha y hy hxy; obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_singleton] at hy; subst hy; exact absurd hxy (Fin.castSucc_ne_last x.1)
  rw [and_iff_left ⟨hsingle, hdisj⟩]

end Predicates

/-! ### 5. Stallings Linear Order, Unimodularity, and Conway Monicity -/

section StallingsCarrier
variable {n : ℕ}
/-- Carrier of the basis loops `w.seifertLoops` of the canonical Seifert surface of `w`, equipped
with Stallings's level-first linear order (`≺`). -/
@[ext]
structure StallingsLoop (w : BraidWord n) where
  /-- The underlying canonical Seifert basis loop in `w.seifertLoops`. -/
  toSeifertLoop : w.seifertLoops

namespace StallingsLoop

/-- The first band position of a Stallings loop lies strictly within `w`. -/
theorem fst_lt_length {w : BraidWord n} (a : StallingsLoop w) :
    a.toSeifertLoop.val.1 < w.length :=
        ((w.mem_seifertLoops).mp a.toSeifertLoop.property).fst_lt_length

/-- The second band position of a Stallings loop lies strictly within `w`. -/
theorem snd_lt_length {w : BraidWord n} (a : StallingsLoop w) :
    a.toSeifertLoop.val.2 < w.length :=
        ((w.mem_seifertLoops).mp a.toSeifertLoop.property).snd_lt_length

/-- Canonical bijection between `StallingsLoop w` and `w.seifertLoops`. -/
def equiv (w : BraidWord n) : StallingsLoop w ≃ w.seifertLoops :=
  ⟨StallingsLoop.toSeifertLoop, StallingsLoop.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Defining equation for `TauCeti.BraidWord.StallingsLoop.equiv`. -/
theorem equiv_def (w : BraidWord n) :
    StallingsLoop.equiv w =
      ⟨StallingsLoop.toSeifertLoop, StallingsLoop.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := (rfl)

/-- Applying `StallingsLoop.equiv w` extracts the underlying Seifert loop `a.toSeifertLoop`. -/
@[simp, grind =] theorem equiv_apply {w : BraidWord n} (a : StallingsLoop w) :
    StallingsLoop.equiv w a = a.toSeifertLoop := (rfl)

/-- Applying `(StallingsLoop.equiv w).symm` wraps a Seifert loop into `StallingsLoop w`. -/
@[simp, grind =] theorem equiv_symm_apply {w : BraidWord n} (a : w.seifertLoops) :
    (StallingsLoop.equiv w).symm a = ⟨a⟩ := (rfl)

/-- Finite-type structure on `StallingsLoop w` transported along `StallingsLoop.equiv`. -/
instance instFintype (w : BraidWord n) : Fintype (StallingsLoop w) :=
  Fintype.ofEquiv w.seifertLoops (StallingsLoop.equiv w).symm

/-- Lexicographic comparison key `StallingsLoop w → ℕ ×ₗ ℕ` ordering first by level `i` and then by
`a.1.1` when every letter at level `i` has sign `1` and by `w.length - a.1.1` otherwise. -/
def key {w : BraidWord n} (a : StallingsLoop w) : ℕ ×ₗ ℕ :=
  let i := (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1
  toLex ((i : ℕ),
    if ∀ x ∈ w, x.1 = i → x.2 = 1 then a.toSeifertLoop.val.1 else w.length - a.toSeifertLoop.val.1)

/-- Defining equation for `TauCeti.BraidWord.StallingsLoop.key`. -/
theorem key_def {w : BraidWord n} (a : StallingsLoop w) :
    a.key = toLex (((w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 : ℕ),
      if ∀ x ∈ w, x.1 = (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 → x.2 = 1
        then a.toSeifertLoop.val.1 else w.length - a.toSeifertLoop.val.1) := (rfl)

/-- The Stallings comparison key is injective on `StallingsLoop w`. -/
theorem key_injective (w : BraidWord n) :
    Function.Injective (StallingsLoop.key (w := w)) := by
  intro a b h
  obtain ⟨hl, hp⟩ := Prod.ext_iff.mp (congrArg ofLex h)
  rw [key_def, key_def, ofLex_toLex, ofLex_toLex] at hl hp
  have hfin : (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 =
      (w[b.toSeifertLoop.val.1]'b.fst_lt_length).1 := Fin.ext hl
  rw [hfin] at hp
  have hfst : a.toSeifertLoop.val.1 = b.toSeifertLoop.val.1 := by
    split_ifs at hp
    · exact hp
    · have ha := a.fst_lt_length; have hb := b.fst_lt_length; omega
  exact StallingsLoop.ext <| Subtype.ext <|
    ((w.mem_seifertLoops).mp a.toSeifertLoop.property).eq_of_fst_eq
      ((w.mem_seifertLoops).mp b.toSeifertLoop.property) hfst

/-- Stallings's level-first linear order (`≺`) on `StallingsLoop w`, constructed explicitly in term
mode by pulling back `ℕ ×ₗ ℕ` along `StallingsLoop.key`. -/
instance instLinearOrder (w : BraidWord n) : LinearOrder (StallingsLoop w) where
  le a b := a.key ≤ b.key
  lt a b := a.key < b.key
  le_refl a := le_refl a.key
  le_trans a b c := @le_trans (ℕ ×ₗ ℕ) _ a.key b.key c.key
  lt_iff_le_not_ge a b := @lt_iff_le_not_ge (ℕ ×ₗ ℕ) _ a.key b.key
  le_antisymm a b h₁ h₂ :=
    StallingsLoop.key_injective w (@le_antisymm (ℕ ×ₗ ℕ) _ a.key b.key h₁ h₂)
  le_total a b := le_total a.key b.key
  toDecidableLE a b := inferInstanceAs (Decidable (a.key ≤ b.key))
  toDecidableLT a b := inferInstanceAs (Decidable (a.key < b.key))
  toDecidableEq a b :=
    decidable_of_iff (a.toSeifertLoop = b.toSeifertLoop) StallingsLoop.ext_iff.symm

/-- Non-strict comparison of Stallings keys coincides with the linear order on `StallingsLoop w`. -/
@[simp, grind =] theorem key_le_key {w : BraidWord n} {a b : StallingsLoop w} :
    a.key ≤ b.key ↔ a ≤ b := Iff.rfl

/-- Strict comparison of Stallings keys coincides with the strict order on `StallingsLoop w`. -/
@[simp, grind =] theorem key_lt_key {w : BraidWord n} {a b : StallingsLoop w} :
    a.key < b.key ↔ a < b := Iff.rfl

/-- Explicit comparison rule for Stallings's linear order on `StallingsLoop w`. -/
theorem lt_iff {w : BraidWord n} {a b : StallingsLoop w} :
    a < b ↔
      (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 < (w[b.toSeifertLoop.val.1]'b.fst_lt_length).1 ∨
      (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 = (w[b.toSeifertLoop.val.1]'b.fst_lt_length).1 ∧
        if ∀ x ∈ w, x.1 = (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 → x.2 = 1
          then a.toSeifertLoop.val.1 < b.toSeifertLoop.val.1
          else b.toSeifertLoop.val.1 < a.toSeifertLoop.val.1 := by
  rw [← key_lt_key, key_def, key_def, Prod.Lex.lt_iff, ofLex_toLex, ofLex_toLex, ← Fin.lt_def,
    Fin.ext_iff]
  refine or_congr_right (and_congr_right fun hl ↦ ?_)
  rw [Fin.ext hl]; split_ifs
  · exact Iff.rfl
  · have ha := a.fst_lt_length; have hb := b.fst_lt_length; omega

end StallingsLoop

end StallingsCarrier

section StallingsTheorems
variable {n : ℕ} {w : BraidWord n}
/-- On a homogeneous braid word `w`, `a < b` in `StallingsLoop w` compares first by level
`w[a.1.1].1 < w[b.1.1].1`, and on equal levels orders `a.1.1 < b.1.1` when `w[a.1.1].2 = 1` and
`b.1.1 < a.1.1` otherwise. -/
theorem IsHomogeneous.stallingsLoop_lt_iff (hw : w.IsHomogeneous) {a b : StallingsLoop w} :
    a < b ↔
      (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 < (w[b.toSeifertLoop.val.1]'b.fst_lt_length).1 ∨
      (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 = (w[b.toSeifertLoop.val.1]'b.fst_lt_length).1 ∧
        if (w[a.toSeifertLoop.val.1]'a.fst_lt_length).2 = 1
          then a.toSeifertLoop.val.1 < b.toSeifertLoop.val.1
          else b.toSeifertLoop.val.1 < a.toSeifertLoop.val.1 := by
  rw [StallingsLoop.lt_iff]
  have hcond : (∀ x ∈ w, x.1 = (w[a.toSeifertLoop.val.1]'a.fst_lt_length).1 → x.2 = 1) ↔
      (w[a.toSeifertLoop.val.1]'a.fst_lt_length).2 = 1 :=
    ⟨fun h ↦ h _ (List.getElem_mem a.fst_lt_length) rfl,
      fun h x hx hxl ↦ (hw x hx _ (List.getElem_mem a.fst_lt_length) hxl).trans h⟩
  exact or_congr_right (and_congr_right fun _ ↦ by
    rw [ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)])

/-- For a homogeneous braid word, the two bands of any Seifert loop carry the same sign. -/
theorem IsHomogeneous.signAt_eq_signAt_of_seifertLoops (hw : w.IsHomogeneous)
    (a : w.seifertLoops) : w.signAt a.val.1 = w.signAt a.val.2 := by
  have ha := (w.mem_seifertLoops).mp a.property
  have ha1 := ha.fst_lt_length; have ha2 := ha.snd_lt_length
  have hl := (w.isSeifertLoop_iff.mp ha).2.2.1
  rw [w.levelAt_of_lt ha2, w.levelAt_of_lt ha1, Option.some_inj] at hl
  rw [w.signAt_of_lt ha1, w.signAt_of_lt ha2,
    hw _ (List.getElem_mem ha1) _ (List.getElem_mem ha2) (Fin.ext hl.symm)]

/-- On a homogeneous braid word, every diagonal entry of `w.seifertMatrix` is `-w.signAt a.1.1`. -/
theorem IsHomogeneous.seifertMatrix_apply_self (hw : w.IsHomogeneous) (a : w.seifertLoops) :
    w.seifertMatrix a a = -w.signAt a.val.1 := by
  rw [BraidWord.seifertMatrix_apply_self, ite_eq_left (hw.signAt_eq_signAt_of_seifertLoops a)]

/-- On a homogeneous braid word, every diagonal entry of `w.seifertMatrix` is `1` or `-1`. -/
theorem IsHomogeneous.seifertMatrix_apply_self_eq_one_or_neg_one (hw : w.IsHomogeneous)
    (a : w.seifertLoops) : w.seifertMatrix a a = 1 ∨ w.seifertMatrix a a = -1 := by
  rw [hw.seifertMatrix_apply_self a]
  rcases w.signAt_eq_one_or_eq_neg_one ((w.mem_seifertLoops).mp a.property).fst_lt_length with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h]; ring)

/-- On a homogeneous braid word, every diagonal entry of `w.seifertMatrix` is a unit of `ℤ`. -/
theorem IsHomogeneous.isUnit_seifertMatrix_apply_self (hw : w.IsHomogeneous) (a : w.seifertLoops) :
    IsUnit (w.seifertMatrix a a) :=
  Int.isUnit_iff.mpr (hw.seifertMatrix_apply_self_eq_one_or_neg_one a)

/-- **Stallings strict upper vanishing**: for homogeneous `w`, `a < b` implies
`w.seifertMatrix a b = 0`. -/
theorem IsHomogeneous.seifertMatrix_eq_zero_of_lt (hw : w.IsHomogeneous) {a b : StallingsLoop w}
    (hab : a < b) : w.seifertMatrix a.toSeifertLoop b.toSeifertLoop = 0 := by
  have hne : a.toSeifertLoop ≠ b.toSeifertLoop := fun h ↦ hab.ne (StallingsLoop.ext h)
  have ha1 := a.fst_lt_length; have hb1 := b.fst_lt_length
  have ha12 := ((w.mem_seifertLoops).mp a.toSeifertLoop.property).fst_lt_snd
  have hb12 := ((w.mem_seifertLoops).mp b.toSeifertLoop.property).fst_lt_snd
  rw [w.seifertMatrix_apply, ite_eq_right hne]
  rcases (hw.stallingsLoop_lt_iff.mp hab) with hlt | ⟨heq, hord⟩
  · rw [Fin.lt_def] at hlt; rw [w.levelAt_of_lt ha1, w.levelAt_of_lt hb1]
    simp only [Option.map_some, Option.some_inj]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hlev : w.levelAt a.toSeifertLoop.val.1 = w.levelAt b.toSeifertLoop.val.1 := by
      rw [w.levelAt_of_lt ha1, w.levelAt_of_lt hb1, heq]
    rw [ite_eq_left hlev]
    by_cases hs : (w[a.toSeifertLoop.val.1]'ha1).2 = 1
    · rw [ite_eq_left hs] at hord
      have hsign2 : w.signAt a.toSeifertLoop.val.2 = 1 := by
        rw [← hw.signAt_eq_signAt_of_seifertLoops a.toSeifertLoop, w.signAt_of_lt ha1, hs,
          Units.val_one]
      have hne21 : b.toSeifertLoop.val.2 ≠ a.toSeifertLoop.val.1 := by omega
      rw [hsign2, ite_eq_right (by decide : (1 : ℤ) ≠ -1), ite_eq_right hne21, ite_self]
    · rw [ite_eq_right hs] at hord
      have hs_neg : (w[a.toSeifertLoop.val.1]'ha1).2 = -1 :=
        (Int.units_eq_one_or _).resolve_left hs
      have hsign1 : w.signAt a.toSeifertLoop.val.1 = -1 := by
        rw [w.signAt_of_lt ha1, hs_neg, Units.val_neg, Units.val_one]
      have hne12 : a.toSeifertLoop.val.2 ≠ b.toSeifertLoop.val.1 := by omega
      rw [ite_eq_right hne12, hsign1, ite_eq_right (by decide : (-1 : ℤ) ≠ 1), ite_self]

/-- **Stallings lower triangularity**: reindexing `w.seifertMatrix` along `StallingsLoop.equiv w`
yields a lower-triangular matrix over `ℤ`. -/
theorem IsHomogeneous.isLowerTriangular_submatrix_seifertMatrix (hw : w.IsHomogeneous) :
    (w.seifertMatrix.submatrix (StallingsLoop.equiv w) (StallingsLoop.equiv w)).IsLowerTriangular :=
  fun _ _ hab ↦ hw.seifertMatrix_eq_zero_of_lt hab

/-- **Stallings determinant formula**: for homogeneous `w`, `w.seifertMatrix.det` equals the product
of `-w.signAt a.1.1` over `a ∈ w.seifertLoops`. -/
theorem IsHomogeneous.det_seifertMatrix (hw : w.IsHomogeneous) :
    w.seifertMatrix.det = ∏ a : w.seifertLoops, -w.signAt a.val.1 := by
  rw [← Matrix.det_submatrix_equiv_self (StallingsLoop.equiv w) w.seifertMatrix,
    Matrix.det_of_isLowerTriangular _ hw.isLowerTriangular_submatrix_seifertMatrix]
  simp only [Matrix.submatrix_apply]
  rw [Equiv.prod_comp (StallingsLoop.equiv w) (fun a ↦ w.seifertMatrix a a)]
  exact Finset.prod_congr rfl fun a _ ↦ hw.seifertMatrix_apply_self a

/-- **Stallings unimodularity**: for homogeneous `w`, `IsUnit w.seifertMatrix.det` over `ℤ`. -/
theorem IsHomogeneous.isUnit_det_seifertMatrix (hw : w.IsHomogeneous) :
    IsUnit w.seifertMatrix.det := by
  rw [hw.det_seifertMatrix]
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun a _ ↦ ?_
  rw [← hw.seifertMatrix_apply_self a]; exact hw.isUnit_seifertMatrix_apply_self a

/-- For a homogeneous braid word `w`, `w.seifertMatrix.det` is `1` or `-1`. -/
theorem IsHomogeneous.det_seifertMatrix_eq_one_or_neg_one (hw : w.IsHomogeneous) :
    w.seifertMatrix.det = 1 ∨ w.seifertMatrix.det = -1 :=
  Int.isUnit_iff.mp hw.isUnit_det_seifertMatrix

/-- For a homogeneous braid word `w`, `w.seifertMatrix` is invertible over `ℤ`. -/
theorem IsHomogeneous.isUnit_seifertMatrix (hw : w.IsHomogeneous) : IsUnit w.seifertMatrix :=
  (Matrix.isUnit_iff_isUnit_det w.seifertMatrix).mpr hw.isUnit_det_seifertMatrix

/-- For a homogeneous braid word `w`, the Conway polynomial of `w.seifertMatrix` is nonzero. -/
theorem IsHomogeneous.conwayPolynomial_seifertMatrix_ne_zero (hw : w.IsHomogeneous) :
    w.seifertMatrix.conwayPolynomial ≠ 0 :=
  Matrix.conwayPolynomial_ne_zero_of_det_ne_zero hw.isUnit_det_seifertMatrix.ne_zero

/-- For homogeneous `w`, `w.seifertMatrix.conwayPolynomial.natDegree = #w.seifertLoops`. -/
theorem IsHomogeneous.natDegree_conwayPolynomial_seifertMatrix (hw : w.IsHomogeneous) :
    w.seifertMatrix.conwayPolynomial.natDegree = #w.seifertLoops := by
  rw [Matrix.natDegree_conwayPolynomial_of_det_ne_zero hw.isUnit_det_seifertMatrix.ne_zero,
    Fintype.card_coe]

/-- For homogeneous `w`, `w.seifertMatrix.conwayPolynomial.degree = #w.seifertLoops`. -/
theorem IsHomogeneous.degree_conwayPolynomial_seifertMatrix (hw : w.IsHomogeneous) :
    w.seifertMatrix.conwayPolynomial.degree = #w.seifertLoops := by
  rw [Matrix.degree_conwayPolynomial_of_det_ne_zero hw.isUnit_det_seifertMatrix.ne_zero,
    Fintype.card_coe]

/-- For homogeneous `w`, `w.seifertMatrix.conwayPolynomial.leadingCoeff` equals
`(-1) ^ #w.seifertLoops * w.seifertMatrix.det`. -/
theorem IsHomogeneous.leadingCoeff_conwayPolynomial_seifertMatrix (hw : w.IsHomogeneous) :
    w.seifertMatrix.conwayPolynomial.leadingCoeff =
      (-1 : ℤ) ^ #w.seifertLoops * w.seifertMatrix.det := by
  rw [Matrix.leadingCoeff_conwayPolynomial_of_det_ne_zero hw.isUnit_det_seifertMatrix.ne_zero,
    Fintype.card_coe]

/-- For homogeneous `w`, `w.seifertMatrix.conwayPolynomial.leadingCoeff` is a unit of `ℤ`. -/
theorem IsHomogeneous.isUnit_leadingCoeff_conwayPolynomial_seifertMatrix (hw : w.IsHomogeneous) :
    IsUnit w.seifertMatrix.conwayPolynomial.leadingCoeff :=
  Matrix.isUnit_leadingCoeff_conwayPolynomial_of_isUnit_det hw.isUnit_det_seifertMatrix

/-- For a positive braid word `w`, `w.seifertMatrix.det = (-1) ^ #w.seifertLoops`. -/
theorem IsPositive.det_seifertMatrix (hw : w.IsPositive) :
    w.seifertMatrix.det = (-1 : ℤ) ^ #w.seifertLoops := by
  rw [hw.isHomogeneous.det_seifertMatrix]
  have hneg : ∀ a : w.seifertLoops, -w.signAt a.val.1 = (-1 : ℤ) := fun a ↦ by
    have ha1 := ((w.mem_seifertLoops).mp a.property).fst_lt_length
    rw [w.signAt_of_lt ha1, (isPositive_iff.mp hw) _ (List.getElem_mem ha1), Units.val_one]
  simp only [hneg, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- **Conway monicity for positive braids**: for positive `w`, `w.seifertMatrix.conwayPolynomial` is
monic. -/
theorem IsPositive.monic_conwayPolynomial_seifertMatrix (hw : w.IsPositive) :
    w.seifertMatrix.conwayPolynomial.Monic := by
  rw [Polynomial.Monic, hw.isHomogeneous.leadingCoeff_conwayPolynomial_seifertMatrix,
    hw.det_seifertMatrix, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- For a negative braid word `w`, `w.seifertMatrix.det = 1`. -/
theorem IsNegative.det_seifertMatrix (hw : w.IsNegative) : w.seifertMatrix.det = 1 := by
  rw [hw.isHomogeneous.det_seifertMatrix]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have ha1 := ((w.mem_seifertLoops).mp a.property).fst_lt_length
  rw [w.signAt_of_lt ha1, hw _ (List.getElem_mem ha1), Units.val_neg, Units.val_one, neg_neg]

/-- For negative `w`, `w.seifertMatrix.conwayPolynomial.leadingCoeff = (-1) ^ #w.seifertLoops`. -/
theorem IsNegative.leadingCoeff_conwayPolynomial_seifertMatrix (hw : w.IsNegative) :
    w.seifertMatrix.conwayPolynomial.leadingCoeff = (-1 : ℤ) ^ #w.seifertLoops := by
  rw [hw.isHomogeneous.leadingCoeff_conwayPolynomial_seifertMatrix, hw.det_seifertMatrix, mul_one]

end StallingsTheorems
end BraidWord
end TauCeti
