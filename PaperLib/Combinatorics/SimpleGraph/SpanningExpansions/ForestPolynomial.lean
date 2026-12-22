module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.WhitneyRank
public import PaperLib.Combinatorics.SimpleGraph.StanleyReciprocity
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Data.Finset.Basic

/-!
# The Reversed Forest Polynomial and Reciprocal Chromatic Duality

This module defines `SimpleGraph.forestPolynomial` on arbitrary vertex types `V` (with zero
`[Fintype]`, `[DecidableEq]`, or `[DecidableRel]` binders) from the canonical
`PaperLib.Combinatorics.chromaticPolynomial` and develops palette
  evaluations, uniqueness over
characteristic-
zero domains, degree and leading-coefficient properties, reciprocal field duality between
`chromaticPolynomial` and `forestPolynomial`, isomorphism invariance, disconnected bipartition
multiplicativity, isolated-vertex and incident-edge deletion invariance, deletion--contraction and
tree formulas for `forestPolynomial`, and concrete witnesses on `completeGraph (Fin 3)` and
`cycleGraph 4`.

## Main declarations

* `SimpleGraph.forestPolynomial`, `SimpleGraph.forestPolynomial_def`,
  `SimpleGraph.forestPolynomial_eq_sum`, `PaperLib.Combinatorics.eval_chromaticPolynomial`,
  `SimpleGraph.eval_chromaticPolynomial_card`, `SimpleGraph.eq_chromaticPolynomial_of_eval`,
  `aeval_chromaticPolynomial_eq_pow_mul_forestPolynomial`,
  `aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial`,
  `SimpleGraph.aeval_chromaticPolynomial_eq_zero_iff`.
* `SimpleGraph.Iso.forestPolynomial_eq`, `SimpleGraph.forestPolynomial_sum`,
  `SimpleGraph.chromaticPolynomial_eq_mul_induce_compl`,
  `SimpleGraph.forestPolynomial_eq_mul_induce_compl`,
  `SimpleGraph.chromaticPolynomial_of_forall_not_adj`,
  `SimpleGraph.forestPolynomial_induce_ne_of_forall_not_adj`,
  `SimpleGraph.forestPolynomial_deleteEdges_mem`,
  `SimpleGraph.chromaticPolynomial_eq_deleteEdges_sub_contractEdge`,
  `SimpleGraph.forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge`,
  `SimpleGraph.IsTree.forestPolynomial_eq`.

## References

* Ferenc Bencs, Guus Regts, *Improved bounds on the zeros of the chromatic polynomial of graphs
  and claw-free graphs*, arXiv:2505.04366 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section Definitions

variable {V : Type*}

/-- Reversed forest polynomial $F_G(X) = \sum_{k=0}^{|V|} (-1)^k ([X^{|V|-k}]\,\chi_G(X)) X^k$
(equal to `0` when `V` is infinite). -/
noncomputable def forestPolynomial (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ᶠ ft : Finite V, ∑ k ∈ Finset.range (Nat.card V + 1),
    (-1 : Polynomial ℤ) ^ k * Polynomial.C ((@PaperLib.Combinatorics.chromaticPolynomial V ft
      G).coeff (Nat.card V - k)) *
      Polynomial.X ^ k

/-- Definitional expansion of `SimpleGraph.forestPolynomial`. -/
theorem forestPolynomial_def (G : SimpleGraph V) :
    G.forestPolynomial = ∑ᶠ ft : Finite V, ∑ k ∈ Finset.range (Nat.card V + 1),
      (-1 : Polynomial ℤ) ^ k *
        Polynomial.C ((@PaperLib.Combinatorics.chromaticPolynomial V ft
          G).coeff (Nat.card V - k)) *
        Polynomial.X ^ k := rfl

/-- On a finite vertex type `V`, `G.forestPolynomial` expands as the finite sum over
`k ∈ Finset.range (Nat.card V + 1)`. -/
theorem forestPolynomial_eq_sum [Finite V] (G : SimpleGraph V) :
    G.forestPolynomial = ∑ k ∈ Finset.range (Nat.card V + 1),
      (-1 : Polynomial ℤ) ^ k * Polynomial.C ((PaperLib.Combinatorics.chromaticPolynomial G).coeff
        (Nat.card V - k)) *
        Polynomial.X ^ k := by
  let _ : Unique (Finite V) :=
    { default := ‹Finite V›, uniq := fun _ ↦ Subsingleton.elim _ _ }
  rw [forestPolynomial_def, finsum_unique]

end Definitions

section EvaluationAndUniqueness

private lemma eq_zero_of_forall_eval_nat_pos {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P : Polynomial R} (h : ∀ q : ℕ, 1 ≤ q → P.eval (q : R) = 0) : P = 0 := by
  by_contra hP
  let emb : ℕ ↪ R := ⟨fun n ↦ ((n + 1 : ℕ) : R), fun a b hab ↦ by
    have hnat : a + 1 = b + 1 := Nat.cast_injective hab; omega⟩
  let s : Finset R := (Finset.range (P.natDegree + 1)).map emb
  have hsub : s.val ≤ P.roots := Finset.val_le_iff_val_subset.mpr fun x hx ↦ by
    rcases Finset.mem_map.mp (show x ∈ s from hx) with ⟨n, _, rfl⟩
    exact (Polynomial.mem_roots hP).mpr (h (n + 1) (Nat.succ_pos n))
  have h1 : s.card = P.natDegree + 1 := by simp [s]
  have h2 : s.card ≤ P.roots.card := Multiset.card_le_card hsub
  have h3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Palette evaluation of the chromatic polynomial: for every finite vertex type `V` and every
`q : ℕ` (including `q = 0` and `IsEmpty V`), evaluating `(PaperLib.Combinatorics.chromaticPolynomial
  G)` at `(q : ℤ)`
equals the number of proper `(Fin q)`-colorings of `G`. -/
@[simp, grind =]
theorem _root_.PaperLib.Combinatorics.eval_chromaticPolynomial {V : Type*} [Finite V]
  (G : SimpleGraph V) (q : ℕ) :
    (PaperLib.Combinatorics.chromaticPolynomial G).eval (q : ℤ) =
      (Nat.card (G.Coloring
      (Fin q)) : ℤ) :=
  G.eval_chromaticPolynomial_natCast_eq_natCard q

/-- Palette evaluation of `(PaperLib.Combinatorics.chromaticPolynomial G)`
  at `Nat.card α` for any
finite palette `α`. -/
theorem eval_chromaticPolynomial_natCard {V α : Type*} [Finite V] [Finite α] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).eval (Nat.card α : ℤ) =
      (Nat.card
      (G.Coloring α) : ℤ) := by
  let e : α ≃ Fin (Nat.card α) := Finite.equivFin α
  let ec : G.Coloring α ≃ G.Coloring (Fin (Nat.card α)) :=
    { toFun := fun c ↦ (Iso.completeGraph e).toHom.comp c
      invFun := fun c ↦ (Iso.completeGraph e.symm).toHom.comp c
      left_inv := fun c ↦ by ext v; exact e.symm_apply_apply (c v)
      right_inv := fun c ↦ by ext v; exact congrArg Fin.val (e.apply_symm_apply (c v)) }
  rw [PaperLib.Combinatorics.eval_chromaticPolynomial, Nat.card_congr ec]

/-- `Fintype.card` version of `SimpleGraph.eval_chromaticPolynomial_natCard`. -/
theorem eval_chromaticPolynomial_card {V α : Type*} [Finite V] [Fintype α] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).eval (Fintype.card α :
      ℤ) = (Nat.card
      (G.Coloring α) : ℤ) := by
  rw [← Nat.card_eq_fintype_card, eval_chromaticPolynomial_natCard]

/-- Evaluating `(PaperLib.Combinatorics.chromaticPolynomial G)` via
  `Polynomial.aeval` at `(q : R)`
in any `CommRing R`. -/
theorem aeval_chromaticPolynomial_nat {V R : Type*} [Finite V] [CommRing R]
    (G : SimpleGraph V) (q : ℕ) :
    Polynomial.aeval (q : R) (PaperLib.Combinatorics.chromaticPolynomial
      G) = (Nat.card (G.Coloring
      (Fin q)) : R) := by
  rw [Polynomial.aeval_def,
    Polynomial.eval₂_at_natCast, PaperLib.Combinatorics.eval_chromaticPolynomial, map_natCast]

/-- Polynomial uniqueness of `(PaperLib.Combinatorics.chromaticPolynomial
  G)` over `ℤ` from
evaluations at `q ≥ 1`. -/
theorem eq_chromaticPolynomial_of_eval {V : Type*} [Finite V] {G : SimpleGraph V} {P : Polynomial ℤ}
    (h : ∀ q : ℕ, 1 ≤ q → P.eval (q : ℤ) = (Nat.card (G.Coloring (Fin q)) : ℤ)) :
    P = (PaperLib.Combinatorics.chromaticPolynomial G) :=
  sub_eq_zero.mp <| eq_zero_of_forall_eval_nat_pos fun q hq ↦ by
    rw [Polynomial.eval_sub, h q hq, PaperLib.Combinatorics.eval_chromaticPolynomial, sub_self]

/-- Polynomial uniqueness over any characteristic-zero integral domain `R`. -/
theorem map_chromaticPolynomial_eq_of_eval {V R : Type*} [Finite V] [CommRing R] [IsDomain R]
    [CharZero R] {G : SimpleGraph V} {Q : Polynomial R}
    (h : ∀ q : ℕ, 1 ≤ q → Q.eval (q : R) = (Nat.card (G.Coloring (Fin q)) : R)) :
    Q = (PaperLib.Combinatorics.chromaticPolynomial G).map
      (Int.castRingHom R) :=
  sub_eq_zero.mp <| eq_zero_of_forall_eval_nat_pos fun q hq ↦ by
    have halg : (algebraMap ℤ R) = Int.castRingHom R := Subsingleton.elim _ _
    rw [Polynomial.eval_sub, h q hq, ← aeval_chromaticPolynomial_nat, Polynomial.aeval_def,
      Polynomial.eval_map, halg, sub_self]

private lemma poly_int_eq_of_aeval_rat {P Q : Polynomial ℤ}
    (h : ∀ q : ℕ, 1 ≤ q → Polynomial.aeval (q : ℚ) P = Polynomial.aeval (q : ℚ) Q) : P = Q := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  refine sub_eq_zero.mp (eq_zero_of_forall_eval_nat_pos fun q hq ↦ ?_)
  have hq' := h q hq
  rw [Polynomial.aeval_def, Polynomial.aeval_def,
    show (algebraMap ℤ ℚ) = Int.castRingHom ℚ from Subsingleton.elim _ _] at hq'
  rw [Polynomial.eval_sub, Polynomial.eval_map, Polynomial.eval_map, hq', sub_self]

end EvaluationAndUniqueness

section DegreeAndDuality

variable {V : Type*}

private lemma coeff_signed_C_mul_X_pow (i m k : ℕ) (c : ℤ) :
    ((-1 : Polynomial ℤ) ^ i * Polynomial.C c * Polynomial.X ^ m).coeff k =
      if k = m then (-1 : ℤ) ^ i * c else 0 := by
  rw [show (-1 : Polynomial ℤ) ^ i * Polynomial.C c = Polynomial.C ((-1 : ℤ) ^ i * c) by simp,
    Polynomial.coeff_C_mul_X_pow]

/-- Leading coefficient of `(PaperLib.Combinatorics.chromaticPolynomial
  G)` at degree `Nat.card V`
is `1`. -/
theorem coeff_chromaticPolynomial_card [Finite V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).coeff (Nat.card V) = 1
      := by
  rw [← G.natDegree_chromaticPolynomial_natCard]
  exact G.monic_chromaticPolynomial.leadingCoeff

/-- All coefficients of `(PaperLib.Combinatorics.chromaticPolynomial G)`
  strictly above `Nat.card V`
vanish. -/
theorem coeff_chromaticPolynomial_of_gt [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : Nat.card V < k) : (PaperLib.Combinatorics.chromaticPolynomial
      G).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (G.natDegree_chromaticPolynomial_natCard.trans_lt hk)

/-- On any finite vertex type `V`, `(PaperLib.Combinatorics.chromaticPolynomial G)` is nonzero. -/
theorem chromaticPolynomial_ne_zero [Finite V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) ≠ 0 :=
      G.monic_chromaticPolynomial.ne_zero

/-- On any finite vertex type `V`, `(PaperLib.Combinatorics.chromaticPolynomial G)` has `degree`
equal to `Nat.card V`. -/
@[simp]
theorem degree_chromaticPolynomial [Finite V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).degree = (Nat.card V :
      WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree G.chromaticPolynomial_ne_zero,
    G.natDegree_chromaticPolynomial_natCard]

/-- On a nonempty finite vertex type `V`, evaluating `(PaperLib.Combinatorics.chromaticPolynomial
G)` at `0` yields `0`. -/
@[simp]
theorem eval_zero_chromaticPolynomial_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).eval 0 = 0 := by
  have _ : IsEmpty (G.Coloring (Fin 0)) := ⟨fun c ↦ Fin.elim0 (c (Classical.arbitrary V))⟩
  classical simpa using G.eval_chromaticPolynomial_natCast_eq_natCard 0

/-- On a nonempty finite vertex type `V`, `[X^0] (PaperLib.Combinatorics.chromaticPolynomial G) =
0`. -/
@[simp]
theorem coeff_chromaticPolynomial_zero_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_chromaticPolynomial_of_nonempty]

/-- Explicit coefficient formula for `G.forestPolynomial` in the range `k ≤ Nat.card V`. -/
theorem coeff_forestPolynomial [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Nat.card V) :
    G.forestPolynomial.coeff k = (-1 : ℤ) ^ k * (PaperLib.Combinatorics.chromaticPolynomial G).coeff
      (Nat.card V - k) := by
  rw [forestPolynomial_eq_sum, Polynomial.finsetSum_coeff]; simp_rw [coeff_signed_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

/-- All coefficients of `G.forestPolynomial` strictly above `Nat.card V` vanish. -/
theorem coeff_forestPolynomial_of_gt (G : SimpleGraph V) {k : ℕ} (hk : Nat.card V < k) :
    G.forestPolynomial.coeff k = 0 := by
  by_cases hfin : Finite V
  · rw [forestPolynomial_eq_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [coeff_signed_C_mul_X_pow]; simp [show k ≠ i by have := Finset.mem_range.mp hi; omega]
  · have _ : IsEmpty (Finite V) := ⟨hfin⟩
    rw [forestPolynomial_def, finsum_of_isEmpty, Polynomial.coeff_zero]

/-- On any finite vertex type `V`, the constant term of `G.forestPolynomial` is `1`. -/
@[simp, grind =]
theorem coeff_forestPolynomial_zero [Finite V] (G : SimpleGraph V) :
    G.forestPolynomial.coeff 0 = 1 := by
  rw [G.coeff_forestPolynomial (Nat.zero_le _), pow_zero, one_mul, Nat.sub_zero,
    G.coeff_chromaticPolynomial_card]

/-- Evaluating `G.forestPolynomial` at `0 : ℤ` yields `1` on any finite vertex type `V`. -/
@[simp, grind =]
theorem eval_zero_forestPolynomial [Finite V] (G : SimpleGraph V) :
    G.forestPolynomial.eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_forestPolynomial_zero]

/-- Evaluating `G.forestPolynomial` via `Polynomial.aeval` at `0` in any `CommRing R` yields `1`. -/
@[simp, grind =]
theorem aeval_zero_forestPolynomial {R : Type*} [Finite V] [CommRing R] (G : SimpleGraph V) :
    Polynomial.aeval (0 : R) G.forestPolynomial = 1 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, coeff_forestPolynomial_zero, map_one]

/-- On any finite vertex type `V`, `G.forestPolynomial` is nonzero. -/
theorem forestPolynomial_ne_zero [Finite V] (G : SimpleGraph V) :
    G.forestPolynomial ≠ 0 := fun h ↦
  zero_ne_one ((Polynomial.coeff_zero 0).symm.trans (h ▸ G.coeff_forestPolynomial_zero))

/-- The `natDegree` of `G.forestPolynomial` is at most `Nat.card V`. -/
theorem natDegree_forestPolynomial_le (G : SimpleGraph V) :
    G.forestPolynomial.natDegree ≤ Nat.card V :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ G.coeff_forestPolynomial_of_gt hk

/-- On a nonempty finite vertex type `V`, `G.forestPolynomial.natDegree ≤ Nat.card V - 1`. -/
theorem natDegree_forestPolynomial_le_pred [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.forestPolynomial.natDegree ≤ Nat.card V - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  have hpos : 1 ≤ Nat.card V := by
    rw [Nat.one_le_iff_ne_zero, Nat.card_ne_zero]; exact ⟨‹Nonempty V›, inferInstance⟩
  rcases lt_or_eq_of_le (by omega : Nat.card V ≤ k) with hgt | rfl
  · exact G.coeff_forestPolynomial_of_gt hgt
  · rw [G.coeff_forestPolynomial le_rfl, Nat.sub_self, coeff_chromaticPolynomial_zero_of_nonempty,
      mul_zero]

/-- Inverse coefficient recovery of `(PaperLib.Combinatorics.chromaticPolynomial G)` from
`G.forestPolynomial`. -/
theorem chromaticPolynomial_eq_sum_forestPolynomial_coeff [Finite V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) = ∑ k ∈ Finset.range
      (Nat.card V + 1),
      (-1 : Polynomial ℤ) ^ k * Polynomial.C (G.forestPolynomial.coeff k) *
        Polynomial.X ^ (Nat.card V - k) := by
  ext m; rw [Polynomial.finsetSum_coeff]; simp_rw [coeff_signed_C_mul_X_pow]
  by_cases hm : m ≤ Nat.card V
  · have hterm (k) (hk : k ∈ Finset.range (Nat.card V + 1)) :
        (if m = Nat.card V - k then (-1 : ℤ) ^ k * G.forestPolynomial.coeff k else 0) =
          if k = Nat.card V - m then (-1 : ℤ) ^ k * G.forestPolynomial.coeff k else 0 := by
      have _ := Finset.mem_range.mp hk
      rcases eq_or_ne k (Nat.card V - m) with rfl | hk_ne
      · rw [Nat.sub_sub_self hm]; simp
      · simp [hk_ne, show m ≠ Nat.card V - k by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      show (if Nat.card V - m ∈ Finset.range (Nat.card V + 1) then
        (-1 : ℤ) ^ (Nat.card V - m) * G.forestPolynomial.coeff (Nat.card V - m) else 0) =
        (-1 : ℤ) ^ (Nat.card V - m) * G.forestPolynomial.coeff (Nat.card V - m) by
        simp [Finset.mem_range.mpr (by omega : Nat.card V - m < Nat.card V + 1)],
      G.coeff_forestPolynomial (Nat.sub_le _ _), Nat.sub_sub_self hm, ← mul_assoc, ← pow_add,
      ← two_mul, Even.neg_one_pow ⟨Nat.card V - m, by ring⟩, one_mul]
  · rw [G.coeff_chromaticPolynomial_of_gt (by omega)]
    exact (Finset.sum_eq_zero fun k _ ↦ by simp [show m ≠ Nat.card V - k by omega]).symm

/-- Reciprocal evaluation identity for `(PaperLib.Combinatorics.chromaticPolynomial G)` over any
field `K` (`x ≠ 0`). -/
theorem aeval_chromaticPolynomial_eq_pow_mul_forestPolynomial {K : Type*} [Finite V] [Field K]
    (G : SimpleGraph V) {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x (PaperLib.Combinatorics.chromaticPolynomial G) =
      x ^ Nat.card V * Polynomial.aeval (-1 / x) G.forestPolynomial := by
  have hF_expand : G.forestPolynomial = ∑ k ∈ Finset.range (Nat.card V + 1),
      Polynomial.C (G.forestPolynomial.coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' G.forestPolynomial (Nat.card V + 1)
      (Nat.lt_succ_of_le G.natDegree_forestPolynomial_le)]
    exact Finset.sum_congr rfl fun k _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
  conv_lhs => rw [G.chromaticPolynomial_eq_sum_forestPolynomial_coeff]
  conv_rhs => rw [hF_expand]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : x ^ Nat.card V = x ^ (Nat.card V - k) * x ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  calc (-1 : K) ^ k * (G.forestPolynomial.coeff k : K) * x ^ (Nat.card V - k)
      = x ^ (Nat.card V - k) * (G.forestPolynomial.coeff k : K) * (x * (-1 / x)) ^ k := by
          rw [show x * (-1 / x) = (-1 : K) by field_simp [hx]]; ring
    _ = x ^ Nat.card V * ((G.forestPolynomial.coeff k : K) * (-1 / x) ^ k) := by
          rw [hpow, mul_pow]; ring

/-- Reciprocal evaluation identity for `G.forestPolynomial` over any field `K` (`x ≠ 0`). -/
theorem aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial {K : Type*} [Finite V] [Field K]
    (G : SimpleGraph V) {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x G.forestPolynomial =
      (-x) ^ Nat.card V * Polynomial.aeval (-1 / x) (PaperLib.Combinatorics.chromaticPolynomial G)
        := by
  have hx' : (-1 / x : K) ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hx
  have hprod : (-x) ^ Nat.card V * (-1 / x) ^ Nat.card V = 1 := by
    rw [← mul_pow, show (-x) * (-1 / x) = (1 : K) by field_simp [hx], one_pow]
  rw [(aeval_chromaticPolynomial_eq_pow_mul_forestPolynomial G) hx',
    show (-1 : K) / (-1 / x) = x by field_simp [hx], ← mul_assoc, hprod, one_mul]

/-- Root duality between `(PaperLib.Combinatorics.chromaticPolynomial G)`
  and `G.forestPolynomial`
over any field `K`. -/
theorem aeval_chromaticPolynomial_eq_zero_iff {K : Type*} [Finite V] [Field K]
    (G : SimpleGraph V) {z : K} (hz : z ≠ 0) :
    Polynomial.aeval z (PaperLib.Combinatorics.chromaticPolynomial G) = 0
      ↔
      Polynomial.aeval (-1 / z) G.forestPolynomial = 0 := by
  rw [(aeval_chromaticPolynomial_eq_pow_mul_forestPolynomial G) hz, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hz)

end DegreeAndDuality

section IsomorphismSpecialAndMultiplicativity

/-- Graph isomorphisms preserve `SimpleGraph.forestPolynomial` (without finiteness). -/
theorem Iso.forestPolynomial_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₁.forestPolynomial = G₂.forestPolynomial := by
  by_cases h₁ : Finite V₁
  · have _ : Finite V₂ := Finite.of_equiv V₁ e.toEquiv
    rw [forestPolynomial_eq_sum,
      forestPolynomial_eq_sum,
      PaperLib.Combinatorics.chromaticPolynomial_eq e,
      Nat.card_congr e.toEquiv]
  · have h₂ : ¬ Finite V₂ := fun _ ↦ h₁ (Finite.of_equiv V₂ e.symm.toEquiv)
    have _ : IsEmpty (Finite V₁) := ⟨h₁⟩
    have _ : IsEmpty (Finite V₂) := ⟨h₂⟩
    rw [forestPolynomial_def, forestPolynomial_def, finsum_of_isEmpty, finsum_of_isEmpty]

variable {V : Type*}

/-- On an empty vertex type, `(PaperLib.Combinatorics.chromaticPolynomial
  G) = 1`. -/
@[simp]
theorem _root_.PaperLib.Combinatorics.chromaticPolynomial_of_isEmpty
  [IsEmpty V]
  (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) = 1 :=
  (eq_chromaticPolynomial_of_eval fun q _ ↦ by
    let _ : Unique (G.Coloring (Fin q)) :=
      { default := Coloring.ofIsEmpty, uniq := fun c ↦ by ext v; exact isEmptyElim v }
    simp).symm

/-- On an empty vertex type, `G.forestPolynomial = 1`. -/
@[simp]
theorem forestPolynomial_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.forestPolynomial = 1 := by
  rw [forestPolynomial_eq_sum, Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty V›), zero_add,
    Finset.range_one, Finset.sum_singleton, PaperLib.Combinatorics.chromaticPolynomial_of_isEmpty]
  simp

/-- Reversed forest polynomial of `⊥` on a finite vertex type `V` is `1`. -/
@[simp]
theorem forestPolynomial_bot [Finite V] : (⊥ : SimpleGraph V).forestPolynomial = 1 := by
  refine poly_int_eq_of_aeval_rat fun q hq ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial (⊥ : SimpleGraph V)) hq0,
    chromaticPolynomial_bot_natCard]
  simp only [map_pow, Polynomial.aeval_X, map_one, ← mul_pow]
  rw [show (-(q : ℚ)) * (-1 / (q : ℚ)) = 1 by field_simp [hq0], one_pow]

private lemma prod_sub_nat_eq_descFactorial (q n : ℕ) :
    (∏ i ∈ Finset.range n, ((q : ℤ) - (i : ℤ))) = (q.descFactorial n : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hmq : m ≤ q
    · rw [Nat.cast_sub hmq, mul_comm]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q < m)]

/-- Linear-factor product form of the chromatic polynomial of `⊤` on a finite vertex type `V`:
$\chi_{\top_V}(X) = \prod_{i=0}^{|V|-1} (X - i)$. -/
theorem chromaticPolynomial_top_eq_prod [Finite V] :
    (PaperLib.Combinatorics.chromaticPolynomial (⊤ : SimpleGraph V)) =
      ∏ i ∈ Finset.range (Nat.card V), (Polynomial.X - Polynomial.C (i : ℤ)) := by
  symm; refine eq_chromaticPolynomial_of_eval fun q _ ↦ ?_
  classical
  cases nonempty_fintype V
  let eqv : (⊤ : SimpleGraph V).Coloring (Fin q) ≃ (V ↪ Fin q) :=
    { toFun := fun c ↦ ⟨c, fun u v huv ↦ by by_contra hne; exact c.valid hne huv⟩
      invFun := fun f ↦ Coloring.mk f fun hne ↦ f.injective.ne hne
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card (α := V ↪ Fin q), Fintype.card_embedding_eq,
    Fintype.card_fin, ← Nat.card_eq_fintype_card, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact prod_sub_nat_eq_descFactorial q (Nat.card V)

/-- Multiplicativity of `SimpleGraph.forestPolynomial` over disjoint graph sums `G₁ ⊕g G₂`. -/
@[simp]
theorem forestPolynomial_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).forestPolynomial = G₁.forestPolynomial * G₂.forestPolynomial := by
  cases nonempty_fintype V₁; cases nonempty_fintype V₂; classical
  refine poly_int_eq_of_aeval_rat fun q hq ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial (G₁ ⊕g G₂)) hq0,
    map_mul, aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial G₁ hq0,
    aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial G₂ hq0,
    PaperLib.Combinatorics.chromaticPolynomial_sum, map_mul, Nat.card_sum, pow_add]; ring

private noncomputable def induceSumComplIso {G : SimpleGraph V} {S : Set V}
    (h : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) : (G.induce S ⊕g G.induce Sᶜ) ≃g G := by
  classical
  refine { toEquiv := Equiv.Set.sumCompl S, map_rel_iff' := fun {a b} ↦ ?_ }
  rcases a with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases b with ⟨v, hv⟩ | ⟨v, hv⟩
  · simp
  · simp [h u hu v hv]
  · simp [show ¬ G.Adj u v from fun hadj ↦ h v hv u hu hadj.symm]
  · simp

/-- Disconnected bipartition multiplicativity for `PaperLib.Combinatorics.chromaticPolynomial`. -/
theorem chromaticPolynomial_eq_mul_induce_compl [Finite V] {G : SimpleGraph V} {S : Set V}
    (h : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      (PaperLib.Combinatorics.chromaticPolynomial (G.induce S)) *
        (PaperLib.Combinatorics.chromaticPolynomial (G.induce Sᶜ)) := by
  cases nonempty_fintype V; classical
  rw [← (PaperLib.Combinatorics.chromaticPolynomial_eq (induceSumComplIso h)),
    PaperLib.Combinatorics.chromaticPolynomial_sum]

/-- Disconnected bipartition multiplicativity for `SimpleGraph.forestPolynomial`. -/
theorem forestPolynomial_eq_mul_induce_compl [Finite V] {G : SimpleGraph V} {S : Set V}
    (h : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) :
    G.forestPolynomial = (G.induce S).forestPolynomial * (G.induce Sᶜ).forestPolynomial := by
  rw [← (induceSumComplIso h).forestPolynomial_eq, forestPolynomial_sum]

/-- Isolated-vertex factorization for `PaperLib.Combinatorics.chromaticPolynomial`. -/
theorem chromaticPolynomial_of_forall_not_adj [Finite V] {G : SimpleGraph V} {u : V}
    (hu : ∀ w, ¬ G.Adj u w) :
    (PaperLib.Combinatorics.chromaticPolynomial G) = Polynomial.X *
      (PaperLib.Combinatorics.chromaticPolynomial (G.induce {x | x ≠ u}))
        := by
  rw [G.chromaticPolynomial_eq_mul_induce_compl (S := {u})
      (fun a ha b _ ↦ Set.mem_singleton_iff.mp ha ▸ hu b),
    show G.induce ({u} : Set V) = ⊥ from Subsingleton.elim _ _, chromaticPolynomial_bot_natCard,
    Nat.card_coe_set_eq, Set.ncard_singleton, pow_one]; rfl

/-- Isolated-vertex invariance for `SimpleGraph.forestPolynomial`. -/
theorem forestPolynomial_induce_ne_of_forall_not_adj [Finite V] {G : SimpleGraph V} {u : V}
    (hu : ∀ w, ¬ G.Adj u w) : (G.induce {x | x ≠ u}).forestPolynomial = G.forestPolynomial := by
  rw [G.forestPolynomial_eq_mul_induce_compl (S := {u})
      (fun a ha b _ ↦ Set.mem_singleton_iff.mp ha ▸ hu b),
    show G.induce ({u} : Set V) = ⊥ from Subsingleton.elim _ _, forestPolynomial_bot, one_mul]; rfl

/-- Deleting all edges containing `u` preserves `forestPolynomial` relative to `G - u`. -/
theorem forestPolynomial_deleteEdges_mem [Finite V] (G : SimpleGraph V) (u : V) :
    (G.deleteEdges {e | u ∈ e}).forestPolynomial = (G.induce {x | x ≠ u}).forestPolynomial := by
  have hiso_u : ∀ w, ¬ (G.deleteEdges {e | u ∈ e}).Adj u w := fun w hadj ↦
    (deleteEdges_adj.mp hadj).2 (Sym2.mem_mk_left u w)
  have hind : (G.deleteEdges {e | u ∈ e}).induce {x | x ≠ u} = G.induce {x | x ≠ u} := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj, Set.mem_ofPred_eq,
      Sym2.mem_iff, not_or]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Ne.symm ha, Ne.symm hb⟩⟩
  rw [← forestPolynomial_induce_ne_of_forall_not_adj hiso_u, hind]

/-- `SimpleGraph.deleteIncidenceSet` form of `SimpleGraph.forestPolynomial_deleteEdges_mem`. -/
theorem forestPolynomial_deleteIncidenceSet [Finite V] (G : SimpleGraph V) (u : V) :
    (G.deleteIncidenceSet u).forestPolynomial = (G.induce {x | x ≠ u}).forestPolynomial := by
  rw [show G.deleteIncidenceSet u = G.deleteEdges {e | u ∈ e} by
    ext a b; simp [deleteIncidenceSet_adj, eq_comm], forestPolynomial_deleteEdges_mem]

end IsomorphismSpecialAndMultiplicativity

section DeletionContractionAndTrees

variable {V : Type*}

/-- Deletion--contraction for `PaperLib.Combinatorics.chromaticPolynomial`
  along any edge `e ∈
G.edgeSet`. -/
theorem chromaticPolynomial_eq_deleteEdges_sub_contractEdge [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (PaperLib.Combinatorics.chromaticPolynomial G) =
      (PaperLib.Combinatorics.chromaticPolynomial (G.deleteEdges {e})) -
        (PaperLib.Combinatorics.chromaticPolynomial (G.contractEdge e)) :=
  G.chromaticPolynomial_eq_deleteEdges_sub_contractEdge_of_mem_edgeSet he

/-- Deletion--contraction for `SimpleGraph.forestPolynomial` along `G.Adj u v`. -/
theorem Adj.forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge [Finite V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) : G.forestPolynomial =
      (G.deleteEdges {s(u, v)}).forestPolynomial +
        Polynomial.X * (G.contractEdge s(u, v)).forestPolynomial := by
  refine poly_int_eq_of_aeval_rat fun q hq ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial G hq0, map_add, map_mul,
    Polynomial.aeval_X,
    aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial (G.deleteEdges {s(u, v)}) hq0,
    aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial (G.contractEdge s(u, v)) hq0,
    hadj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge, map_sub,
    ← hadj.natCard_quotient_edgeSetoid_add_one, pow_succ]; ring

/-- Deletion--contraction for `SimpleGraph.forestPolynomial` along any edge `e ∈ G.edgeSet`. -/
theorem forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : G.forestPolynomial =
      (G.deleteEdges {e}).forestPolynomial +
        Polynomial.X * (G.contractEdge e).forestPolynomial := by
  induction e with
  | mk u v => exact (G.mem_edgeSet.mp he).forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge

/-- `Nat.card` form of the chromatic polynomial of a finite tree `G`:
$X (X - 1)^{|V| - 1}$. -/
theorem IsTree.chromaticPolynomial_eq_natCard [Finite V] {G : SimpleGraph
  V} (hG : G.IsTree) :
    (PaperLib.Combinatorics.chromaticPolynomial G) = Polynomial.X *
      (Polynomial.X - 1) ^
      (Nat.card V - 1) := by
  cases nonempty_fintype V
  rw [(PaperLib.Combinatorics.ChromaticPolynomial.chromaticPolynomial_eq
    hG),
    Nat.card_eq_fintype_card]

/-- The reversed forest polynomial of any finite tree `G` is $(1 + X)^{|V| - 1}$. -/
theorem IsTree.forestPolynomial_eq [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.forestPolynomial = (1 + Polynomial.X) ^ (Nat.card V - 1) := by
  have hpos : 1 ≤ Nat.card V := by
    rw [Nat.one_le_iff_ne_zero, Nat.card_ne_zero]; exact ⟨hG.connected.nonempty, inferInstance⟩
  refine poly_int_eq_of_aeval_rat fun q hq ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial G hq0,
    (IsTree.chromaticPolynomial_eq_natCard hG)]
  conv_lhs => rw [(Nat.sub_add_cancel hpos).symm]
  simp only [pow_succ, map_mul, map_pow, map_sub, map_add, map_one, Polynomial.aeval_X]
  calc (-(q : ℚ)) ^ (Nat.card V - 1) * (-(q : ℚ)) *
        (-1 / (q : ℚ) * (-1 / (q : ℚ) - 1) ^ (Nat.card V - 1))
      = ((-(q : ℚ)) * (-1 / (q : ℚ))) *
          ((-(q : ℚ)) * (-1 / (q : ℚ) - 1)) ^ (Nat.card V - 1) := by rw [mul_pow]; ring
    _ = (1 + (q : ℚ)) ^ (Nat.card V - 1) := by
          rw [show (-(q : ℚ)) * (-1 / (q : ℚ)) = 1 by field_simp [hq0],
            show (-(q : ℚ)) * (-1 / (q : ℚ) - 1) = 1 + (q : ℚ) by field_simp [hq0]; ring, one_mul]

end DeletionContractionAndTrees

section Witnesses

/-- Chromatic polynomial of `completeGraph (Fin 3)` is $X(X - 1)(X - 2)$. -/
theorem chromaticPolynomial_completeGraph_fin_three :
    PaperLib.Combinatorics.chromaticPolynomial (completeGraph (Fin 3)) =
    Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
  rw [show completeGraph (Fin 3) = ⊤ from rfl, chromaticPolynomial_top_eq_prod, Nat.card_fin]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, map_zero, map_one, map_ofNat]; ring

/-- Reversed forest polynomial of `completeGraph (Fin 3)` is $1 + 3X + 2X^2$. -/
theorem forestPolynomial_completeGraph_fin_three :
    (completeGraph (Fin 3)).forestPolynomial = 1 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  refine poly_int_eq_of_aeval_rat fun q hq ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial (completeGraph (Fin 3)) hq0,
    chromaticPolynomial_completeGraph_fin_three, Nat.card_fin]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
  field_simp [hq0]; ring

/-- Chromatic polynomial of `cycleGraph 4` is $X(X - 1)(X^2 - 3X + 3)$. -/
theorem chromaticPolynomial_cycleGraph_four : (PaperLib.Combinatorics.chromaticPolynomial
  (cycleGraph 4)) =
    Polynomial.X * (Polynomial.X - 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X + 3) := by
  have hadj : (cycleGraph 4).Adj 0 3 := by decide
  have hdel : (cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)} = pathGraph 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have htop : (cycleGraph 4).contractEdge s((0 : Fin 4), 3) = ⊤ := by
    ext c₁ c₂; obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    change ((cycleGraph 4).contractEdge s(0, 3)).Adj (contractProj _ x) (contractProj _ y) ↔
      contractProj s((0 : Fin 4), 3) x ≠ contractProj s((0 : Fin 4), 3) y
    rw [contractEdge_adj_iff]; refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    have hnot := contractProj_eq_iff.not.mp hne
    fin_cases x <;> fin_cases y <;> first
      | exact False.elim (hnot (by decide))
      | exact ⟨_, _, by decide, rfl, rfl⟩
      | exact ⟨3, 2, by decide, contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap), rfl⟩
      | exact ⟨1, 0, by decide, rfl, contractProj_eq_iff.mpr (Or.inr rfl)⟩
      | exact ⟨2, 3, by decide, rfl, contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)⟩
      | exact ⟨0, 1, by decide, contractProj_eq_iff.mpr (Or.inr rfl), rfl⟩
  have hcard_q : Nat.card (Quotient (edgeSetoid s((0 : Fin 4), 3))) = 3 := by
    have h := hadj.natCard_quotient_edgeSetoid_add_one; rw [Nat.card_fin] at h; omega
  rw [hadj.chromaticPolynomial_eq_deleteEdges_sub_contractEdge, hdel,
    htop,
    (IsTree.chromaticPolynomial_eq_natCard (isTree_pathGraph_add_one 3)),
      Nat.card_fin,
    chromaticPolynomial_top_eq_prod, hcard_q]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, map_zero, map_one, map_ofNat]; ring

/-- Reversed forest polynomial of `cycleGraph 4` is $1 + 4X + 6X^2 + 3X^3$. -/
theorem forestPolynomial_cycleGraph_four : (cycleGraph 4).forestPolynomial =
    1 + 4 * Polynomial.X + 6 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 := by
  refine poly_int_eq_of_aeval_rat fun q hq ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial (cycleGraph 4)) hq0,
    chromaticPolynomial_cycleGraph_four, Nat.card_fin]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
  field_simp [hq0]; ring

/-- Non-real root witness: $\frac{3 + i\sqrt{3}}{2}$ is a chromatic root of `cycleGraph 4`. -/
theorem aeval_chromaticPolynomial_cycleGraph_four_complex_root :
    Polynomial.aeval ((3 + Complex.I * Real.sqrt 3) / 2)
      (PaperLib.Combinatorics.chromaticPolynomial (cycleGraph 4)) = 0 :=
        by
  rw [chromaticPolynomial_cycleGraph_four]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hquad : (((3 + Complex.I * Real.sqrt 3) / 2 : ℂ) ^ 2 -
      3 * ((3 + Complex.I * Real.sqrt 3) / 2 : ℂ) + 3) = 0 := by
    trans (3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4
    · ring
    · rw [Complex.I_sq, hsq]; ring
  rw [hquad, mul_zero]

end Witnesses
end SimpleGraph
