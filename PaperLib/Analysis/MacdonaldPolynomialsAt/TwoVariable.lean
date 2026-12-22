module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.DifferenceOperator.Basic
public import PaperLib.Analysis.MacdonaldPolynomialsAt.Specialization
public import Mathlib.RingTheory.PowerSeries.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Explicit Two-Variable Macdonald Polynomials, q-Binomial Series, and Principal Evaluation

This module constructs the explicit hypergeometric two-variable Macdonald polynomials
$P_{(a, b)}(X_0, X_1; q, t)$ over an arbitrary field $K$, proves their coefficient and variable
symmetry, homogeneity, dominance unitriangularity, exact Vandermonde-cleared Macdonald
$q$-difference eigenfunction equation, and closed-form specializations at $t = 1$ (monomial
symmetric polynomials), $t = q$ (Schur polynomials), $q = 0$ (Hall--Littlewood interpolation), and
$t = 0$ ($q$-Whittaker / Gaussian $q$-binomial polynomials). It then develops the formal Cauchy
$q$-binomial power series $F_t(z) = \sum_{m \ge 0} \frac{(t; q)_m}{(q; q)_m} z^m \in K[[z]]$, its
unique first-order $q$-difference characterization $(1 - z) F(z) = (1 - t z) F(q z)$, the formal
product identity $F_t(z) F_t(t z) = F_{t^2}(z)$, the $q$-Chu--Vandermonde convolution, and
Macdonald's two-variable principal specialization formula
$P_{(a, b)}(1, t; q, t) = t^b \frac{(t^2; q)_{a - b}}{(t; q)_{a - b}}$.

## Main declarations

* `TauCeti.twoPartPartition`: the partition of $a + b$ with nonzero parts drawn from $\{a, b\}$ for
  $b \le a$, equipped with row-length `@[simp]` lemmas and dominance characterization
  `TauCeti.twoPartPartition_dominates_iff`.
* `TauCeti.macdonaldCoeffFinTwo`, `TauCeti.macdonaldPolyFinTwo`: the $q$-Pochhammer coefficient
  $c_{d, r}(q, t)$ and explicit two-variable Macdonald polynomial $P_{(a, b)}(X_0, X_1; q, t)$.
* `TauCeti.macdonaldCoeffFinTwo_sub`, `TauCeti.isSymmetric_macdonaldPolyFinTwo`,
  `TauCeti.isHomogeneous_macdonaldPolyFinTwo`,
  `TauCeti.macdonaldPolyFinTwo_mem_symmetricHomogeneousSubmodule`: palindromic coefficient symmetry,
  variable symmetry, and homogeneity of $P_{(a, b)}$.
* `TauCeti.coeff_macdonaldPolyFinTwo_partWeight_self`,
  `TauCeti.coeff_macdonaldPolyFinTwo_partWeight_eq_zero_of_not_dominates`,
  `TauCeti.isDominanceUnitriangular_macdonaldPolyFinTwo`: monic dominance unitriangularity of
  $P_{(a, b)}$ (`TauCeti.IsDominanceUnitriangular`).
* `TauCeti.macdonaldClearedOp_macdonaldPolyFinTwo`,
  `TauCeti.macdonaldClearedOp_macdonaldPolyFinTwo_eq_eigenvalue`: exact polynomial eigenfunction
  equation $\widetilde{D}_2^1(q, t)(P_{(a, b)}) = (q^a t + q^b)(X_0 - X_1) P_{(a, b)}$.
* `TauCeti.macdonaldPolyFinTwo_one_right`, `TauCeti.macdonaldPolyFinTwo_self`,
  `TauCeti.macdonaldPolyFinTwo_zero_left`, `TauCeti.macdonaldPolyFinTwo_zero_right`: closed-form
  parameter specializations at $t = 1$, $t = q$, $q = 0$, and $t = 0$.
* `TauCeti.qBinomialSeries`, `TauCeti.qBinomialSeries_iff_qdiff`,
  `TauCeti.qBinomialSeries_mul_rescale`, `TauCeti.sum_qBinomial_convolution`: Cauchy $q$-binomial
  formal power series, its $q$-difference characterization, rescaled product identity, and
  $q$-Chu--Vandermonde convolution.
* `TauCeti.qPochhammer_mul_eval_principal_macdonaldPolyFinTwo`,
  `TauCeti.eval_principal_macdonaldPolyFinTwo`: Macdonald's two-variable principal evaluation
  formula at $(1, t)$.
* `TauCeti.macdonaldClearedOp_macdonaldPolyFinTwo_two_zero_rat`,
  `TauCeti.eval_principal_macdonaldPolyFinTwo_two_zero_rat`,
  `TauCeti.macdonaldPolyFinTwo_two_zero_ne_schurPoly_rat`: concrete non-vacuity and non-tautology
  witnesses for $(a, b) = (2, 0)$ over $\mathbb{Q}$.

## Source correspondence

* `TauCeti.twoPartPartition`,
  `TauCeti.macdonaldCoeffFinTwo`, `TauCeti.macdonaldPolyFinTwo`, `TauCeti.qBinomialSeries`.
* `TauCeti.twoPartPartition`,
  `TauCeti.rowLen_ofPartition_twoPartPartition_zero`,
  `TauCeti.rowLen_ofPartition_twoPartPartition_one`,
  `TauCeti.rowLen_ofPartition_twoPartPartition_add_two`, `TauCeti.card_parts_twoPartPartition_le`,
  `TauCeti.twoPartPartition_dominates_iff`, `TauCeti.macdonaldCoeffFinTwo`,
  `TauCeti.macdonaldCoeffFinTwo_def`, `TauCeti.macdonaldCoeffFinTwo_zero_right`,
  `TauCeti.macdonaldCoeffFinTwo_of_le`, `TauCeti.macdonaldCoeffFinTwo_self`,
  `TauCeti.macdonaldCoeffFinTwo_of_pos_of_lt`, `TauCeti.macdonaldPolyFinTwo`,
  `TauCeti.macdonaldPolyFinTwo_def`, `TauCeti.macdonaldPolyFinTwo_diag`,
  `TauCeti.macdonaldCoeffFinTwo_sub`, `TauCeti.isSymmetric_macdonaldPolyFinTwo`,
  `TauCeti.isHomogeneous_macdonaldPolyFinTwo`,
  `TauCeti.macdonaldPolyFinTwo_mem_symmetricHomogeneousSubmodule`,
  `TauCeti.coeff_macdonaldPolyFinTwo_partWeight_self`,
  `TauCeti.coeff_macdonaldPolyFinTwo_partWeight_eq_zero_of_not_dominates`,
  `TauCeti.isDominanceUnitriangular_macdonaldPolyFinTwo`,
  `TauCeti.macdonaldClearedOp_macdonaldPolyFinTwo`,
  `TauCeti.macdonaldClearedOp_macdonaldPolyFinTwo_eq_eigenvalue`,
  `TauCeti.macdonaldPolyFinTwo_one_right`, `TauCeti.macdonaldPolyFinTwo_self`,
  `TauCeti.macdonaldPolyFinTwo_zero_left`, `TauCeti.macdonaldPolyFinTwo_zero_right`.
* `TauCeti.qBinomialSeries`,
  `TauCeti.qBinomialSeries_def`, `TauCeti.coeff_qBinomialSeries`,
  `TauCeti.constantCoeff_qBinomialSeries`, `TauCeti.qBinomialSeries_iff_qdiff`,
  `TauCeti.qBinomialSeries_mul_rescale`, `TauCeti.sum_qBinomial_convolution`,
  `TauCeti.qPochhammer_mul_eval_principal_macdonaldPolyFinTwo`,
  `TauCeti.eval_principal_macdonaldPolyFinTwo`,
  `TauCeti.macdonaldClearedOp_macdonaldPolyFinTwo_two_zero_rat`,
  `TauCeti.eval_principal_macdonaldPolyFinTwo_two_zero_rat`,
  `TauCeti.macdonaldPolyFinTwo_two_zero_ne_schurPoly_rat`.
-/

@[expose] public section

namespace TauCeti

open MvPolynomial Finset

/-! ### Two-part partitions and explicit two-variable symmetric polynomials -/

section TwoPartPartition

/-- The partition of `a + b` with nonzero parts drawn from `{a, b}` for natural numbers `b ≤ a`. -/
def twoPartPartition (a b : ℕ) (hab : b ≤ a) : (a + b).Partition where
  parts := if a = 0 then 0 else if b = 0 then {a} else {a, b}
  parts_pos := by
    intro i hi; split_ifs at hi with ha hb
    · simp at hi
    · rw [Multiset.mem_singleton.mp hi]; omega
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> omega
  parts_sum := by
    split_ifs with ha hb
    · simp [ha, Nat.eq_zero_of_le_zero (ha ▸ hab)]
    · simp [hb]
    · simp

private theorem sort_parts_twoPartPartition (a b : ℕ) (hab : b ≤ a) :
    (twoPartPartition a b hab).parts.sort (· ≥ ·) =
      if a = 0 then [] else if b = 0 then [a] else [a, b] := by
  change (if a = 0 then (0 : Multiset ℕ) else if b = 0 then {a} else {a, b}).sort (· ≥ ·) = _
  split_ifs with ha hb
  · simp
  · simp
  · rw [Multiset.insert_eq_cons, Multiset.sort_cons, Multiset.sort_singleton]
    intro x hx; rw [Multiset.mem_singleton.mp hx]; exact hab

/-- Row `0` of the Young diagram of `twoPartPartition a b hab` has length `a`. -/
@[simp high, grind =]
theorem rowLen_ofPartition_twoPartPartition_zero (a b : ℕ) (hab : b ≤ a) :
    (YoungDiagram.ofPartition (twoPartPartition a b hab)).rowLen 0 = a := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoPartPartition]; split_ifs <;> simp_all

/-- Row `1` of the Young diagram of `twoPartPartition a b hab` has length `b`. -/
@[simp high, grind =]
theorem rowLen_ofPartition_twoPartPartition_one (a b : ℕ) (hab : b ≤ a) :
    (YoungDiagram.ofPartition (twoPartPartition a b hab)).rowLen 1 = b := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoPartPartition]
  split_ifs with ha hb
  · simp; omega
  · simp [hb]
  · simp

/-- Every row of index `k + 2` in the Young diagram of `twoPartPartition a b hab` has length `0`. -/
@[simp high, grind =]
theorem rowLen_ofPartition_twoPartPartition_add_two (a b : ℕ) (hab : b ≤ a) (k : ℕ) :
    (YoungDiagram.ofPartition (twoPartPartition a b hab)).rowLen (k + 2) = 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoPartPartition]; split_ifs <;> simp

/-- The partition `twoPartPartition a b hab` has at most `2` nonzero parts. -/
theorem card_parts_twoPartPartition_le (a b : ℕ) (hab : b ≤ a) :
    (twoPartPartition a b hab).parts.card ≤ 2 := by
  change (if a = 0 then (0 : Multiset ℕ) else if b = 0 then {a} else {a, b}).card ≤ 2
  split_ifs <;> simp

/-- A two-part partition `(a, b)` of `a + b` dominates `ν` if and only if the largest part of `ν`
is at most `a`. -/
theorem twoPartPartition_dominates_iff {a b : ℕ} (hab : b ≤ a) (ν : (a + b).Partition) :
    (twoPartPartition a b hab).Dominates ν ↔ (YoungDiagram.ofPartition ν).rowLen 0 ≤ a := by
  rw [Nat.Partition.dominates_iff]
  have htake1 : ∀ l : List ℕ, (l.take 1).sum = l.getD 0 0 := by
    rintro (_ | ⟨x, xs⟩) <;> simp
  refine ⟨fun h ↦ ?_, fun h0 k ↦ ?_⟩
  · have h1 := h 1
    rwa [htake1, htake1, ← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition,
      rowLen_ofPartition_twoPartPartition_zero] at h1
  · rcases k with _ | _ | k
    · simp
    · rwa [htake1, htake1, ← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition,
        rowLen_ofPartition_twoPartPartition_zero]
    · have hlen : ((twoPartPartition a b hab).parts.sort (· ≥ ·)).length ≤ k + 2 := by
        rw [Multiset.length_sort]
        exact (card_parts_twoPartPartition_le a b hab).trans (by omega)
      rw [List.take_of_length_le hlen, Nat.Partition.sum_sort_parts]
      exact ((List.take_sublist _ _).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans_eq
        (Nat.Partition.sum_sort_parts ν)

private theorem isSymmetric_fin_two_of_swap {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin 2) R}
    (h : rename (Equiv.swap (0 : Fin 2) 1) f = f) : f.IsSymmetric := by
  intro e; rcases (by revert e; decide : e = 1 ∨ e = Equiv.swap 0 1) with rfl | rfl
  · exact rename_id_apply f
  · exact h

private theorem partWeight_fin_two_cases {n : ℕ} (ν : n.Partition) :
    (partWeight (Fin 2) ν 0 = (YoungDiagram.ofPartition ν).rowLen 0 ∧
      partWeight (Fin 2) ν 1 = (YoungDiagram.ofPartition ν).rowLen 1) ∨
    (partWeight (Fin 2) ν 0 = (YoungDiagram.ofPartition ν).rowLen 1 ∧
      partWeight (Fin 2) ν 1 = (YoungDiagram.ofPartition ν).rowLen 0) := by
  rw [partWeight_apply, partWeight_apply]
  set i0 := Fintype.equivFin (Fin 2) 0; set i1 := Fintype.equivFin (Fin 2) 1
  have hlt0 : (i0 : ℕ) < 2 := i0.isLt.trans_eq (Fintype.card_fin 2)
  have hlt1 : (i1 : ℕ) < 2 := i1.isLt.trans_eq (Fintype.card_fin 2)
  have hne : (i0 : ℕ) ≠ (i1 : ℕ) :=
    Fin.val_ne_of_ne ((Fintype.equivFin (Fin 2)).injective.ne (by decide))
  rcases (by omega : ((i0 : ℕ) = 0 ∧ (i1 : ℕ) = 1) ∨ ((i0 : ℕ) = 1 ∧ (i1 : ℕ) = 0)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; rw [h0, h1]; exact ⟨rfl, rfl⟩
  · right; rw [h0, h1]; exact ⟨rfl, rfl⟩

private theorem coeff_C_mul_X0_pow_mul_X1_pow {R : Type*} [CommSemiring R]
    (c : R) (p q : ℕ) (d : Fin 2 →₀ ℕ) :
    (C c * (X 0 : MvPolynomial (Fin 2) R) ^ p * X 1 ^ q).coeff d =
      if d 0 = p ∧ d 1 = q then c else 0 := by
  have hmon : C c * (X 0 : MvPolynomial (Fin 2) R) ^ p * X 1 ^ q =
      monomial (Finsupp.single 0 p + Finsupp.single 1 q) c := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul_monomial,
      mul_one]
  rw [hmon, coeff_monomial]; refine if_congr ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩ rfl rfl
  · subst h; simp
  · ext i; fin_cases i <;> simp [h0, h1]

private theorem schurPoly_fin_two_twoPartPartition {R : Type*} [CommRing R] {a b : ℕ}
    (hab : b ≤ a) :
    schurPoly (Fin 2) R (twoPartPartition a b hab) =
      (X 0 * X 1) ^ b * ∑ r ∈ range (a - b + 1), X 0 ^ (a - b - r) * X 1 ^ r := by
  suffices hZ : schurPoly (Fin 2) ℤ (twoPartPartition a b hab) =
      (X 0 * X 1) ^ b * ∑ r ∈ range (a - b + 1), X 0 ^ (a - b - r) * X 1 ^ r by
    have hmap := map_schurPoly (σ := Fin 2) (R := ℤ) (twoPartPartition a b hab) (Int.castRingHom R)
    rw [hZ] at hmap
    simpa [map_pow, map_mul, map_sum] using hmap.symm
  have hcol : (YoungDiagram.ofPartition (twoPartPartition a b hab)).colLen 0 ≤ 2 :=
    (YoungDiagram.colLen_zero_ofPartition _).trans_le (card_parts_twoPartPartition_le a b hab)
  have hbialt : schurPoly (Fin 2) ℤ (twoPartPartition a b hab) * (X 0 - X 1) =
      X 0 ^ (a + 1) * X 1 ^ b - X 0 ^ b * X 1 ^ (a + 1) := by
    rw [schurPoly_eq_rename, rename_diagramSchurPoly]
    have hd := diagramSchurPoly_mul_alternant (R := ℤ) 2
      (YoungDiagram.ofPartition (twoPartPartition a b hab)) hcol
    rw [← vandermondeProd_eq_alternant 2 ℤ, vandermondeProd_two] at hd
    rw [hd, alternant_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, YoungDiagram.betaNumber_def, Fin.val_zero, Fin.val_one,
      rowLen_ofPartition_twoPartPartition_zero, rowLen_ofPartition_twoPartPartition_one]; ring
  have hgeom : ∀ d : ℕ,
      (∑ r ∈ range (d + 1), (X 0 : MvPolynomial (Fin 2) ℤ) ^ (d - r) * X 1 ^ r) * (X 0 - X 1) =
        X 0 ^ (d + 1) - X 1 ^ (d + 1) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ', add_mul]
      have hsub : ∑ k ∈ range (d + 1),
          (X 0 : MvPolynomial (Fin 2) ℤ) ^ (d + 1 - (k + 1)) * X 1 ^ (k + 1) =
          (∑ k ∈ range (d + 1), X 0 ^ (d - k) * X 1 ^ k) * X 1 := by
        rw [sum_mul]; exact sum_congr rfl fun k _ ↦ by
          rw [Nat.succ_sub_succ_eq_sub, pow_succ, mul_assoc]
      rw [hsub, mul_assoc, mul_comm (X 1) (X 0 - X 1), ← mul_assoc, ih]
      simp only [Nat.sub_zero, pow_zero, mul_one]; ring
  have hrhs : ((X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ^ b *
      ∑ r ∈ range (a - b + 1), X 0 ^ (a - b - r) * X 1 ^ r) * (X 0 - X 1) =
      X 0 ^ (a + 1) * X 1 ^ b - X 0 ^ b * X 1 ^ (a + 1) := by
    rw [mul_assoc, hgeom (a - b), mul_pow, mul_sub]
    have ha : b + (a - b + 1) = a + 1 := by omega
    rw [mul_right_comm (X 0 ^ b) (X 1 ^ b) (X 0 ^ (a - b + 1)), ← pow_add,
      mul_assoc (X 0 ^ b) (X 1 ^ b) (X 1 ^ (a - b + 1)), ← pow_add, ha]
  have hvan : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun hz ↦ by
    have hv := congrArg (MvPolynomial.eval ![1, 0]) hz; simp at hv
  exact mul_right_cancel₀ hvan (hbialt.trans hrhs.symm)

private theorem msymm_fin_two_twoPartPartition {R : Type*} [CommSemiring R] {a b : ℕ}
    (hab : b ≤ a) :
    msymm (Fin 2) R (twoPartPartition a b hab) =
      if a = b then (X 0 * X 1) ^ b
      else (X 0 * X 1) ^ b * (X 0 ^ (a - b) + X 1 ^ (a - b)) := by
  set rhs : MvPolynomial (Fin 2) R :=
    if a = b then (X 0 * X 1) ^ b else (X 0 * X 1) ^ b * (X 0 ^ (a - b) + X 1 ^ (a - b))
  have hrhs_symm : rhs.IsSymmetric := isSymmetric_fin_two_of_swap <| by
    dsimp [rhs]; split_ifs <;> simp [mul_comm, add_comm]
  have hrhs_hom : rhs.IsHomogeneous (a + b) := by
    dsimp [rhs]
    have hX01 : ((X 0 * X 1 : MvPolynomial (Fin 2) R) ^ b).IsHomogeneous (2 * b) := by
      simpa [two_mul] using ((isHomogeneous_X R (0 : Fin 2)).mul (isHomogeneous_X R 1)).pow b
    split_ifs with heq
    · subst heq; simpa [two_mul] using hX01
    · have hd : ((X 0 : MvPolynomial (Fin 2) R) ^ (a - b) +
          X 1 ^ (a - b)).IsHomogeneous (a - b) := by
        simpa using ((isHomogeneous_X R (0 : Fin 2)).pow (a - b)).add
          ((isHomogeneous_X R 1).pow (a - b))
      have hdeg : 2 * b + (a - b) = a + b := by omega
      exact hdeg ▸ hX01.mul hd
  have hinj := @partWeightCoeff_injective (Fin 2) R _ (a + b) _
  suffices hsub : (⟨msymm (Fin 2) R (twoPartPartition a b hab),
      msymm_mem_symmetricHomogeneousSubmodule (twoPartPartition a b hab)⟩ :
        symmetricHomogeneousSubmodule (Fin 2) R (a + b)) =
      ⟨rhs, mem_symmetricHomogeneousSubmodule.mpr ⟨hrhs_symm, hrhs_hom⟩⟩ from
    congrArg Subtype.val hsub
  refine hinj (Finsupp.ext fun ν ↦ ?_)
  rw [partWeightCoeff_apply, partWeightCoeff_apply,
    coeff_msymm_partWeight R (twoPartPartition a b hab) ν.val ν.property]
  set r0 := (YoungDiagram.ofPartition ν.val).rowLen 0
  set r1 := (YoungDiagram.ofPartition ν.val).rowLen 1
  have hνsum : r0 + r1 = a + b := by
    have hdeg := degree_partWeight ν.val ν.property
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
    rcases partWeight_fin_two_cases ν.val with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  have hνeq : ν.val = twoPartPartition a b hab ↔ r0 = a ∧ r1 = b := by
    refine ⟨fun h ↦ ?_, fun ⟨hr0, hr1⟩ ↦ ?_⟩
    · dsimp [r0, r1]; rw [h, rowLen_ofPartition_twoPartPartition_zero,
        rowLen_ofPartition_twoPartPartition_one]; exact ⟨rfl, rfl⟩
    · apply YoungDiagram.ofPartition_injective
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rcases i with _ | _ | k
      · exact hr0.trans (rowLen_ofPartition_twoPartPartition_zero a b hab).symm
      · exact hr1.trans (rowLen_ofPartition_twoPartPartition_one a b hab).symm
      · have h0 : (YoungDiagram.ofPartition ν.val).rowLen (k + 2) = 0 :=
          YoungDiagram.rowLen_eq_zero_iff.mpr
            ((YoungDiagram.colLen_zero_ofPartition _).trans_le
              (ν.property.trans (by rw [Fintype.card_fin]; omega)))
        exact h0.trans (rowLen_ofPartition_twoPartPartition_add_two a b hab k).symm
  dsimp [rhs]
  rcases eq_or_ne a b with rfl | hab_ne
  · rw [ite_eq_left rfl]
    have hexp : ((X 0 * X 1 : MvPolynomial (Fin 2) R) ^ a) =
        C 1 * X 0 ^ a * X 1 ^ a := by rw [map_one, one_mul, mul_pow]
    rw [hexp, coeff_C_mul_X0_pow_mul_X1_pow]
    rcases partWeight_fin_two_cases ν.val with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact if_congr hνeq rfl rfl
    · rw [h0, h1]; exact if_congr (hνeq.trans and_comm) rfl rfl
  · rw [ite_eq_right hab_ne]
    have hexp : (X 0 * X 1 : MvPolynomial (Fin 2) R) ^ b * (X 0 ^ (a - b) + X 1 ^ (a - b)) =
        C 1 * X 0 ^ a * X 1 ^ b + C 1 * X 0 ^ b * X 1 ^ a := by
      rw [mul_pow, mul_add]
      have ha : b + (a - b) = a := by omega
      rw [mul_right_comm (X 0 ^ b) (X 1 ^ b) (X 0 ^ (a - b)), ← pow_add,
        mul_assoc (X 0 ^ b) (X 1 ^ b) (X 1 ^ (a - b)), ← pow_add, ha, map_one, one_mul, one_mul]
    rw [hexp, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply,
      coeff_C_mul_X0_pow_mul_X1_pow, coeff_C_mul_X0_pow_mul_X1_pow]
    have hanti : r1 ≤ r0 := (YoungDiagram.ofPartition ν.val).rowLen_anti 0 1 (by omega)
    rcases partWeight_fin_two_cases ν.val with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
      by_cases hν : ν.val = twoPartPartition a b hab
      · obtain ⟨hr0, hr1⟩ := hνeq.mp hν
        rw [ite_eq_left hν, ite_eq_left ⟨hr0, hr1⟩,
          ite_eq_right (fun ⟨hba, _⟩ ↦ hab_ne (hr0.symm.trans hba)), add_zero]
      · rw [ite_eq_right hν, ite_eq_right (mt hνeq.mpr hν), ite_eq_right (by omega), add_zero]
    · rw [h0, h1]
      by_cases hν : ν.val = twoPartPartition a b hab
      · obtain ⟨hr0, hr1⟩ := hνeq.mp hν
        rw [ite_eq_left hν, ite_eq_right (fun ⟨hba, _⟩ ↦ hab_ne (hba.symm.trans hr1)),
          ite_eq_left ⟨hr1, hr0⟩, zero_add]
      · rw [ite_eq_right hν, ite_eq_right (by omega),
          ite_eq_right (fun ⟨hb', ha'⟩ ↦ hν (hνeq.mpr ⟨ha', hb'⟩)), add_zero]

end TwoPartPartition

/-! ### Explicit two-variable Macdonald polynomials and parameter specializations -/

section MacdonaldPolyFinTwo

variable {K : Type*} [Field K]

/-- The $q$-Pochhammer coefficient $c_{d, r}(q, t)$ in the monomial expansion of the two-variable
Macdonald polynomial $P_{(a, b)}(X_0, X_1; q, t)$ with $d = a - b$: equal to `1` for $r = 0$ or
$d \le r$, and $\frac{(t; q)_r (q^{d - r + 1}; q)_r}{(q; q)_r (q^{d - r} t; q)_r}$ for
$1 \le r \le d - 1$. -/
def macdonaldCoeffFinTwo (q t : K) (d r : ℕ) : K :=
  if r = 0 ∨ d ≤ r then 1
  else (qPochhammer t q r * qPochhammer (q ^ (d - r + 1)) q r) /
    (qPochhammer q q r * qPochhammer (q ^ (d - r) * t) q r)

/-- Defining formula for `macdonaldCoeffFinTwo q t d r`. -/
theorem macdonaldCoeffFinTwo_def (q t : K) (d r : ℕ) :
    macdonaldCoeffFinTwo q t d r = if r = 0 ∨ d ≤ r then 1
      else (qPochhammer t q r * qPochhammer (q ^ (d - r + 1)) q r) /
        (qPochhammer q q r * qPochhammer (q ^ (d - r) * t) q r) := rfl

/-- Boundary normalization $c_{d, 0}(q, t) = 1$. -/
@[simp, grind =]
theorem macdonaldCoeffFinTwo_zero_right (q t : K) (d : ℕ) : macdonaldCoeffFinTwo q t d 0 = 1 := by
  simp [macdonaldCoeffFinTwo_def]

/-- Boundary value $c_{d, r}(q, t) = 1$ whenever $d \le r$. -/
theorem macdonaldCoeffFinTwo_of_le (q t : K) {d r : ℕ} (h : d ≤ r) :
    macdonaldCoeffFinTwo q t d r = 1 := by rw [macdonaldCoeffFinTwo_def, ite_eq_left (Or.inr h)]

/-- Boundary normalization $c_{d, d}(q, t) = 1$. -/
@[simp, grind =]
theorem macdonaldCoeffFinTwo_self (q t : K) (d : ℕ) : macdonaldCoeffFinTwo q t d d = 1 :=
  macdonaldCoeffFinTwo_of_le q t le_rfl

/-- Interior $q$-Pochhammer ratio formula for `macdonaldCoeffFinTwo q t d r` when $0 < r < d$. -/
theorem macdonaldCoeffFinTwo_of_pos_of_lt (q t : K) {d r : ℕ} (hr₀ : 0 < r) (hrd : r < d) :
    macdonaldCoeffFinTwo q t d r = (qPochhammer t q r * qPochhammer (q ^ (d - r + 1)) q r) /
      (qPochhammer q q r * qPochhammer (q ^ (d - r) * t) q r) := by
  rw [macdonaldCoeffFinTwo_def, ite_eq_right]; rintro (rfl | hle) <;> omega

/-- Explicit hypergeometric two-variable Macdonald polynomial
$P_{(a, b)}(X_0, X_1; q, t) = (X_0 X_1)^b \sum_{r=0}^{a-b} c_{a-b, r}(q, t) X_0^{a-b-r} X_1^r$
over a field `K`. -/
noncomputable def macdonaldPolyFinTwo (q t : K) (a b : ℕ) : MvPolynomial (Fin 2) K :=
  (X 0 * X 1) ^ b *
    ∑ r ∈ range (a - b + 1), C (macdonaldCoeffFinTwo q t (a - b) r) * X 0 ^ (a - b - r) * X 1 ^ r

/-- Defining expansion of `macdonaldPolyFinTwo q t a b`. -/
theorem macdonaldPolyFinTwo_def (q t : K) (a b : ℕ) :
    macdonaldPolyFinTwo q t a b = (X 0 * X 1) ^ b * ∑ r ∈ range (a - b + 1),
      C (macdonaldCoeffFinTwo q t (a - b) r) * X 0 ^ (a - b - r) * X 1 ^ r := rfl

/-- On a rectangular two-row shape $(b, b)$, $P_{(b, b)}(X_0, X_1; q, t) = (X_0 X_1)^b$. -/
@[simp, grind =]
theorem macdonaldPolyFinTwo_diag (q t : K) (b : ℕ) :
    macdonaldPolyFinTwo q t b b = (X 0 * X 1) ^ b := by simp [macdonaldPolyFinTwo_def]

/-- Palindromic symmetry $c_{d, d - r}(q, t) = c_{d, r}(q, t)$ whenever the interior denominators
$(q; q)_k (q^{d - k} t; q)_k$ ($1 \le k \le d - 1$) are nonzero. -/
theorem macdonaldCoeffFinTwo_sub {q t : K} {d r : ℕ}
    (hden : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 →
      qPochhammer q q k * qPochhammer (q ^ (d - k) * t) q k ≠ 0) :
    macdonaldCoeffFinTwo q t d (d - r) = macdonaldCoeffFinTwo q t d r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  rcases le_or_gt d r with hdr | hrd
  · rw [Nat.sub_eq_zero_of_le hdr, macdonaldCoeffFinTwo_zero_right,
      macdonaldCoeffFinTwo_of_le q t hdr]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hdr_pos : 0 < d - r := Nat.sub_pos_of_lt hrd
    have hdr_lt : d - r < d := Nat.sub_lt (hr_pos.trans hrd) hr_pos
    have hsub : d - (d - r) = r := Nat.sub_sub_self hrd.le
    rw [macdonaldCoeffFinTwo_of_pos_of_lt q t hdr_pos hdr_lt,
      macdonaldCoeffFinTwo_of_pos_of_lt q t hr_pos hrd, hsub]
    have hden1 : qPochhammer q q (d - r) * qPochhammer (q ^ r * t) q (d - r) ≠ 0 := by
      simpa only [hsub] using hden (d - r) (by omega) (by omega)
    have hden2 : qPochhammer q q r * qPochhammer (q ^ (d - r) * t) q r ≠ 0 :=
      hden r (by omega) (by omega)
    rw [div_eq_div_iff hden1 hden2]
    have ht1 : qPochhammer t q d =
        qPochhammer t q (d - r) * qPochhammer (q ^ (d - r) * t) q r := by
      conv_lhs => rw [← Nat.sub_add_cancel hrd.le]; rw [qPochhammer_add, mul_comm t]
    have ht2 : qPochhammer t q d =
        qPochhammer t q r * qPochhammer (q ^ r * t) q (d - r) := by
      conv_lhs => rw [← Nat.add_sub_of_le hrd.le]; rw [qPochhammer_add, mul_comm t]
    have hq1 : qPochhammer q q d =
        qPochhammer q q (d - r) * qPochhammer (q ^ (d - r + 1)) q r := by
      conv_lhs => rw [← Nat.sub_add_cancel hrd.le]; rw [qPochhammer_add, ← pow_succ']
    have hq2 : qPochhammer q q d =
        qPochhammer q q r * qPochhammer (q ^ (r + 1)) q (d - r) := by
      conv_lhs => rw [← Nat.add_sub_of_le hrd.le]; rw [qPochhammer_add, ← pow_succ']
    calc (qPochhammer t q (d - r) * qPochhammer (q ^ (r + 1)) q (d - r)) *
            (qPochhammer q q r * qPochhammer (q ^ (d - r) * t) q r)
        = (qPochhammer t q (d - r) * qPochhammer (q ^ (d - r) * t) q r) *
            (qPochhammer q q r * qPochhammer (q ^ (r + 1)) q (d - r)) := by ring
      _ = qPochhammer t q d * qPochhammer q q d := by rw [← ht1, ← hq2]
      _ = (qPochhammer t q r * qPochhammer (q ^ r * t) q (d - r)) *
            (qPochhammer q q (d - r) * qPochhammer (q ^ (d - r + 1)) q r) := by rw [ht2, hq1]
      _ = (qPochhammer t q r * qPochhammer (q ^ (d - r + 1)) q r) *
            (qPochhammer q q (d - r) * qPochhammer (q ^ r * t) q (d - r)) := by ring

/-- Under nonvanishing of the interior denominators $(q; q)_r (q^{a - b - r} t; q)_r$
($1 \le r \le a - b - 1$), `macdonaldPolyFinTwo q t a b` is symmetric in $(X_0, X_1)$. -/
theorem isSymmetric_macdonaldPolyFinTwo {q t : K} {a b : ℕ}
    (hden : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      qPochhammer q q r * qPochhammer (q ^ (a - b - r) * t) q r ≠ 0) :
    (macdonaldPolyFinTwo q t a b).IsSymmetric := by
  refine isSymmetric_fin_two_of_swap ?_
  rw [macdonaldPolyFinTwo_def, map_mul, map_pow, map_mul, rename_X, rename_X]
  have hswap0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
  have hswap1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  rw [hswap0, hswap1, mul_comm (X 1) (X 0)]; congr 1; rw [map_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, map_mul, map_pow, rename_C, rename_X, hswap0,
    hswap1]
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hr)), macdonaldCoeffFinTwo_sub hden]; ring

/-- For $b \le a$, `macdonaldPolyFinTwo q t a b` is homogeneous of total degree $a + b$ for all
$q, t \in K$ (without denominator hypotheses). -/
theorem isHomogeneous_macdonaldPolyFinTwo (q t : K) {a b : ℕ} (hab : b ≤ a) :
    (macdonaldPolyFinTwo q t a b).IsHomogeneous (a + b) := by
  rw [macdonaldPolyFinTwo_def]
  have hpref : ((X 0 * X 1 : MvPolynomial (Fin 2) K) ^ b).IsHomogeneous (2 * b) := by
    simpa [two_mul] using ((isHomogeneous_X K (0 : Fin 2)).mul (isHomogeneous_X K 1)).pow b
  have hsum : (∑ r ∈ range (a - b + 1),
      C (macdonaldCoeffFinTwo q t (a - b) r) *
        (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (a - b - r) * X 1 ^ r).IsHomogeneous
      (a - b) := by
    refine IsHomogeneous.sum _ _ _ fun r hr ↦ ?_
    have hr_le : r ≤ a - b := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hterm := ((isHomogeneous_C (Fin 2) (macdonaldCoeffFinTwo q t (a - b) r)).mul
      ((isHomogeneous_X K (0 : Fin 2)).pow (a - b - r))).mul
      ((isHomogeneous_X K (1 : Fin 2)).pow r)
    simpa [Nat.sub_add_cancel hr_le] using hterm
  simpa [show 2 * b + (a - b) = a + b by omega] using hpref.mul hsum

/-- For $b \le a$ and nonzero interior denominators, `macdonaldPolyFinTwo q t a b` belongs to
`TauCeti.symmetricHomogeneousSubmodule (Fin 2) K (a + b)`. -/
theorem macdonaldPolyFinTwo_mem_symmetricHomogeneousSubmodule {q t : K} {a b : ℕ} (hab : b ≤ a)
    (hden : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      qPochhammer q q r * qPochhammer (q ^ (a - b - r) * t) q r ≠ 0) :
    macdonaldPolyFinTwo q t a b ∈ symmetricHomogeneousSubmodule (Fin 2) K (a + b) :=
  mem_symmetricHomogeneousSubmodule.mpr
    ⟨isSymmetric_macdonaldPolyFinTwo hden, isHomogeneous_macdonaldPolyFinTwo q t hab⟩

private theorem coeff_macdonaldPolyFinTwo_eq_sum (q t : K) (a b : ℕ) (w : Fin 2 →₀ ℕ) :
    (macdonaldPolyFinTwo q t a b).coeff w =
      ∑ r ∈ range (a - b + 1),
        if w 0 = b + (a - b - r) ∧ w 1 = b + r then macdonaldCoeffFinTwo q t (a - b) r else 0 := by
  have hexp : macdonaldPolyFinTwo q t a b =
      ∑ r ∈ range (a - b + 1),
        C (macdonaldCoeffFinTwo q t (a - b) r) * X 0 ^ (b + (a - b - r)) * X 1 ^ (b + r) := by
    rw [macdonaldPolyFinTwo_def, mul_pow, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    calc (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ b * X 1 ^ b *
            (C (macdonaldCoeffFinTwo q t (a - b) r) * X 0 ^ (a - b - r) * X 1 ^ r)
        = C (macdonaldCoeffFinTwo q t (a - b) r) * (X 0 ^ b * X 0 ^ (a - b - r)) *
            (X 1 ^ b * X 1 ^ r) := by ring
      _ = C (macdonaldCoeffFinTwo q t (a - b) r) * X 0 ^ (b + (a - b - r)) * X 1 ^ (b + r) := by
          rw [← pow_add, ← pow_add]
  rw [hexp, coeff_sum]
  exact sum_congr rfl fun r _ ↦ coeff_C_mul_X0_pow_mul_X1_pow _ _ _ w

/-- Monic leading coefficient: for $b \le a$, the coefficient of `macdonaldPolyFinTwo q t a b` at
the sorted monomial `partWeight (Fin 2) (twoPartPartition a b hab)` equals `1`. -/
theorem coeff_macdonaldPolyFinTwo_partWeight_self (q t : K) {a b : ℕ} (hab : b ≤ a) :
    (macdonaldPolyFinTwo q t a b).coeff (partWeight (Fin 2) (twoPartPartition a b hab)) = 1 := by
  rw [coeff_macdonaldPolyFinTwo_eq_sum]
  rcases partWeight_fin_two_cases (twoPartPartition a b hab) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [rowLen_ofPartition_twoPartPartition_zero] at h0
    rw [rowLen_ofPartition_twoPartPartition_one] at h1
    rw [sum_eq_single 0]
    · rw [h0, h1, Nat.sub_zero, add_zero, Nat.add_sub_of_le hab, ite_eq_left ⟨rfl, rfl⟩,
        macdonaldCoeffFinTwo_zero_right]
    · intro r _ hr0; rw [h0, h1, ite_eq_right]; omega
    · simp
  · rw [rowLen_ofPartition_twoPartPartition_one] at h0
    rw [rowLen_ofPartition_twoPartPartition_zero] at h1
    rw [sum_eq_single (a - b)]
    · rw [h0, h1, Nat.sub_self, add_zero, Nat.add_sub_of_le hab, ite_eq_left ⟨rfl, rfl⟩,
        macdonaldCoeffFinTwo_self]
    · intro r hr hne
      have := Nat.lt_succ_iff.mp (mem_range.mp hr); rw [h0, h1, ite_eq_right]; omega
    · simp

/-- Dominance triangularity: for $b \le a$ and any partition $\nu \vdash a + b$ not dominated by
`twoPartPartition a b hab`, the coefficient of `macdonaldPolyFinTwo q t a b` at
`partWeight (Fin 2) ν` vanishes. -/
theorem coeff_macdonaldPolyFinTwo_partWeight_eq_zero_of_not_dominates (q t : K) {a b : ℕ}
    (hab : b ≤ a) (ν : (a + b).Partition)
    (hndom : ¬ (twoPartPartition a b hab).Dominates ν) :
    (macdonaldPolyFinTwo q t a b).coeff (partWeight (Fin 2) ν) = 0 := by
  have hgt : a < (YoungDiagram.ofPartition ν).rowLen 0 :=
    not_le.mp (mt (twoPartPartition_dominates_iff hab ν).mpr hndom)
  rw [coeff_macdonaldPolyFinTwo_eq_sum]; refine sum_eq_zero fun r hr ↦ ?_
  have := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rcases partWeight_fin_two_cases ν with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> (rw [h0, h1, ite_eq_right]; omega)

/-- When its interior $q$-Pochhammer denominators are nonzero and $b \le a$, the explicit
two-variable Macdonald polynomial $P_{(a, b)}(X_0, X_1; q, t)$ is dominance-unitriangular of
shape $(a, b)$. -/
theorem isDominanceUnitriangular_macdonaldPolyFinTwo {q t : K} {a b : ℕ} (hab : b ≤ a)
    (hden : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      qPochhammer q q r * qPochhammer (q ^ (a - b - r) * t) q r ≠ 0) :
    IsDominanceUnitriangular (twoPartPartition a b hab) (macdonaldPolyFinTwo q t a b) :=
  isDominanceUnitriangular_iff.mpr
    ⟨macdonaldPolyFinTwo_mem_symmetricHomogeneousSubmodule hab hden,
      coeff_macdonaldPolyFinTwo_partWeight_self q t hab, fun ν _ hndom ↦
      coeff_macdonaldPolyFinTwo_partWeight_eq_zero_of_not_dominates q t hab ν hndom⟩

private theorem macdonaldCoeffFinTwo_recurrence {q t : K} {d k : ℕ} (hk : k < d)
    (hden : ∀ r : ℕ, 1 ≤ r → r ≤ d - 1 →
      qPochhammer q q r * qPochhammer (q ^ (d - r) * t) q r ≠ 0) :
    (1 - q ^ (k + 1)) * (1 - q ^ (d - (k + 1)) * t) * macdonaldCoeffFinTwo q t d (k + 1) =
      (1 - q ^ k * t) * (1 - q ^ (d - k)) * macdonaldCoeffFinTwo q t d k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [zero_add, pow_one, pow_zero, one_mul, Nat.sub_zero, macdonaldCoeffFinTwo_zero_right,
      mul_one]
    rcases eq_or_ne d 1 with rfl | hd1
    · simp [mul_comm]
    · rw [macdonaldCoeffFinTwo_of_pos_of_lt q t zero_lt_one (by omega),
        show d - 1 + 1 = d by omega, qPochhammer_one, qPochhammer_one, qPochhammer_one,
        qPochhammer_one,
        mul_div_cancel₀ _ (by simpa [qPochhammer_one] using hden 1 le_rfl (by omega))]
  · rcases eq_or_ne (k + 1) d with hkd | hkd
    · subst hkd
      simp only [Nat.sub_self, pow_zero, one_mul, macdonaldCoeffFinTwo_self, mul_one,
        Nat.add_sub_cancel_left, pow_one]
      have hsymm : macdonaldCoeffFinTwo q t (k + 1) k = macdonaldCoeffFinTwo q t (k + 1) 1 := by
        simpa using macdonaldCoeffFinTwo_sub (d := k + 1) (r := 1) hden
      rw [hsymm, macdonaldCoeffFinTwo_of_pos_of_lt q t zero_lt_one (by omega)]
      simp only [Nat.add_sub_cancel, qPochhammer_one]
      have hne : (1 - q) * (1 - q ^ k * t) ≠ 0 := by
        simpa only [Nat.add_sub_cancel, qPochhammer_one] using hden 1 le_rfl (by omega)
      calc (1 - q ^ (k + 1)) * (1 - t)
          = (1 - t) * (1 - q ^ (k + 1)) := mul_comm _ _
        _ = (1 - q ^ k * t) * (1 - q) *
              (((1 - t) * (1 - q ^ (k + 1))) / ((1 - q) * (1 - q ^ k * t))) := by
            rw [mul_comm (1 - q ^ k * t) (1 - q), mul_div_cancel₀ _ hne]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hk1_lt : k + 1 < d := by omega
      rw [macdonaldCoeffFinTwo_of_pos_of_lt q t (Nat.succ_pos k) hk1_lt,
        macdonaldCoeffFinTwo_of_pos_of_lt q t hk_pos hk]
      have hsub1 : d - (k + 1) + 1 = d - k := by omega
      have hnum : qPochhammer t q (k + 1) * qPochhammer (q ^ (d - (k + 1) + 1)) q (k + 1) =
          ((1 - q ^ k * t) * (1 - q ^ (d - k))) *
            (qPochhammer t q k * qPochhammer (q ^ (d - k + 1)) q k) := by
        rw [hsub1, qPochhammer_succ t q k, qPochhammer_succ', ← pow_succ]; ring
      have hden_eq : qPochhammer q q (k + 1) * qPochhammer (q ^ (d - (k + 1)) * t) q (k + 1) =
          ((1 - q ^ (k + 1)) * (1 - q ^ (d - (k + 1)) * t)) *
            (qPochhammer q q k * qPochhammer (q ^ (d - k) * t) q k) := by
        rw [qPochhammer_succ q q k, ← pow_succ', qPochhammer_succ' (q ^ (d - (k + 1)) * t) q k,
          mul_right_comm (q ^ (d - (k + 1))) t q, ← pow_succ, hsub1]; ring
      have hne_top : qPochhammer q q (k + 1) * qPochhammer (q ^ (d - (k + 1)) * t) q (k + 1) ≠ 0 :=
        hden (k + 1) (by omega) (by omega)
      have hfac_ne : (1 - q ^ (k + 1)) * (1 - q ^ (d - (k + 1)) * t) ≠ 0 :=
        fun hz ↦ hne_top (by rw [hden_eq, hz, zero_mul])
      rw [hnum, hden_eq, ← div_mul_div_comm, ← mul_assoc, mul_div_cancel₀ _ hfac_ne]

/-- Exact Vandermonde-cleared Macdonald $q$-difference eigenfunction equation in two variables:
$\widetilde{D}_2^1(q, t)(P_{(a, b)}) = (q^a t + q^b)(X_0 - X_1) P_{(a, b)}$ for $b \le a$ when
the interior denominators $(q; q)_r (q^{a - b - r} t; q)_r$ ($1 \le r \le a - b - 1$) are
nonzero. -/
theorem macdonaldClearedOp_macdonaldPolyFinTwo {q t : K} {a b : ℕ} (hab : b ≤ a)
    (hden : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      qPochhammer q q r * qPochhammer (q ^ (a - b - r) * t) q r ≠ 0) :
    macdonaldClearedOp q t (macdonaldPolyFinTwo q t a b) =
      C (q ^ a * t + q ^ b) * (X 0 - X 1) * macdonaldPolyFinTwo q t a b := by
  set d := a - b
  set Q : MvPolynomial (Fin 2) K :=
    ∑ r ∈ range (d + 1), C (macdonaldCoeffFinTwo q t d r) * X 0 ^ (d - r) * X 1 ^ r
  have hQ0 : ∀ i : Fin 2, qShift q i ((X 0 * X 1 : MvPolynomial (Fin 2) K) ^ b) =
      C (q ^ b) * (X 0 * X 1) ^ b := fun i ↦ by
    fin_cases i
    · dsimp; rw [map_pow, map_mul, qShift_X_self, qShift_X_of_ne q (by decide), mul_assoc,
        mul_pow, ← map_pow]
    · dsimp; rw [map_pow, map_mul, qShift_X_of_ne q (by decide), qShift_X_self, mul_left_comm,
        mul_pow, ← map_pow]
  have hfactor : macdonaldClearedOp q t ((X 0 * X 1) ^ b * Q) =
      C (q ^ b) * (X 0 * X 1) ^ b * macdonaldClearedOp q t Q := by
    rw [macdonaldClearedOp_two_apply, macdonaldClearedOp_two_apply, map_mul, map_mul, hQ0, hQ0]
    ring
  suffices hQd : macdonaldClearedOp q t Q = C (q ^ d * t + 1) * (X 0 - X 1) * Q by
    rw [macdonaldPolyFinTwo_def, show a - b = d from rfl, hfactor, hQd]
    have hexp : q ^ a * t + q ^ b = q ^ b * (q ^ d * t + 1) := by
      rw [← Nat.add_sub_of_le hab, pow_add]; ring
    rw [hexp, map_mul]; ring
  have hq0 : qShift q 0 Q = ∑ r ∈ range (d + 1),
      C (macdonaldCoeffFinTwo q t d r * q ^ (d - r)) * X 0 ^ (d - r) * X 1 ^ r := by
    rw [map_sum]; refine sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_mul, qShift_C, map_pow, map_pow, qShift_X_self,
      qShift_X_of_ne q (by decide : (1 : Fin 2) ≠ 0), mul_pow, ← map_pow, map_mul]; ring
  have hq1 : qShift q 1 Q = ∑ r ∈ range (d + 1),
      C (macdonaldCoeffFinTwo q t d r * q ^ r) * X 0 ^ (d - r) * X 1 ^ r := by
    rw [map_sum]; refine sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_mul, qShift_C, map_pow, map_pow,
      qShift_X_of_ne q (by decide : (0 : Fin 2) ≠ 1), qShift_X_self, mul_pow, ← map_pow, map_mul]
    ring
  rw [macdonaldClearedOp_two_apply, hq0, hq1, ← sub_eq_zero]
  have hexpand : (C t * X 0 - X 1) * (∑ r ∈ range (d + 1),
        C (macdonaldCoeffFinTwo q t d r * q ^ (d - r)) * X 0 ^ (d - r) * X 1 ^ r) -
      (C t * X 1 - X 0) * (∑ r ∈ range (d + 1),
        C (macdonaldCoeffFinTwo q t d r * q ^ r) * X 0 ^ (d - r) * X 1 ^ r) -
      C (q ^ d * t + 1) * (X 0 - X 1) * Q =
      (∑ r ∈ range (d + 1), C (macdonaldCoeffFinTwo q t d r *
          (t * q ^ (d - r) + q ^ r - (q ^ d * t + 1))) * X 0 ^ (d - r + 1) * X 1 ^ r) -
      ∑ r ∈ range (d + 1), C (macdonaldCoeffFinTwo q t d r *
          (q ^ (d - r) + t * q ^ r - (q ^ d * t + 1))) * X 0 ^ (d - r) * X 1 ^ (r + 1) := by
    dsimp [Q]; simp only [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun r _ ↦ ?_
    simp only [map_add, map_sub, map_mul, pow_succ]; ring
  rw [hexpand, sub_eq_zero, sum_range_succ', sum_range_succ]
  simp only [Nat.sub_zero, pow_zero, Nat.sub_self, macdonaldCoeffFinTwo_zero_right,
    macdonaldCoeffFinTwo_self, one_mul]
  rw [show t * q ^ d + 1 - (q ^ d * t + 1) = 0 by ring,
    show 1 + t * q ^ d - (q ^ d * t + 1) = 0 by ring, map_zero]
  simp only [zero_mul, add_zero]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkd : k < d := mem_range.mp hk
  have hd1 : q ^ d = q ^ (d - (k + 1)) * q ^ (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : k + 1 ≤ d)]
  have hd2 : q ^ d = q ^ (d - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd.le]
  have hscalar : macdonaldCoeffFinTwo q t d (k + 1) *
      (t * q ^ (d - (k + 1)) + q ^ (k + 1) - (q ^ d * t + 1)) =
      macdonaldCoeffFinTwo q t d k * (q ^ (d - k) + t * q ^ k - (q ^ d * t + 1)) := by
    conv_lhs => rw [hd1]
    conv_rhs => rw [hd2]
    linear_combination -(macdonaldCoeffFinTwo_recurrence (q := q) (t := t) hkd hden)
  rw [show d - (k + 1) + 1 = d - k by omega, hscalar]

/-- Eigenvalue form of `macdonaldClearedOp_macdonaldPolyFinTwo` in terms of
`TauCeti.macdonaldEigenvalue 2` and `TauCeti.vandermondeProd 2 K`. -/
theorem macdonaldClearedOp_macdonaldPolyFinTwo_eq_eigenvalue {q t : K} {a b : ℕ} (hab : b ≤ a)
    (hden : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      qPochhammer q q r * qPochhammer (q ^ (a - b - r) * t) q r ≠ 0) :
    macdonaldClearedOp q t (macdonaldPolyFinTwo q t a b) =
      C (macdonaldEigenvalue 2 q t (YoungDiagram.ofPartition (twoPartPartition a b hab))) *
        vandermondeProd 2 K * macdonaldPolyFinTwo q t a b := by
  rw [macdonaldClearedOp_macdonaldPolyFinTwo hab hden, macdonaldEigenvalue_two,
    rowLen_ofPartition_twoPartPartition_zero, rowLen_ofPartition_twoPartPartition_one,
    vandermondeProd_two]

/-- Specialization at $t = 1$: for $b \le a$, $P_{(a, b)}(X_0, X_1; q, 1)$ coincides with the
monomial symmetric polynomial $m_{(a, b)}(X_0, X_1)$. -/
theorem macdonaldPolyFinTwo_one_right (q : K) {a b : ℕ} (hab : b ≤ a) :
    macdonaldPolyFinTwo q 1 a b = msymm (Fin 2) K (twoPartPartition a b hab) := by
  rw [msymm_fin_two_twoPartPartition hab]
  rcases eq_or_ne a b with rfl | hab_ne
  · simp
  · rw [ite_eq_right hab_ne, macdonaldPolyFinTwo_def]; congr 1
    set m := a - b - 1
    rw [show a - b = m + 1 by omega, sum_range_succ', sum_range_succ]
    simp only [Nat.sub_zero, pow_zero, mul_one, macdonaldCoeffFinTwo_zero_right, map_one, one_mul,
      Nat.succ_sub_succ_eq_sub, Nat.sub_self, macdonaldCoeffFinTwo_self]
    have hmid : ∑ k ∈ range m, C (macdonaldCoeffFinTwo q 1 (m + 1) (k + 1)) *
        (X 0 : MvPolynomial (Fin 2) K) ^ (m - k) * X 1 ^ (k + 1) = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [macdonaldCoeffFinTwo_of_pos_of_lt q 1 (Nat.succ_pos k)
          (Nat.succ_lt_succ (mem_range.mp hk)), qPochhammer_one_left, zero_mul, zero_div,
          map_zero, zero_mul, zero_mul]
    rw [hmid, zero_add, add_comm]

/-- Specialization at $t = q$: for $b \le a$, when $(q; q)_r (q^{a - b - r + 1}; q)_r \ne 0$ for
all $1 \le r \le a - b - 1$, $P_{(a, b)}(X_0, X_1; q, q)$ coincides with the Schur polynomial
$s_{(a, b)}(X_0, X_1)$. -/
theorem macdonaldPolyFinTwo_self {q : K} {a b : ℕ} (hab : b ≤ a)
    (hq : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      qPochhammer q q r * qPochhammer (q ^ (a - b - r + 1)) q r ≠ 0) :
    macdonaldPolyFinTwo q q a b = schurPoly (Fin 2) K (twoPartPartition a b hab) := by
  rw [macdonaldPolyFinTwo_def, schurPoly_fin_two_twoPartPartition hab]
  congr 1; refine sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ a - b := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hc : macdonaldCoeffFinTwo q q (a - b) r = 1 := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact macdonaldCoeffFinTwo_zero_right q q (a - b)
    rcases eq_or_lt_of_le hr_le with hreq | hr_lt
    · rw [hreq]; exact macdonaldCoeffFinTwo_self q q (a - b)
    · rw [macdonaldCoeffFinTwo_of_pos_of_lt q q (Nat.pos_of_ne_zero hr0) hr_lt, ← pow_succ]
      exact div_self (hq r (Nat.pos_of_ne_zero hr0) (by omega))
  rw [hc, map_one, one_mul]

/-- Hall--Littlewood specialization at $q = 0$: unconditionally for every $t \in K$ and $b \le a$,
$P_{(a, b)}(X_0, X_1; 0, t) = (1 - t) s_{(a, b)}(X_0, X_1) + t m_{(a, b)}(X_0, X_1)$. -/
theorem macdonaldPolyFinTwo_zero_left (t : K) {a b : ℕ} (hab : b ≤ a) :
    macdonaldPolyFinTwo 0 t a b =
      C (1 - t) * schurPoly (Fin 2) K (twoPartPartition a b hab) +
        C t * msymm (Fin 2) K (twoPartPartition a b hab) := by
  rw [schurPoly_fin_two_twoPartPartition hab, msymm_fin_two_twoPartPartition hab]
  rcases eq_or_ne a b with rfl | hab_ne
  · simp only [macdonaldPolyFinTwo_diag, Nat.sub_self, zero_add, range_one, sum_singleton,
      pow_zero, mul_one, ↓reduceIte]
    rw [← add_mul, ← map_add, sub_add_cancel, map_one, one_mul]
  · rw [ite_eq_right hab_ne, macdonaldPolyFinTwo_def]
    set m := a - b - 1; rw [show a - b = m + 1 by omega]
    have hcoeff : ∀ k ∈ range m, macdonaldCoeffFinTwo 0 t (m + 1) (k + 1) = 1 - t := fun k hk ↦ by
      have hk_lt : k + 1 < m + 1 := Nat.succ_lt_succ (mem_range.mp hk)
      rw [macdonaldCoeffFinTwo_of_pos_of_lt 0 t (Nat.succ_pos k) hk_lt,
        qPochhammer_base_zero _ (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _),
        zero_pow (by omega), zero_mul, qPochhammer_zero_left, mul_one, mul_one, div_one]
    rw [sum_range_succ' _ (m + 1), sum_range_succ _ m,
      sum_range_succ' (fun r ↦ (X 0 : MvPolynomial (Fin 2) K) ^ (m + 1 - r) * X 1 ^ r) (m + 1),
      sum_range_succ _ m]
    have hmid : ∑ k ∈ range m, C (macdonaldCoeffFinTwo 0 t (m + 1) (k + 1)) *
        (X 0 : MvPolynomial (Fin 2) K) ^ (m + 1 - (k + 1)) * X 1 ^ (k + 1) =
        C (1 - t) * ∑ k ∈ range m, X 0 ^ (m + 1 - (k + 1)) * X 1 ^ (k + 1) := by
      rw [mul_sum]; exact sum_congr rfl fun k hk ↦ by rw [hcoeff k hk, mul_assoc]
    rw [hmid]
    simp only [Nat.sub_zero, pow_zero, mul_one, macdonaldCoeffFinTwo_zero_right, map_one, one_mul,
      Nat.succ_sub_succ_eq_sub, Nat.sub_self, macdonaldCoeffFinTwo_self, map_sub]; ring

/-- $q$-Whittaker specialization at $t = 0$: the coefficients of $P_{(a, b)}(X_0, X_1; q, 0)$
collapse to the Gaussian $q$-binomial ratios $(q^{a - b - r + 1}; q)_r / (q; q)_r$. -/
theorem macdonaldPolyFinTwo_zero_right (q : K) (a b : ℕ) :
    macdonaldPolyFinTwo q 0 a b =
      (X 0 * X 1) ^ b *
        ∑ r ∈ range (a - b + 1),
          C (if r = 0 ∨ a - b ≤ r then 1
              else qPochhammer (q ^ (a - b - r + 1)) q r / qPochhammer q q r) *
            X 0 ^ (a - b - r) * X 1 ^ r := by
  rw [macdonaldPolyFinTwo_def]; congr 1; refine sum_congr rfl fun r _ ↦ ?_
  rw [macdonaldCoeffFinTwo_def]; split_ifs with h
  · rfl
  · rw [qPochhammer_zero_left, one_mul, mul_zero, qPochhammer_zero_left, mul_one]

end MacdonaldPolyFinTwo

/-! ### Cauchy q-binomial series, q-Vandermonde convolution, and principal evaluation -/

section QBinomialAndPrincipalEval

private theorem constantCoeff_rescale {R : Type*} [CommSemiring R] (a : R) (F : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale a F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff]

variable {K : Type*} [Field K]

private theorem qPochhammer_self_ne_zero {q : K} (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0) (m : ℕ) :
    qPochhammer q q m ≠ 0 := by
  induction m with
  | zero => simp
  | succ k ih => rw [qPochhammer_succ, ← pow_succ']; exact mul_ne_zero ih (hq _ (Nat.succ_pos k))

/-- The formal Cauchy $q$-binomial power series
$F_t(z) = \sum_{m=0}^\infty \frac{(t; q)_m}{(q; q)_m} z^m \in K[[z]]$ over a field `K`. -/
noncomputable def qBinomialSeries (q t : K) : PowerSeries K :=
  PowerSeries.mk fun m ↦ qPochhammer t q m / qPochhammer q q m

/-- Defining formal power series constructor of `qBinomialSeries q t`. -/
theorem qBinomialSeries_def (q t : K) :
    qBinomialSeries q t = PowerSeries.mk fun m ↦ qPochhammer t q m / qPochhammer q q m := rfl

/-- Coefficient of $z^m$ in `qBinomialSeries q t`. -/
@[simp, grind =]
theorem coeff_qBinomialSeries (q t : K) (m : ℕ) :
    PowerSeries.coeff m (qBinomialSeries q t) = qPochhammer t q m / qPochhammer q q m := by
  simp [qBinomialSeries_def]

/-- Constant term $F_t(0) = 1$ of `qBinomialSeries q t`. -/
@[simp, grind =]
theorem constantCoeff_qBinomialSeries (q t : K) :
    PowerSeries.constantCoeff (qBinomialSeries q t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_qBinomialSeries, qPochhammer_zero,
    qPochhammer_zero, div_one]

/-- First-order $q$-difference characterization of `qBinomialSeries q t`: when $1 - q^m \ne 0$ for
all $m \ge 1$, $F_t(z)$ is the unique formal power series $F(z) \in K[[z]]$ satisfying
$F(0) = 1$ and $(1 - z) F(z) = (1 - t z) F(q z)$. -/
theorem qBinomialSeries_iff_qdiff {q : K} (t : K)
    (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0) (F : PowerSeries K) :
    PowerSeries.constantCoeff F = 1 ∧
        (1 - PowerSeries.X) * F =
          (1 - PowerSeries.C t * PowerSeries.X) * PowerSeries.rescale q F ↔
      F = qBinomialSeries q t := by
  have hrec_coeff : ∀ m : ℕ, qPochhammer t q (m + 1) / qPochhammer q q (m + 1) =
      ((1 - t * q ^ m) / (1 - q ^ (m + 1))) * (qPochhammer t q m / qPochhammer q q m) := fun m ↦ by
    rw [qPochhammer_succ, qPochhammer_succ, ← pow_succ', div_mul_div_comm]; ring
  refine ⟨fun ⟨h0, hF⟩ ↦ ?_, ?_⟩
  · ext m; rw [coeff_qBinomialSeries]; induction m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, h0, qPochhammer_zero, qPochhammer_zero, div_one]
    | succ m ih =>
      have hm := congrArg (PowerSeries.coeff (m + 1)) hF
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_rescale, mul_assoc, PowerSeries.coeff_C_mul] at hm
      rw [hrec_coeff m, ← ih, div_mul_eq_mul_div, eq_div_iff_mul_eq (hq (m + 1) (Nat.succ_pos m))]
      linear_combination hm
  · rintro rfl; refine ⟨constantCoeff_qBinomialSeries q t, ?_⟩
    ext m; rcases m with _ | m
    · simp
    · simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_rescale, mul_assoc, PowerSeries.coeff_C_mul, coeff_qBinomialSeries]
      rw [hrec_coeff m]
      linear_combination (qPochhammer t q m / qPochhammer q q m) *
        mul_div_cancel₀ (1 - t * q ^ m) (hq (m + 1) (Nat.succ_pos m))

/-- Formal product identity $F_t(z) F_t(t z) = F_{t^2}(z)$ in $K[[z]]$ when $1 - q^m \ne 0$ for
all $m \ge 1$. -/
theorem qBinomialSeries_mul_rescale {q : K} (t : K)
    (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0) :
    qBinomialSeries q t * PowerSeries.rescale t (qBinomialSeries q t) =
      qBinomialSeries q (t ^ 2) := by
  set F := qBinomialSeries q t
  refine (qBinomialSeries_iff_qdiff (t ^ 2) hq (F * PowerSeries.rescale t F)).mp ⟨?_, ?_⟩
  · rw [map_mul, constantCoeff_rescale, constantCoeff_qBinomialSeries, mul_one]
  · have hF := ((qBinomialSeries_iff_qdiff t hq F).mpr rfl).2
    have hX : ∀ c : K, PowerSeries.rescale c (PowerSeries.X : PowerSeries K) =
        PowerSeries.C c * PowerSeries.X := by
      intro c; ext n; rcases n with _ | n <;> simp
    have hFt := congrArg (PowerSeries.rescale t) hF
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_C, hX,
      PowerSeries.rescale_rescale, mul_comm q t] at hFt
    have hFt' : (1 - PowerSeries.C t * PowerSeries.X) * PowerSeries.rescale t F =
        (1 - PowerSeries.C (t ^ 2) * PowerSeries.X) *
          PowerSeries.rescale q (PowerSeries.rescale t F) := by
      rw [sq, map_mul, mul_assoc (PowerSeries.C t) (PowerSeries.C t) PowerSeries.X,
        PowerSeries.rescale_rescale]
      exact hFt
    calc (1 - PowerSeries.X) * (F * PowerSeries.rescale t F)
        = ((1 - PowerSeries.X) * F) * PowerSeries.rescale t F := (mul_assoc _ _ _).symm
      _ = ((1 - PowerSeries.C t * PowerSeries.X) * PowerSeries.rescale q F) *
            PowerSeries.rescale t F := by rw [hF]
      _ = PowerSeries.rescale q F *
            ((1 - PowerSeries.C t * PowerSeries.X) * PowerSeries.rescale t F) := by ring
      _ = PowerSeries.rescale q F *
            ((1 - PowerSeries.C (t ^ 2) * PowerSeries.X) *
              PowerSeries.rescale q (PowerSeries.rescale t F)) := by rw [hFt']
      _ = (1 - PowerSeries.C (t ^ 2) * PowerSeries.X) *
            (PowerSeries.rescale q F * PowerSeries.rescale q (PowerSeries.rescale t F)) := by ring
      _ = (1 - PowerSeries.C (t ^ 2) * PowerSeries.X) *
            PowerSeries.rescale q (F * PowerSeries.rescale t F) := by rw [map_mul]

/-- The $q$-Chu--Vandermonde convolution identity
$\sum_{r=0}^d \frac{(t; q)_{d-r}}{(q; q)_{d-r}} \frac{(t; q)_r}{(q; q)_r} t^r =
\frac{(t^2; q)_d}{(q; q)_d}$ when $1 - q^m \ne 0$ for all $m \ge 1$. -/
theorem sum_qBinomial_convolution {q : K} (t : K)
    (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0) (d : ℕ) :
    ∑ r ∈ range (d + 1),
        (qPochhammer t q (d - r) / qPochhammer q q (d - r)) *
          (qPochhammer t q r / qPochhammer q q r) * t ^ r =
      qPochhammer (t ^ 2) q d / qPochhammer q q d := by
  have h := congrArg (PowerSeries.coeff d) (qBinomialSeries_mul_rescale t hq)
  rw [mul_comm (qBinomialSeries q t), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_qBinomialSeries] at h
  rw [← h]; refine sum_congr rfl fun r _ ↦ ?_
  rw [PowerSeries.coeff_rescale, coeff_qBinomialSeries, coeff_qBinomialSeries]; ring

/-- Denominator-cleared two-variable Macdonald principal evaluation formula: when $1 - q^m \ne 0$
($m \ge 1$) and $(q^{a - b - r} t; q)_r \ne 0$ ($1 \le r \le a - b - 1$),
$(t; q)_{a - b} P_{(a, b)}(1, t; q, t) = t^b (t^2; q)_{a - b}$. -/
theorem qPochhammer_mul_eval_principal_macdonaldPolyFinTwo {q t : K}
    {a b : ℕ} (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0)
    (ht : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 → qPochhammer (q ^ (a - b - r) * t) q r ≠ 0) :
    qPochhammer t q (a - b) * MvPolynomial.eval ![1, t] (macdonaldPolyFinTwo q t a b) =
      t ^ b * qPochhammer (t ^ 2) q (a - b) := by
  set d := a - b
  have hterm : ∀ r ∈ range (d + 1),
      qPochhammer t q d * macdonaldCoeffFinTwo q t d r =
        qPochhammer q q d *
          ((qPochhammer t q (d - r) / qPochhammer q q (d - r)) *
            (qPochhammer t q r / qPochhammer q q r)) := by
    intro r hr
    have hr_le : r ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [Nat.sub_zero, macdonaldCoeffFinTwo_zero_right, mul_one, qPochhammer_zero, div_one]
      exact (mul_div_cancel₀ _ (qPochhammer_self_ne_zero hq d)).symm
    rcases eq_or_lt_of_le hr_le with hreq | hr_lt
    · rw [hreq]; simp only [Nat.sub_self, macdonaldCoeffFinTwo_self, mul_one, qPochhammer_zero,
        div_one, one_mul]; exact (mul_div_cancel₀ _ (qPochhammer_self_ne_zero hq d)).symm
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [macdonaldCoeffFinTwo_of_pos_of_lt q t hr_pos hr_lt]
      have ht_split : qPochhammer t q d =
          qPochhammer t q (d - r) * qPochhammer (q ^ (d - r) * t) q r := by
        conv_lhs => rw [← Nat.sub_add_cancel hr_le]; rw [qPochhammer_add, mul_comm t]
      have hq_split : qPochhammer q q d =
          qPochhammer q q (d - r) * qPochhammer (q ^ (d - r + 1)) q r := by
        conv_lhs => rw [← Nat.sub_add_cancel hr_le]; rw [qPochhammer_add, ← pow_succ']
      rw [ht_split, hq_split]
      field_simp [qPochhammer_self_ne_zero hq r, qPochhammer_self_ne_zero hq (d - r),
        ht r hr_pos (by omega)]
  have heval : MvPolynomial.eval ![1, t] (macdonaldPolyFinTwo q t a b) =
      t ^ b * ∑ r ∈ range (d + 1), macdonaldCoeffFinTwo q t d r * t ^ r := by
    rw [macdonaldPolyFinTwo_def, show a - b = d from rfl]; simp [map_sum]
  rw [heval, ← mul_assoc, mul_comm (qPochhammer t q d) (t ^ b), mul_assoc, mul_sum]
  have hsum : ∑ r ∈ range (d + 1), qPochhammer t q d * (macdonaldCoeffFinTwo q t d r * t ^ r) =
      qPochhammer q q d * ∑ r ∈ range (d + 1),
        (qPochhammer t q (d - r) / qPochhammer q q (d - r)) *
          (qPochhammer t q r / qPochhammer q q r) * t ^ r := by
    rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
    rw [← mul_assoc (qPochhammer t q d), hterm r hr]; ring
  rw [hsum, sum_qBinomial_convolution t hq d, mul_div_cancel₀ _ (qPochhammer_self_ne_zero hq d)]

/-- Macdonald's two-variable principal evaluation formula: when $1 - q^m \ne 0$ ($m \ge 1$),
$(q^{a - b - r} t; q)_r \ne 0$ ($1 \le r \le a - b - 1$), and $(t; q)_{a - b} \ne 0$,
$P_{(a, b)}(1, t; q, t) = t^b \frac{(t^2; q)_{a - b}}{(t; q)_{a - b}}$. -/
theorem eval_principal_macdonaldPolyFinTwo {q t : K} {a b : ℕ}
    (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0)
    (ht : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 → qPochhammer (q ^ (a - b - r) * t) q r ≠ 0)
    (htd : qPochhammer t q (a - b) ≠ 0) :
    MvPolynomial.eval ![1, t] (macdonaldPolyFinTwo q t a b) =
      t ^ b * (qPochhammer (t ^ 2) q (a - b) / qPochhammer t q (a - b)) := by
  rw [← mul_div_assoc, eq_div_iff htd, mul_comm]
  exact qPochhammer_mul_eval_principal_macdonaldPolyFinTwo hq ht

end QBinomialAndPrincipalEval

/-! ### Domain-authentic non-vacuity and non-tautology witnesses over `ℚ` -/

section Witnesses

private theorem q_half_pow_ne_one_rat : ∀ m : ℕ, 1 ≤ m → 1 - (1 / 2 : ℚ) ^ m ≠ 0 := fun m hm ↦ by
  linarith [pow_lt_one₀ (a := (1 / 2 : ℚ)) (n := m) (by norm_num) (by norm_num) (by omega)]

private theorem den_two_zero_rat : ∀ r : ℕ, 1 ≤ r → r ≤ (2 : ℕ) - 0 - 1 →
    qPochhammer (1 / 2 : ℚ) (1 / 2) r *
      qPochhammer ((1 / 2 : ℚ) ^ (2 - 0 - r) * (1 / 3)) (1 / 2) r ≠ 0 := fun r _ _ ↦ by
  obtain rfl : r = 1 := by omega
  rw [qPochhammer_one, qPochhammer_one]; norm_num

/-- Non-vacuity witness on `ℚ` at shape $(a, b) = (2, 0)$ and $(q, t) = (1/2, 1/3)$:
`macdonaldPolyFinTwo (1 / 2) (1 / 3) 2 0` satisfies the exact eigenfunction equation with
eigenvalue $13/12$ and nonzero operator output. -/
theorem macdonaldClearedOp_macdonaldPolyFinTwo_two_zero_rat :
    macdonaldClearedOp (1 / 2 : ℚ) (1 / 3) (macdonaldPolyFinTwo (1 / 2) (1 / 3) 2 0) =
        C (13 / 12 : ℚ) * (X 0 - X 1) * macdonaldPolyFinTwo (1 / 2) (1 / 3) 2 0 ∧
      macdonaldClearedOp (1 / 2 : ℚ) (1 / 3) (macdonaldPolyFinTwo (1 / 2) (1 / 3) 2 0) ≠ 0 := by
  have heig := macdonaldClearedOp_macdonaldPolyFinTwo (K := ℚ) (q := 1 / 2) (t := 1 / 3)
    (a := 2) (b := 0) (Nat.zero_le 2) den_two_zero_rat
  rw [show ((1 / 2 : ℚ) ^ 2 * (1 / 3) + (1 / 2) ^ 0) = 13 / 12 by norm_num] at heig
  refine ⟨heig, fun hz ↦ ?_⟩
  have hev := congrArg (MvPolynomial.eval ![1, 0]) (hz.symm.trans heig)
  simp [macdonaldPolyFinTwo_def, sum_range_succ, macdonaldCoeffFinTwo_def, qPochhammer_one] at hev
  norm_num at hev

/-- Non-vacuity witness on `ℚ` for `eval_principal_macdonaldPolyFinTwo` at shape $(a, b) = (2, 0)$
and $(q, t) = (1/2, 1/3)$, evaluating explicitly to $\frac{68}{45} \ne 0$. -/
theorem eval_principal_macdonaldPolyFinTwo_two_zero_rat :
    MvPolynomial.eval ![1, (1 / 3 : ℚ)] (macdonaldPolyFinTwo (1 / 2) (1 / 3) 2 0) = 68 / 45 := by
  have ht : ∀ r : ℕ, 1 ≤ r → r ≤ (2 : ℕ) - 0 - 1 →
      qPochhammer ((1 / 2 : ℚ) ^ (2 - 0 - r) * (1 / 3)) (1 / 2) r ≠ 0 :=
    fun r hr1 hr2 ↦ right_ne_zero_of_mul (den_two_zero_rat r hr1 hr2)
  have htd : qPochhammer (1 / 3 : ℚ) (1 / 2) (2 - 0) ≠ 0 := by
    rw [show (2 : ℕ) - 0 = 1 + 1 from rfl, qPochhammer_succ, qPochhammer_one]; norm_num
  rw [eval_principal_macdonaldPolyFinTwo q_half_pow_ne_one_rat ht htd,
    show (2 : ℕ) - 0 = 1 + 1 from rfl, pow_zero, one_mul, qPochhammer_succ ((1 / 3 : ℚ) ^ 2),
    qPochhammer_succ (1 / 3 : ℚ), qPochhammer_one, qPochhammer_one]; norm_num

/-- Non-tautology witness on `ℚ` at $(a, b) = (2, 0)$: away from the Schur diagonal $t = q$,
`macdonaldPolyFinTwo (1 / 2) (1 / 3) 2 0` genuinely differs from the Schur polynomial
`schurPoly (Fin 2) ℚ (twoPartPartition 2 0 _)`. -/
theorem macdonaldPolyFinTwo_two_zero_ne_schurPoly_rat :
    macdonaldPolyFinTwo (1 / 2 : ℚ) (1 / 3) 2 0 ≠
      schurPoly (Fin 2) ℚ (twoPartPartition 2 0 (Nat.zero_le 2)) := by
  intro heq
  have hev := congrArg (MvPolynomial.eval ![1, (1 / 3 : ℚ)]) heq
  rw [eval_principal_macdonaldPolyFinTwo_two_zero_rat,
    schurPoly_fin_two_twoPartPartition (Nat.zero_le 2)] at hev
  simp [sum_range_succ] at hev; norm_num at hev

end Witnesses

end TauCeti
