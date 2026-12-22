module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.GroupTheory.Perm.Bruhat
public import PaperLib.GroupTheory.Perm.BruhatTableau

import Mathlib.Tactic.FinCases

/-!
# Drake–Gerrish–Skandera Bruhat Pairing Characterization of Totally Nonnegative Monomial Differences

This module proves the **Drake–Gerrish–Skandera theorem** characterizing strong Bruhat order on
`Equiv.Perm (Fin n)` in terms of totally nonnegative matrices: for permutations
$u, v \in \mathfrak{S}_n$,
$$
  u \le v \quad\Longleftrightarrow\quad
  \prod_{i=0}^{n-1} A_{i, v(i)} \le \prod_{i=0}^{n-1} A_{i, u(i)}
  \text{ for every totally nonnegative } n \times n \text{ matrix } A.
$$
The forward implication holds for every matrix that is totally nonnegative of order $2$ over any
ordered commutative ring; the converse uses explicit rank-two step matrices
$M_{a,b}(i, j) = 2$ (for $i \le a, j \le b$) and $1$ (otherwise) together with the
Ehresmann–Björner–Brenti tableau criterion.

## Main declarations

* `Matrix.IsTotallyNonnegOfOrder.prod_perm_le_of_bruhatStep`,
  `Matrix.IsTotallyNonnegOfOrder.prod_perm_le_of_bruhatLE`,
  `Matrix.IsTotallyNonneg.prod_perm_le_of_bruhatLE`: monomial monotonicity along strong Bruhat
  order for `TN_2` and totally nonnegative matrices.
* `Matrix.rankStepMatrix`, `Matrix.rankStepMatrix_isTotallyNonneg`,
  `Matrix.prod_rankStepMatrix_eq_two_pow`: rank-two step matrices witnessing the converse.
* `Matrix.bruhatLE_iff_forall_isTotallyNonneg_prod_le`,
  `Matrix.bruhatLE_iff_forall_isTotallyNonnegOfOrder_two_prod_le`: the Drake–Gerrish–Skandera
  equivalence.
* `Matrix.rankStepMatrix_separates_incomparable_finThree`: concrete `Fin 3` separation witness for
  the incomparable adjacent transpositions `(0 1)` and `(1 2)`.

## Formalization Notes

None.

## References

* Sihong Pan, Mark Skandera, Jiayuan Wang, *From Unit Interval Orders to Totally Nonnegative
  Matrices: Permanental Inequalities and Bruhat-Increasing Bijections*, arXiv:2610.04809 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators
open TauCeti

namespace Matrix

section ForwardBruhat

variable {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

private lemma prod_univ_erase_pair {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (f : α → M) {a b : α} (hab : a ≠ b) :
    ∏ i : α, f i = (f a * f b) * ∏ i ∈ (Finset.univ.erase a).erase b, f i := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) f hb, mul_assoc]

/-- Along a single strong Bruhat step `u → v` in `Equiv.Perm (Fin n)`, any `TN_2` matrix `A`
satisfies `∏ i, A i (v i) ≤ ∏ i, A i (u i)`. -/
theorem IsTotallyNonnegOfOrder.prod_perm_le_of_bruhatStep {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonnegOfOrder 2) {u v : Equiv.Perm (Fin n)}
    (hstep : (permCoxeterSystem n).BruhatStep u v) :
    ∏ i : Fin n, A i (v i) ≤ ∏ i : Fin n, A i (u i) := by
  obtain ⟨a, b, hab, huab, rfl⟩ := Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mp hstep
  rw [prod_univ_erase_pair (fun i ↦ A i ((u * Equiv.swap a b) i)) hab.ne,
    prod_univ_erase_pair (fun i ↦ A i (u i)) hab.ne]
  have hrest :
      ∏ i ∈ (Finset.univ.erase a).erase b, A i ((u * Equiv.swap a b) i) =
        ∏ i ∈ (Finset.univ.erase a).erase b, A i (u i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
  have hprod_nn : 0 ≤ ∏ i ∈ (Finset.univ.erase a).erase b, A i (u i) :=
    Finset.prod_nonneg fun i _ ↦ hA.entry_nonneg (by decide) i (u i)
  have hminor : A a (u b) * A b (u a) ≤ A a (u a) * A b (u b) :=
    hA.pairMinor_nonneg le_rfl hab huab
  have hpair :
      A a ((u * Equiv.swap a b) a) * A b ((u * Equiv.swap a b) b) ≤ A a (u a) * A b (u b) := by
    simpa [Equiv.Perm.mul_apply] using hminor
  rw [hrest]
  exact mul_le_mul_of_nonneg_right hpair hprod_nn

/-- Monomial inequality along strong Bruhat order for `TN_2` matrices: if `u ≤ v` in
`TauCeti.permCoxeterSystem n` and `A` is totally nonnegative of order `2`, then
`∏ i, A i (v i) ≤ ∏ i, A i (u i)`. -/
theorem IsTotallyNonnegOfOrder.prod_perm_le_of_bruhatLE {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonnegOfOrder 2) {u v : Equiv.Perm (Fin n)}
    (huv : (permCoxeterSystem n).BruhatLE u v) :
    ∏ i : Fin n, A i (v i) ≤ ∏ i : Fin n, A i (u i) := by
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at huv
  induction huv with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (hA.prod_perm_le_of_bruhatStep hstep).trans ih

/-- Monomial inequality along strong Bruhat order for totally nonnegative matrices: if `u ≤ v` in
`TauCeti.permCoxeterSystem n` and `A` is totally nonnegative, then
`∏ i, A i (v i) ≤ ∏ i, A i (u i)`. -/
theorem IsTotallyNonneg.prod_perm_le_of_bruhatLE {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) {u v : Equiv.Perm (Fin n)}
    (huv : (permCoxeterSystem n).BruhatLE u v) :
    ∏ i : Fin n, A i (v i) ≤ ∏ i : Fin n, A i (u i) :=
  ((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA |>.ofOrder 2).prod_perm_le_of_bruhatLE huv

end ForwardBruhat

section RankStepMatrix

variable {R : Type*} [CommRing R]

/-- Rank-two step matrix `rankStepMatrix n a b` with entry `2` on `{i ≤ a} × {j ≤ b}` and `1`
elsewhere. Every `rankStepMatrix` is totally nonnegative and separates permutations failing the
lower-rank Bruhat inequality at `(a, b)`. -/
def rankStepMatrix (n : ℕ) (a b : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≤ a ∧ j ≤ b then 2 else 1

theorem rankStepMatrix_def (n : ℕ) (a b : Fin n) :
    rankStepMatrix (R := R) n a b = Matrix.of fun i j ↦ if i ≤ a ∧ j ≤ b then 2 else 1 := rfl

@[simp, grind =]
theorem rankStepMatrix_apply (n : ℕ) (a b i j : Fin n) :
    rankStepMatrix (R := R) n a b i j = if i ≤ a ∧ j ≤ b then 2 else 1 := rfl

/-- Every `rankStepMatrix n a b` is totally nonnegative. -/
theorem rankStepMatrix_isTotallyNonneg [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) (a b : Fin n) :
    (rankStepMatrix (R := R) n a b).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  match k with
  | 0 => simp
  | 1 =>
    rw [det_fin_one]
    dsimp [rankStepMatrix]
    split_ifs <;> norm_num
  | 2 =>
    rw [det_fin_two]
    dsimp [rankStepMatrix]
    have hr01 : rows 0 < rows 1 := hrows (by decide)
    have hc01 : cols 0 < cols 1 := hcols (by decide)
    by_cases hr0 : rows 0 ≤ a <;> by_cases hr1 : rows 1 ≤ a <;>
      by_cases hc0 : cols 0 ≤ b <;> by_cases hc1 : cols 1 ≤ b
    all_goals
      try exact absurd (hr01.le.trans hr1) hr0
      try exact absurd (hc01.le.trans hc1) hc0
    all_goals simp [hr0, hr1, hc0, hc1]
  | k + 3 =>
    have h01 : (0 : Fin (k + 3)) < 1 :=
      Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_one]; omega)
    have h12 : (1 : Fin (k + 3)) < 2 :=
      Fin.lt_def.mpr (by rw [Fin.val_one, Fin.val_two]; omega)
    have hrow_eq : ∃ u v : Fin (k + 3), u ≠ v ∧
        (rankStepMatrix (R := R) n a b).submatrix rows cols u =
          (rankStepMatrix (R := R) n a b).submatrix rows cols v := by
      by_cases hr1 : rows 1 ≤ a
      · have hr0 : rows 0 ≤ a := (hrows h01).le.trans hr1
        refine ⟨0, 1, h01.ne, funext fun j ↦ ?_⟩
        simp [hr0, hr1]
      · have hr2 : ¬ rows 2 ≤ a := fun h ↦ hr1 ((hrows h12).le.trans h)
        refine ⟨1, 2, h12.ne, funext fun j ↦ ?_⟩
        simp [hr1, hr2]
    obtain ⟨u, v, huv, hrow⟩ := hrow_eq
    rw [Matrix.det_zero_of_row_eq huv hrow]

/-- The permutation monomial `∏ i, rankStepMatrix n a b i (w i)` evaluates to
`2 ^ #{i ≤ a | w i ≤ b}`. -/
theorem prod_rankStepMatrix_eq_two_pow (n : ℕ) (a b : Fin n) (w : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, rankStepMatrix (R := R) n a b i (w i) =
      (2 : R) ^ ((Finset.Iic a).filter fun i ↦ w i ≤ b).card := by
  have hprod :
      ∏ i : Fin n, rankStepMatrix (R := R) n a b i (w i) =
        ∏ i ∈ (Finset.Iic a).filter fun i ↦ w i ≤ b, (2 : R) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ i ≤ a ∧ w i ≤ b)]
    have h1 :
        Finset.univ.filter (fun i : Fin n ↦ i ≤ a ∧ w i ≤ b) =
          (Finset.Iic a).filter (fun i : Fin n ↦ w i ≤ b) := by
      ext i; simp [Finset.mem_Iic]
    have h2 :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i ≤ a ∧ w i ≤ b)),
            rankStepMatrix (R := R) n a b i (w i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]
    have h3 :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ a ∧ w i ≤ b),
            rankStepMatrix (R := R) n a b i (w i) =
          ∏ _i ∈ (Finset.Iic a).filter (fun i : Fin n ↦ w i ≤ b), (2 : R) := by
      rw [h1]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Iic] at hi
      simp [hi.1, hi.2]
    rw [h3, h2, mul_one]
  rw [hprod, Finset.prod_const]

end RankStepMatrix

section Equivalence

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Drake–Gerrish–Skandera Bruhat pairing theorem**: permutations `u, v : Equiv.Perm (Fin n)`
satisfy `u ≤ v` in strong Bruhat order if and only if
`∏ i, A i (v i) ≤ ∏ i, A i (u i)` for every totally nonnegative matrix `A`. -/
theorem bruhatLE_iff_forall_isTotallyNonneg_prod_le (u v : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ A : Matrix (Fin n) (Fin n) R, A.IsTotallyNonneg →
        ∏ i : Fin n, A i (v i) ≤ ∏ i : Fin n, A i (u i) := by
  constructor
  · intro huv A hA
    exact hA.prod_perm_le_of_bruhatLE huv
  · intro hA
    rw [Equiv.Perm.bruhatLE_iff_forall_card_Iic_filter_le]
    intro a b
    have hstep := hA (rankStepMatrix n a b) (rankStepMatrix_isTotallyNonneg n a b)
    rw [prod_rankStepMatrix_eq_two_pow, prod_rankStepMatrix_eq_two_pow] at hstep
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : R) < 2)).mp hstep

/-- **Drake–Gerrish–Skandera Bruhat pairing theorem (order-`2` form)**: permutations
`u, v : Equiv.Perm (Fin n)` satisfy `u ≤ v` in strong Bruhat order if and only if
`∏ i, A i (v i) ≤ ∏ i, A i (u i)` for every `TN_2` matrix `A`. -/
theorem bruhatLE_iff_forall_isTotallyNonnegOfOrder_two_prod_le (u v : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ A : Matrix (Fin n) (Fin n) R, A.IsTotallyNonnegOfOrder 2 →
        ∏ i : Fin n, A i (v i) ≤ ∏ i : Fin n, A i (u i) := by
  constructor
  · intro huv A hA
    exact hA.prod_perm_le_of_bruhatLE huv
  · intro hA
    exact (bruhatLE_iff_forall_isTotallyNonneg_prod_le (R := R) u v).mpr fun A hATNN ↦
      hA A ((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hATNN |>.ofOrder 2)

/-- Concrete `Fin 3` witness: the incomparable adjacent transpositions `s₀ = (0 1)` and
`s₁ = (1 2)` are separated in opposite directions by `rankStepMatrix 3 0 0` and
`rankStepMatrix 3 1 1`. -/
theorem rankStepMatrix_separates_incomparable_finThree :
    let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    ¬ (permCoxeterSystem 3).BruhatLE s₀ s₁ ∧
      ¬ (permCoxeterSystem 3).BruhatLE s₁ s₀ ∧
      ∏ i : Fin 3, rankStepMatrix (R := ℝ) 3 0 0 i (s₀ i) <
        ∏ i : Fin 3, rankStepMatrix (R := ℝ) 3 0 0 i (s₁ i) ∧
      ∏ i : Fin 3, rankStepMatrix (R := ℝ) 3 1 1 i (s₁ i) <
        ∏ i : Fin 3, rankStepMatrix (R := ℝ) 3 1 1 i (s₀ i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [prod_rankStepMatrix_eq_two_pow, prod_rankStepMatrix_eq_two_pow]
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by decide)
  · rw [prod_rankStepMatrix_eq_two_pow, prod_rankStepMatrix_eq_two_pow]
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by decide)

end Equivalence

end Matrix
