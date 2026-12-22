module

public import PaperLib.Combinatorics.AssociationScheme.SymmetricBorderRank
public import PaperLib.Combinatorics.AssociationScheme.TranslationFourier
public import Mathlib.Algebra.Field.ZMod

import PaperLib.NumberTheory.GaussSum.QuadraticForm
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Egawa's Association Scheme of Symmetric Matrices and Delsarte--Goethals Singleton Bounds

This module formalizes Y. Egawa's association scheme of symmetric matrices (quadratic forms) over
finite fields of odd characteristic (*J. Combin. Theory Ser. A* **38** (1985), 1--14, Theorems 1
and 2) together with the Delsarte--Goethals Singleton bound and paired rank-enumerator formulas at
equality (*J. Combin. Theory Ser. A* **19** (1975), 26--50), stated on
`Matrix.symmSubmodule (Fin m) F`:

1. **Scheme parameter and eigenmatrix recursions**: `AssociationScheme.symSchemeC` ($c_m(q) = q^m$
   for odd $m$, $q^{m+1}$ for even $m$), satisfying $c_m(q)^{\lfloor (m+1)/2 \rfloor} =
   q^{m(m+1)/2}$ for $m \ge 1$, plus scaling, dimension-step, and reciprocity identities for
   `AssociationScheme.delsarteMatrixP`.
2. **Full-rank constancy and exact character-sum evaluation**:
   `AssociationScheme.symRankCharSum_eq_one_of_rank_eq_odd`,
   `AssociationScheme.symRankCharSum_eq_one_of_rank_eq_two_mul`, and
   `AssociationScheme.symRankCharSum_eq_delsarteMatrixP`.
3. **Egawa's association scheme, formal self-duality, and Singleton equality**:
   `AssociationScheme.symMatrixSchemeAdj`, `AssociationScheme.symMatrixSchemeIdempotent`,
   `AssociationScheme.isSymmAssociationScheme_symMatrixScheme`,
   `AssociationScheme.isPrimitiveIdempotentBasis_symMatrixScheme`,
   `AssociationScheme.isFormallySelfDual_symMatrixScheme`,
   `AssociationScheme.firstEigenmatrix_symMatrixScheme`,
   `AssociationScheme.secondEigenmatrix_symMatrixScheme`,
   `AssociationScheme.valency_symMatrixScheme_eq_delsarteMatrixP`,
   `AssociationScheme.card_symRankClass_eq_delsarteMatrixP`,
   `AssociationScheme.ncard_le_of_symRankDist_ge`,
   `AssociationScheme.innerDist_eq_of_symRankDist_ge_eq`, and paired rank enumerators for
   subtraction-closed codes and $F$-subspaces.
4. **Concrete witness and characteristic-$2$ sharpness**:
   `AssociationScheme.symMatrixScheme_zmod_three_witness` on
   $\mathrm{Sym}_3(\mathbb{Z}/3\mathbb{Z})$ and
   `AssociationScheme.exists_ne_zero_symTraceBichar_eq_one_zmod_two` on
   $\mathrm{Sym}_2(\mathbb{Z}/2\mathbb{Z})$.

All declarations are proved under standard Lean axioms.

## Main declarations

* `AssociationScheme.symSchemeC`, `AssociationScheme.symSchemeC_pos`,
  `AssociationScheme.symSchemeC_pow_half`.
* `AssociationScheme.symRankCharSum_eq_one_of_rank_eq_odd`,
  `AssociationScheme.symRankCharSum_eq_one_of_rank_eq_two_mul`,
  `AssociationScheme.symRankCharSum_eq_delsarteMatrixP`.
* `AssociationScheme.symMatrixSchemeAdj`, `AssociationScheme.symMatrixSchemeIdempotent`,
  `AssociationScheme.isSymmAssociationScheme_symMatrixScheme`,
  `AssociationScheme.isPrimitiveIdempotentBasis_symMatrixScheme`,
  `AssociationScheme.isFormallySelfDual_symMatrixScheme`,
  `AssociationScheme.firstEigenmatrix_symMatrixScheme`,
  `AssociationScheme.secondEigenmatrix_symMatrixScheme`,
  `AssociationScheme.valency_symMatrixScheme_eq_delsarteMatrixP`,
  `AssociationScheme.card_symRankClass_eq_delsarteMatrixP`.
* `AssociationScheme.ncard_le_of_symRankDist_ge`,
  `AssociationScheme.innerDist_eq_of_symRankDist_ge_eq`,
  `AssociationScheme.ncard_rank_mem_of_symRankDist_ge_eq`,
  `AssociationScheme.card_filter_rank_mem_of_symRankDist_ge_eq`,
  `AssociationScheme.card_filter_rank_mem_submodule_of_symRankDist_ge_eq`,
  `AssociationScheme.symMatrixScheme_zmod_three_witness`,
  `AssociationScheme.exists_ne_zero_symTraceBichar_eq_one_zmod_two`.

## References

* Xiaogang Liu, Yuan Luo, *The weight distributions of some cyclic codes with three or four
  nonzeros over F3*, arXiv:1302.0394 (2013) (source licensed under CC BY 3.0).
-/

public section

open scoped Matrix BigOperators

namespace AssociationScheme

private lemma ite_pos {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma ite_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-! ### 1. Scheme parameter and recursions for Delsarte--Goethals eigenmatrices -/

section SchemeParamAndRecursions

/-- Parameter $c_m(q)$ of Egawa's symmetric-matrix association scheme in dimension $m$:
$c_m(q) = q^m$ if $m$ is odd, and $c_m(q) = q^{m+1}$ if $m$ is even. -/
noncomputable def symSchemeC (q : ℝ) (m : ℕ) : ℝ :=
  @ite ℝ (Odd m) (Classical.propDecidable _) (q ^ m) (q ^ (m + 1))

theorem symSchemeC_def (q : ℝ) (m : ℕ) [Decidable (Odd m)] :
    symSchemeC q m = if Odd m then q ^ m else q ^ (m + 1) := by
  unfold symSchemeC; by_cases h : Odd m <;> simp [h]

theorem symSchemeC_of_odd {q : ℝ} {m : ℕ} (hm : Odd m) : symSchemeC q m = q ^ m := by
  classical rw [symSchemeC_def, ite_pos hm]

theorem symSchemeC_of_even {q : ℝ} {m : ℕ} (hm : Even m) : symSchemeC q m = q ^ (m + 1) := by
  classical rw [symSchemeC_def, ite_neg (Nat.not_odd_iff_even.mpr hm)]

theorem symSchemeC_pos {q : ℝ} (hq : 0 < q) (m : ℕ) : 0 < symSchemeC q m := by
  classical rw [symSchemeC_def]; split_ifs <;> positivity

/-- For $m \ge 1$, $c_m(q)^{\lfloor (m + 1) / 2 \rfloor} = q^{m(m + 1) / 2}$. -/
theorem symSchemeC_pow_half {q : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    (symSchemeC q m) ^ ((m + 1) / 2) = q ^ (m * (m + 1) / 2) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [symSchemeC_of_even ⟨k, two_mul k⟩, ← pow_mul]; congr 1; have hk : 1 ≤ k := by omega
    rw [show (2 * k + 1) / 2 = k by omega,
      show 2 * k * (2 * k + 1) = (2 * k + 1) * k * 2 by ring, Nat.mul_div_cancel _ (by omega)]
  · rw [symSchemeC_of_odd ⟨k, rfl⟩, ← pow_mul]; congr 1
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) * (2 * k + 1 + 1) = (2 * k + 1) * (k + 1) * 2 by ring,
      Nat.mul_div_cancel _ (by omega)]

private lemma choose_two_succ' (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_zero_two : Nat.choose 0 2 = 0 := rfl

private lemma choose_one_two : Nat.choose 1 2 = 0 := rfl

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, choose_two_succ', ih, choose_two_succ']; ring

private lemma delsarteMatrixP_scale_c {R : Type*} [CommRing R] (b c : R) {n r : ℕ}
    (hr : r + 1 ≤ n) (l : ℕ) :
    delsarteMatrixP b (b * c) n l (r + 1) =
      b ^ (r + 1) * delsarteMatrixP b c n l (r + 1) +
        (b ^ n - b ^ r) * delsarteMatrixP b c n l r := by
  rw [delsarteMatrixP_def, delsarteMatrixP_def, delsarteMatrixP_def,
    Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ _ (r + 1), mul_add, Finset.mul_sum,
    Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  simp only [Nat.sub_self, pow_zero, choose_zero_two, qBinom_zero_right, one_mul, mul_pow]
  have htop : qBinom b (n - l) (r + 1) * (b ^ (r + 1) * c ^ (r + 1)) =
      b ^ (r + 1) * (qBinom b (n - l) (r + 1) * c ^ (r + 1)) := by ring
  rw [htop]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  set t := r - j
  have hrt : r + 1 - j = t + 1 := by omega
  have hnt : n - j - t = n - r := by omega
  have hpow_j : b ^ (r + 1) = b ^ j * b ^ (t + 1) := by rw [← pow_add]; congr 1; omega
  have hpow_ch : b ^ ((t + 1).choose 2) * b ^ j = b ^ (t.choose 2) * b ^ r := by
    rw [choose_two_succ', ← pow_add, ← pow_add]; congr 1; omega
  have hpow_n : b ^ r * (b ^ (n - r) - 1) = b ^ n - b ^ r := by
    rw [mul_sub, mul_one, ← pow_add, show r + (n - r) = n by omega]
  have habs := qBinom_mul_pow_sub_one_ring b (n - j) t; rw [hnt] at habs
  rw [hrt, pow_succ (-1 : R) t]
  calc (-1 : R) ^ t * -1 * b ^ ((t + 1).choose 2) * qBinom b (n - j) (t + 1) *
          qBinom b (n - l) j * (b ^ j * c ^ j)
      = b ^ (r + 1) * ((-1 : R) ^ t * -1 * b ^ ((t + 1).choose 2) *
          qBinom b (n - j) (t + 1) * qBinom b (n - l) j * c ^ j) +
        (-1 : R) ^ t * (b ^ ((t + 1).choose 2) * b ^ j) *
          (qBinom b (n - j) (t + 1) * (b ^ (t + 1) - 1)) * qBinom b (n - l) j * c ^ j := by
        rw [hpow_j]; ring
    _ = b ^ (r + 1) * ((-1 : R) ^ t * -1 * b ^ ((t + 1).choose 2) *
          qBinom b (n - j) (t + 1) * qBinom b (n - l) j * c ^ j) +
        (b ^ n - b ^ r) * ((-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (n - j) t *
          qBinom b (n - l) j * c ^ j) := by
        rw [hpow_ch, habs, ← hpow_n]; ring

private lemma delsarteMatrixP_succ_gt {R : Type*} [CommRing R] (b c : R) (n l : ℕ) :
    delsarteMatrixP b c n l (n + 1) = 0 := by
  rw [delsarteMatrixP_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rcases lt_or_ge j (n + 1) with hlt | hge
  · rw [qBinom_eq_zero_of_lt b (by omega : n - j < n + 1 - j)]; ring
  · rw [qBinom_eq_zero_of_lt b (by omega : n - l < j)]; ring

private lemma delsarteMatrixP_step_n {R : Type*} [CommRing R] (b c : R) {n l r : ℕ}
    (hl : l ≤ n) (hr : r ≤ n) :
    delsarteMatrixP b c (n + 1) l (r + 1) =
      b ^ (r + 1) * delsarteMatrixP b c n l (r + 1) +
        (c - b ^ r) * delsarteMatrixP b c n l r := by
  rw [delsarteMatrixP_def, delsarteMatrixP_def, delsarteMatrixP_def, Finset.sum_range_succ',
    Finset.sum_range_succ, Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ _ r]
  have hsub := sub_mul c (b ^ r)
    (∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
      qBinom b (n - j) (r - j) * qBinom b (n - l) j * c ^ j)
  rw [hsub]
  have hc_part : c * (∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
        qBinom b (n - j) (r - j) * qBinom b (n - l) j * c ^ j) =
      (∑ k' ∈ Finset.range r, (-1 : R) ^ (r - k') * b ^ ((r - k').choose 2) *
        qBinom b (n - k') (r - k') * qBinom b (n - l) k' * c ^ (k' + 1)) +
        qBinom b (n - l) r * c ^ (r + 1) := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, choose_zero_two, qBinom_zero_right, one_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k' _ ↦ by rw [pow_succ c k']; ring
    · rw [pow_succ c r]; ring
  have hb_part : b ^ r * (∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
        qBinom b (n - j) (r - j) * qBinom b (n - l) j * c ^ j) =
      (∑ k' ∈ Finset.range r, b ^ r * ((-1 : R) ^ (r - (k' + 1)) *
        b ^ ((r - (k' + 1)).choose 2) * qBinom b (n - (k' + 1)) (r - (k' + 1)) *
        qBinom b (n - l) (k' + 1) * c ^ (k' + 1))) +
        b ^ r * ((-1 : R) ^ r * b ^ (r.choose 2) * qBinom b n r) := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [Nat.sub_zero, pow_zero, qBinom_zero_right, mul_one]
  rw [hc_part, hb_part, mul_add, mul_add, Finset.mul_sum]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, choose_zero_two, qBinom_zero_right,
    one_mul, mul_one, Nat.add_sub_add_right]
  have hj0 : (-1 : R) ^ (r + 1) * b ^ ((r + 1).choose 2) * qBinom b (n + 1) (r + 1) =
      b ^ (r + 1) * ((-1 : R) ^ (r + 1) * b ^ ((r + 1).choose 2) * qBinom b n (r + 1)) -
        b ^ r * ((-1 : R) ^ r * b ^ (r.choose 2) * qBinom b n r) := by
    rw [qBinom_succ_succ, pow_succ (-1 : R) r, choose_two_succ' r, pow_add b r (r.choose 2)]; ring
  have hjtop : qBinom b (n + 1 - l) (r + 1) * c ^ (r + 1) =
      b ^ (r + 1) * (qBinom b (n - l) (r + 1) * c ^ (r + 1)) +
        qBinom b (n - l) r * c ^ (r + 1) := by
    rw [show n + 1 - l = (n - l) + 1 by omega, qBinom_succ_succ]; ring
  have hmid : (∑ k' ∈ Finset.range r,
        (-1 : R) ^ (r - k') * b ^ ((r - k').choose 2) * qBinom b (n - k') (r - k') *
          qBinom b (n + 1 - l) (k' + 1) * c ^ (k' + 1)) =
      (∑ k' ∈ Finset.range r,
        b ^ (r + 1) * ((-1 : R) ^ (r - k') * b ^ ((r - k').choose 2) *
          qBinom b (n - (k' + 1)) (r - k') * qBinom b (n - l) (k' + 1) * c ^ (k' + 1))) +
      (∑ k' ∈ Finset.range r,
        (-1 : R) ^ (r - k') * b ^ ((r - k').choose 2) * qBinom b (n - k') (r - k') *
          qBinom b (n - l) k' * c ^ (k' + 1)) -
      (∑ k' ∈ Finset.range r,
        b ^ r * ((-1 : R) ^ (r - (k' + 1)) * b ^ ((r - (k' + 1)).choose 2) *
          qBinom b (n - (k' + 1)) (r - (k' + 1)) * qBinom b (n - l) (k' + 1) * c ^ (k' + 1))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk'r : k' < r := Finset.mem_range.mp hk'
    set t := r - (k' + 1)
    have hrt : r - k' = t + 1 := by omega
    have hnk : n - k' = (n - (k' + 1)) + 1 := by omega
    have hnl : n + 1 - l = (n - l) + 1 := by omega
    have hb1 : b ^ (r + 1) * b ^ ((t + 1).choose 2) =
        b ^ (k' + 1) * b ^ ((t + 1).choose 2) * b ^ (t + 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hb2 : b ^ r * b ^ (t.choose 2) = b ^ (k' + 1) * b ^ ((t + 1).choose 2) := by
      rw [choose_two_succ', ← pow_add, ← pow_add]; congr 1; omega
    rw [hrt, pow_succ (-1 : R) t, hnk, hnl, qBinom_succ_succ b (n - (k' + 1)) t,
      qBinom_succ_succ b (n - l) k']
    calc (-1 : R) ^ t * -1 * b ^ ((t + 1).choose 2) *
            (b ^ (t + 1) * qBinom b (n - (k' + 1)) (t + 1) + qBinom b (n - (k' + 1)) t) *
            (b ^ (k' + 1) * qBinom b (n - l) (k' + 1) + qBinom b (n - l) k') * c ^ (k' + 1)
        = (-1 : R) ^ t * -1 * (b ^ (k' + 1) * b ^ ((t + 1).choose 2) * b ^ (t + 1)) *
            qBinom b (n - (k' + 1)) (t + 1) * qBinom b (n - l) (k' + 1) * c ^ (k' + 1) +
          (-1 : R) ^ t * -1 * b ^ ((t + 1).choose 2) *
            (b ^ (t + 1) * qBinom b (n - (k' + 1)) (t + 1) + qBinom b (n - (k' + 1)) t) *
            qBinom b (n - l) k' * c ^ (k' + 1) -
          (b ^ (k' + 1) * b ^ ((t + 1).choose 2)) * ((-1 : R) ^ t * qBinom b (n - (k' + 1)) t *
            qBinom b (n - l) (k' + 1) * c ^ (k' + 1)) := by ring
      _ = _ := by rw [← hb1, ← hb2]; ring
  rw [hj0, hjtop, hmid]; ring

private lemma qBinom_alt_prod_homog {R : Type*} [CommRing R] (b c d : R) (s : ℕ) :
    ∏ i ∈ Finset.range s, (c - d * b ^ i) =
      ∑ j ∈ Finset.range (s + 1),
        (-1 : R) ^ (s - j) * b ^ ((s - j).choose 2) * d ^ (s - j) * qBinom b s j * c ^ j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, mul_comm, ih, sub_mul, Finset.mul_sum, Finset.mul_sum]
    have hleft :
        ∑ j ∈ Finset.range (s + 1),
          c * ((-1 : R) ^ (s - j) * b ^ ((s - j).choose 2) * d ^ (s - j) * qBinom b s j * c ^ j) =
        (∑ j ∈ Finset.range s, (-1 : R) ^ (s - j) * b ^ ((s - j).choose 2) * d ^ (s - j) *
          qBinom b s j * c ^ (j + 1)) + c ^ (s + 1) := by
      rw [Finset.sum_range_succ]; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ c j]; ring
      · simp [pow_succ']
    have hright :
        ∑ j ∈ Finset.range (s + 1), (d * b ^ s) *
          ((-1 : R) ^ (s - j) * b ^ ((s - j).choose 2) * d ^ (s - j) * qBinom b s j * c ^ j) =
        (∑ j ∈ Finset.range s, (d * b ^ s) *
          ((-1 : R) ^ (s - (j + 1)) * b ^ ((s - (j + 1)).choose 2) * d ^ (s - (j + 1)) *
            qBinom b s (j + 1) * c ^ (j + 1))) +
          (-1 : R) ^ s * b ^ (s + s.choose 2) * d ^ (s + 1) := by
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, qBinom_zero_right, pow_zero, mul_one]
      congr 1; rw [pow_add b s, pow_succ d s]; ring
    rw [hleft, hright, Finset.sum_range_succ (f := fun j ↦
      (-1 : R) ^ (s + 1 - j) * b ^ ((s + 1 - j).choose 2) * d ^ (s + 1 - j) *
        qBinom b (s + 1) j * c ^ j),
      Finset.sum_range_succ' (f := fun j ↦
      (-1 : R) ^ (s + 1 - j) * b ^ ((s + 1 - j).choose 2) * d ^ (s + 1 - j) *
        qBinom b (s + 1) j * c ^ j)]
    simp only [Nat.sub_self, pow_zero, choose_zero_two, qBinom_self, one_mul, Nat.sub_zero,
      qBinom_zero_right, mul_one, Nat.add_sub_add_right]
    have hmid :
        (∑ j ∈ Finset.range s, ((-1 : R) ^ (s - j) * b ^ ((s - j).choose 2) * d ^ (s - j) *
          qBinom b s j * c ^ (j + 1) - (d * b ^ s) * ((-1 : R) ^ (s - (j + 1)) *
          b ^ ((s - (j + 1)).choose 2) * d ^ (s - (j + 1)) * qBinom b s (j + 1) * c ^ (j + 1)))) =
        ∑ j ∈ Finset.range s, (-1 : R) ^ (s - j) * b ^ ((s - j).choose 2) * d ^ (s - j) *
          qBinom b (s + 1) (j + 1) * c ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjs : j < s := Finset.mem_range.mp hj
      have hsj : s - j = (s - (j + 1)) + 1 := by omega
      have hpow_b : b ^ s * b ^ ((s - (j + 1)).choose 2) =
          b ^ (j + 1) * b ^ ((s - j).choose 2) := by
        rw [← pow_add, ← pow_add]; congr 1; rw [hsj, choose_two_succ']; omega
      have hpow_d : d * d ^ (s - (j + 1)) = d ^ (s - j) := by rw [hsj, pow_succ']
      have hneg : (-1 : R) ^ (s - j) = -((-1 : R) ^ (s - (j + 1))) := by
        rw [hsj, pow_succ]; ring
      rw [qBinom_succ_succ]
      calc _ = (-1 : R) ^ (s - j) * b ^ ((s - j).choose 2) * d ^ (s - j) *
              qBinom b s j * c ^ (j + 1) +
            (-1 : R) ^ (s - j) * (b ^ s * b ^ ((s - (j + 1)).choose 2)) *
              (d * d ^ (s - (j + 1))) * qBinom b s (j + 1) * c ^ (j + 1) := by
            rw [hneg]; ring
        _ = _ := by rw [hpow_b, hpow_d]; ring
    rw [← hmid, Finset.sum_sub_distrib, choose_two_succ', pow_succ (-1 : R)]; ring

/-- Top--bottom row reciprocity of `delsarteMatrixP`: for all $k \le n$,
$P_{0, n}^{(n)}(b, c) P_{n, k}^{(n)}(b, c) = P_{0, k}^{(n)}(b, c) P_{k, n}^{(n)}(b, c)$. -/
private lemma delsarteMatrixP_reciprocity_top {R : Type*} [CommRing R] (b c : R) {n k : ℕ}
    (hk : k ≤ n) :
    delsarteMatrixP b c n 0 n * delsarteMatrixP b c n n k =
      delsarteMatrixP b c n 0 k * delsarteMatrixP b c n k n := by
  have hbot : delsarteMatrixP b c n n k = (-1 : R) ^ k * b ^ (k.choose 2) * qBinom b n k := by
    rw [delsarteMatrixP_def, Nat.sub_self, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; rw [qBinom_eq_zero_of_lt b (Nat.pos_of_ne_zero hj0)]; ring
    · simp
  have hright : delsarteMatrixP b c n k n =
      (-1 : R) ^ k * b ^ (k.choose 2) * ∏ i ∈ Finset.range (n - k), (c - b ^ (k + i)) := by
    set s := n - k
    have hsub : delsarteMatrixP b c n k n =
        ∑ j ∈ Finset.range (s + 1), (-1 : R) ^ (n - j) * b ^ ((n - j).choose 2) *
          qBinom b (n - j) (n - j) * qBinom b s j * c ^ j := by
      rw [delsarteMatrixP_def]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le n k)))
        fun j _ hjs ↦ ?_).symm
      simp only [Finset.mem_range, not_lt] at hjs
      rw [qBinom_eq_zero_of_lt b hjs]; ring
    have hprod_pow : ∏ i ∈ Finset.range s, (c - b ^ (k + i)) =
        ∏ i ∈ Finset.range s, (c - b ^ k * b ^ i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [pow_add]
    rw [hsub, hprod_pow, qBinom_alt_prod_homog, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnj : n - j = k + (s - j) := by omega
    rw [qBinom_self, hnj, pow_add (-1 : R) k (s - j), choose_two_add k (s - j),
      pow_add b, pow_add b, pow_mul b k (s - j)]; ring
  rw [delsarteMatrixP_zero_left b c n n, qBinom_self, one_mul,
    delsarteMatrixP_zero_left b c n k, hbot, hright]
  have hsplit := Finset.prod_range_add (fun i ↦ c - b ^ i) k (n - k)
  rw [show k + (n - k) = n by omega] at hsplit
  calc (∏ i ∈ Finset.range n, (c - b ^ i)) * ((-1 : R) ^ k * b ^ (k.choose 2) * qBinom b n k)
      = (-1 : R) ^ k * b ^ (k.choose 2) * qBinom b n k *
          ((∏ i ∈ Finset.range k, (c - b ^ i)) *
            ∏ i ∈ Finset.range (n - k), (c - b ^ (k + i))) := by rw [← hsplit]; ring
    _ = _ := by ring

private lemma delsarteMatrixP_row_n_sum_zero {R : Type*} [CommRing R] (b c : R) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), delsarteMatrixP b c n n k = 0 := by
  have h := delsarteMatrixP_qBinom_sum b c (n := n) (l := 0) n (Nat.zero_le n)
  simp only [qBinom_zero_right, one_mul, Nat.sub_self, Nat.sub_zero,
    qBinom_eq_zero_of_lt b hn, zero_mul] at h; exact h

end SchemeParamAndRecursions

/-! ### 2. Full-rank constancy and exact evaluation of paired rank-class character sums -/

section CharacterSumEvaluation

private lemma symRankCharSum_smul_of_ne_zero {F : Type*} [Field F] [Finite F] {m : ℕ}
    {α : F} (hα : α ≠ 0) (k : ℕ) (A : Matrix.symmSubmodule (Fin m) F) :
    symRankCharSum F m k (α • A) = symRankCharSum F m k A := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [symRankCharSum_eq_sum, symRankCharSum_eq_sum]
  have hrank_smul : ∀ {c : F}, c ≠ 0 → ∀ M : Matrix (Fin m) (Fin m) F, (c • M).rank = M.rank := by
    intro c hc M
    have hmul : c • M = (c • (1 : Matrix (Fin m) (Fin m) F)) * M := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    have hdet : IsUnit (c • (1 : Matrix (Fin m) (Fin m) F)).det := by
      rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      exact (isUnit_iff_ne_zero.mpr hc).pow m
    rw [hmul, Matrix.rank_mul_eq_right_of_isUnit_det _ M hdet]
  refine Finset.sum_nbij (fun B ↦ α • B)
    (fun B hB ↦ by
      rw [Finset.mem_filter] at hB ⊢
      exact ⟨Finset.mem_univ _, by rw [Submodule.coe_smul, hrank_smul hα]; exact hB.2⟩)
    (fun B₁ _ B₂ _ h ↦ by
      dsimp only at h
      calc B₁ = (α⁻¹ * α) • B₁ := by rw [inv_mul_cancel₀ hα, one_smul]
        _ = α⁻¹ • (α • B₁) := mul_smul α⁻¹ α B₁
        _ = α⁻¹ • (α • B₂) := by rw [h]
        _ = B₂ := by rw [← mul_smul, inv_mul_cancel₀ hα, one_smul])
    (fun C hC ↦ ⟨α⁻¹ • C, by
      rw [Finset.mem_coe, Finset.mem_filter] at hC ⊢
      exact ⟨Finset.mem_univ _,
        by rw [Submodule.coe_smul, hrank_smul (inv_ne_zero hα)]; exact hC.2⟩,
      by dsimp only; rw [← mul_smul, mul_inv_cancel₀ hα, one_smul]⟩)
    (fun B _ ↦ by
      simp only [symTraceBichar_def, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul])

private lemma symBorder1_one_zero_one (F : Type*) [Zero F] [One F] (m : ℕ) :
    Matrix.symBorder1 (1 : Matrix (Fin m) (Fin m) F) 0 1 = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [(Fin.castSucc_ne_last _).symm]
  · simp [Fin.castSucc_ne_last]
  · simp [Matrix.one_apply]

private lemma symRankCharSum_symBorder1_one_of_isSquare {F : Type*} [Field F] [Finite F]
    {m : ℕ} {a : F} (ha : a ≠ 0) (hsq : IsSquare a) (k : ℕ) :
    symRankCharSum F (m + 1) k ⟨Matrix.symBorder1 1 0 a,
      Matrix.symBorder1_mem_symmSubmodule_iff.mpr Matrix.one_mem_symmSubmodule⟩ =
      symRankCharSum F (m + 1) k ⟨1, Matrix.one_mem_symmSubmodule⟩ := by
  obtain ⟨u, rfl⟩ := hsq
  have hu : u ≠ 0 := fun h0 ↦ ha (by rw [h0, zero_mul])
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.symBorder1 1 0 u⁻¹
  let Dinv : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.symBorder1 1 0 u
  have hmul : ∀ x y : F,
      Matrix.symBorder1 (1 : Matrix (Fin m) (Fin m) F) 0 x *
        Matrix.symBorder1 (1 : Matrix (Fin m) (Fin m) F) 0 y =
        Matrix.symBorder1 (1 : Matrix (Fin m) (Fin m) F) 0 (x * y) := fun x y ↦ by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simp
    · simp
    · simp [Matrix.one_apply]
  have hone := symBorder1_one_zero_one F m
  have hD_unit : IsUnit D :=
    ⟨⟨D, Dinv, by dsimp [D, Dinv]; rw [hmul, inv_mul_cancel₀ hu, hone],
      by dsimp [D, Dinv]; rw [hmul, mul_inv_cancel₀ hu, hone]⟩, rfl⟩
  have hcongr : Matrix.unitCongrSymmEquiv hD_unit
      ⟨Matrix.symBorder1 1 0 (u * u),
        Matrix.symBorder1_mem_symmSubmodule_iff.mpr Matrix.one_mem_symmSubmodule⟩ =
      ⟨1, Matrix.one_mem_symmSubmodule⟩ := by
    apply Subtype.ext; rw [Matrix.coe_unitCongrSymmEquiv_apply]
    have hDt : Dᵀ = D := by dsimp [D]; rw [Matrix.transpose_symBorder1, Matrix.transpose_one]
    rw [hDt]; dsimp [D]; rw [hmul, hmul, show u⁻¹ * (u * u) * u⁻¹ = 1 by field_simp [hu], hone]
  rw [← hcongr, symRankCharSum_unitCongrSymmEquiv hD_unit]

/-- **Full-rank constancy in odd dimension**: over any finite field $F$ with
$\mathrm{char}(F) \ne 2$, if $m$ is odd and $A \in \mathrm{Sym}_m(F)$ has full rank $m$, then
$S_m(k; A) = S_m(k; I_m)$ for all $k \in \mathbb{N}$. -/
theorem symRankCharSum_eq_one_of_rank_eq_odd {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {m : ℕ} (hm : Odd m) (k : ℕ)
    {A : Matrix.symmSubmodule (Fin m) F} (hr : A.val.rank = m) :
    symRankCharSum F m k A = symRankCharSum F m k ⟨1, Matrix.one_mem_symmSubmodule⟩ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨t, rfl⟩ := hm
  have hfull : ∀ {B : Matrix.symmSubmodule (Fin (2 * t + 1)) F}, B.val.rank = 2 * t + 1 →
      ∃ (P : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) F) (a : F),
        IsUnit P ∧ a ≠ 0 ∧ Pᵀ * B.val * P = Matrix.symBorder1 1 0 a := fun {B} hBr ↦ by
    obtain ⟨P₁, d, hP₁, hdiag₁, hd⟩ :=
      Matrix.exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank hF B
    have hd_ne : ∀ i : Fin (2 * t + 1), d i ≠ 0 := fun i ↦ (hd i).mpr (by rw [hBr]; exact i.isLt)
    obtain ⟨Q, _, hQ, hQ_eq⟩ := Matrix.exists_isUnit_transpose_mul_mul_eq_symBorder1_one hF hd_ne
    refine ⟨P₁ * Q, ∏ i, d i, hP₁.mul hQ, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i, ?_⟩
    calc (P₁ * Q)ᵀ * B.val * (P₁ * Q) = Qᵀ * (P₁ᵀ * B.val * P₁) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.symBorder1 1 0 (∏ i, d i) := by rw [hdiag₁, hQ_eq]
  obtain ⟨P, a, hP, ha, hPA⟩ := hfull hr
  have hA_eq : Matrix.unitCongrSymmEquiv hP A =
      ⟨Matrix.symBorder1 1 0 a,
        Matrix.symBorder1_mem_symmSubmodule_iff.mpr Matrix.one_mem_symmSubmodule⟩ :=
    Subtype.ext ((Matrix.coe_unitCongrSymmEquiv_apply hP A).trans hPA)
  by_cases hsq : IsSquare a
  · rw [← symRankCharSum_unitCongrSymmEquiv hP k A, hA_eq,
      symRankCharSum_symBorder1_one_of_isSquare ha hsq]
  · obtain ⟨αu, hα_chi⟩ := quadraticChar_exists_neg_one' (F := F) hF
    let α : F := αu
    have hα : α ≠ 0 := αu.ne_zero
    have ha_chi : quadraticChar F a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
    let d' : Fin (2 * t + 1) → F := Fin.lastCases (α * a) (fun _ ↦ α)
    have hd'_ne : ∀ i : Fin (2 * t + 1), d' i ≠ 0 := fun i ↦ by
      refine Fin.lastCases ?_ (fun _ ↦ ?_) i
      · simpa [d'] using mul_ne_zero hα ha
      · simpa [d'] using hα
    have hPA_smul : Pᵀ * (α • A).val * P = Matrix.diagonal d' := by
      change Pᵀ * (α • A.val) * P = Matrix.diagonal d'
      rw [Matrix.mul_smul, Matrix.smul_mul, hPA]; ext i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [d']
      · simp [d', (Fin.castSucc_ne_last _).symm]
      · simp [d', Fin.castSucc_ne_last]
      · simp [d', Matrix.diagonal_apply, Matrix.one_apply]
    obtain ⟨Q, _, hQ, hQ_eq⟩ := Matrix.exists_isUnit_transpose_mul_mul_eq_symBorder1_one hF hd'_ne
    have hprod_eq : ∏ i : Fin (2 * t + 1), d' i = (α ^ t) ^ 2 * (α * a) := by
      rw [Fin.prod_univ_castSucc]; simp [d', pow_mul']
    have hprod_ne : ∏ i : Fin (2 * t + 1), d' i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd'_ne i
    have hprod_sq : IsSquare (∏ i : Fin (2 * t + 1), d' i) := by
      rw [← quadraticChar_one_iff_isSquare hprod_ne, hprod_eq, map_mul, map_mul, map_pow,
        quadraticChar_sq_one (pow_ne_zero t hα), hα_chi, ha_chi]; norm_num
    have hsmul_congr : Matrix.unitCongrSymmEquiv (hP.mul hQ) (α • A) =
        ⟨Matrix.symBorder1 1 0 (∏ i, d' i),
          Matrix.symBorder1_mem_symmSubmodule_iff.mpr Matrix.one_mem_symmSubmodule⟩ := by
      apply Subtype.ext; rw [Matrix.coe_unitCongrSymmEquiv_apply]
      calc (P * Q)ᵀ * (α • A).val * (P * Q) = Qᵀ * (Pᵀ * (α • A).val * P) * Q := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.symBorder1 1 0 (∏ i, d' i) := by rw [hPA_smul, hQ_eq]
    rw [← symRankCharSum_smul_of_ne_zero hα k A,
      ← symRankCharSum_unitCongrSymmEquiv (hP.mul hQ) k (α • A), hsmul_congr,
      symRankCharSum_symBorder1_one_of_isSquare hprod_ne hprod_sq]

private lemma addChar_sum {F ι : Type*} [AddCommMonoid F] (ψ : AddChar F ℂ) (s : Finset ι)
    (f : ι → F) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

private lemma diag_border_sum_indep_of_even_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' s k : ℕ} (hs_le : s ≤ m')
    {d : Fin m' → F} (hd : ∀ i : Fin m', d i ≠ 0 ↔ i.val < s) {a : F} (ha : a ≠ 0)
    [DecidablePred fun p : (Fin m' → F) × F ↦
      (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank ≤ 2 * k] :
    (∑ p ∈ Finset.univ.filter (fun p : (Fin m' → F) × F ↦
        (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank ≤ 2 * k),
      AddChar.FiniteField.stdAddChar F (a * p.2)) =
    if s = 2 * k then
      ∏ j : Fin s,
        ((quadraticChar F (d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩)⁻¹ : ℂ) *
          ∑ t : F, AddChar.FiniteField.stdAddChar F (t ^ 2))
    else 0 := by
  classical
  let ψ := AddChar.FiniteField.stdAddChar F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  have hsum_zero : ∑ β : F, ψ (a * β) = 0 := by simpa [mul_comm, ha] using AddChar.sum_mulShift a hψ
  let qval : (Fin m' → F) → F := fun v ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin m' ↦ i.val < s), (d i)⁻¹ * (v i) ^ 2
  have hrank : ∀ v : Fin m' → F, ∀ β : F,
      (Matrix.symBorder1 (Matrix.diagonal d) v β).rank =
        if ∀ i : Fin m', s ≤ i.val → v i = 0 then if β = qval v then s else s + 1
        else s + 2 := fun v β ↦ Matrix.rank_symBorder1_diagonal hs_le hd v β
  by_cases hs2k : s = 2 * k
  · rw [ite_pos hs2k]
    let Z : Finset (Fin m' → F) := Finset.univ.filter fun v : Fin m' → F ↦
      ∀ i : Fin m', s ≤ i.val → v i = 0
    have hfilt : (Finset.univ.filter fun p : (Fin m' → F) × F ↦
        (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank ≤ 2 * k) =
        Z.biUnion (fun v ↦ {(v, qval v)}) := by
      ext ⟨v, β⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_singleton, Prod.mk.injEq, Z, hrank v β]
      by_cases hv : ∀ i : Fin m', s ≤ i.val → v i = 0
      · by_cases hβ : β = qval v
        · rw [ite_pos hv, ite_pos hβ]; exact ⟨fun _ ↦ ⟨v, hv, rfl, hβ⟩, fun _ ↦ hs2k.le⟩
        · rw [ite_pos hv, ite_neg hβ]; exact ⟨fun h ↦ by omega, fun ⟨_, _, rfl, hq⟩ ↦ absurd hq hβ⟩
      · rw [ite_neg hv]; exact ⟨fun h ↦ by omega, fun ⟨_, hv', rfl, _⟩ ↦ absurd hv' hv⟩
    rw [hfilt, Finset.sum_biUnion (fun v₁ _ v₂ _ hne ↦ by simp [hne]), Finset.sum_congr rfl
      fun _ _ ↦ Finset.sum_singleton _ _]
    let eZ : (Fin s → F) ≃ {v : Fin m' → F // v ∈ Z} :=
      { toFun := fun w ↦ ⟨fun i ↦ if hi : i.val < s then w ⟨i.val, hi⟩ else 0, by
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [not_lt.mpr hi]⟩
        invFun := fun ⟨v, _⟩ j ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩
        left_inv := fun w ↦ funext fun j ↦ by simp [j.isLt]
        right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hi : i.val < s <;> simp [hi, fun h : ¬ i.val < s ↦ hv' i (not_lt.mp h)] }
    have hZ_sum : (∑ v ∈ Z, ψ (a * qval v)) =
        ∏ j : Fin s, ∑ t : F, ψ ((a * (d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩)⁻¹) * t ^ 2) := by
      rw [← Finset.sum_coe_sort Z, ← Equiv.sum_comp eZ,
        Fintype.prod_sum (fun (j : Fin s) (t : F) ↦
          ψ ((a * (d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩)⁻¹) * t ^ 2))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hq_eq : a * qval (eZ w).val =
          ∑ j : Fin s, (a * (d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩)⁻¹) * (w j) ^ 2 := by
        dsimp only [qval]; rw [Finset.mul_sum]
        refine (Finset.sum_nbij (fun j : Fin s ↦ (⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ : Fin m'))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
          (fun j _ ↦ by dsimp [eZ]; simp [j.isLt]; ring)).symm
      rw [hq_eq, addChar_sum]
    rw [hZ_sum]
    have hgauss : ∀ j : Fin s,
        (∑ t : F, ψ ((a * (d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩)⁻¹) * t ^ 2)) =
          (quadraticChar F a : ℂ) *
            ((quadraticChar F (d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩)⁻¹ : ℂ) *
              ∑ t : F, ψ (t ^ 2)) := fun j ↦ by
      have hdj : d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ ≠ 0 := (hd _).mpr j.isLt
      have hmul_sq : ∑ t : F, ψ ((a * (d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩)⁻¹) * t ^ 2) =
          (quadraticChar F (a * (d ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩)⁻¹) : ℂ) *
            ∑ t : F, ψ (t ^ 2) := by
        simpa only [TauCeti.quadraticExpSum_def, one_mul] using
          TauCeti.quadraticExpSum_eq_quadraticChar_mul hψ.ne_one
            (mul_ne_zero ha (inv_ne_zero hdj))
      rw [hmul_sq, map_mul, Int.cast_mul, mul_assoc]
    simp_rw [hgauss]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have ha_pow : ((quadraticChar F a : ℂ)) ^ s = 1 := by
      rw [hs2k, pow_mul, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one, one_pow]
    rw [ha_pow, one_mul]
  · rw [ite_neg hs2k]
    rcases lt_or_gt_of_ne hs2k with hlt | hgt
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hs1 | hs2
      · let Z : Finset (Fin m' → F) := Finset.univ.filter fun v : Fin m' → F ↦
          ∀ i : Fin m', s ≤ i.val → v i = 0
        have hfilt : (Finset.univ.filter fun p : (Fin m' → F) × F ↦
            (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank ≤ 2 * k) =
            Z ×ˢ (Finset.univ : Finset F) := by
          ext ⟨v, β⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
            Z, hrank v β]
          by_cases hv : ∀ i : Fin m', s ≤ i.val → v i = 0
          · by_cases hβ : β = qval v <;>
              [rw [ite_pos hv, ite_pos hβ]; rw [ite_pos hv, ite_neg hβ]] <;>
              exact ⟨fun _ ↦ hv, fun _ ↦ by omega⟩
          · rw [ite_neg hv]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h hv⟩
        rw [hfilt, Finset.sum_product]; simp [ψ, hsum_zero]
      · have hfilt : (Finset.univ.filter fun p : (Fin m' → F) × F ↦
            (Matrix.symBorder1 (Matrix.diagonal d) p.1 p.2).rank ≤ 2 * k) = Finset.univ := by
          ext ⟨v, β⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hrank v β]
          split_ifs <;> omega
        rw [hfilt, Fintype.sum_prod_type]; simp [ψ, hsum_zero]
    · refine Finset.sum_eq_zero fun ⟨v, β⟩ hp ↦ ?_
      have hle := (Finset.mem_filter.mp hp).2; rw [hrank v β] at hle; split_ifs at hle <;> omega

/-- **Full-rank constancy in even dimension**: over any finite field $F$ with
$\mathrm{char}(F) \ne 2$, for $n \ge 1$, $0 \le k < n$, and any full-rank
$A \in \mathrm{Sym}_{2n}(F)$ ($\mathrm{rank}(A) = 2n$), $S_{2n}(k; A) = S_{2n}(k; I_{2n})$. -/
theorem symRankCharSum_eq_one_of_rank_eq_two_mul {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hn : 1 ≤ n) (hk : k < n)
    {A : Matrix.symmSubmodule (Fin (2 * n)) F} (hr : A.val.rank = 2 * n) :
    symRankCharSum F (2 * n) k A =
      symRankCharSum F (2 * n) k ⟨1, Matrix.one_mem_symmSubmodule⟩ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let m' : ℕ := 2 * n₀ + 1
  let M : F → Matrix.symmSubmodule (Fin (m' + 1)) F := fun a ↦
    ⟨Matrix.symBorder1 1 0 a,
      Matrix.symBorder1_mem_symmSubmodule_iff.mpr Matrix.one_mem_symmSubmodule⟩
  have hM1 : M 1 = ⟨1, Matrix.one_mem_symmSubmodule⟩ := Subtype.ext (symBorder1_one_zero_one F m')
  obtain ⟨P₁, d, hP₁, hdiag₁, hd⟩ :=
    Matrix.exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank hF A
  have hd_ne : ∀ i : Fin (m' + 1), d i ≠ 0 := fun i ↦ (hd i).mpr (by rw [hr]; exact i.isLt)
  obtain ⟨Q, _, hQ, hQ_eq⟩ := Matrix.exists_isUnit_transpose_mul_mul_eq_symBorder1_one hF hd_ne
  let a₀ : F := ∏ i : Fin (m' + 1), d i
  have ha₀ : a₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i
  have hA_congr : Matrix.unitCongrSymmEquiv (hP₁.mul hQ) A = M a₀ := by
    apply Subtype.ext; rw [Matrix.coe_unitCongrSymmEquiv_apply]
    calc (P₁ * Q)ᵀ * A.val * (P₁ * Q) = Qᵀ * (P₁ᵀ * A.val * P₁) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.symBorder1 1 0 a₀ := by rw [hdiag₁, hQ_eq]
  have hT_eq : ∀ j : ℕ, j < n₀ + 1 → ∀ a : F, a ≠ 0 →
      (∑ i ∈ Finset.range (j + 1), symRankCharSum F (m' + 1) i (M a)) =
      ∑ i ∈ Finset.range (j + 1), symRankCharSum F (m' + 1) i (M 1) := by
    intro j hj a ha
    have hpartial : ∀ b : F,
        (∑ i ∈ Finset.range (j + 1), symRankCharSum F (m' + 1) i (M b)) =
        ∑ B ∈ Finset.univ.filter (fun B : Matrix.symmSubmodule (Fin (m' + 1)) F ↦
            B.val.rank ≤ 2 * j), symTraceBichar (M b) B := fun b ↦ by
      simp_rw [symRankCharSum_eq_sum]
      rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
      congr 1; ext B
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hBi⟩ ↦ by omega, fun hle ↦ ⟨(B.val.rank + 1) / 2, by omega, rfl⟩⟩
    have hfiber : ∀ b : F, b ≠ 0 →
        (∑ B ∈ Finset.univ.filter (fun B : Matrix.symmSubmodule (Fin (m' + 1)) F ↦
            B.val.rank ≤ 2 * j), symTraceBichar (M b) B) =
        ∑ B' : Matrix.symmSubmodule (Fin m') F,
          AddChar.FiniteField.stdAddChar F (Matrix.trace B'.val) *
            ∑ p ∈ Finset.univ.filter (fun p : (Fin m' → F) × F ↦
                (Matrix.symBorder1 B'.val p.1 p.2).rank ≤ 2 * j),
              AddChar.FiniteField.stdAddChar F (b * p.2) := fun b _ ↦ by
      let e := Matrix.symBorder1Equiv F m'
      have hB_coe : ∀ B : Matrix.symmSubmodule (Fin (m' + 1)) F,
          B.val = Matrix.symBorder1 (e.symm B).1.val (e.symm B).2.1 (e.symm B).2.2 := fun B ↦ by
        rw [← Matrix.symBorder1Equiv_apply_coe, e.apply_symm_apply]
      have h1 :
          (∑ B ∈ Finset.univ.filter (fun B : Matrix.symmSubmodule (Fin (m' + 1)) F ↦
              B.val.rank ≤ 2 * j), symTraceBichar (M b) B) =
          ∑ q ∈ Finset.univ.filter (fun q : Matrix.symmSubmodule (Fin m') F × ((Fin m' → F) × F) ↦
              (Matrix.symBorder1 q.1.val q.2.1 q.2.2).rank ≤ 2 * j),
            AddChar.FiniteField.stdAddChar F (Matrix.trace q.1.val) *
              AddChar.FiniteField.stdAddChar F (b * q.2.2) :=
        Finset.sum_nbij e.symm
          (fun B hB ↦ by
            rw [Finset.mem_filter] at hB ⊢
            exact ⟨Finset.mem_univ _, by rw [← hB_coe B]; exact hB.2⟩)
          (fun _ _ _ _ h ↦ e.symm.injective h)
          (fun q hq ↦ ⟨e q, by
            rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
            exact ⟨Finset.mem_univ _, by rw [Matrix.symBorder1Equiv_apply_coe]; exact hq.2⟩,
            e.symm_apply_apply q⟩)
          (fun B _ ↦ by
            simp only [symTraceBichar_def, M]; rw [hB_coe B, Matrix.trace_symBorder1_mul_symBorder1]
            simp [AddChar.map_add_eq_mul])
      rw [h1, Finset.sum_filter, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun B' _ ↦ ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hpartial a, hpartial 1, hfiber a ha, hfiber 1 one_ne_zero]
    refine Finset.sum_congr rfl fun B' _ ↦ ?_; congr 1
    obtain ⟨PB, dB, hPB, hdiagB, hdB⟩ :=
      Matrix.exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank hF B'
    have hs_le : B'.val.rank ≤ m' := by simpa using B'.val.rank_le_width
    have hPtB : IsUnit PBᵀ := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    let QB : Matrix (Fin m') (Fin m') F := ↑hPtB.unit⁻¹
    have hQPB : QB * PBᵀ = 1 := hPtB.val_inv_mul; have hPQB : PBᵀ * QB = 1 := hPtB.mul_val_inv
    let eB : (Fin m' → F) × F ≃ (Fin m' → F) × F :=
      { toFun := fun p ↦ (PBᵀ *ᵥ p.1, p.2), invFun := fun p ↦ (QB *ᵥ p.1, p.2)
        left_inv := fun ⟨u, β⟩ ↦ Prod.ext
          (by dsimp only; rw [Matrix.mulVec_mulVec, hQPB, Matrix.one_mulVec]) rfl
        right_inv := fun ⟨v, β⟩ ↦ Prod.ext
          (by dsimp only; rw [Matrix.mulVec_mulVec, hPQB, Matrix.one_mulVec]) rfl }
    have heB_app : ∀ p, eB p = (PBᵀ *ᵥ p.1, p.2) := fun _ ↦ rfl
    have heB_sym : ∀ q, eB.symm q = (QB *ᵥ q.1, q.2) := fun _ ↦ rfl
    have hPB1 : IsUnit (Matrix.symBorder1 PB 0 1) := by
      let PBinv : Matrix (Fin m') (Fin m') F := hPB.unit⁻¹.val
      have h1 : PB * PBinv = 1 := hPB.mul_val_inv
      have h2 : PBinv * PB = 1 := hPB.val_inv_mul
      refine ⟨⟨Matrix.symBorder1 PB 0 1, Matrix.symBorder1 PBinv 0 1, ?_, ?_⟩, rfl⟩
      · ext x y; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y
        · simp
        · simp [(Fin.castSucc_ne_last _).symm]
        · simp [Fin.castSucc_ne_last]
        · simp [ ← Matrix.mul_apply, h1, Matrix.one_apply]
      · ext x y; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y
        · simp
        · simp [(Fin.castSucc_ne_last _).symm]
        · simp [Fin.castSucc_ne_last]
        · simp [← Matrix.mul_apply, h2, Matrix.one_apply]
    have hrankB : ∀ u β, (Matrix.symBorder1 B'.val u β).rank =
        (Matrix.symBorder1 (Matrix.diagonal dB) (PBᵀ *ᵥ u) β).rank := fun u β ↦ by
      rw [← Matrix.rank_unitCongrSymmEquiv hPB1
        ⟨Matrix.symBorder1 B'.val u β, Matrix.symBorder1_mem_symmSubmodule_iff.mpr B'.property⟩,
        Matrix.coe_unitCongrSymmEquiv_apply]
      congr 1; ext x y; rw [Matrix.transpose_symBorder1, Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, ← hdiagB]
      refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y
      · simp
      · simp only [Matrix.symBorder1_last_castSucc, Matrix.symBorder1_last_last,
          Matrix.symBorder1_castSucc_castSucc, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          zero_add, one_mul, mul_zero, add_zero, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      · simp [Matrix.mul_apply]
    have hreindex : ∀ b : F,
        (∑ p ∈ Finset.univ.filter (fun p : (Fin m' → F) × F ↦
            (Matrix.symBorder1 B'.val p.1 p.2).rank ≤ 2 * j),
          AddChar.FiniteField.stdAddChar F (b * p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : (Fin m' → F) × F ↦
            (Matrix.symBorder1 (Matrix.diagonal dB) p.1 p.2).rank ≤ 2 * j),
          AddChar.FiniteField.stdAddChar F (b * p.2) := fun b ↦
      Finset.sum_nbij eB
        (fun p hp ↦ by
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_univ _, by rw [heB_app, ← hrankB p.1 p.2]; exact hp.2⟩)
        (fun _ _ _ _ h ↦ eB.injective h)
        (fun q hq ↦ ⟨eB.symm q, by
          rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          rw [hrankB, heB_sym, Matrix.mulVec_mulVec, hPQB, Matrix.one_mulVec]; exact hq.2,
          eB.apply_symm_apply q⟩)
        (fun _ _ ↦ rfl)
    rw [hreindex a, hreindex 1, diag_border_sum_indep_of_even_bound hs_le hdB ha,
      diag_border_sum_indep_of_even_bound hs_le hdB one_ne_zero]
  rw [← symRankCharSum_unitCongrSymmEquiv (hP₁.mul hQ) k A, hA_congr, ← hM1]
  cases k with
  | zero => simp
  | succ k₀ =>
    have h1 := hT_eq (k₀ + 1) hk a₀ ha₀; have h0 := hT_eq k₀ (Nat.lt_of_succ_lt hk) a₀ ha₀
    rw [Finset.sum_range_succ _ (k₀ + 1), Finset.sum_range_succ _ (k₀ + 1), h0] at h1
    exact add_left_cancel h1

private lemma sum_symRankCharSum_eq_zero_of_ne_zero {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {m : ℕ} {A : Matrix.symmSubmodule (Fin m) F} (hA : A ≠ 0) :
    ∑ k ∈ Finset.range ((m + 1) / 2 + 1), symRankCharSum F m k A = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hpart : (∑ k ∈ Finset.range ((m + 1) / 2 + 1), symRankCharSum F m k A) =
      ∑ B : Matrix.symmSubmodule (Fin m) F, symTraceBichar A B := by
    simp_rw [symRankCharSum_eq_sum]
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    have huniv : (Finset.range ((m + 1) / 2 + 1)).biUnion
        (fun k ↦ Finset.univ.filter fun B : Matrix.symmSubmodule (Fin m) F ↦
          (B.val.rank + 1) / 2 = k) = Finset.univ := by
      ext B; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have hr : B.val.rank ≤ m := by simpa using B.val.rank_le_width
      exact ⟨(B.val.rank + 1) / 2, by omega, rfl⟩
    rw [huniv]
  rw [hpart]
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Matrix.symmSubmodule (Fin m) F, symTraceBichar A B₀ ≠ 1 := by
    by_contra! hall; exact hA (symTraceBichar_nondeg hF A hall)
  have hshift : symTraceBichar A B₀ * ∑ B : Matrix.symmSubmodule (Fin m) F, symTraceBichar A B =
      ∑ B : Matrix.symmSubmodule (Fin m) F, symTraceBichar A B := by
    rw [Finset.mul_sum]
    calc ∑ B, symTraceBichar A B₀ * symTraceBichar A B
        = ∑ B, symTraceBichar A (B₀ + B) :=
          Finset.sum_congr rfl fun B _ ↦ (symTraceBichar_add_right A B₀ B).symm
      _ = ∑ B, symTraceBichar A B := Equiv.sum_comp (Equiv.addLeft B₀) _
  exact (mul_eq_zero.mp
    (by linear_combination hshift : (symTraceBichar A B₀ - 1) * ∑ B, symTraceBichar A B = 0)
    ).resolve_left (sub_ne_zero.mpr hB₀)

/-- **Exact eigenmatrix evaluation of paired rank-class character sums**: over any finite field
$F$ with $\mathrm{char}(F) \ne 2$ and $q = |F|$, for every $m \in \mathbb{N}$,
$0 \le k \le \lfloor (m + 1) / 2 \rfloor$, and $A \in \mathrm{Sym}_m(F)$,
$S_m(k; A) = P_{c_m(A), k}^{(\lfloor (m + 1) / 2 \rfloor)}(q^2, c_m(q))$. -/
theorem symRankCharSum_eq_delsarteMatrixP {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {m k : ℕ} (hk : k ≤ (m + 1) / 2)
    (A : Matrix.symmSubmodule (Fin m) F) :
    symRankCharSum F m k A =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (symSchemeC (Fintype.card F) m)
        ((m + 1) / 2) (symRankClass F m A).val k : ℝ) : ℂ) := by
  classical
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [symRankCharSum_zero_class, delsarteMatrixP_zero_right]
  | succ m ih =>
    set q := Fintype.card F; set b : ℝ := (q : ℝ) ^ 2
    set c' : ℝ := symSchemeC (q : ℝ) (m + 1); set n' : ℕ := (m + 1 + 1) / 2
    have hq_def : Fintype.card F = q := rfl
    have hb_pow : ∀ u : ℕ, ((b ^ u : ℝ) : ℂ) = (q : ℂ) ^ (2 * u) := fun u ↦ by
      dsimp [b]; push_cast; rw [← pow_mul]
    have hn'_pos : 1 ≤ n' := by dsimp [n']; omega
    have hstep1 : ∀ {A' : Matrix.symmSubmodule (Fin (m + 1)) F}, A'.val.rank < m + 1 →
        ∀ {r : ℕ}, r ≤ n' → symRankCharSum F (m + 1) r A' =
          ((delsarteMatrixP b c' n' (symRankClass F (m + 1) A').val r : ℝ) : ℂ) := by
      intro A' hlt r hr
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · simp
      · obtain ⟨P, d, hP, hdiag, hd⟩ :=
          Matrix.exists_isUnit_transpose_mul_mul_eq_diagonal_of_rank hF A'
        have hd_last : d (Fin.last m) = 0 :=
          not_not.mp (mt (hd (Fin.last m)).mp (by simp [Nat.not_lt.mpr (Nat.le_of_lt_succ hlt)]))
        let A₀ : Matrix.symmSubmodule (Fin m) F :=
          ⟨Matrix.diagonal (d ∘ Fin.castSucc), Matrix.isSymm_diagonal _⟩
        have hcast_eq : Matrix.unitCongrSymmEquiv hP A' = Matrix.symCastUp A₀ := by
          apply Subtype.ext
          rw [Matrix.coe_unitCongrSymmEquiv_apply, Matrix.coe_symCastUp, hdiag]; dsimp [A₀]; ext i j
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp [hd_last]
          · simp [(Fin.castSucc_ne_last _).symm]
          · simp [Fin.castSucc_ne_last]
          · simp [Matrix.diagonal_apply]
        have hrank_A₀ : A₀.val.rank = A'.val.rank := by
          rw [← Matrix.rank_symCastUp hF A₀, ← hcast_eq, Matrix.rank_unitCongrSymmEquiv hP]
        set l := (symRankClass F (m + 1) A').val
        have hl_A₀ : (symRankClass F m A₀).val = l := by simp [l, hrank_A₀]
        have hl_le : l ≤ (m + 1) / 2 := by have := (symRankClass F m A₀).isLt; omega
        rw [← symRankCharSum_unitCongrSymmEquiv hP r A', hcast_eq,
          symRankCharSum_symCastUp hF hr_pos A₀]
        obtain ⟨r₀, rfl⟩ := Nat.exists_eq_add_of_le' hr_pos; simp only [Nat.add_sub_cancel]
        rcases Nat.even_or_odd' m with ⟨t, hm_eq | hm_eq⟩
        · have hn'_t : n' = t + 1 := by dsimp [n']; omega
          have hm_half : (m + 1) / 2 = t := by omega
          have hc_eq : symSchemeC (q : ℝ) m = c' := by
            dsimp [c']; rw [hm_eq, symSchemeC_of_even ⟨t, two_mul t⟩, symSchemeC_of_odd ⟨t, rfl⟩]
          have hterm1 : symRankCharSum F m (r₀ + 1) A₀ =
              ((delsarteMatrixP b c' t l (r₀ + 1) : ℝ) : ℂ) := by
            rcases le_or_gt (r₀ + 1) t with hle | hgt
            · rw [ih (hm_half ▸ hle) A₀, hl_A₀, hm_half, hc_eq]
            · have hrt : r₀ + 1 = t + 1 := by omega
              rw [hrt, symRankCharSum_eq_zero_of_gt F (by omega), delsarteMatrixP_succ_gt]; simp
          have hterm0 : symRankCharSum F m r₀ A₀ = ((delsarteMatrixP b c' t l r₀ : ℝ) : ℂ) := by
            rw [ih (by omega) A₀, hl_A₀, hm_half, hc_eq]
          have hc'_pow : (c' : ℂ) = (q : ℂ) ^ (m + 1) := by
            dsimp [c']; rw [hm_eq, symSchemeC_of_odd ⟨t, rfl⟩]; push_cast; rfl
          rw [hterm1, hterm0, hq_def, hn'_t,
            delsarteMatrixP_step_n b c' (hm_half ▸ hl_le) (by omega : r₀ ≤ t),
            Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub,
            hb_pow (r₀ + 1), hb_pow r₀, hc'_pow]
        · have hn'_t : n' = t + 1 := by dsimp [n']; omega
          have hm_half : (m + 1) / 2 = n' := by omega
          have hc'_scale : c' = b * symSchemeC (q : ℝ) m := by
            dsimp [c', b]
            rw [hm_eq, symSchemeC_of_odd ⟨t, rfl⟩,
              show 2 * t + 1 + 1 = 2 * (t + 1) by ring, symSchemeC_of_even ⟨t + 1, two_mul _⟩]
            ring
          have hbn' : (q : ℂ) ^ (2 * n') = (q : ℂ) ^ (m + 1) := by rw [hn'_t, hm_eq]; ring
          rw [ih (hm_half ▸ hr) A₀, ih (by omega) A₀, hl_A₀, hm_half, hq_def, hc'_scale,
            delsarteMatrixP_scale_c b (symSchemeC (q : ℝ) m) hr l,
            Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub,
            hb_pow (r₀ + 1), hb_pow n', hb_pow r₀, hbn']
    have hr_le : A.val.rank ≤ m + 1 := by simpa using A.val.rank_le_width
    rcases lt_or_eq_of_le hr_le with hlt | hfull
    · exact hstep1 hlt hk
    have hclass_A : (symRankClass F (m + 1) A).val = n' := by rw [symRankClass_val, hfull]
    have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0] at hfull; simp at hfull
    let oneM : Matrix.symmSubmodule (Fin (m + 1)) F := ⟨1, Matrix.one_mem_symmSubmodule⟩
    have h1_rank : oneM.val.rank = m + 1 := by
      change (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F).rank = m + 1
      rw [← Matrix.diagonal_one, Matrix.rank_diagonal, Fintype.card_subtype]; simp
    let C : ℕ → Finset (Matrix.symmSubmodule (Fin (m + 1)) F) := fun j ↦
      Finset.univ.filter fun B ↦ (B.val.rank + 1) / 2 = j
    have hcard_C : ∀ {j : ℕ}, j ≤ n' → ((C j).card : ℂ) = ((delsarteMatrixP b c' n' 0 j : ℝ) : ℂ) :=
      fun {j} hj ↦ by
        have h0 := hstep1 (A' := 0) (by simp) hj
        rw [symRankCharSum_eq_sum] at h0; simpa [C] using h0
    have hdouble : ∀ {r : ℕ}, r < n' →
        ∑ A' ∈ C n', symRankCharSum F (m + 1) r A' =
          ((C n').card : ℂ) * ((delsarteMatrixP b c' n' n' r : ℝ) : ℂ) := by
      intro r hr
      have hswap : ∑ A' ∈ C n', symRankCharSum F (m + 1) r A' =
          ∑ B ∈ C r, symRankCharSum F (m + 1) n' B := by
        simp_rw [symRankCharSum_eq_sum]
        change ∑ A' ∈ C n', ∑ B ∈ C r, symTraceBichar A' B =
          ∑ B ∈ C r, ∑ A' ∈ C n', symTraceBichar B A'
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun B _ ↦
          Finset.sum_congr rfl fun A' _ ↦ symTraceBichar_symm A' B
      have hB_eval : ∀ B ∈ C r, symRankCharSum F (m + 1) n' B =
          ((delsarteMatrixP b c' n' r n' : ℝ) : ℂ) := fun B hB ↦ by
        have hBr : (B.val.rank + 1) / 2 = r := (Finset.mem_filter.mp hB).2
        have hBlt : B.val.rank < m + 1 := by dsimp [n'] at hr; omega
        rw [hstep1 hBlt le_rfl, symRankClass_val, hBr]
      rw [hswap, Finset.sum_congr rfl hB_eval, Finset.sum_const, nsmul_eq_mul,
        hcard_C (Nat.le_of_lt hr), ← Complex.ofReal_mul,
        ← delsarteMatrixP_reciprocity_top b c' (Nat.le_of_lt hr), Complex.ofReal_mul,
        ← hcard_C le_rfl]
    have hlt_eval : ∀ {r : ℕ}, r < n' →
        symRankCharSum F (m + 1) r A = ((delsarteMatrixP b c' n' n' r : ℝ) : ℂ) := by
      intro r hr
      rcases Nat.even_or_odd' (m + 1) with ⟨u, hm1_even | hm1_odd⟩
      · have hu_eq : u = n' := by dsimp [n']; omega
        let S₁ : Finset (Matrix.symmSubmodule (Fin (m + 1)) F) :=
          Finset.univ.filter fun A' ↦ A'.val.rank = 2 * n' - 1
        let S₂ : Finset (Matrix.symmSubmodule (Fin (m + 1)) F) :=
          Finset.univ.filter fun A' ↦ A'.val.rank = 2 * n'
        have hm1_2n : m + 1 = 2 * n' := by omega
        have hCn_union : C n' = S₁ ∪ S₂ := by
          ext A'; simp only [C, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union]
          have hA'le : A'.val.rank ≤ 2 * n' := hm1_2n ▸ (by simpa using A'.val.rank_le_width)
          omega
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hS₁_sum : ∑ A' ∈ S₁, symRankCharSum F (m + 1) r A' =
            (S₁.card : ℂ) * ((delsarteMatrixP b c' n' n' r : ℝ) : ℂ) := by
          have hterm : ∀ A' ∈ S₁, symRankCharSum F (m + 1) r A' =
              ((delsarteMatrixP b c' n' n' r : ℝ) : ℂ) := fun A' hA' ↦ by
            have hrA' : A'.val.rank = 2 * n' - 1 := (Finset.mem_filter.mp hA').2
            rw [hstep1 (by omega) (Nat.le_of_lt hr), symRankClass_val, hrA',
              show (2 * n' - 1 + 1) / 2 = n' by omega]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hconst_2n : ∀ {A' : Matrix.symmSubmodule (Fin (m + 1)) F}, A'.val.rank = m + 1 →
            symRankCharSum F (m + 1) r A' = symRankCharSum F (m + 1) r oneM := by
          intro A' hA'r
          have hgen : ∀ (M : ℕ) (hM : M = 2 * n') (B : Matrix.symmSubmodule (Fin M) F),
              B.val.rank = M →
              symRankCharSum F M r B = symRankCharSum F M r ⟨1, Matrix.one_mem_symmSubmodule⟩ := by
            rintro _ rfl B hBr
            exact symRankCharSum_eq_one_of_rank_eq_two_mul hF hn'_pos hr hBr
          exact hgen (m + 1) hm1_2n A' hA'r
        have hS₂_sum : ∑ A' ∈ S₂, symRankCharSum F (m + 1) r A' =
            (S₂.card : ℂ) * symRankCharSum F (m + 1) r oneM := by
          have hterm : ∀ A' ∈ S₂, symRankCharSum F (m + 1) r A' =
              symRankCharSum F (m + 1) r oneM :=
            fun A' hA' ↦ hconst_2n (hm1_2n.trans (Finset.mem_filter.mp hA').2.symm).symm
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hS₂_ne : (S₂.card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
            ⟨oneM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_rank.trans hm1_2n⟩⟩).ne'
        have hd := hdouble hr
        rw [hCn_union, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj,
          Nat.cast_add, add_mul, hS₁_sum, hS₂_sum] at hd
        rw [hconst_2n hfull, mul_left_cancel₀ hS₂_ne (add_left_cancel hd)]
      · have hm1_odd' : Odd (m + 1) := ⟨u, hm1_odd⟩
        have hconst_Cn : ∀ A' ∈ C n',
            symRankCharSum F (m + 1) r A' = symRankCharSum F (m + 1) r oneM := fun A' hA' ↦ by
          have hA'c : (A'.val.rank + 1) / 2 = n' := (Finset.mem_filter.mp hA').2
          have hA'le : A'.val.rank ≤ m + 1 := by simpa using A'.val.rank_le_width
          exact symRankCharSum_eq_one_of_rank_eq_odd hF hm1_odd' r (by dsimp [n'] at hA'c; omega)
        have hCn_ne : ((C n').card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
            ⟨oneM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1_rank]⟩⟩).ne'
        have hd := hdouble hr
        rw [Finset.sum_congr rfl hconst_Cn, Finset.sum_const, nsmul_eq_mul] at hd
        rw [symRankCharSum_eq_one_of_rank_eq_odd hF hm1_odd' r hfull, mul_left_cancel₀ hCn_ne hd]
    rw [hclass_A]
    rcases lt_or_eq_of_le hk with hlt_k | rfl
    · exact hlt_eval hlt_k
    · have hsumL := sum_symRankCharSum_eq_zero_of_ne_zero hF hA_ne
      change ∑ r ∈ Finset.range (n' + 1), symRankCharSum F (m + 1) r A = 0 at hsumL
      have hsumR : ∑ r ∈ Finset.range (n' + 1),
          ((delsarteMatrixP b c' n' n' r : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_sum, delsarteMatrixP_row_n_sum_zero b c' hn'_pos, Complex.ofReal_zero]
      rw [Finset.sum_range_succ] at hsumL hsumR
      have hinit : ∑ r ∈ Finset.range n', symRankCharSum F (m + 1) r A =
          ∑ r ∈ Finset.range n', ((delsarteMatrixP b c' n' n' r : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun r hr ↦ hlt_eval (Finset.mem_range.mp hr)
      rw [hinit] at hsumL; linear_combination hsumL - hsumR

end CharacterSumEvaluation

/-! ### 3. Egawa's association scheme, formal self-duality, and Singleton equality -/

section EgawaSchemeAndSingleton

/-- Relation adjacency matrices $(A_i)_{i = 0}^{\lfloor (m+1)/2 \rfloor}$ of Egawa's
symmetric-matrix association scheme on `Matrix.symmSubmodule (Fin m) F`. -/
noncomputable def symMatrixSchemeAdj (F : Type*) [Field F] (m : ℕ) (i : Fin ((m + 1) / 2 + 1)) :
    Matrix (Matrix.symmSubmodule (Fin m) F) (Matrix.symmSubmodule (Fin m) F) ℂ :=
  translationSchemeAdj (symRankClass F m) i

theorem symMatrixSchemeAdj_def (F : Type*) [Field F] (m : ℕ) (i : Fin ((m + 1) / 2 + 1)) :
    symMatrixSchemeAdj F m i = translationSchemeAdj (symRankClass F m) i := by rfl

@[simp, grind =] theorem symMatrixSchemeAdj_apply (F : Type*) [Field F] (m : ℕ)
    (i : Fin ((m + 1) / 2 + 1)) (X Y : Matrix.symmSubmodule (Fin m) F) :
    symMatrixSchemeAdj F m i X Y = if symRankClass F m (Y - X) = i then 1 else 0 := by
  rw [symMatrixSchemeAdj_def, translationSchemeAdj_apply]

/-- Primitive spectral idempotents $(E_j)_{j = 0}^{\lfloor (m+1)/2 \rfloor}$ of Egawa's
symmetric-matrix association scheme on `Matrix.symmSubmodule (Fin m) F`. -/
noncomputable def symMatrixSchemeIdempotent (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (j : Fin ((m + 1) / 2 + 1)) :
    Matrix (Matrix.symmSubmodule (Fin m) F) (Matrix.symmSubmodule (Fin m) F) ℂ :=
  translationSchemeIdempotent (symRankClass F m) symTraceBichar j

theorem symMatrixSchemeIdempotent_def (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (j : Fin ((m + 1) / 2 + 1)) : symMatrixSchemeIdempotent F m j =
      translationSchemeIdempotent (symRankClass F m) symTraceBichar j := by rfl

@[simp, grind =] theorem symMatrixSchemeIdempotent_apply (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (j : Fin ((m + 1) / 2 + 1)) (X Y : Matrix.symmSubmodule (Fin m) F) :
    symMatrixSchemeIdempotent F m j X Y = ((Fintype.card (Matrix.symmSubmodule (Fin m) F) : ℂ)⁻¹) *
      ∑ B ∈ Finset.univ.filter (fun B : Matrix.symmSubmodule (Fin m) F ↦ symRankClass F m B = j),
        symTraceBichar B (X - Y) := by
  rw [symMatrixSchemeIdempotent_def, translationSchemeIdempotent_apply]

private lemma sum_filter_symRankClass_eq_delsarteMatrixP {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (m : ℕ) (A : Matrix.symmSubmodule (Fin m) F) (i : Fin ((m + 1) / 2 + 1)) :
    ∑ B ∈ Finset.univ.filter (fun B : Matrix.symmSubmodule (Fin m) F ↦ symRankClass F m B = i),
        symTraceBichar A B = ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
          (symSchemeC (Fintype.card F) m) ((m + 1) / 2) (symRankClass F m A).val i.val : ℝ) : ℂ) :=
  by
  classical
  rw [← symRankCharSum_eq_delsarteMatrixP hF (Nat.lt_succ_iff.mp i.isLt) A, symRankCharSum_eq_sum]
  congr 1; ext B; simp [Fin.ext_iff]

/-- **Egawa's symmetric-matrix association scheme**: over any finite field $F$ with
$\mathrm{char}(F) \ne 2$, `symMatrixSchemeAdj F m` is a symmetric association scheme of class
$\lfloor (m + 1) / 2 \rfloor$ on `Matrix.symmSubmodule (Fin m) F`. -/
theorem isSymmAssociationScheme_symMatrixScheme {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (m : ℕ) :
    IsSymmAssociationScheme (0 : Fin ((m + 1) / 2 + 1)) (symMatrixSchemeAdj F m) :=
  isSymmAssociationScheme_translationScheme_of_bichar (symRankClass_eq_zero_iff F m)
    (symRankClass_neg F m) (symRankClass_surjective F m) symTraceBichar_zero_left
    symTraceBichar_add_left symTraceBichar_symm (symTraceBichar_nondeg hF)
    (fun j i ↦ ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (symSchemeC (Fintype.card F) m)
      ((m + 1) / 2) j.val i.val : ℝ) : ℂ)) (sum_filter_symRankClass_eq_delsarteMatrixP hF m)

private theorem symMatrixScheme_idempotent_data {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (m : ℕ) :
    (isSymmAssociationScheme_symMatrixScheme hF m).1.IsPrimitiveIdempotentBasis 0
      (symMatrixSchemeIdempotent F m) ∧
    (∀ j i, firstEigenmatrix (symMatrixSchemeAdj F m) (symMatrixSchemeIdempotent F m) j i =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (symSchemeC (Fintype.card F) m)
        ((m + 1) / 2) j.val i.val : ℝ) : ℂ)) ∧
    (∀ i j, secondEigenmatrix (symMatrixSchemeAdj F m) (symMatrixSchemeIdempotent F m) j i =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (symSchemeC (Fintype.card F) m)
        ((m + 1) / 2) j.val i.val : ℝ) : ℂ)) :=
  isPrimitiveIdempotentBasis_translationScheme
    (isSymmAssociationScheme_symMatrixScheme hF m)
    (symRankClass_eq_zero_iff F m) (symRankClass_neg F m) (symRankClass_surjective F m)
    symTraceBichar_zero_left symTraceBichar_add_left symTraceBichar_symm symTraceBichar_conj
    (symTraceBichar_nondeg hF)
    (fun j i ↦ ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (symSchemeC (Fintype.card F) m)
      ((m + 1) / 2) j.val i.val : ℝ) : ℂ))
    (sum_filter_symRankClass_eq_delsarteMatrixP hF m)

/-- `symMatrixSchemeIdempotent F m` forms a primitive idempotent basis of Egawa's scheme. -/
theorem isPrimitiveIdempotentBasis_symMatrixScheme {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (m : ℕ) :
    (isSymmAssociationScheme_symMatrixScheme hF m).1.IsPrimitiveIdempotentBasis 0
      (symMatrixSchemeIdempotent F m) :=
  (symMatrixScheme_idempotent_data hF m).1

/-- **First eigenmatrix of Egawa's symmetric-matrix association scheme**:
$P_{j, k} = P_{j, k}^{(\lfloor (m+1)/2 \rfloor)}(q^2, c_m(q))$. -/
theorem firstEigenmatrix_symMatrixScheme {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (m : ℕ) (j k : Fin ((m + 1) / 2 + 1)) :
    firstEigenmatrix (symMatrixSchemeAdj F m) (symMatrixSchemeIdempotent F m) j k =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (symSchemeC (Fintype.card F) m)
        ((m + 1) / 2) j.val k.val : ℝ) : ℂ) := by
  classical
  exact (symMatrixScheme_idempotent_data hF m).2.1 j k

/-- **Second eigenmatrix of Egawa's scheme**:
$Q_{j, k} = P_{j, k}^{(\lfloor (m+1)/2 \rfloor)}(q^2, c_m(q))$. -/
theorem secondEigenmatrix_symMatrixScheme {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (m : ℕ) (j k : Fin ((m + 1) / 2 + 1)) :
    secondEigenmatrix (symMatrixSchemeAdj F m) (symMatrixSchemeIdempotent F m) j k =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (symSchemeC (Fintype.card F) m)
        ((m + 1) / 2) j.val k.val : ℝ) : ℂ) := by
  classical
  exact (symMatrixScheme_idempotent_data hF m).2.2 k j

/-- **Formal self-duality of Egawa's symmetric-matrix association scheme** ($P = Q$). -/
theorem isFormallySelfDual_symMatrixScheme {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (m : ℕ) :
    (isPrimitiveIdempotentBasis_symMatrixScheme hF m).IsFormallySelfDual := by
  ext j k; rw [firstEigenmatrix_symMatrixScheme hF, secondEigenmatrix_symMatrixScheme hF]

/-- **Paired rank-class cardinality formula**:
$|\{B \in \mathrm{Sym}_m(F) \mid c_m(B) = k\}| =
  P_{0, k}^{(\lfloor (m+1)/2 \rfloor)}(q^2, c_m(q))$. -/
theorem card_symRankClass_eq_delsarteMatrixP {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (m : ℕ) (k : Fin ((m + 1) / 2 + 1)) :
    ((Finset.univ.filter fun B : Matrix.symmSubmodule (Fin m) F ↦ symRankClass F m B = k).card :
      ℝ) = delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (symSchemeC (Fintype.card F) m)
        ((m + 1) / 2) 0 k.val := by
  have h := sum_filter_symRankClass_eq_delsarteMatrixP hF m 0 k
  simp only [symTraceBichar_zero_left, Finset.sum_const, nsmul_eq_mul, mul_one,
    symRankClass_zero, Fin.val_zero] at h; exact_mod_cast h

/-- **Valencies of Egawa's scheme**:
$k_k = P_{0, k}^{(\lfloor (m+1)/2 \rfloor)}(q^2, c_m(q))$. -/
theorem valency_symMatrixScheme_eq_delsarteMatrixP {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (m : ℕ) (k : Fin ((m + 1) / 2 + 1)) :
    (valency (symMatrixSchemeAdj F m) k : ℝ) = delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
      (symSchemeC (Fintype.card F) m) ((m + 1) / 2) 0 k.val := by
  classical
  have h0 := (isPrimitiveIdempotentBasis_symMatrixScheme hF m).firstEigenmatrix_j₀ k
  rw [firstEigenmatrix_symMatrixScheme hF m 0 k, Fin.val_zero] at h0; exact_mod_cast h0.symm

private lemma symRankDist_code_cond {F : Type*} [Field F] {m d : ℕ}
    {X : Set (Matrix.symmSubmodule (Fin m) F)}
    (hdist : ∀ A ∈ X, ∀ B ∈ X, A ≠ B → 2 * d - 1 ≤ (A.val - B.val).rank) :
    ∀ A ∈ X, ∀ B ∈ X, A ≠ B → ∀ k : Fin ((m + 1) / 2 + 1),
      1 ≤ k.val → k.val < d → symMatrixSchemeAdj F m k A B ≠ 1 := by
  intro A hA B hB hAB k _ hkd h1; rw [symMatrixSchemeAdj_apply] at h1
  by_cases hck : symRankClass F m (B - A) = k
  · have hu : IsUnit (-1 : Matrix (Fin m) (Fin m) F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp isUnit_one.neg
    have hBA : (B.val - A.val).rank = (A.val - B.val).rank := by
      simpa [neg_sub] using Matrix.rank_mul_eq_right_of_isUnit_det (-1) (A.val - B.val) hu
    have hge := hBA ▸ hdist A hA B hB hAB
    have hkval : ((B.val - A.val).rank + 1) / 2 = k.val := by
      simpa [Submodule.coe_sub] using congr_arg Fin.val hck
    omega
  · rw [ite_neg hck] at h1; exact zero_ne_one h1

/-- **Delsarte--Goethals Singleton bound for symmetric matrix codes**: over $F$ with
$\mathrm{char}(F) \ne 2$, if $1 \le d \le \lfloor (m + 1) / 2 \rfloor$ and distinct
$A, B \in X \subseteq \mathrm{Sym}_m(F)$ satisfy $\mathrm{rank}(A - B) \ge 2d - 1$, then
$|X| \le c_m(|F|)^{\lfloor (m+1)/2 \rfloor - d + 1}$. -/
theorem ncard_le_of_symRankDist_ge {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {m d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ (m + 1) / 2) {X : Set (Matrix.symmSubmodule (Fin m) F)}
    (hdist : ∀ A ∈ X, ∀ B ∈ X, A ≠ B → 2 * d - 1 ≤ (A.val - B.val).rank) :
    (X.ncard : ℝ) ≤ (symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1) := by
  classical
  exact delsarte_singleton_bound (isFormallySelfDual_symMatrixScheme hF m)
    (sq_nonneg (Fintype.card F : ℝ))
    (symSchemeC_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)) m)
    (firstEigenmatrix_symMatrixScheme hF m) hd1 hdn (symRankDist_code_cond hdist)

/-- **Exact inner distribution at Singleton equality for symmetric matrix codes**. -/
theorem innerDist_eq_of_symRankDist_ge_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {m d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ (m + 1) / 2)
    {X : Set (Matrix.symmSubmodule (Fin m) F)}
    (hdist : ∀ A ∈ X, ∀ B ∈ X, A ≠ B → 2 * d - 1 ≤ (A.val - B.val).rank)
    (heq : (X.ncard : ℝ) = (symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1))
    {i : ℕ} (hi : i ≤ (m + 1) / 2 - d) :
    innerDist (symMatrixSchemeAdj F m) X ⟨(m + 1) / 2 - i, by omega⟩ =
      ∑ j ∈ Finset.Icc i ((m + 1) / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((Fintype.card F : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((Fintype.card F : ℝ) ^ 2) j i *
          qBinom ((Fintype.card F : ℝ) ^ 2) ((m + 1) / 2) j *
          ((symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1 - j) - 1) := by
  classical
  exact innerDist_eq_of_delsarte_singleton_eq (isFormallySelfDual_symMatrixScheme hF m)
    (sq_nonneg (Fintype.card F : ℝ))
    (symSchemeC_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)) m)
    (firstEigenmatrix_symMatrixScheme hF m) hd1 hdn (symRankDist_code_cond hdist) heq hi

/-- **Paired rank enumerator for subtraction-closed codes attaining Singleton equality** (`Set`
form). -/
theorem ncard_rank_mem_of_symRankDist_ge_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {m d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ (m + 1) / 2)
    {X : Set (Matrix.symmSubmodule (Fin m) F)} (hsub : ∀ A ∈ X, ∀ B ∈ X, A - B ∈ X)
    (hdist : ∀ A ∈ X, ∀ B ∈ X, A ≠ B → 2 * d - 1 ≤ (A.val - B.val).rank)
    (heq : (X.ncard : ℝ) = (symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1))
    {i : ℕ} (hi : i ≤ (m + 1) / 2 - d) :
    ({B ∈ X | B.val.rank = 2 * ((m + 1) / 2 - i) - 1 ∨
        B.val.rank = 2 * ((m + 1) / 2 - i)}.ncard : ℝ) =
      ∑ j ∈ Finset.Icc i ((m + 1) / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((Fintype.card F : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((Fintype.card F : ℝ) ^ 2) j i *
          qBinom ((Fintype.card F : ℝ) ^ 2) ((m + 1) / 2) j *
          ((symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1 - j) - 1) := by
  classical
  set n := (m + 1) / 2; let k : Fin (n + 1) := ⟨n - i, by omega⟩
  have hk1 : 1 ≤ k.val := by dsimp [k]; omega
  have hc_pos : 0 < (symSchemeC (Fintype.card F) m) ^ (n - d + 1) :=
    pow_pos (symSchemeC_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)) m) _
  obtain ⟨A₀, hA₀⟩ : X.Nonempty :=
    Set.nonempty_of_ncard_ne_zero fun h0 ↦ hc_pos.ne (by simpa [h0] using heq)
  have h0_mem : (0 : Matrix.symmSubmodule (Fin m) F) ∈ X := sub_self A₀ ▸ hsub A₀ hA₀ A₀ hA₀
  have hadd_mem : ∀ C ∈ X, ∀ A ∈ X, C + A ∈ X := fun C hC A hA ↦ by
    simpa [sub_neg_eq_add] using hsub C hC (-A) (by simpa using hsub 0 h0_mem A hA)
  rw [← innerDist_eq_of_symRankDist_ge_eq hF hd1 hdn hdist heq hi,
    innerDist_of_nonempty (symMatrixSchemeAdj F m) ⟨A₀, hA₀⟩ k]
  let FX : Finset (Matrix.symmSubmodule (Fin m) F) := Finset.univ.filter (· ∈ X)
  let FK : Finset (Matrix.symmSubmodule (Fin m) F) :=
    Finset.univ.filter fun C ↦ C ∈ X ∧ symRankClass F m C = k
  have hFX_card : (FX.card : ℝ) = (X.ncard : ℝ) := by
    congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext A; simp [FX]
  have hFK_card : FK.card =
      {B ∈ X | B.val.rank = 2 * (n - i) - 1 ∨ B.val.rank = 2 * (n - i)}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext B
    simp only [FK, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ symRankClass_eq_iff_of_one_le hk1 B
  have hpair_card :
      (Finset.univ.filter fun p : Matrix.symmSubmodule (Fin m) F × Matrix.symmSubmodule (Fin m) F ↦
        p.1 ∈ X ∧ p.2 ∈ X ∧ symMatrixSchemeAdj F m k p.1 p.2 = 1).card = (FX ×ˢ FK).card :=
    Finset.card_nbij (fun p ↦ (p.1, p.2 - p.1))
      (fun p hp ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hp; rcases hp.2 with ⟨hp1, hp2, hAdj⟩
        rw [symMatrixSchemeAdj_apply] at hAdj
        have hck : symRankClass F m (p.2 - p.1) = k := by
          by_contra hne; rw [ite_neg hne] at hAdj; exact zero_ne_one hAdj
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub p.2 hp2 p.1 hp1, hck⟩⟩))
      (fun p₁ _ p₂ _ h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext h1 (by rw [← sub_add_cancel p₁.2 p₁.1, h2, h1, sub_add_cancel]))
      (fun q hq ↦ by
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hq) with ⟨hq1, hq2⟩
        have h1X := (Finset.mem_filter.mp hq1).2
        rcases (Finset.mem_filter.mp hq2).2 with ⟨h2X, h2k⟩
        refine ⟨(q.1, q.2 + q.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h1X, hadd_mem q.2 h2X q.1 h1X, ?_⟩),
          Prod.ext rfl (add_sub_cancel_right q.2 q.1)⟩
        rw [symMatrixSchemeAdj_apply, add_sub_cancel_right, ite_pos h2k])
  have hX_pos : (0 : ℝ) < (X.ncard : ℝ) := heq ▸ hc_pos
  rw [hpair_card, Finset.card_product, Nat.cast_mul, hFX_card, hFK_card,
    mul_div_cancel_left₀ _ hX_pos.ne']

/-- **Paired rank enumerator for subtraction-closed `Finset` codes attaining Singleton equality**.
-/
theorem card_filter_rank_mem_of_symRankDist_ge_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {m d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ (m + 1) / 2)
    {X : Finset (Matrix.symmSubmodule (Fin m) F)} (hsub : ∀ A ∈ X, ∀ B ∈ X, A - B ∈ X)
    (hdist : ∀ A ∈ X, ∀ B ∈ X, A ≠ B → 2 * d - 1 ≤ (A.val - B.val).rank)
    (heq : (X.card : ℝ) = (symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1))
    {i : ℕ} (hi : i ≤ (m + 1) / 2 - d)
    [DecidablePred fun B : Matrix.symmSubmodule (Fin m) F ↦
      B.val.rank = 2 * ((m + 1) / 2 - i) - 1 ∨ B.val.rank = 2 * ((m + 1) / 2 - i)] :
    ((X.filter fun B ↦ B.val.rank = 2 * ((m + 1) / 2 - i) - 1 ∨
        B.val.rank = 2 * ((m + 1) / 2 - i)).card : ℝ) =
      ∑ j ∈ Finset.Icc i ((m + 1) / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((Fintype.card F : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((Fintype.card F : ℝ) ^ 2) j i *
          qBinom ((Fintype.card F : ℝ) ^ 2) ((m + 1) / 2) j *
          ((symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1 - j) - 1) := by
  have heq' : ((X : Set (Matrix.symmSubmodule (Fin m) F)).ncard : ℝ) =
      (symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1) := by rwa [Set.ncard_coe_finset]
  have hncard := ncard_rank_mem_of_symRankDist_ge_eq hF hd1 hdn hsub hdist heq' hi
  have hcoe : ({B ∈ (X : Set (Matrix.symmSubmodule (Fin m) F)) |
      B.val.rank = 2 * ((m + 1) / 2 - i) - 1 ∨ B.val.rank = 2 * ((m + 1) / 2 - i)}).ncard =
      (X.filter fun B ↦ B.val.rank = 2 * ((m + 1) / 2 - i) - 1 ∨
        B.val.rank = 2 * ((m + 1) / 2 - i)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext B; simp
  rwa [hcoe] at hncard

/-- **Paired rank enumerator for $F$-linear subspaces attaining Singleton equality**. -/
theorem card_filter_rank_mem_submodule_of_symRankDist_ge_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {m d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ (m + 1) / 2)
    (W : Submodule F (Matrix.symmSubmodule (Fin m) F))
    (hrank : ∀ A ∈ W, A ≠ 0 → 2 * d - 1 ≤ A.val.rank)
    (heq : ((W : Set (Matrix.symmSubmodule (Fin m) F)).ncard : ℝ) =
      (symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1))
    {i : ℕ} (hi : i ≤ (m + 1) / 2 - d) :
    ({B ∈ (W : Set (Matrix.symmSubmodule (Fin m) F)) |
        B.val.rank = 2 * ((m + 1) / 2 - i) - 1 ∨ B.val.rank = 2 * ((m + 1) / 2 - i)}.ncard : ℝ) =
      ∑ j ∈ Finset.Icc i ((m + 1) / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((Fintype.card F : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((Fintype.card F : ℝ) ^ 2) j i *
          qBinom ((Fintype.card F : ℝ) ^ 2) ((m + 1) / 2) j *
          ((symSchemeC (Fintype.card F) m) ^ ((m + 1) / 2 - d + 1 - j) - 1) :=
  ncard_rank_mem_of_symRankDist_ge_eq hF hd1 hdn (fun _ hA _ hB ↦ W.sub_mem hA hB)
    (fun A hA B hB hAB ↦ by
      simpa [Submodule.coe_sub] using hrank (A - B) (W.sub_mem hA hB) (sub_ne_zero.mpr hAB)) heq hi

end EgawaSchemeAndSingleton

/-! ### 4. Witness on $\mathrm{Sym}_3(\mathbb{Z}/3\mathbb{Z})$ and characteristic-$2$ sharpness -/

section WitnessAndSharpness

/-- **Concrete witness on $\mathrm{Sym}_3(\mathbb{Z}/3\mathbb{Z})$**: verifies the $2$-class
formally self-dual symmetric association scheme on $3^6 = 729$ vertices, valencies
$(1, 260, 468)$, and Singleton-equality inner distribution $(a_1, a_2) = (260, 468)$ on `Set.univ`
at $d = 1$. -/
theorem symMatrixScheme_zmod_three_witness :
    ∃ (hsym : IsSymmAssociationScheme (0 : Fin 3) (symMatrixSchemeAdj (ZMod 3) 3))
      (hBasis : hsym.1.IsPrimitiveIdempotentBasis 0 (symMatrixSchemeIdempotent (ZMod 3) 3)),
      hBasis.IsFormallySelfDual ∧
      Fintype.card (Matrix.symmSubmodule (Fin 3) (ZMod 3)) = 729 ∧
      valency (symMatrixSchemeAdj (ZMod 3) 3) 0 = 1 ∧
      valency (symMatrixSchemeAdj (ZMod 3) 3) 1 = 260 ∧
      valency (symMatrixSchemeAdj (ZMod 3) 3) 2 = 468 ∧
      innerDist (symMatrixSchemeAdj (ZMod 3) 3)
        (Set.univ : Set (Matrix.symmSubmodule (Fin 3) (ZMod 3))) 1 = 260 ∧
      innerDist (symMatrixSchemeAdj (ZMod 3) 3)
        (Set.univ : Set (Matrix.symmSubmodule (Fin 3) (ZMod 3))) 2 = 468 := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : Fintype.card (Matrix.symmSubmodule (Fin 3) (ZMod 3)) = 729 := by
    rw [Matrix.fintypeCard_symmSubmodule, ZMod.card]; norm_num
  have hc3 : symSchemeC (Fintype.card (ZMod 3) : ℝ) 3 = 27 := by
    rw [ZMod.card, symSchemeC_of_odd (m := 3) ⟨1, rfl⟩]; norm_num
  have hq21 : qBinom (9 : ℝ) 2 1 = 10 := by
    simp only [qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ]; norm_num
  have hval : ∀ k : Fin 3, (valency (symMatrixSchemeAdj (ZMod 3) 3) k : ℝ) =
      delsarteMatrixP 9 27 2 0 k.val := fun k ↦ by
    have hv := valency_symMatrixScheme_eq_delsarteMatrixP hchar 3 k
    rw [hc3, ZMod.card] at hv; norm_num at hv; exact hv
  have hv0 : valency (symMatrixSchemeAdj (ZMod 3) 3) 0 = 1 := by
    have h := hval 0; simp only [Fin.val_zero, delsarteMatrixP_zero_right] at h; exact_mod_cast h
  have hv1 : valency (symMatrixSchemeAdj (ZMod 3) 3) 1 = 260 := by
    have h := hval 1
    simp only [Fin.val_one, delsarteMatrixP_zero_left, Finset.prod_range_one, pow_zero, hq21] at h
    norm_num at h; exact_mod_cast h
  have hv2 : valency (symMatrixSchemeAdj (ZMod 3) 3) 2 = 468 := by
    have h := hval 2
    simp only [Fin.val_two, delsarteMatrixP_zero_left, qBinom_self, one_mul,
      Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one] at h
    norm_num at h; exact_mod_cast h
  have hdist : ∀ A ∈ (Set.univ : Set (Matrix.symmSubmodule (Fin 3) (ZMod 3))),
      ∀ B ∈ (Set.univ : Set (Matrix.symmSubmodule (Fin 3) (ZMod 3))),
        A ≠ B → 2 * 1 - 1 ≤ (A.val - B.val).rank := fun A _ B _ hAB ↦ by
    have hne0 := mt (symRankClass_eq_zero_iff (ZMod 3) 3 (A - B)).mp (sub_ne_zero.mpr hAB)
    have hval_ne : ((A.val - B.val).rank + 1) / 2 ≠ 0 := by
      simpa [Fin.ext_iff, Submodule.coe_sub] using hne0
    omega
  have huniv_card : ((Set.univ : Set (Matrix.symmSubmodule (Fin 3) (ZMod 3))).ncard : ℝ) =
      (symSchemeC (Fintype.card (ZMod 3)) 3) ^ ((3 + 1) / 2 - 1 + 1) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard, hc3]; norm_num
  have ha2 := innerDist_eq_of_symRankDist_ge_eq hchar (d := 1) (by omega) (by omega)
    hdist huniv_card (i := 0) (by omega)
  rw [hc3] at ha2
  simp only [Nat.sub_zero, show (3 + 1) / 2 - 1 = 1 by omega, ZMod.card, Nat.cast_ofNat] at ha2
  rw [show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide)] at ha2
  simp only [Nat.sub_zero, pow_zero, pow_one, choose_zero_two, choose_one_two,
    qBinom_zero_right, qBinom_self] at ha2
  norm_num at ha2; rw [hq21] at ha2; norm_num at ha2
  have ha1 := innerDist_eq_of_symRankDist_ge_eq hchar (d := 1) (by omega) (by omega)
    hdist huniv_card (i := 1) (by omega)
  rw [hc3] at ha1
  simp only [show (3 + 1) / 2 - 1 = 1 by omega, ZMod.card, Nat.cast_ofNat, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, pow_zero, choose_zero_two, qBinom_self] at ha1
  norm_num at ha1; rw [hq21] at ha1; norm_num at ha1
  exact ⟨isSymmAssociationScheme_symMatrixScheme hchar 3,
    isPrimitiveIdempotentBasis_symMatrixScheme hchar 3,
    isFormallySelfDual_symMatrixScheme hchar 3, hcard, hv0, hv1, hv2, ha1, ha2⟩

/-- **Characteristic-$2$ sharpness counterexample**: over $\mathbb{Z}/2\mathbb{Z}$
($\mathrm{char}(F) = 2$), the nonzero symmetric matrix
$E_{0,1} + E_{1,0} \in \mathrm{Sym}_2(\mathbb{Z}/2\mathbb{Z})$ satisfies $\chi(A, B) = 1$ for
*every* $B \in \mathrm{Sym}_2(\mathbb{Z}/2\mathbb{Z})$, showing `hF : ringChar F ≠ 2` is sharp. -/
theorem exists_ne_zero_symTraceBichar_eq_one_zmod_two :
    ∃ A : Matrix.symmSubmodule (Fin 2) (ZMod 2),
      A ≠ 0 ∧ ∀ B : Matrix.symmSubmodule (Fin 2) (ZMod 2), symTraceBichar A B = 1 := by
  let A : Matrix.symmSubmodule (Fin 2) (ZMod 2) := ⟨Matrix.single 0 1 1 + Matrix.single 1 0 1, by
    rw [Matrix.mem_symmSubmodule_iff, Matrix.transpose_add, Matrix.transpose_single,
      Matrix.transpose_single, add_comm]⟩
  refine ⟨A, fun h0 ↦ ?_, fun B ↦ ?_⟩
  · have h01 : A.val 0 1 = 0 := by rw [h0]; rfl
    revert h01; decide
  · have hBsymm : B.val 1 0 = B.val 0 1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun B.property 0) 1
    have htr : Matrix.trace (A.val * B.val) = 0 := by
      simp only [A, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.add_apply, Matrix.single_apply, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, true_and, false_and, and_false, zero_add,
        add_zero, one_mul, zero_mul, hBsymm]
      exact (by decide : ∀ x : ZMod 2, x + x = 0) (B.val 0 1)
    rw [symTraceBichar_def, htr, AddChar.map_zero_eq_one]

end WitnessAndSharpness

end AssociationScheme
