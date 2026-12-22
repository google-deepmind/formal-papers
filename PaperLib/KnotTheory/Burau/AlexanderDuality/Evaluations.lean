module

public import PaperLib.KnotTheory.Braid.HalfTwist
public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks
public import TauCeti.KnotTheory.Burau.Normalization

import PaperLib.KnotTheory.Burau.AlexanderDuality.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Closed-Braid Burau–Alexander Evaluations and Determinant-Specialization Inequivalence

This module establishes division-free closed-form geometric evaluations of the unnormalized and
Markov-normalized Burau–Alexander invariants (`TauCeti.MarkovBraid.burauAlexander` and
`TauCeti.MarkovBraid.normalizedBurauAlexander`) on all two-strand torus braids
`TauCeti.MarkovBraid.twoStrand`, explicit evaluations on the Hopf links, trefoils, granny and
square knots, figure-eight braid, and Borromean rings braid, and determinant-specialization
($s^2 = -1$) Markov inequivalence theorems over arbitrary commutative rings.

## Main declarations

- **Two-strand torus links**: `TauCeti.MarkovBraid.one_add_mul_burauAlexander_twoStrand`,
  `TauCeti.MarkovBraid.add_inv_mul_normalizedBurauAlexander_twoStrand`,
  `TauCeti.MarkovBraid.burauAlexander_twoStrand_natCast`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_twoStrand_odd`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_twoStrand_even`.
- **Classical closed braids**: `TauCeti.MarkovBraid.normalizedBurauAlexander_twoStrand_two`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_twoStrand_neg_two`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_twoStrand_three`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_twoStrand_neg_three`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_grannyKnot`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_squareKnot`,
  `TauCeti.MarkovBraid.burauAlexander_figureEightBraid`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_figureEightBraid`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_figureEightBraid_eq_one_sub_sq`,
  `TauCeti.MarkovBraid.burauAlexander_borromeanBraid`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_borromeanBraid`.
- **Determinant specialization and Markov inequivalence**:
  `TauCeti.MarkovBraid.normalizedBurauAlexander_twoStrand_odd_of_sq_eq_neg_one`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_figureEightBraid_of_sq_eq_neg_one`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_borromeanBraid_of_sq_eq_neg_one`,
  `TauCeti.MarkovBraid.not_markovEquiv_twoStrand_odd_of_ne`,
  `TauCeti.MarkovBraid.not_markovEquiv_figureEightBraid_twoStrand_odd`,
  `TauCeti.MarkovBraid.not_markovEquiv_borromeanBraid_disjointUnion`,
  `TauCeti.MarkovQuotient.toMarkovQuotient_twoStrand_odd_injective`,
  `TauCeti.MarkovQuotient.toMarkovQuotient_figureEightBraid_ne_twoStrand_odd`,
  `TauCeti.MarkovQuotient.toMarkovQuotient_borromeanBraid_ne_mul`.

## References

* Anwesh Ray, *On the distribution of Alexander polynomials in certain families of closed
  braids*, arXiv:2212.10689 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open scoped BigOperators Matrix

namespace TauCeti

open PaperLib

/-! ### Two-strand torus links, classical closed braids, and determinant specialization -/

namespace MarkovBraid
open BraidGroup KnotTheory

section TwoStrandAndClassical
variable {R : Type*} [CommRing R]

private lemma burauMatrix_mulVec_burauCol_self {n : ℕ} (t : R) (i : Fin (n - 1)) :
    burauMatrix (n := n) t i *ᵥ burauCol (n := n) t i = (-t) • burauCol (n := n) t i := by
  rw [burauMatrix_mulVec, burauRow_dotProduct_burauCol_self]; module

private lemma burau_two_sigma_zpow_mulVec_burauCol (k : ℤ) (t : Rˣ) :
    (burau 2 t (sigma 0 ^ k) : Matrix (Fin 2) (Fin 2) R) *ᵥ burauCol (n := 2) (t : R) 0 =
      (((-t) ^ k : Rˣ) : R) • burauCol (n := 2) (t : R) 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, burau_sigma, coe_burauGL,
      burauMatrix_mulVec_burauCol_self, Matrix.mulVec_smul, ih, smul_smul, zpow_add_one,
      Units.val_mul, Units.val_neg, mul_comm]
  | pred k ih =>
    have hstep : (burau 2 t (sigma 0)⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ
        burauCol (n := 2) (t : R) 0 = (((-t)⁻¹ : Rˣ) : R) • burauCol (n := 2) (t : R) 0 := by
      have h1 : (burau 2 t (sigma 0)⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ
          ((-(t : R)) • burauCol (n := 2) (t : R) 0) = burauCol (n := 2) (t : R) 0 := by
        rw [← burauMatrix_mulVec_burauCol_self, ← coe_burauGL (t := t), ← burau_sigma,
          Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.one_mulVec]
      rw [Matrix.mulVec_smul] at h1
      have hinv : (((-t)⁻¹ : Rˣ) : R) * -(t : R) = 1 := by
        simpa only [Units.val_mul, Units.val_neg, Units.val_one] using
          congrArg Units.val (inv_mul_cancel (-t))
      calc _ = ((((-t)⁻¹ : Rˣ) : R) * -(t : R)) •
            ((burau 2 t (sigma 0)⁻¹ : Matrix (Fin 2) (Fin 2) R) *ᵥ
              burauCol (n := 2) (t : R) 0) := by rw [hinv, one_smul]
        _ = _ := by rw [mul_smul, h1]
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      hstep, Matrix.mulVec_smul, ih, smul_smul, zpow_add, zpow_neg_one, Units.val_mul, mul_comm]

private lemma strand_two_zero :
    strand (n := 2) 0 = 0 ∧ strandSucc (n := 2) 0 = 1 :=
  ⟨Fin.ext (by simp [val_strand]), Fin.ext (by simp [val_strandSucc])⟩

/-- **Division-free two-strand torus identity for the unnormalized Burau–Alexander corner minor**:
$(1 + t) \, \Delta^{\mathrm{Bur}}(\beta_2(m); t) = t ((-t)^m - 1)$ for all $m \in \mathbb{Z}$. -/
theorem one_add_mul_burauAlexander_twoStrand (m : ℤ) (t : Rˣ) :
    (1 + (t : R)) * (twoStrand m).burauAlexander t =
      (t : R) * ((((-t) ^ m : Rˣ) : R) - 1) := by
  obtain ⟨hs0, hs1⟩ := strand_two_zero
  have he0 : ((1 + (t : R)) • (Pi.single 0 1 : Fin 2 → R)) =
      (1 : Fin 2 → R) + burauCol (n := 2) (t : R) 0 := by
    ext k; fin_cases k <;> simp [burauCol_apply, hs0, hs1]
  have hv := congrFun (show (burau 2 t (sigma 0 ^ m) : Matrix (Fin 2) (Fin 2) R) *ᵥ
      ((1 + (t : R)) • (Pi.single 0 1 : Fin 2 → R)) =
      (1 : Fin 2 → R) + (((-t) ^ m : Rˣ) : R) • burauCol (n := 2) (t : R) 0 by
    rw [he0, Matrix.mulVec_add, burau_mulVec_one, burau_two_sigma_zpow_mulVec_burauCol]) 0
  rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
    burauCol_apply, hs0, hs1] at hv
  simp only [↓reduceIte, show ¬ ((0 : Fin 2) = 1) by decide, sub_zero] at hv
  rw [twoStrand_def, burauAlexander_def]; dsimp only
  rw [Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
    show (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 from rfl, ite_eq_left rfl]
  linear_combination hv

/-- **Division-free two-strand torus identity for the Markov-normalized Burau–Alexander
invariant**: $(s + s^{-1}) \, \widetilde{\Delta}^{\mathrm{Bur}}(\beta_2(m); s) =
s^{-m} - (-1)^m s^m$ for every $m \in \mathbb{Z}$. -/
theorem add_inv_mul_normalizedBurauAlexander_twoStrand (m : ℤ) (s : Rˣ) :
    ((s : R) + ((s⁻¹ : Rˣ) : R)) * (twoStrand m).normalizedBurauAlexander s =
      ((s ^ (-m) : Rˣ) : R) - (((-1 : Rˣ) ^ m : Rˣ) : R) * ((s ^ m : Rˣ) : R) := by
  have h1 : (s : R) + ((s⁻¹ : Rˣ) : R) = ((s⁻¹ : Rˣ) : R) * (1 + ((s ^ 2 : Rˣ) : R)) := by
    rw [Units.val_pow_eq_pow_val, sq, mul_add, mul_one, ← mul_assoc, Units.inv_mul, one_mul,
      add_comm]
  rw [twoStrand_def, normalizedBurauAlexander_def]; dsimp only
  rw [map_zpow, exponentSum_sigma, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one, ← twoStrand_def]
  have hmul := one_add_mul_burauAlexander_twoStrand m (s ^ 2)
  have hlhs : ((s : R) + ((s⁻¹ : Rˣ) : R)) *
      ((-1 : R) ^ 1 * ((s ^ (-(m + (1 : ℕ))) : Rˣ) : R) *
        (twoStrand m).burauAlexander (s ^ 2)) =
      -(((s⁻¹ : Rˣ) : R) * ((s ^ (-(m + 1)) : Rˣ) : R) *
        ((1 + ((s ^ 2 : Rˣ) : R)) * (twoStrand m).burauAlexander (s ^ 2))) := by
    rw [h1, Nat.cast_one, pow_one]; ring
  rw [hlhs, hmul]
  have hs_sq : s ^ 2 = s ^ (2 : ℤ) := by rw [zpow_two, sq]
  have hneg : ((-(s ^ 2)) ^ m : Rˣ) = (-1 : Rˣ) ^ m * s ^ (2 * m) := by
    rw [show -(s ^ 2 : Rˣ) = (-1 : Rˣ) * s ^ 2 by simp, mul_zpow, hs_sq, ← zpow_mul]
  have hs1 : ((s⁻¹ : Rˣ) : R) * ((s ^ (-(m + 1)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) =
      ((s ^ (-m) : Rˣ) : R) := by
    rw [← zpow_neg_one, hs_sq, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2; omega
  have hs2 : ((s ^ (-m) : Rˣ) : R) * ((s ^ (2 * m) : Rˣ) : R) = ((s ^ m : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add, show -m + 2 * m = m by omega]
  rw [hneg, Units.val_mul]
  calc -(((s⁻¹ : Rˣ) : R) * ((s ^ (-(m + 1)) : Rˣ) : R) *
        (((s ^ 2 : Rˣ) : R) * ((((-1 : Rˣ) ^ m : Rˣ) : R) * ((s ^ (2 * m) : Rˣ) : R) - 1)))
      = -((((s⁻¹ : Rˣ) : R) * ((s ^ (-(m + 1)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R)) *
          ((((-1 : Rˣ) ^ m : Rˣ) : R) * ((s ^ (2 * m) : Rˣ) : R) - 1)) := by ring
    _ = -(((s ^ (-m) : Rˣ) : R) * ((((-1 : Rˣ) ^ m : Rˣ) : R) * ((s ^ (2 * m) : Rˣ) : R) - 1)) := by
          rw [hs1]
    _ = ((s ^ (-m) : Rˣ) : R) -
          (((-1 : Rˣ) ^ m : Rˣ) : R) * (((s ^ (-m) : Rˣ) : R) * ((s ^ (2 * m) : Rˣ) : R)) := by
          ring
    _ = ((s ^ (-m) : Rˣ) : R) - (((-1 : Rˣ) ^ m : Rˣ) : R) * ((s ^ m : Rˣ) : R) := by rw [hs2]

/-- **Explicit division-free geometric-sum formula for `twoStrand k` ($k \in \mathbb{N}$)**:
$\Delta^{\mathrm{Bur}}(\beta_2(k); t) = -t \sum_{j = 0}^{k - 1} (-t)^j$. -/
theorem burauAlexander_twoStrand_natCast (k : ℕ) (t : Rˣ) :
    (twoStrand (k : ℤ)).burauAlexander t =
      -(t : R) * ∑ j ∈ Finset.range k, (-(t : R)) ^ j := by
  obtain ⟨hs0, hs1⟩ := strand_two_zero
  have hv : ∀ m : ℕ,
      (burau 2 t (sigma 0 ^ m) : Matrix (Fin 2) (Fin 2) R) *ᵥ (Pi.single 0 1 : Fin 2 → R) =
        (Pi.single 0 1 : Fin 2 → R) -
          (∑ j ∈ Finset.range m, (-(t : R)) ^ j) • burauCol (n := 2) (t : R) 0 := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, map_one, Units.val_one, Matrix.one_mulVec]; simp
    | succ m ih =>
      have he0 : (burauMatrix (n := 2) (t : R) 0) *ᵥ (Pi.single 0 1 : Fin 2 → R) =
          (Pi.single 0 1 : Fin 2 → R) - burauCol (n := 2) (t : R) 0 := by
        rw [burauMatrix_mulVec]
        have hdot : burauRow R (n := 2) 0 ⬝ᵥ (Pi.single 0 1 : Fin 2 → R) = 1 := by
          simp [burauRow_apply, hs0, hs1]
        rw [hdot, one_smul]
      have hcol_m := burau_two_sigma_zpow_mulVec_burauCol (m : ℤ) t
      rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg] at hcol_m
      rw [pow_succ, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, burau_sigma, coe_burauGL, he0,
        Matrix.mulVec_sub, ih, hcol_m, Finset.sum_range_succ]
      ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hv0 := congrFun (hv k) 0
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.smul_apply, smul_eq_mul, burauCol_apply, hs0, hs1] at hv0
  simp only [↓reduceIte, show ¬ ((0 : Fin 2) = 1) by decide, sub_zero] at hv0
  rw [twoStrand_def, zpow_natCast, burauAlexander_def]; dsimp only
  rw [Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
    show (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 from rfl, ite_eq_left rfl, hv0]; ring

/-- **Division-free closed-form evaluation of odd two-strand torus knots**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_2(2k + 1); s) =
\sum_{j = 0}^{2k} (-1)^j s^{2k - 2j}$. -/
theorem normalizedBurauAlexander_twoStrand_odd (k : ℕ) (s : Rˣ) :
    (twoStrand (2 * (k : ℤ) + 1)).normalizedBurauAlexander s =
      ∑ j ∈ Finset.range (2 * k + 1),
        (-1 : R) ^ j * ((s ^ (2 * (k : ℤ) - 2 * (j : ℤ)) : Rˣ) : R) := by
  have hk : (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hk, twoStrand_def, normalizedBurauAlexander_def]; dsimp only
  rw [map_zpow, exponentSum_sigma, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one,
    ← twoStrand_def, burauAlexander_twoStrand_natCast, pow_one, Nat.cast_one]
  have hlhs : (-1 : R) * ((s ^ (-(((2 * k + 1 : ℕ) : ℤ) + 1)) : Rˣ) : R) *
      (-((s ^ 2 : Rˣ) : R) * ∑ j ∈ Finset.range (2 * k + 1), (-((s ^ 2 : Rˣ) : R)) ^ j) =
      ((s ^ (-2 * (k : ℤ)) : Rˣ) : R) *
        ∑ j ∈ Finset.range (2 * k + 1), (-((s ^ 2 : Rˣ) : R)) ^ j := by
    have hs : ((s ^ (-(((2 * k + 1 : ℕ) : ℤ) + 1)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) =
        ((s ^ (-2 * (k : ℤ)) : Rˣ) : R) := by
      rw [← zpow_natCast s 2, ← Units.val_mul, ← zpow_add]; congr 2; push_cast; omega
    calc _ = (((s ^ (-(((2 * k + 1 : ℕ) : ℤ) + 1)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R)) *
          ∑ j ∈ Finset.range (2 * k + 1), (-((s ^ 2 : Rˣ) : R)) ^ j := by ring
      _ = _ := by rw [hs]
  rw [hlhs, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show 2 * k + 1 - 1 - j = 2 * k - j from rfl]
  have hpow : (-((s ^ 2 : Rˣ) : R)) ^ (2 * k - j) =
      (-1 : R) ^ j * ((s ^ (2 * ((2 * k - j : ℕ) : ℤ)) : Rˣ) : R) := by
    have hsign : (-1 : R) ^ (2 * k - j) = (-1 : R) ^ j := by
      have h1 : (-1 : R) ^ (2 * k - j) * (-1 : R) ^ j = 1 := by
        rw [← pow_add, show 2 * k - j + j = 2 * k by omega, pow_mul]; norm_num
      have h2 : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination (-1 : R) ^ j * h1 - (-1 : R) ^ (2 * k - j) * h2
    rw [show -((s ^ 2 : Rˣ) : R) = (-1 : R) * ((s ^ 2 : Rˣ) : R) by ring, mul_pow, hsign,
      ← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [hpow, mul_left_comm, ← Units.val_mul, ← zpow_add]; congr 3; omega

/-- **Division-free closed-form evaluation of even two-strand torus links**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_2(2k); s) =
(s^{-1} - s) \sum_{j = 0}^{k - 1} s^{4j + 2 - 2k}$. -/
theorem normalizedBurauAlexander_twoStrand_even (k : ℕ) (s : Rˣ) :
    (twoStrand (2 * (k : ℤ))).normalizedBurauAlexander s =
      (((s⁻¹ : Rˣ) : R) - (s : R)) *
        ∑ j ∈ Finset.range k, ((s ^ (4 * (j : ℤ) + 2 - 2 * (k : ℤ)) : Rˣ) : R) := by
  have hk : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; rfl
  rw [hk, twoStrand_def, normalizedBurauAlexander_def]; dsimp only
  rw [map_zpow, exponentSum_sigma, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one,
    ← twoStrand_def, burauAlexander_twoStrand_natCast, pow_one, Nat.cast_one]
  have hpair : ∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * m), (-((s ^ 2 : Rˣ) : R)) ^ j) =
        (1 - ((s ^ 2 : Rˣ) : R)) * ∑ j ∈ Finset.range m, ((s ^ 2 : Rˣ) : R) ^ (2 * j) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, mul_add]
      have heven : (-((s ^ 2 : Rˣ) : R)) ^ (2 * m) = ((s ^ 2 : Rˣ) : R) ^ (2 * m) := by
        rw [pow_mul, neg_sq, pow_mul]
      have hodd : (-((s ^ 2 : Rˣ) : R)) ^ (2 * m + 1) =
          -((s ^ 2 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) ^ (2 * m) := by
        rw [pow_succ', heven]
      rw [heven, hodd]; ring
  rw [hpair k]
  have hfactor : (-1 : R) * ((s ^ (-(((2 * k : ℕ) : ℤ) + 1)) : Rˣ) : R) *
      (-((s ^ 2 : Rˣ) : R) * ((1 - ((s ^ 2 : Rˣ) : R)) *
        ∑ j ∈ Finset.range k, ((s ^ 2 : Rˣ) : R) ^ (2 * j))) =
      (((s⁻¹ : Rˣ) : R) - (s : R)) *
        (((s ^ (2 - 2 * (k : ℤ)) : Rˣ) : R) *
          ∑ j ∈ Finset.range k, ((s ^ 2 : Rˣ) : R) ^ (2 * j)) := by
    have hdiff : ((s ^ (-(((2 * k : ℕ) : ℤ) + 1)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) *
        (1 - ((s ^ 2 : Rˣ) : R)) =
        (((s⁻¹ : Rˣ) : R) - (s : R)) * ((s ^ (2 - 2 * (k : ℤ)) : Rˣ) : R) := by
      have hs1 : ((s ^ (-(((2 * k : ℕ) : ℤ) + 1)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) =
          ((s ^ (1 - 2 * (k : ℤ)) : Rˣ) : R) := by
        rw [← zpow_natCast s 2, ← Units.val_mul, ← zpow_add]; congr 2; push_cast; omega
      have hs2 : ((s⁻¹ : Rˣ) : R) * ((s ^ (2 - 2 * (k : ℤ)) : Rˣ) : R) =
          ((s ^ (1 - 2 * (k : ℤ)) : Rˣ) : R) := by
        rw [← zpow_neg_one, ← Units.val_mul, ← zpow_add]; congr 2; omega
      have hs3 : (s : R) * ((s ^ (2 - 2 * (k : ℤ)) : Rˣ) : R) =
          ((s ^ (1 - 2 * (k : ℤ)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) := by
        calc (s : R) * ((s ^ (2 - 2 * (k : ℤ)) : Rˣ) : R)
            = ((s ^ (1 : ℤ) : Rˣ) : R) * ((s ^ (2 - 2 * (k : ℤ)) : Rˣ) : R) := by rw [zpow_one]
          _ = ((s ^ (3 - 2 * (k : ℤ)) : Rˣ) : R) := by
              rw [← Units.val_mul, ← zpow_add]; congr 2; omega
          _ = ((s ^ (1 - 2 * (k : ℤ)) : Rˣ) : R) * ((s ^ (2 : ℤ) : Rˣ) : R) := by
              rw [← Units.val_mul, ← zpow_add]; congr 2; omega
          _ = ((s ^ (1 - 2 * (k : ℤ)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) := by rw [zpow_two, sq]
      rw [hs1, mul_sub, mul_one, sub_mul, hs2, hs3]
    calc _ = (((s ^ (-(((2 * k : ℕ) : ℤ) + 1)) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) *
          (1 - ((s ^ 2 : Rˣ) : R))) * ∑ j ∈ Finset.range k, ((s ^ 2 : Rˣ) : R) ^ (2 * j) := by ring
      _ = _ := by rw [hdiff, mul_assoc]
  rw [hfactor, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
  congr 2; push_cast; omega

/-- **Positive Hopf link evaluation**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_2(2); s) = s^{-1} - s$. -/
@[simp] theorem normalizedBurauAlexander_twoStrand_two (s : Rˣ) :
    (twoStrand 2).normalizedBurauAlexander s = ((s⁻¹ : Rˣ) : R) - (s : R) := by
  simpa using normalizedBurauAlexander_twoStrand_even 1 s

/-- **Negative Hopf link evaluation**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_2(-2); s) = s - s^{-1}$. -/
@[simp] theorem normalizedBurauAlexander_twoStrand_neg_two (s : Rˣ) :
    (twoStrand (-2)).normalizedBurauAlexander s = (s : R) - ((s⁻¹ : Rˣ) : R) := by
  rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, ← mirror_twoStrand, normalizedBurauAlexander_mirror,
    componentCount_twoStrand, ite_eq_right (show ¬ Odd (2 : ℤ) by decide),
    normalizedBurauAlexander_twoStrand_two]
  ring

/-- **Right-handed trefoil evaluation**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_2(3); s) = s^2 - 1 + s^{-2}$. -/
@[simp] theorem normalizedBurauAlexander_twoStrand_three (s : Rˣ) :
    (twoStrand 3).normalizedBurauAlexander s =
      ((s ^ 2 : Rˣ) : R) - 1 + ((s ^ (-2 : ℤ) : Rˣ) : R) := by
  rw [twoStrand_def, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    normalizedBurauAlexander_sigma_pow_three]

/-- **Left-handed trefoil evaluation**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_2(-3); s) = s^2 - 1 + s^{-2}$. -/
@[simp] theorem normalizedBurauAlexander_twoStrand_neg_three (s : Rˣ) :
    (twoStrand (-3)).normalizedBurauAlexander s =
      ((s ^ 2 : Rˣ) : R) - 1 + ((s ^ (-2 : ℤ) : Rˣ) : R) := by
  have hknot : (twoStrand 3).IsKnot := (isKnot_twoStrand_iff 3).mpr ⟨1, by omega⟩
  rw [show (-3 : ℤ) = -(3 : ℤ) from rfl, ← mirror_twoStrand,
    hknot.normalizedBurauAlexander_mirror, normalizedBurauAlexander_twoStrand_three]

/-- **Granny knot evaluation**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_{\mathrm{granny}}; s) = (s^2 - 1 + s^{-2})^2$. -/
@[simp] theorem normalizedBurauAlexander_grannyKnot (s : Rˣ) :
    grannyKnot.normalizedBurauAlexander s =
      (((s ^ 2 : Rˣ) : R) - 1 + ((s ^ (-2 : ℤ) : Rˣ) : R)) ^ 2 := by
  rw [grannyKnot_def, normalizedBurauAlexander_connectedSum,
    normalizedBurauAlexander_twoStrand_three]
  exact (sq _).symm

/-- **Square knot evaluation**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_{\mathrm{square}}; s) = (s^2 - 1 + s^{-2})^2$. -/
@[simp] theorem normalizedBurauAlexander_squareKnot (s : Rˣ) :
    squareKnot.normalizedBurauAlexander s =
      (((s ^ 2 : Rˣ) : R) - 1 + ((s ^ (-2 : ℤ) : Rˣ) : R)) ^ 2 := by
  rw [squareKnot_def, normalizedBurauAlexander_connectedSum,
    normalizedBurauAlexander_twoStrand_three, normalizedBurauAlexander_twoStrand_neg_three]
  exact (sq _).symm

private lemma burau_three_sigma0_mul_sigma1_inv_apply (t : Rˣ) :
    let M : Matrix (Fin 3) (Fin 3) R :=
      (burau 3 t (sigma 0 * (sigma 1)⁻¹) : Matrix (Fin 3) (Fin 3) R)
    M 0 0 = 1 - (t : R) ∧ M 0 1 = 0 ∧ M 0 2 = (t : R) ∧
      M 1 0 = 1 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧
      M 2 0 = 0 ∧ M 2 1 = ((t⁻¹ : Rˣ) : R) ∧ M 2 2 = 1 - ((t⁻¹ : Rˣ) : R) := by
  intro M
  have hM : M = burauMatrix (n := 3) (t : R) 0 * (burauMatrix (n := 3) (t : R) 1)⁻¹ := by
    simp only [M, map_mul, Units.val_mul, map_inv, Matrix.coe_units_inv, burau_sigma, coe_burauGL]
  have hsum (A B : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3) :
      (A * B) a b = A a 0 * B 0 b + A a 1 * B 1 b + A a 2 * B 2 b := by
    rw [Matrix.mul_apply]; exact Fin.sum_univ_three fun k ↦ A a k * B k b
  have hs0 : strand (n := 3) 0 = 0 ∧ strandSucc (n := 3) 0 = 1 ∧
      strand (n := 3) 1 = 1 ∧ strandSucc (n := 3) 1 = 2 :=
    ⟨Fin.ext (by simp [val_strand]), Fin.ext (by simp [val_strandSucc]),
      Fin.ext (by simp [val_strand]), Fin.ext (by simp [val_strandSucc])⟩
  have hti : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := t.mul_inv
  rw [hM]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hsum, inv_burauMatrix]
    simp only [burauMatrix_apply, burauCol_apply, burauRow_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2, Fin.isValue]
    simp only [↓reduceIte, show ¬ ((0 : Fin 3) = 1) by decide,
      show ¬ ((0 : Fin 3) = 2) by decide, show ¬ ((1 : Fin 3) = 0) by decide,
      show ¬ ((1 : Fin 3) = 2) by decide, show ¬ ((2 : Fin 3) = 0) by decide,
      show ¬ ((2 : Fin 3) = 1) by decide]
  · ring
  · linear_combination -(t : R) * hti
  · linear_combination (t : R) * hti
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

/-- **Unnormalized Burau–Alexander corner minor of the figure-eight braid**:
$\Delta^{\mathrm{Bur}}(\beta_{4_1}; t) = -t^2 + 3t - 1$. -/
@[simp] theorem burauAlexander_figureEightBraid (t : Rˣ) :
    figureEightBraid.burauAlexander t = -(t : R) ^ 2 + 3 * (t : R) - 1 := by
  set M : Matrix (Fin 3) (Fin 3) R :=
    (burau 3 t (sigma 0 * (sigma 1)⁻¹) : Matrix (Fin 3) (Fin 3) R)
  obtain ⟨m00, m01, m02, m10, m11, m12, m20, m21, _⟩ :
      M 0 0 = 1 - (t : R) ∧ M 0 1 = 0 ∧ M 0 2 = (t : R) ∧
        M 1 0 = 1 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧
        M 2 0 = 0 ∧ M 2 1 = ((t⁻¹ : Rˣ) : R) ∧ M 2 2 = 1 - ((t⁻¹ : Rˣ) : R) :=
    burau_three_sigma0_mul_sigma1_inv_apply t
  rw [figureEightBraid_def, burauAlexander_def]; dsimp only
  have hfig : (burau 3 t (sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) :
      Matrix (Fin 3) (Fin 3) R) = M * M := by
    rw [mul_assoc (sigma 0 * (sigma 1)⁻¹), map_mul, Units.val_mul]
  have hsum (a b : Fin 3) : (M * M) a b = M a 0 * M 0 b + M a 1 * M 1 b + M a 2 * M 2 b := by
    rw [Matrix.mul_apply]; exact Fin.sum_univ_three fun k ↦ M a k * M k b
  rw [hfig, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Fin.isValue,
    show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
    ↓reduceIte, show ¬ ((0 : Fin 3) = 1) by decide, show ¬ ((1 : Fin 3) = 0) by decide,
    hsum, m00, m01, m02, m10, m11, m12, m20, m21]
  have hti : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := t.mul_inv
  linear_combination -(1 - (t : R)) * hti

/-- **Markov-normalized Burau–Alexander invariant of the figure-eight braid**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_{4_1}; s) = 3 - s^2 - s^{-2}$. -/
@[simp] theorem normalizedBurauAlexander_figureEightBraid (s : Rˣ) :
    figureEightBraid.normalizedBurauAlexander s =
      3 - ((s ^ 2 : Rˣ) : R) - ((s ^ (-2 : ℤ) : Rˣ) : R) := by
  have hba := burauAlexander_figureEightBraid (s ^ 2)
  rw [figureEightBraid_def] at hba
  rw [figureEightBraid_def, normalizedBurauAlexander_def]; dsimp only
  rw [hba]
  simp only [map_mul, map_inv, exponentSum_sigma, toAdd_mul, toAdd_inv, toAdd_ofAdd]; norm_num only
  have hcancel : ((s ^ (-2 : ℤ) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) = 1 := by
    rw [← zpow_natCast s 2, ← Units.val_mul, ← zpow_add]; norm_num
  have hsq : ((s ^ (-2 : ℤ) : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) ^ 2 = ((s ^ 2 : Rˣ) : R) := by
    rw [sq, ← mul_assoc, hcancel, one_mul]
  linear_combination -hsq + 3 * hcancel

/-- Conway-polynomial form of the figure-eight Burau–Alexander invariant:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_{4_1}; s) = 1 - (s^{-1} - s)^2$. -/
theorem normalizedBurauAlexander_figureEightBraid_eq_one_sub_sq (s : Rˣ) :
    figureEightBraid.normalizedBurauAlexander s =
      1 - (((s⁻¹ : Rˣ) : R) - (s : R)) ^ 2 := by
  rw [normalizedBurauAlexander_figureEightBraid]
  have hmul : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := s.mul_inv
  have hsn2 : ((s ^ (-2 : ℤ) : Rˣ) : R) = ((s⁻¹ : Rˣ) : R) ^ 2 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]
  rw [Units.val_pow_eq_pow_val s 2, hsn2]; linear_combination -2 * hmul

/-- **Unnormalized Burau–Alexander corner minor of the Borromean rings braid**:
$\Delta^{\mathrm{Bur}}(\beta_{\mathrm{Borr}}; t) = t^{-1} (t - 1)^4$. -/
@[simp] theorem burauAlexander_borromeanBraid (t : Rˣ) :
    borromeanBraid.burauAlexander t = ((t⁻¹ : Rˣ) : R) * ((t : R) - 1) ^ 4 := by
  set M : Matrix (Fin 3) (Fin 3) R :=
    (burau 3 t (sigma 0 * (sigma 1)⁻¹) : Matrix (Fin 3) (Fin 3) R)
  obtain ⟨m00, m01, m02, m10, m11, m12, m20, m21, m22⟩ :
      M 0 0 = 1 - (t : R) ∧ M 0 1 = 0 ∧ M 0 2 = (t : R) ∧
        M 1 0 = 1 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧
        M 2 0 = 0 ∧ M 2 1 = ((t⁻¹ : Rˣ) : R) ∧ M 2 2 = 1 - ((t⁻¹ : Rˣ) : R) :=
    burau_three_sigma0_mul_sigma1_inv_apply t
  rw [borromeanBraid_def, burauAlexander_def]; dsimp only
  have hbor : (burau 3 t ((sigma 0 * (sigma 1)⁻¹) ^ 3) : Matrix (Fin 3) (Fin 3) R) =
      (M * M) * M := by rw [pow_three', map_mul, map_mul, Units.val_mul, Units.val_mul]
  have hsum (A B : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3) :
      (A * B) a b = A a 0 * B 0 b + A a 1 * B 1 b + A a 2 * B 2 b := by
    rw [Matrix.mul_apply]; exact Fin.sum_univ_three fun k ↦ A a k * B k b
  rw [hbor, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Fin.isValue,
    show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
    ↓reduceIte, show ¬ ((0 : Fin 3) = 1) by decide, show ¬ ((1 : Fin 3) = 0) by decide,
    hsum, m00, m01, m02, m10, m11, m12, m20, m21, m22]
  have hti : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := t.mul_inv
  linear_combination
    ((1 - (t : R)) ^ 3 + (t : R) * ((t⁻¹ : Rˣ) : R) - 1 +
      ((t⁻¹ : Rˣ) : R) * ((t : R) - 1) ^ 2) * hti

/-- **Markov-normalized Burau–Alexander invariant of the Borromean rings braid**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_{\mathrm{Borr}}; s) = (s^{-1} - s)^4$. -/
@[simp] theorem normalizedBurauAlexander_borromeanBraid (s : Rˣ) :
    borromeanBraid.normalizedBurauAlexander s = (((s⁻¹ : Rˣ) : R) - (s : R)) ^ 4 := by
  have hba := burauAlexander_borromeanBraid (s ^ 2)
  rw [borromeanBraid_def] at hba
  rw [borromeanBraid_def, normalizedBurauAlexander_def]; dsimp only
  rw [hba]
  simp only [map_pow, map_mul, map_inv, exponentSum_sigma, toAdd_pow, toAdd_mul, toAdd_inv,
    toAdd_ofAdd, nsmul_eq_mul]; norm_num only
  have hmul : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := s.mul_inv
  have hsi2 : (((s ^ 2)⁻¹ : Rˣ) : R) = ((s⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have hsn2 : ((s ^ (-2 : ℤ) : Rˣ) : R) = ((s⁻¹ : Rˣ) : R) ^ 2 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]
  rw [Units.val_pow_eq_pow_val s 2, hsi2, hsn2, one_mul]
  have hfactor : ((s⁻¹ : Rˣ) : R) * ((s : R) ^ 2 - 1) = (s : R) - ((s⁻¹ : Rˣ) : R) := by
    linear_combination (s : R) * hmul
  calc ((s⁻¹ : Rˣ) : R) ^ 2 * (((s⁻¹ : Rˣ) : R) ^ 2 * ((s : R) ^ 2 - 1) ^ 4)
      = (((s⁻¹ : Rˣ) : R) * ((s : R) ^ 2 - 1)) ^ 4 := by ring
    _ = ((s : R) - ((s⁻¹ : Rˣ) : R)) ^ 4 := by rw [hfactor]
    _ = (((s⁻¹ : Rˣ) : R) - (s : R)) ^ 4 := by ring

end TwoStrandAndClassical

/-! ### Determinant specialization ($s^2 = -1$) and Markov inequivalence -/

section DeterminantAndInequivalence
variable {R : Type*} [CommRing R]

/-- At any unit $s \in R^\times$ satisfying $s^2 = -1$, the odd two-strand torus knot
`twoStrand (2k + 1)` has normalized Burau–Alexander value $(-1)^k (2k + 1)$. -/
theorem normalizedBurauAlexander_twoStrand_odd_of_sq_eq_neg_one (k : ℕ) {s : Rˣ}
    (hs : (s : R) ^ 2 = -1) :
    (twoStrand (2 * (k : ℤ) + 1)).normalizedBurauAlexander s =
      (-1 : R) ^ k * ((2 * k + 1 : ℕ) : R) := by
  have hs2 : s ^ (2 : ℤ) = -1 := Units.ext (by
    rw [zpow_two, Units.val_mul, ← sq, hs, Units.val_neg, Units.val_one])
  rw [normalizedBurauAlexander_twoStrand_odd]
  have hterm : ∀ j ∈ Finset.range (2 * k + 1),
      (-1 : R) ^ j * ((s ^ (2 * (k : ℤ) - 2 * (j : ℤ)) : Rˣ) : R) = (-1 : R) ^ k := fun j _ ↦ by
    have hinvj : ((-1 : Rˣ) ^ j)⁻¹ = (-1 : Rˣ) ^ j :=
      inv_eq_of_mul_eq_one_right (Units.ext (by
        rw [Units.val_mul, Units.val_pow_eq_pow_val, ← pow_add, ← two_mul, pow_mul,
          Units.val_neg, Units.val_one, neg_one_sq, one_pow]))
    have hexp : s ^ (2 * (k : ℤ) - 2 * (j : ℤ)) = (-1 : Rˣ) ^ k * (-1 : Rˣ) ^ j := by
      rw [show (2 * (k : ℤ) - 2 * (j : ℤ)) = 2 * ((k : ℤ) - (j : ℤ)) by omega, zpow_mul, hs2,
        zpow_sub, zpow_natCast, zpow_natCast, hinvj]
    rw [hexp, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one]
    have hj : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : R) ^ j * ((-1 : R) ^ k * (-1 : R) ^ j)
        = (-1 : R) ^ k * ((-1 : R) ^ j * (-1 : R) ^ j) := by ring
      _ = (-1 : R) ^ k := by rw [hj, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- At any unit $s \in R^\times$ satisfying $s^2 = -1$, `figureEightBraid` has normalized
Burau–Alexander value $5$. -/
theorem normalizedBurauAlexander_figureEightBraid_of_sq_eq_neg_one {s : Rˣ}
    (hs : (s : R) ^ 2 = -1) :
    figureEightBraid.normalizedBurauAlexander s = 5 := by
  have hs2 : ((s ^ 2 : Rˣ) : R) = -1 := by rw [Units.val_pow_eq_pow_val, hs]
  have hsn2 : ((s ^ (-2 : ℤ) : Rˣ) : R) = -1 := by
    have hmul : ((s ^ 2 : Rˣ) : R) * ((s ^ (-2 : ℤ) : Rˣ) : R) = 1 := by
      rw [← zpow_natCast s 2, ← Units.val_mul, ← zpow_add]; norm_num
    rw [hs2] at hmul; linear_combination -hmul
  rw [normalizedBurauAlexander_figureEightBraid, hs2, hsn2]; ring

/-- At any unit $s \in R^\times$ satisfying $s^2 = -1$, `borromeanBraid` has normalized
Burau–Alexander value $16$. -/
theorem normalizedBurauAlexander_borromeanBraid_of_sq_eq_neg_one {s : Rˣ}
    (hs : (s : R) ^ 2 = -1) :
    borromeanBraid.normalizedBurauAlexander s = 16 := by
  have hsinv : ((s⁻¹ : Rˣ) : R) = -(s : R) := by
    have hmul : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := s.mul_inv
    linear_combination ((s⁻¹ : Rˣ) : R) * hs - (s : R) * hmul
  rw [normalizedBurauAlexander_borromeanBraid, hsinv,
    show -(s : R) - (s : R) = -2 * (s : R) by ring, mul_pow,
    show (s : R) ^ 4 = ((s : R) ^ 2) ^ 2 by ring, hs]; ring

private def gaussianImagUnit : (Zsqrtd (-1))ˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private lemma gaussianImagUnit_sq : (gaussianImagUnit : Zsqrtd (-1)) ^ 2 = -1 := by
  rw [sq]; ext <;> simp [gaussianImagUnit]

/-- **Pairwise Markov inequivalence of odd two-strand torus knots** proved via the determinant
specialization of `normalizedBurauAlexander`: for $k \neq l$, `twoStrand (2k + 1)` and
`twoStrand (2l + 1)` are not Markov equivalent. -/
theorem not_markovEquiv_twoStrand_odd_of_ne {k l : ℕ} (hkl : k ≠ l) :
    ¬ MarkovEquiv (twoStrand (2 * (k : ℤ) + 1)) (twoStrand (2 * (l : ℤ) + 1)) := fun h ↦ by
  have heq := h.normalizedBurauAlexander_eq gaussianImagUnit
  rw [normalizedBurauAlexander_twoStrand_odd_of_sq_eq_neg_one k gaussianImagUnit_sq,
    normalizedBurauAlexander_twoStrand_odd_of_sq_eq_neg_one l gaussianImagUnit_sq] at heq
  have hre : ((-1 : ℤ) ^ k * ((2 * k + 1 : ℕ) : ℤ)) =
      ((-1 : ℤ) ^ l * ((2 * l + 1 : ℕ) : ℤ)) := by
    have hmap := congrArg Zsqrtd.re heq
    have hcast (m : ℕ) :
        ((-1 : Zsqrtd (-1)) ^ m * ((2 * m + 1 : ℕ) : Zsqrtd (-1))).re =
          (-1 : ℤ) ^ m * ((2 * m + 1 : ℕ) : ℤ) := by
      have hinl : (-1 : Zsqrtd (-1)) ^ m * ((2 * m + 1 : ℕ) : Zsqrtd (-1)) =
          Int.castRingHom (Zsqrtd (-1)) ((-1 : ℤ) ^ m * ((2 * m + 1 : ℕ) : ℤ)) := by
        rw [map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [hinl, eq_intCast, Zsqrtd.re_intCast]
    rwa [hcast k, hcast l] at hmap
  have habs := congrArg Int.natAbs hre
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast] at habs; omega

/-- **Markov inequivalence of the figure-eight braid and odd two-strand torus knots**: for every
$k \neq 2$, `figureEightBraid` is not Markov equivalent to `twoStrand (2k + 1)`. -/
theorem not_markovEquiv_figureEightBraid_twoStrand_odd {k : ℕ} (hk : k ≠ 2) :
    ¬ MarkovEquiv figureEightBraid (twoStrand (2 * (k : ℤ) + 1)) := fun h ↦ by
  have heq := h.normalizedBurauAlexander_eq gaussianImagUnit
  rw [normalizedBurauAlexander_figureEightBraid_of_sq_eq_neg_one gaussianImagUnit_sq,
    normalizedBurauAlexander_twoStrand_odd_of_sq_eq_neg_one k gaussianImagUnit_sq] at heq
  have hre : (5 : ℤ) = (-1 : ℤ) ^ k * ((2 * k + 1 : ℕ) : ℤ) := by
    have hmap := congrArg Zsqrtd.re heq
    have hcast : (-1 : Zsqrtd (-1)) ^ k * ((2 * k + 1 : ℕ) : Zsqrtd (-1)) =
        Int.castRingHom (Zsqrtd (-1)) ((-1 : ℤ) ^ k * ((2 * k + 1 : ℕ) : ℤ)) := by
      rw [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [Zsqrtd.re_ofNat, hcast, eq_intCast, Zsqrtd.re_intCast] at hmap
    exact hmap
  have habs := congrArg Int.natAbs hre
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast] at habs
  change 5 = 2 * k + 1 at habs; omega

/-- **Non-splitness of the Borromean rings braid**: `borromeanBraid` is not Markov equivalent to
any disjoint union `β₁.disjointUnion β₂` of Markov braids. -/
theorem not_markovEquiv_borromeanBraid_disjointUnion (β₁ β₂ : MarkovBraid) :
    ¬ MarkovEquiv borromeanBraid (β₁.disjointUnion β₂) := fun h ↦ by
  have heq := h.normalizedBurauAlexander_eq gaussianImagUnit
  rw [normalizedBurauAlexander_borromeanBraid_of_sq_eq_neg_one gaussianImagUnit_sq,
    normalizedBurauAlexander_disjointUnion] at heq
  have hre : (16 : ℤ) = 0 := by simpa using congrArg Zsqrtd.re heq
  omega

end DeterminantAndInequivalence
end MarkovBraid

namespace MarkovQuotient

open PaperLib.MarkovQuotient
open PaperLib.MarkovBraid (toMarkovQuotient toMarkovQuotient_eq_iff)

/-- The map $k \mapsto [\beta_2(2k + 1)]$ into `MarkovQuotient` is injective. -/
theorem toMarkovQuotient_twoStrand_odd_injective :
    Function.Injective fun k : ℕ ↦
      toMarkovQuotient (MarkovBraid.twoStrand (2 * (k : ℤ) + 1)) :=
  fun _ _ h ↦ by_contra fun hne ↦ MarkovBraid.not_markovEquiv_twoStrand_odd_of_ne hne
    (toMarkovQuotient_eq_iff.mp h)

/-- In `MarkovQuotient`, `[figureEightBraid]` is distinct from `[twoStrand (2k + 1)]` for every
$k \neq 2$. -/
theorem toMarkovQuotient_figureEightBraid_ne_twoStrand_odd {k : ℕ} (hk : k ≠ 2) :
    toMarkovQuotient MarkovBraid.figureEightBraid ≠
      toMarkovQuotient (MarkovBraid.twoStrand (2 * (k : ℤ) + 1)) :=
  fun h ↦ MarkovBraid.not_markovEquiv_figureEightBraid_twoStrand_odd hk
    (toMarkovQuotient_eq_iff.mp h)

/-- In `MarkovQuotient`, `[borromeanBraid]` is indecomposable under semigroup multiplication
(disjoint union): `[borromeanBraid] ≠ q₁ * q₂` for all `q₁, q₂ : MarkovQuotient`. -/
theorem toMarkovQuotient_borromeanBraid_ne_mul (q₁ q₂ : MarkovQuotient) :
    toMarkovQuotient MarkovBraid.borromeanBraid ≠ q₁ * q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun β₁ β₂ h ↦ by
    change toMarkovQuotient MarkovBraid.borromeanBraid =
      toMarkovQuotient β₁ * toMarkovQuotient β₂ at h
    rw [mul_toMarkovQuotient, toMarkovQuotient_eq_iff] at h
    exact MarkovBraid.not_markovEquiv_borromeanBraid_disjointUnion β₁ β₂ h

end MarkovQuotient

end TauCeti
