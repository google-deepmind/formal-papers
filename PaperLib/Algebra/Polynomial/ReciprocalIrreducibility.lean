module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Resultant Reduction, Chebyshev Trace Representation, and Cafure--Cesaratto Irreducibility

This module extends `PaperLib.Algebra.Polynomial.SelfReciprocal` and
`PaperLib.Algebra.Polynomial.JoukowskyLift` with Euclidean resultant reduction, symmetric
Chebyshev / Vieta--Lucas representations of the Joukowsky reciprocal trace, the Cafure--Cesaratto
irreducibility criterion for general (possibly non-monic) primitive self-reciprocal integer
polynomials, and the reversed Eisenstein irreducibility criterion.

## Main declarations

* `Polynomial.resultant_add_mul_of_natDegree_le`, `Polynomial.resultant_add_mul_field`:
  Euclidean reduction formulas for `Polynomial.resultant` over commutative rings and fields, with
  positive non-vacuity witnesses `Polynomial.resultant_add_mul_witness_int` and
  `Polynomial.resultant_add_mul_field_witness_rat`.
* `Polynomial.reciprocalLift_one_eq_X_pow`, `Polynomial.reciprocalLift_chebyshevC`,
  `Polynomial.reciprocalTrace_eq_sum_chebyshevC`, `Polynomial.reciprocalTrace_eq_sum_chebyshevT`,
  `Polynomial.reciprocalTrace_eq_sum_chebyshevT_rat`: Vieta--Lucas `Chebyshev.C` and Chebyshev
  `Chebyshev.T` representations of `Polynomial.reciprocalLift` and `Polynomial.reciprocalTrace`.
* `Polynomial.IsPrimitive.reciprocalTrace`,
  `Polynomial.IsSelfReciprocal.irreducible_of_irreducible_reciprocalTrace`,
  `Polynomial.IsSelfReciprocal.irreducible_map_rat_of_irreducible_reciprocalTrace`: preservation of
  primitivity under `Polynomial.reciprocalTrace` and the Cafure--Cesaratto irreducibility criterion
  over `ℤ` and `ℚ`.
* `Polynomial.IsReversedEisensteinAt`, `Polynomial.isReversedEisensteinAt_def`,
  `Polynomial.isReversedEisensteinAt_iff`,
  `Polynomial.IsReversedEisensteinAt.reverse_isEisensteinAt`,
  `Polynomial.isReversedEisensteinAt_iff_reverse_isEisensteinAt`,
  `Polynomial.IsReversedEisensteinAt.irreducible`,
  `Polynomial.irreducible_map_rat_of_reversed_eisenstein`: reversed Eisenstein predicate,
  reversal bridge to `Polynomial.IsEisensteinAt`, and irreducibility over domains and `ℚ`.
* `Polynomial.irreducible_three_X_sq_add_two_X_add_three_rat`,
  `Polynomial.not_irreducible_two_X_sq_add_five_X_add_two_witness`: non-monic positive witness and
  square-obstruction sharpness negative witness.

## References

* Karl Dilcher, Seon-Hong Kim, Kenneth B. Stolarsky, *Properties of two Chebyshev-like
  polynomial sequences*, arXiv:2607.16940 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section ResultantEuclideanReduction

/-- Euclidean reduction of `g.resultant f` over any commutative ring `R`: if `f = q * g + r`
with `r.natDegree ≤ f.natDegree` and either `q = 0` or `q.natDegree + g.natDegree ≤ f.natDegree`,
then `g.resultant f = g.leadingCoeff ^ (f.natDegree - r.natDegree) * g.resultant r`. -/
theorem resultant_add_mul_of_natDegree_le {R : Type*} [CommRing R] {f g q r : R[X]}
    (hf : f = q * g + r) (hr : r.natDegree ≤ f.natDegree)
    (hq : q = 0 ∨ q.natDegree + g.natDegree ≤ f.natDegree) :
    g.resultant f = g.leadingCoeff ^ (f.natDegree - r.natDegree) * g.resultant r := by
  rcases hq with rfl | hdeg
  · rw [zero_mul, zero_add] at hf
    subst hf
    simp
  · have hres_eq : resultant g f g.natDegree f.natDegree =
        resultant g (r + g * q) g.natDegree f.natDegree := by
      congr 1
      rw [hf, add_comm, mul_comm q g]
    change resultant g f g.natDegree f.natDegree =
      g.leadingCoeff ^ (f.natDegree - r.natDegree) * resultant g r g.natDegree r.natDegree
    rw [hres_eq, resultant_add_mul_right g r q g.natDegree f.natDegree hdeg le_rfl]
    have hsplit : f.natDegree = r.natDegree + (f.natDegree - r.natDegree) :=
      (Nat.add_sub_cancel' hr).symm
    conv_lhs => rw [hsplit]
    rw [resultant_add_right_deg g r g.natDegree r.natDegree (f.natDegree - r.natDegree) le_rfl,
      coeff_natDegree]

/-- Euclidean reduction of `g.resultant f` over a field `K`: if `f = q * g + r` and `g ≠ 0`,
then `g.resultant f = g.leadingCoeff ^ ((f.natDegree : ℤ) - (r.natDegree : ℤ)) * g.resultant r`.
-/
theorem resultant_add_mul_field {K : Type*} [Field K] {f g q r : K[X]}
    (hf : f = q * g + r) (hg : g ≠ 0) :
    g.resultant f =
      g.leadingCoeff ^ ((f.natDegree : ℤ) - (r.natDegree : ℤ)) * g.resultant r := by
  by_cases hr : r.natDegree ≤ f.natDegree
  · have hcast : (f.natDegree : ℤ) - (r.natDegree : ℤ) = ((f.natDegree - r.natDegree : ℕ) : ℤ) :=
      by omega
    rw [hcast, zpow_natCast]
    by_cases hq0 : q = 0
    · exact resultant_add_mul_of_natDegree_le hf hr (Or.inl hq0)
    · have hqg : q * g = f - r := by linear_combination -hf
      have hdeg : q.natDegree + g.natDegree ≤ f.natDegree := by
        rw [← natDegree_mul hq0 hg, hqg]
        exact (natDegree_sub_le f r).trans_eq (max_eq_left hr)
      exact resultant_add_mul_of_natDegree_le hf hr (Or.inr hdeg)
  · have hfr : f.natDegree ≤ r.natDegree := by omega
    have hf' : r = (-q) * g + f := by linear_combination -hf
    have hnq0 : -q ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hf'
      rw [hf'] at hr
      exact hr (Nat.le_refl _)
    have hnqg : (-q) * g = r - f := by linear_combination hf
    have hdeg : (-q).natDegree + g.natDegree ≤ r.natDegree := by
      rw [← natDegree_mul hnq0 hg, hnqg]
      exact (natDegree_sub_le r f).trans_eq (max_eq_left hfr)
    have hred := resultant_add_mul_of_natDegree_le hf' hfr (Or.inr hdeg)
    have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
    have hcast :
        (f.natDegree : ℤ) - (r.natDegree : ℤ) = -((r.natDegree - f.natDegree : ℕ) : ℤ) := by
      omega
    rw [hcast, zpow_neg, zpow_natCast, hred, inv_mul_cancel_left₀ (pow_ne_zero _ hlc)]

/-- Non-vacuity witness for Euclidean resultant reduction with `r.natDegree < f.natDegree` and
`g.leadingCoeff ≠ 1`: for `f = 2 * X ^ 2 + 3 * X + 5`, `g = 2 * X + 1`, `q = X + 1`, and `r = 4`
in `ℤ[X]`, `f = q * g + r`, `r.natDegree < f.natDegree`, `g.leadingCoeff = 2 ≠ 1`, and
`g.resultant f = g.leadingCoeff ^ (f.natDegree - r.natDegree) * g.resultant r = 16`. -/
theorem resultant_add_mul_witness_int :
    let f : ℤ[X] := 2 * X ^ 2 + 3 * X + 5
    let g : ℤ[X] := 2 * X + 1
    let q : ℤ[X] := X + 1
    let r : ℤ[X] := 4
    f = q * g + r ∧ r.natDegree < f.natDegree ∧ g.leadingCoeff ≠ 1 ∧
      g.resultant f = g.leadingCoeff ^ (f.natDegree - r.natDegree) * g.resultant r ∧
      g.resultant f = 16 := by
  dsimp only
  set f : ℤ[X] := 2 * X ^ 2 + 3 * X + 5
  set g : ℤ[X] := 2 * X + 1
  set q : ℤ[X] := X + 1
  set r : ℤ[X] := 4
  have hf_eq : f = q * g + r := by dsimp [f, g, q, r]; ring
  have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hg_deg : g.natDegree = 1 := by dsimp [g]; compute_degree!
  have hq_deg : q.natDegree = 1 := by dsimp [q]; compute_degree!
  have hr_deg : r.natDegree = 0 := by dsimp [r]; compute_degree!
  have hg_lc : g.leadingCoeff = 2 := by
    rw [leadingCoeff, hg_deg]
    simp only [g, coeff_add, coeff_mul_X, coeff_ofNat_zero, coeff_one]
    norm_num
  have hred : g.resultant f = g.leadingCoeff ^ (f.natDegree - r.natDegree) * g.resultant r :=
    resultant_add_mul_of_natDegree_le hf_eq (by omega) (Or.inr (by omega))
  have hres_r : g.resultant r = 4 := by
    change resultant g (C 4) g.natDegree r.natDegree = 4
    rw [hr_deg, resultant_C_zero_right, hg_deg, pow_one]
  refine ⟨hf_eq, by omega, by omega, hred, ?_⟩
  rw [hred, hres_r, hg_lc, hf_deg, hr_deg]
  norm_num

/-- Non-vacuity witness over `ℚ` for `Polynomial.resultant_add_mul_field` with
`r.natDegree < f.natDegree` and `g.leadingCoeff ≠ 1`. -/
theorem resultant_add_mul_field_witness_rat :
    let f : ℚ[X] := 2 * X ^ 2 + 3 * X + 5
    let g : ℚ[X] := 2 * X + 1
    let q : ℚ[X] := X + 1
    let r : ℚ[X] := 4
    f = q * g + r ∧ r.natDegree < f.natDegree ∧ g.leadingCoeff ≠ 1 ∧
      g.resultant f =
        g.leadingCoeff ^ ((f.natDegree : ℤ) - (r.natDegree : ℤ)) * g.resultant r := by
  dsimp only
  set f : ℚ[X] := 2 * X ^ 2 + 3 * X + 5
  set g : ℚ[X] := 2 * X + 1
  set q : ℚ[X] := X + 1
  set r : ℚ[X] := 4
  have hf_eq : f = q * g + r := by dsimp [f, g, q, r]; ring
  have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hg_deg : g.natDegree = 1 := by dsimp [g]; compute_degree!
  have hr_deg : r.natDegree = 0 := by dsimp [r]; compute_degree!
  have hg0 : g ≠ 0 := by intro h; rw [h, natDegree_zero] at hg_deg; omega
  have hg_lc : g.leadingCoeff = 2 := by
    rw [leadingCoeff, hg_deg, show g = C (2 : ℚ) * X + 1 by dsimp [g]; rw [map_ofNat]]
    simp [coeff_one]
  refine ⟨hf_eq, by omega, by rw [hg_lc]; norm_num, resultant_add_mul_field hf_eq hg0⟩

end ResultantEuclideanReduction

section ReciprocalTraceChebyshev

/-- Over any commutative ring `R`, `reciprocalLift n 1 = X ^ n`. -/
@[simp, grind =]
theorem reciprocalLift_one_eq_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    reciprocalLift n (1 : R[X]) = X ^ n := by
  rw [reciprocalLift_apply, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [coeff_one, ite_eq_right hj0, map_zero, zero_mul, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hmem

private lemma natDegree_chebyshevC_le {R : Type*} [CommRing R] (k : ℕ) :
    (Chebyshev.C R k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.cast_one, Chebyshev.C_one]
    exact natDegree_X_le
  | more k ih0 ih1 =>
    have hrec : Chebyshev.C R ((k + 2 : ℕ) : ℤ) =
        X * Chebyshev.C R ((k + 1 : ℕ) : ℤ) - Chebyshev.C R (k : ℤ) := by
      have h := Chebyshev.C_add_two R k
      push_cast at h ⊢
      exact h
    rw [hrec]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (ih0.trans (by omega)))
    exact natDegree_mul_le.trans ((add_le_add natDegree_X_le ih1).trans_eq (by omega))

private lemma reciprocalLift_chebyshevC_self {R : Type*} [CommRing R] (k : ℕ) :
    reciprocalLift k (Chebyshev.C R k) = X ^ (2 * k) + 1 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.C_zero, reciprocalLift_zero_left, coeff_ofNat_zero]
    simp only [mul_zero, pow_zero, C_ofNat]
    ring
  | one =>
    rw [Nat.cast_one, Chebyshev.C_one, reciprocalLift_one]
    simp [coeff_X]
  | more k ih0 ih1 =>
    have hrec : Chebyshev.C R ((k + 2 : ℕ) : ℤ) =
        X * Chebyshev.C R ((k + 1 : ℕ) : ℤ) - Chebyshev.C R (k : ℤ) := by
      have h := Chebyshev.C_add_two R k
      push_cast at h ⊢
      exact h
    rw [hrec, map_sub]
    have h1 : reciprocalLift (k + 2) (X * Chebyshev.C R ((k + 1 : ℕ) : ℤ)) =
        (X ^ 2 + 1) * (X ^ (2 * (k + 1)) + 1) := by
      rw [show k + 2 = 1 + (k + 1) by omega,
        reciprocalLift_mul natDegree_X_le (natDegree_chebyshevC_le (k + 1)), ih1,
        reciprocalLift_one]
      simp [coeff_X]
    have h2 : reciprocalLift (k + 2) (Chebyshev.C R (k : ℤ)) = X ^ 2 * (X ^ (2 * k) + 1) := by
      rw [show k + 2 = 2 + k by omega,
        show (Chebyshev.C R (k : ℤ)) = 1 * Chebyshev.C R (k : ℤ) from (one_mul _).symm,
        reciprocalLift_mul (natDegree_one.le.trans (Nat.zero_le 2)) (natDegree_chebyshevC_le k),
        ih0, reciprocalLift_one_eq_X_pow]
    rw [h1, h2]
    ring

/-- Over any commutative ring `R`, for `0 ≤ k ≤ n`,
`reciprocalLift n (Chebyshev.C R k) = X ^ (n + k) + X ^ (n - k)`. -/
theorem reciprocalLift_chebyshevC {R : Type*} [CommRing R] {k n : ℕ} (hkn : k ≤ n) :
    reciprocalLift n (Chebyshev.C R k) = X ^ (n + k) + X ^ (n - k) := by
  have hn : n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
  conv_lhs =>
    rw [hn, show (Chebyshev.C R (k : ℤ)) = 1 * Chebyshev.C R (k : ℤ) from (one_mul _).symm]
  rw [reciprocalLift_mul (natDegree_one.le.trans (Nat.zero_le (n - k)))
      (natDegree_chebyshevC_le k),
    reciprocalLift_one_eq_X_pow, reciprocalLift_chebyshevC_self, mul_add, mul_one, ← pow_add]
  have hexp : (n - k) + 2 * k = n + k := by omega
  rw [hexp]

/-- Symmetric Vieta--Lucas representation of `Polynomial.reciprocalTrace`: over any commutative
ring `R`, if `p : R[X]` is self-reciprocal of even degree `2 * n`, then
`reciprocalTrace n p = C (p.coeff n) + ∑ k ∈ Finset.Icc 1 n, C (p.coeff (n + k)) * Chebyshev.C R k`.
-/
theorem reciprocalTrace_eq_sum_chebyshevC {R : Type*} [CommRing R] {n : ℕ} {p : R[X]}
    (hp : p.IsSelfReciprocal) (hdeg : p.natDegree = 2 * n) :
    reciprocalTrace n p =
      C (p.coeff n) + ∑ k ∈ Finset.Icc 1 n, C (p.coeff (n + k)) * Chebyshev.C R k := by
  set Q : R[X] :=
    C (p.coeff n) + ∑ k ∈ Finset.Icc 1 n, C (p.coeff (n + k)) * Chebyshev.C R k
  have hQ_deg : Q.natDegree ≤ n := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_C _).trans_le (Nat.zero_le n)) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    exact natDegree_mul_le.trans
      ((add_le_add (natDegree_C _).le (natDegree_chebyshevC_le k)).trans (by omega))
  have hlift : reciprocalLift n Q = p := by
    have hsmul : ∀ (a : R) (f : R[X]), reciprocalLift n (C a * f) = C a * reciprocalLift n f :=
      fun a f ↦ by rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    rw [show Q = C (p.coeff n) * 1 +
        ∑ k ∈ Finset.Icc 1 n, C (p.coeff (n + k)) * Chebyshev.C R k by simp [Q],
      map_add, hsmul, reciprocalLift_one_eq_X_pow, map_sum]
    have hsum :
        (∑ k ∈ Finset.Icc 1 n, reciprocalLift n (C (p.coeff (n + k)) * Chebyshev.C R k)) =
          (∑ j ∈ Finset.Icc (n + 1) (2 * n), C (p.coeff j) * X ^ j) +
            ∑ j ∈ Finset.range n, C (p.coeff j) * X ^ j := by
      have hterm :
          (∑ k ∈ Finset.Icc 1 n, reciprocalLift n (C (p.coeff (n + k)) * Chebyshev.C R k)) =
            (∑ k ∈ Finset.Icc 1 n, C (p.coeff (n + k)) * X ^ (n + k)) +
              ∑ k ∈ Finset.Icc 1 n, C (p.coeff (n + k)) * X ^ (n - k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
        rw [hsmul, reciprocalLift_chebyshevC hk_le, mul_add]
      rw [hterm]
      congr 1
      · refine Finset.sum_bij (fun k _ ↦ n + k) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro _ _ _ _ h; omega
        · intro j hj
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
          exact ⟨j - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      · refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          rcases Finset.mem_Icc.mp hk₁ with ⟨_, h1⟩
          rcases Finset.mem_Icc.mp hk₂ with ⟨_, h2⟩
          omega
        · intro j hj
          have hj' : j < n := Finset.mem_range.mp hj
          exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          have hsub : n - k ≤ p.natDegree := by omega
          have hsym := hp.coeff_natDegree_sub hsub
          rw [hdeg, show 2 * n - (n - k) = n + k by omega] at hsym
          rw [hsym]
    rw [hsum]
    have hrange :
        (∑ j ∈ Finset.range n, C (p.coeff j) * X ^ j) + C (p.coeff n) * X ^ n +
          ∑ j ∈ Finset.Icc (n + 1) (2 * n), C (p.coeff j) * X ^ j =
          ∑ j ∈ Finset.range (2 * n + 1), C (p.coeff j) * X ^ j := by
      rw [← Finset.sum_range_succ (fun j ↦ C (p.coeff j) * X ^ j) n]
      have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Icc (n + 1) (2 * n)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_Icc] at hj2
        omega
      have hunion :
          Finset.range (n + 1) ∪ Finset.Icc (n + 1) (2 * n) = Finset.range (2 * n + 1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    calc C (p.coeff n) * X ^ n +
          ((∑ j ∈ Finset.Icc (n + 1) (2 * n), C (p.coeff j) * X ^ j) +
            ∑ j ∈ Finset.range n, C (p.coeff j) * X ^ j)
        = (∑ j ∈ Finset.range n, C (p.coeff j) * X ^ j) + C (p.coeff n) * X ^ n +
            ∑ j ∈ Finset.Icc (n + 1) (2 * n), C (p.coeff j) * X ^ j := by ring
      _ = ∑ j ∈ Finset.range (2 * n + 1), C (p.coeff j) * X ^ j := hrange
      _ = p := (as_sum_range_C_mul_X_pow' p (by omega)).symm
  calc reciprocalTrace n p = reciprocalTrace n (reciprocalLift n Q) := by rw [hlift]
    _ = Q := reciprocalTrace_reciprocalLift hQ_deg

/-- Symmetric Chebyshev representation of `Polynomial.reciprocalTrace`: over any commutative ring
`R` with `Invertible (2 : R)`, for any self-reciprocal `p : R[X]` of even degree `2 * n`,
`reciprocalTrace n p` expands as
`C (p.coeff n) + 2 * ∑ k ∈ Finset.Icc 1 n, C (p.coeff (n + k)) * (Chebyshev.T R k).comp (C ⅟2 * X)`.
-/
theorem reciprocalTrace_eq_sum_chebyshevT {R : Type*} [CommRing R] [Invertible (2 : R)]
    {n : ℕ} {p : R[X]} (hp : p.IsSelfReciprocal) (hdeg : p.natDegree = 2 * n) :
    reciprocalTrace n p = C (p.coeff n) +
      2 * ∑ k ∈ Finset.Icc 1 n, C (p.coeff (n + k)) * (Chebyshev.T R k).comp (C ⅟2 * X) := by
  rw [reciprocalTrace_eq_sum_chebyshevC hp hdeg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Chebyshev.C_eq_two_mul_T_comp_half_mul_X]
  ring

/-- Specialization of `Polynomial.reciprocalTrace_eq_sum_chebyshevT` to `ℚ`. -/
theorem reciprocalTrace_eq_sum_chebyshevT_rat {n : ℕ} {p : ℚ[X]}
    (hp : p.IsSelfReciprocal) (hdeg : p.natDegree = 2 * n) :
    reciprocalTrace n p = C (p.coeff n) +
      2 * ∑ k ∈ Finset.Icc 1 n,
        C (p.coeff (n + k)) * (Chebyshev.T ℚ k).comp (C (1 / 2 : ℚ) * X) := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have h := reciprocalTrace_eq_sum_chebyshevT (R := ℚ) hp hdeg
  rwa [show (⅟(2 : ℚ) : ℚ) = (1 / 2 : ℚ) by rw [invOf_eq_inv, one_div]] at h

end ReciprocalTraceChebyshev

section CafureCesarattoIrreducibility

/-- Over any commutative ring `R`, if `p : R[X]` is primitive and self-reciprocal of even degree
`2 * n`, then `reciprocalTrace n p` is primitive. -/
theorem IsPrimitive.reciprocalTrace {R : Type*} [CommRing R] {n : ℕ} {p : R[X]}
    (hprim : p.IsPrimitive) (hp : p.IsSelfReciprocal) (hdeg : p.natDegree = 2 * n) :
    (Polynomial.reciprocalTrace n p).IsPrimitive := by
  rintro r ⟨q, hq⟩
  refine hprim r ⟨reciprocalLift n q, ?_⟩
  calc p = reciprocalLift n (Polynomial.reciprocalTrace n p) :=
        (reciprocalLift_reciprocalTrace hp hdeg).symm
    _ = reciprocalLift n (r • q) := by rw [hq, smul_eq_C_mul]
    _ = r • reciprocalLift n q := map_smul _ r q
    _ = C r * reciprocalLift n q := by rw [smul_eq_C_mul]

private lemma reverse_eval_one {R : Type*} [CommRing R] (g : R[X]) :
    g.reverse.eval 1 = g.eval 1 := by
  simp

private lemma reverse_eval_neg_one {R : Type*} [CommRing R] (g : R[X]) :
    g.reverse.eval (-1) = (-1 : R) ^ g.natDegree * g.eval (-1) := by
  let : Invertible (-1 : R) := ⟨-1, by simp, by simp⟩
  have h := eval₂_reverse_mul_pow (RingHom.id R) (-1 : R) g
  have hinv : (⅟(-1 : R) : R) = -1 := rfl
  rw [eval₂_id, eval₂_id, hinv] at h
  calc g.reverse.eval (-1)
      = (g.reverse.eval (-1) * (-1 : R) ^ g.natDegree) * (-1 : R) ^ g.natDegree := by
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : R) ^ g.natDegree * g.eval (-1) := by rw [h, mul_comm]

/-- **Cafure--Cesaratto irreducibility criterion over `ℤ`**: if `p : ℤ[X]` is primitive and
self-reciprocal of even degree `2 * n`, its trace polynomial `reciprocalTrace n p` is irreducible in
`ℤ[X]`, and at least one of `|(p.eval 1)|` or `|(p.eval (-1))|` is not a square in `ℕ`, then `p` is
irreducible in `ℤ[X]`. -/
theorem IsSelfReciprocal.irreducible_of_irreducible_reciprocalTrace {n : ℕ} {p : ℤ[X]}
    (hp : p.IsSelfReciprocal) (hprim : p.IsPrimitive) (hdeg : p.natDegree = 2 * n)
    (hirr : Irreducible (reciprocalTrace n p))
    (hsq : ¬ IsSquare (p.eval 1).natAbs ∨ ¬ IsSquare (p.eval (-1)).natAbs) :
    Irreducible p := by
  have hp0 : p ≠ 0 := hprim.ne_zero
  have hc0 : p.coeff 0 ≠ 0 := hp.coeff_zero_ne_zero hp0
  have hp_not_unit : ¬ IsUnit p := by
    intro hu
    have hd0 : p.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hn0 : n = 0 := by omega
    subst hn0
    have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    rw [reciprocalTrace_zero, ← hpC] at hirr
    exact hirr.not_isUnit hu
  refine ⟨hp_not_unit, fun g h hgh ↦ ?_⟩
  by_contra hnot_unit
  obtain ⟨hg_nu, hh_nu⟩ := not_or.mp hnot_unit
  have hg0_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hp0)
  have hh0_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hp0)
  have hdeg_pos : ∀ {u : ℤ[X]}, u ∣ p → ¬ IsUnit u → 1 ≤ u.natDegree := by
    intro u hdiv hu_nu
    by_contra hlt
    have hd0 : u.natDegree = 0 := by omega
    have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    exact hu_nu (huC ▸ isUnit_C.mpr (hprim (u.coeff 0) (huC ▸ hdiv)))
  set k := g.natDegree
  set l := h.natDegree
  have hk_pos : 1 ≤ k := hdeg_pos ⟨h, hgh⟩ hg_nu
  have hl_pos : 1 ≤ l := hdeg_pos ⟨g, by rw [hgh, mul_comm]⟩ hh_nu
  have hkl : k + l = 2 * n := by rw [← natDegree_mul hg0_ne hh0_ne, ← hgh, hdeg]
  have hc0_gh : g.coeff 0 * h.coeff 0 = p.coeff 0 := by rw [← mul_coeff_zero, ← hgh]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul (hc0_gh ▸ hc0)
  have hh0 : h.coeff 0 ≠ 0 := right_ne_zero_of_mul (hc0_gh ▸ hc0)
  set G := g * g.reverse
  set H := h * h.reverse
  have hG_sr : G.IsSelfReciprocal := isSelfReciprocal_mul_reverse hg0
  have hH_sr : H.IsSelfReciprocal := isSelfReciprocal_mul_reverse hh0
  have hG_deg : G.natDegree = 2 * k := by
    have htrail : g.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg0)
    have hrev_deg : g.reverse.natDegree = k := by rw [reverse_natDegree, htrail, Nat.sub_zero]
    rw [natDegree_mul hg0_ne (mt reverse_eq_zero.mp hg0_ne), hrev_deg, two_mul]
  have hH_deg : H.natDegree = 2 * l := by
    have htrail : h.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hh0)
    have hrev_deg : h.reverse.natDegree = l := by rw [reverse_natDegree, htrail, Nat.sub_zero]
    rw [natDegree_mul hh0_ne (mt reverse_eq_zero.mp hh0_ne), hrev_deg, two_mul]
  have hGH : G * H = p ^ 2 := by
    have hrev_mul : g.reverse * h.reverse = p := by
      rw [← reverse_mul_of_domain, ← hgh, hp.reverse_eq]
    calc G * H = (g * h) * (g.reverse * h.reverse) := by dsimp [G, H]; ring
      _ = p ^ 2 := by rw [← hgh, hrev_mul, sq]
  set A := reciprocalTrace k G
  set B := reciprocalTrace l H
  set Q := reciprocalTrace n p
  have hA_deg : A.natDegree = k := natDegree_reciprocalTrace hG_deg
  have hB_deg : B.natDegree = l := natDegree_reciprocalTrace hH_deg
  have hQ_deg : Q.natDegree = n := natDegree_reciprocalTrace hdeg
  have hGA : reciprocalLift k A = G := reciprocalLift_reciprocalTrace hG_sr hG_deg
  have hHB : reciprocalLift l B = H := reciprocalLift_reciprocalTrace hH_sr hH_deg
  have hpQ : reciprocalLift n Q = p := reciprocalLift_reciprocalTrace hp hdeg
  have hAB_lift : reciprocalLift (2 * n) (A * B) = reciprocalLift (2 * n) (Q ^ 2) := by
    calc reciprocalLift (2 * n) (A * B)
        = reciprocalLift (k + l) (A * B) := by rw [hkl]
      _ = G * H := by rw [reciprocalLift_mul hA_deg.le hB_deg.le, hGA, hHB]
      _ = p ^ 2 := hGH
      _ = reciprocalLift (2 * n) (Q ^ 2) := by rw [← hpQ, ← reciprocalLift_pow hQ_deg.le 2]
  have hAB_deg : (A * B).natDegree ≤ 2 * n :=
    natDegree_mul_le.trans (by rw [hA_deg, hB_deg, hkl])
  have hQ2_deg : (Q ^ 2).natDegree ≤ 2 * n :=
    natDegree_pow_le.trans (by rw [hQ_deg, mul_comm])
  have hAB_eq : A * B = Q ^ 2 := by
    have htr := congr_arg (reciprocalTrace (2 * n)) hAB_lift
    rwa [reciprocalTrace_reciprocalLift hAB_deg, reciprocalTrace_reciprocalLift hQ2_deg] at htr
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  obtain ⟨i, hi_le, hassoc⟩ := (dvd_prime_pow hQ_prime 2).mp ⟨B, hAB_eq.symm⟩
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨r, hr_unit, hr_eq⟩ := isUnit_iff.mp u.isUnit
  have hr_pm : r = 1 ∨ r = -1 := Int.isUnit_iff.mp hr_unit
  have hr_ne : r ≠ 0 := by rcases hr_pm with rfl | rfl <;> norm_num
  have hA_mul : A * C r = Q ^ i := by rw [hr_eq, hu]
  have hki : k = i * n := by
    have hdeg_mul : (A * C r).natDegree = (Q ^ i).natDegree := congr_arg natDegree hA_mul
    rwa [natDegree_mul_C hr_ne, hA_deg, natDegree_pow, hQ_deg] at hdeg_mul
  have hi_eq_one : i = 1 := by
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl <;> omega
  subst hi_eq_one
  have hkm : k = n := by omega
  have hA_pm : A = Q ∨ A = -Q := by
    rw [pow_one] at hA_mul
    rcases hr_pm with rfl | rfl
    · left; simpa using hA_mul
    · right
      rw [C_neg, C_1, mul_neg, mul_one] at hA_mul
      exact neg_eq_iff_eq_neg.mp hA_mul
  have hG_pm : G = p ∨ G = -p := by
    rcases hA_pm with hA | hA
    · left; rw [← hGA, hkm, hA, hpQ]
    · right; rw [← hGA, hkm, hA, map_neg, hpQ]
  have hsq1 : IsSquare (p.eval 1).natAbs := by
    have hev : G.eval 1 = (g.eval 1) * (g.eval 1) := by
      simp [G, eval_mul]
    have habs : (p.eval 1).natAbs = (G.eval 1).natAbs := by
      rcases hG_pm with hG | hG <;> simp [hG]
    refine ⟨(g.eval 1).natAbs, ?_⟩
    rw [habs, hev, Int.natAbs_mul]
  have hsqm1 : IsSquare (p.eval (-1)).natAbs := by
    have hev : G.eval (-1) = (-1 : ℤ) ^ g.natDegree * (g.eval (-1) * g.eval (-1)) := by
      simp [G, eval_mul, reverse_eval_neg_one]
      ring
    have habs : (p.eval (-1)).natAbs = (G.eval (-1)).natAbs := by
      rcases hG_pm with hG | hG <;> simp [hG]
    refine ⟨(g.eval (-1)).natAbs, ?_⟩
    rw [habs, hev, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
      one_mul, Int.natAbs_mul]
  exact hsq.elim (fun h1 ↦ h1 hsq1) (fun hm1 ↦ hm1 hsqm1)

/-- **Cafure--Cesaratto irreducibility criterion over `ℚ`**: if `p : ℤ[X]` is primitive and
self-reciprocal of even degree `2 * n`, its trace polynomial `reciprocalTrace n p` is irreducible
over `ℚ`, and at least one of `|(p.eval 1)|` or `|(p.eval (-1))|` is not a square in `ℕ`, then
`p.map (Int.castRingHom ℚ)` is irreducible over `ℚ`. -/
theorem IsSelfReciprocal.irreducible_map_rat_of_irreducible_reciprocalTrace {n : ℕ} {p : ℤ[X]}
    (hp : p.IsSelfReciprocal) (hprim : p.IsPrimitive) (hdeg : p.natDegree = 2 * n)
    (hirr : Irreducible ((reciprocalTrace n p).map (Int.castRingHom ℚ)))
    (hsq : ¬ IsSquare (p.eval 1).natAbs ∨ ¬ IsSquare (p.eval (-1)).natAbs) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  have htr_prim : (reciprocalTrace n p).IsPrimitive := hprim.reciprocalTrace hp hdeg
  have htr_irr : Irreducible (reciprocalTrace n p) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast htr_prim).mpr hirr
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
    (hp.irreducible_of_irreducible_reciprocalTrace hprim hdeg htr_irr hsq)

end CafureCesarattoIrreducibility

section ReversedEisenstein

/-- Given an ideal `P` of a commutative semiring `R`, a polynomial `f : R[X]` is *reversed
Eisenstein at `P`* if `f.coeff 0 ∉ P`, `f.coeff n ∈ P` for every positive `n : ℕ`, and
`f.leadingCoeff ∉ P ^ 2`. -/
def IsReversedEisensteinAt {R : Type*} [CommSemiring R] (f : R[X]) (P : Ideal R) : Prop :=
  f.coeff 0 ∉ P ∧ (∀ n, 0 < n → f.coeff n ∈ P) ∧ f.leadingCoeff ∉ P ^ 2

/-- Definitional unfolding of `Polynomial.IsReversedEisensteinAt`. -/
theorem isReversedEisensteinAt_def {R : Type*} [CommSemiring R] (f : R[X]) (P : Ideal R) :
    f.IsReversedEisensteinAt P =
      (f.coeff 0 ∉ P ∧ (∀ n, 0 < n → f.coeff n ∈ P) ∧ f.leadingCoeff ∉ P ^ 2) :=
  rfl

/-- Characterization of `Polynomial.IsReversedEisensteinAt` by coefficient membership. -/
@[simp, grind =]
theorem isReversedEisensteinAt_iff {R : Type*} [CommSemiring R] (f : R[X]) (P : Ideal R) :
    f.IsReversedEisensteinAt P ↔
      f.coeff 0 ∉ P ∧ (∀ n, 0 < n → f.coeff n ∈ P) ∧ f.leadingCoeff ∉ P ^ 2 :=
  Iff.rfl

/-- A reversed Eisenstein polynomial at `P` has `f.coeff 0 ∉ P`. -/
theorem IsReversedEisensteinAt.constant_notMem {R : Type*} [CommSemiring R] {f : R[X]}
    {P : Ideal R} (hf : f.IsReversedEisensteinAt P) : f.coeff 0 ∉ P := hf.1

/-- Every positive-degree coefficient of a reversed Eisenstein polynomial at `P` lies in `P`. -/
theorem IsReversedEisensteinAt.coeff_mem {R : Type*} [CommSemiring R] {f : R[X]} {P : Ideal R}
    (hf : f.IsReversedEisensteinAt P) {n : ℕ} (hn : 0 < n) : f.coeff n ∈ P := hf.2.1 n hn

/-- A reversed Eisenstein polynomial at `P` has `f.leadingCoeff ∉ P ^ 2`. -/
theorem IsReversedEisensteinAt.leadingCoeff_notMem_sq {R : Type*} [CommSemiring R] {f : R[X]}
    {P : Ideal R} (hf : f.IsReversedEisensteinAt P) : f.leadingCoeff ∉ P ^ 2 := hf.2.2

/-- A reversed Eisenstein polynomial has nonzero constant coefficient. -/
theorem IsReversedEisensteinAt.coeff_zero_ne_zero {R : Type*} [CommSemiring R] {f : R[X]}
    {P : Ideal R} (hf : f.IsReversedEisensteinAt P) : f.coeff 0 ≠ 0 := fun h ↦
  hf.constant_notMem (h ▸ P.zero_mem)

/-- If `f : R[X]` is reversed Eisenstein at `P`, then its reversal `f.reverse` is Eisenstein at
`P`. -/
theorem IsReversedEisensteinAt.reverse_isEisensteinAt {R : Type*} [CommSemiring R] {f : R[X]}
    {P : Ideal R} (hf : f.IsReversedEisensteinAt P) : f.reverse.IsEisensteinAt P := by
  have hc0 : f.coeff 0 ≠ 0 := hf.coeff_zero_ne_zero
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hc0)
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [reverse_leadingCoeff, trailingCoeff, htrail]; exact hf.constant_notMem
  · intro n hn
    rw [hrev_deg] at hn
    rw [coeff_reverse, revAt_le hn.le]
    exact hf.coeff_mem (Nat.sub_pos_of_lt hn)
  · rw [coeff_zero_reverse]; exact hf.leadingCoeff_notMem_sq

/-- Bidirectional equivalence between `f.IsReversedEisensteinAt P` and
`f.reverse.IsEisensteinAt P` whenever `f.coeff 0 ≠ 0`. -/
theorem isReversedEisensteinAt_iff_reverse_isEisensteinAt {R : Type*} [CommSemiring R]
    {f : R[X]} {P : Ideal R} (hc0 : f.coeff 0 ≠ 0) :
    f.IsReversedEisensteinAt P ↔ f.reverse.IsEisensteinAt P := by
  refine ⟨IsReversedEisensteinAt.reverse_isEisensteinAt, fun hrev ↦ ?_⟩
  have htrail : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0)
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hlead := hrev.leading
    rwa [reverse_leadingCoeff, trailingCoeff, htrail] at hlead
  · intro n hn
    by_cases hle : n ≤ f.natDegree
    · have hlt : f.natDegree - n < f.reverse.natDegree := by rw [hrev_deg]; omega
      have hmem := hrev.mem hlt
      rwa [coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hle] at hmem
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hle)]
      exact P.zero_mem
  · have h0 := hrev.notMem
    rwa [coeff_zero_reverse] at h0

/-- Over an integral domain `R`, if a primitive polynomial `f : R[X]` of positive degree is
reversed Eisenstein at a prime ideal `P`, then `f` is irreducible. -/
theorem IsReversedEisensteinAt.irreducible {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} {P : Ideal R} (hf : f.IsReversedEisensteinAt P) (hprime : P.IsPrime)
    (hprim : f.IsPrimitive) (hdeg : 0 < f.natDegree) : Irreducible f := by
  have hc0 : f.coeff 0 ≠ 0 := hf.coeff_zero_ne_zero
  have htrail : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0)
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hrev_rev : f.reverse.reverse = f := by rw [reverse, hrev_deg, reverse, reflect_reflect]
  have hrev_prim : f.reverse.IsPrimitive := by
    intro r hr
    rcases hr with ⟨q, hq⟩
    have hmul : f = C r * q.reverse := by
      calc f = f.reverse.reverse := hrev_rev.symm
        _ = (C r * q).reverse := by rw [hq]
        _ = (C r).reverse * q.reverse := reverse_mul_of_domain _ _
        _ = C r * q.reverse := by rw [reverse_C]
    exact hprim r ⟨q.reverse, hmul⟩
  have hrev_irr : Irreducible f.reverse :=
    hf.reverse_isEisensteinAt.irreducible hprime hrev_prim (hrev_deg ▸ hdeg)
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun g h hgh ↦ ?_⟩
  have hrev_mul : f.reverse = g.reverse * h.reverse := by
    rw [hgh, reverse_mul_of_domain]
  have hc0_gh : g.coeff 0 * h.coeff 0 = f.coeff 0 := by rw [← mul_coeff_zero, ← hgh]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul (hc0_gh ▸ hc0)
  have hh0 : h.coeff 0 ≠ 0 := right_ne_zero_of_mul (hc0_gh ▸ hc0)
  have hunit_of_rev : ∀ {u : R[X]}, u.coeff 0 ≠ 0 → IsUnit u.reverse → IsUnit u := by
    intro u hu0 hu_rev
    have hutrail : u.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hu0)
    have hudeg : u.reverse.natDegree = u.natDegree := by
      rw [reverse_natDegree, hutrail, Nat.sub_zero]
    have hurev_deg : u.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu_rev
    have hu_deg0 : u.natDegree = 0 := by omega
    have huc : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu_deg0
    have hurev_c : u.reverse = C (u.coeff 0) := by
      conv_lhs => rw [huc, reverse_C]
    rw [hurev_c, ← huc] at hu_rev
    exact hu_rev
  rcases hrev_irr.isUnit_or_isUnit hrev_mul with hgu | hhu
  · exact Or.inl (hunit_of_rev hg0 hgu)
  · exact Or.inr (hunit_of_rev hh0 hhu)

/-- Reversed Eisenstein irreducibility criterion over `ℚ`: if `f : ℤ[X]` has positive degree and
there is a prime `p : ℕ` such that `(p : ℤ) ∣ f.coeff i` for all `i > 0`,
`¬ ((p : ℤ) ^ 2 ∣ f.leadingCoeff)`, and `¬ ((p : ℤ) ∣ f.coeff 0)`, then
`f.map (Int.castRingHom ℚ)` is irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_reversed_eisenstein {f : ℤ[X]} (hdeg : 0 < f.natDegree)
    {p : ℕ} (hp : Nat.Prime p) (hmem : ∀ i, 0 < i → (p : ℤ) ∣ f.coeff i)
    (hlead : ¬ ((p : ℤ) ^ 2 ∣ f.leadingCoeff)) (hc0 : ¬ ((p : ℤ) ∣ f.coeff 0)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  set P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_int_prime.ne_zero).mpr hp_int_prime
  set f₀ : ℤ[X] := f.primPart
  have hf_eq : f = C f.content * f₀ := eq_C_content_mul_primPart f
  have hf₀_prim : f₀.IsPrimitive := isPrimitive_primPart f
  have hf₀_deg : f₀.natDegree = f.natDegree := natDegree_primPart f
  have hf_content_not_dvd : ¬ ((p : ℤ) ∣ f.content) := fun hdvd ↦
    hc0 (hdvd.trans (content_dvd_coeff 0))
  have hf₀_rev_eis : f₀.IsReversedEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Ideal.mem_span_singleton]
      intro hdvd
      have hcf : f.coeff 0 = f.content * f₀.coeff 0 := by
        conv_lhs => rw [hf_eq, mul_coeff_zero, coeff_C_zero]
      exact hc0 (hcf ▸ dvd_mul_of_dvd_right hdvd _)
    · intro n hn
      rw [Ideal.mem_span_singleton]
      have hcf : f.coeff n = f.content * f₀.coeff n := by
        conv_lhs => rw [hf_eq, coeff_C_mul]
      have hdvd_prod : (p : ℤ) ∣ f.content * f₀.coeff n := hcf ▸ hmem n hn
      exact (hp_int_prime.dvd_or_dvd hdvd_prod).resolve_left hf_content_not_dvd
    · have hP2 : P ^ 2 = Ideal.span {(p : ℤ) ^ 2} := Ideal.span_singleton_pow (p : ℤ) 2
      rw [hP2, Ideal.mem_span_singleton]
      intro hdvd
      have hlc : f.leadingCoeff = f.content * f₀.leadingCoeff := by
        conv_lhs => rw [hf_eq, leadingCoeff_mul, leadingCoeff_C]
      exact hlead (hlc ▸ dvd_mul_of_dvd_right hdvd _)
  have hf₀_irr : Irreducible f₀ :=
    hf₀_rev_eis.irreducible hP_prime hf₀_prim (hf₀_deg ▸ hdeg)
  have hf₀_rat_irr : Irreducible (f₀.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf₀_prim).mp hf₀_irr
  have hf_ne : f ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hcont_ne : (f.content : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hf_ne)
  have hunit : IsUnit (C (f.content : ℚ)) := isUnit_C.mpr hcont_ne.isUnit
  have hf_rat : f.map (Int.castRingHom ℚ) = C (f.content : ℚ) * f₀.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [hf_eq]
    simp
  rw [hf_rat]
  exact (associated_unit_mul_left _ _ hunit).symm.irreducible hf₀_rat_irr

end ReversedEisenstein

section Witnesses

/-- Non-monic positive witness: `3 * X ^ 2 + 2 * X + 3 : ℤ[X]` is primitive and self-reciprocal
of degree `2`, its trace `reciprocalTrace 1 (3 * X ^ 2 + 2 * X + 3) = 3 * X + 2` is reversed
Eisenstein at `3` (hence irreducible over `ℚ`), `|(3 * 1 ^ 2 + 2 * 1 + 3)| = 8` is not a square,
and therefore `(3 * X ^ 2 + 2 * X + 3 : ℤ[X]).map (Int.castRingHom ℚ)` is irreducible over `ℚ`.
-/
theorem irreducible_three_X_sq_add_two_X_add_three_rat :
    Irreducible ((3 * X ^ 2 + 2 * X + 3 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  set p : ℤ[X] := 3 * X ^ 2 + 2 * X + 3
  have hp_eq : p = C 3 * X ^ 2 + C 2 * X + C 3 := by dsimp [p]; simp
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hp_sr : p.IsSelfReciprocal := by
    rw [isSelfReciprocal_iff_coeff, hp_deg]
    intro k hk
    interval_cases k <;> simp [hp_eq, coeff_X, coeff_X_pow]
  have hp_prim : p.IsPrimitive := by
    intro r ⟨q, hq⟩
    have hc0 : p.coeff 0 = r * q.coeff 0 := by rw [hq, coeff_C_mul]
    have hc1 : p.coeff 1 = r * q.coeff 1 := by rw [hq, coeff_C_mul]
    have h3 : r ∣ (3 : ℤ) := ⟨q.coeff 0, by simpa [hp_eq, coeff_X, coeff_X_pow] using hc0⟩
    have h2 : r ∣ (2 : ℤ) := ⟨q.coeff 1, by simpa [hp_eq, coeff_X, coeff_X_pow] using hc1⟩
    have h1 : r ∣ (1 : ℤ) := by
      rcases h3 with ⟨a, ha⟩
      rcases h2 with ⟨b, hb⟩
      exact ⟨a - b, by linarith⟩
    exact isUnit_of_dvd_one h1
  have htrace : reciprocalTrace 1 p = 3 * X + 2 := by
    rw [reciprocalTrace_one]
    have hc2 : p.coeff 2 = 3 := by simp [hp_eq, coeff_X, coeff_X_pow]
    have hc1 : p.coeff 1 = 2 := by simp [hp_eq, coeff_X, coeff_X_pow]
    rw [hc2, hc1]
    simp
  have htr_irr : Irreducible ((reciprocalTrace 1 p).map (Int.castRingHom ℚ)) := by
    rw [htrace]
    set f : ℤ[X] := 3 * X + 2
    have hf_eq : f = C 3 * X + C 2 := by dsimp [f]; simp
    have hf_deg : f.natDegree = 1 := by dsimp [f]; compute_degree!
    have hf_lc : f.leadingCoeff = 3 := by
      rw [leadingCoeff, hf_deg]
      simp [hf_eq, coeff_X]
    refine irreducible_map_rat_of_reversed_eisenstein (by omega) (Nat.prime_three) ?_ ?_ ?_
    · intro i hi
      rcases eq_or_ne i 1 with rfl | hi1
      · simp [hf_eq, coeff_X]
      · have hcz : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcz]
        exact dvd_zero _
    · rw [hf_lc]; norm_num
    · simp [hf_eq, coeff_X]
  have hnsq : ¬ IsSquare (p.eval 1).natAbs := by
    have hev : (p.eval 1).natAbs = 8 := by
      have hp1 : p.eval 1 = 8 := by simp [p]
      rw [hp1]; rfl
    rw [hev]
    rintro ⟨r, hr⟩
    have hle : r ≤ 2 ∨ 3 ≤ r := by omega
    rcases hle with h | h <;> nlinarith
  exact hp_sr.irreducible_map_rat_of_irreducible_reciprocalTrace hp_prim hp_deg htr_irr
    (Or.inl hnsq)

/-- Sharpness negative witness showing the non-square condition in the Cafure--Cesaratto
criterion cannot be dropped: `p := 2 * X ^ 2 + 5 * X + 2 : ℤ[X]` is primitive and self-reciprocal
of degree `2`, its trace `reciprocalTrace 1 p = 2 * X + 5` is irreducible over `ℤ` and `ℚ`, yet
`|(p.eval 1)| = 9` and `|(p.eval (-1))| = 1` are both squares and `p = (X + 2) * (2 * X + 1)` is
reducible over `ℚ`. -/
theorem not_irreducible_two_X_sq_add_five_X_add_two_witness :
    let p : ℤ[X] := 2 * X ^ 2 + 5 * X + 2
    p.IsPrimitive ∧ p.IsSelfReciprocal ∧ p.natDegree = 2 ∧
      reciprocalTrace 1 p = 2 * X + 5 ∧
      Irreducible (reciprocalTrace 1 p) ∧
      Irreducible ((reciprocalTrace 1 p).map (Int.castRingHom ℚ)) ∧
      (p.eval 1).natAbs = 9 ∧ IsSquare (p.eval 1).natAbs ∧
      (p.eval (-1)).natAbs = 1 ∧ IsSquare (p.eval (-1)).natAbs ∧
      p = (X + 2) * (2 * X + 1) ∧
      ¬ Irreducible (p.map (Int.castRingHom ℚ)) := by
  dsimp only
  set p : ℤ[X] := 2 * X ^ 2 + 5 * X + 2
  have hp_eq : p = C 2 * X ^ 2 + C 5 * X + C 2 := by dsimp [p]; simp
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hp_sr : p.IsSelfReciprocal := by
    rw [isSelfReciprocal_iff_coeff, hp_deg]
    intro k hk
    interval_cases k <;> simp [hp_eq, coeff_X, coeff_X_pow]
  have hp_prim : p.IsPrimitive := by
    intro r ⟨q, hq⟩
    have hc0 : p.coeff 0 = r * q.coeff 0 := by rw [hq, coeff_C_mul]
    have hc1 : p.coeff 1 = r * q.coeff 1 := by rw [hq, coeff_C_mul]
    have h2 : r ∣ (2 : ℤ) := ⟨q.coeff 0, by simpa [hp_eq, coeff_X, coeff_X_pow] using hc0⟩
    have h5 : r ∣ (5 : ℤ) := ⟨q.coeff 1, by simpa [hp_eq, coeff_X, coeff_X_pow] using hc1⟩
    have h1 : r ∣ (1 : ℤ) := by
      rcases h2 with ⟨a, ha⟩
      rcases h5 with ⟨b, hb⟩
      exact ⟨b - 2 * a, by linarith⟩
    exact isUnit_of_dvd_one h1
  have htrace : reciprocalTrace 1 p = 2 * X + 5 := by
    rw [reciprocalTrace_one]
    have hc2 : p.coeff 2 = 2 := by simp [hp_eq, coeff_X, coeff_X_pow]
    have hc1 : p.coeff 1 = 5 := by simp [hp_eq, coeff_X, coeff_X_pow]
    rw [hc2, hc1]
    simp
  have htr_prim : (reciprocalTrace 1 p).IsPrimitive := hp_prim.reciprocalTrace hp_sr hp_deg
  have htr_rat_irr : Irreducible ((reciprocalTrace 1 p).map (Int.castRingHom ℚ)) := by
    rw [htrace]
    have hdeg1 : ((2 * X + 5 : ℤ[X]).map (Int.castRingHom ℚ)).natDegree = 1 := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X]
      compute_degree!
    exact irreducible_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr hdeg1)
  have htr_irr : Irreducible (reciprocalTrace 1 p) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast htr_prim).mpr htr_rat_irr
  have hp1 : (p.eval 1).natAbs = 9 := by
    have h : p.eval 1 = 9 := by simp [p]
    rw [h]; rfl
  have hpm1 : (p.eval (-1)).natAbs = 1 := by
    have h : p.eval (-1) = -1 := by simp [p]
    rw [h]; rfl
  have hfact : p = (X + 2) * (2 * X + 1) := by dsimp [p]; ring
  have hnot_irr : ¬ Irreducible (p.map (Int.castRingHom ℚ)) := by
    intro hirr
    have hmap : p.map (Int.castRingHom ℚ) =
        ((X + 2 : ℤ[X]).map (Int.castRingHom ℚ)) *
          ((2 * X + 1 : ℤ[X]).map (Int.castRingHom ℚ)) := by
      rw [hfact, Polynomial.map_mul]
    have hd1 : ((X + 2 : ℤ[X]).map (Int.castRingHom ℚ)).natDegree = 1 := by
      simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]
      compute_degree!
    have hd2 : ((2 * X + 1 : ℤ[X]).map (Int.castRingHom ℚ)).natDegree = 1 := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
        Polynomial.map_one]
      compute_degree!
    rcases hirr.isUnit_or_isUnit hmap with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu; omega
    · have := natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hp_prim, hp_sr, hp_deg, htrace, htr_irr, htr_rat_irr, hp1, ⟨3, by omega⟩, hpm1,
    ⟨1, by omega⟩, hfact, hnot_irr⟩

end Witnesses

end Polynomial
