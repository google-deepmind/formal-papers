module

public import PaperLib.Combinatorics.Additive.SubproductStabilizer
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Combinatorics.Additive.RestrictedSumset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# The Dias da Silva–Hamidoune Theorem

This module proves the **Dias da Silva–Hamidoune theorem** on the minimum cardinality of the
restricted `k`-fold sumset `A.val.subsumSet k` of a nonempty subset `A ⊆ ZMod p` (`p` prime),
following the polynomial-method proof of Alon, Nathanson, and Ruzsa via Alon's Combinatorial
Nullstellensatz:

1. **Falling-factorial determinant (`Matrix.det_eval_descPochhammer`, `Matrix.det_descFactorial`)**:
   over any commutative ring `R`, the `k × k` determinant `det ((descPochhammer R j).eval (t i))`
   equals the Vandermonde product `∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (t j - t i)`, specializing on
   `t : Fin k → ℕ` over `ℤ` to `det ((t i).descFactorial j)`.
2. **Vandermonde–multinomial coefficient identity
   (`MvPolynomial.coeff_vandermonde_mul_sum_pow`)**: for `t : Fin k → ℕ` with
   `∑ i, t i = k * (k - 1) / 2 + m`, expanding the transposed Vandermonde determinant and applying
   the multinomial theorem yields
   `(∏ i, (t i)!) * coeff_t (Δ(X) * (∑ i, X_i)^m) = m! * ∏_{i < j} (t_j - t_i)` in `ℤ`.
3. **Dias da Silva–Hamidoune theorem (`ZMod.card_subsumSet_ge_dias_da_silva_hamidoune`)**: for a
   prime `p`, a nonempty `A : Finset (ZMod p)`, and any `k : ℕ`,
   `min (p : ℤ) (k * #A - k ^ 2 + 1) ≤ #(A.val.subsumSet k)`, together with its `ℕ`-valued
   specialization for `k ≤ #A` (`ZMod.card_subsumSet_ge_dias_da_silva_hamidoune_of_le`) and its
   transport to any finite additive commutative group of prime cardinality
   (`AddCommGroup.card_subsumSet_ge_of_prime_card`).
4. **Sharpness and primality witnesses**: tightness of the `k * #A - k ^ 2 + 1` branch in `ZMod 7`
   (`ZMod.exists_subsumSet_tight_zmod7`) and failure of the prime-modulus formula in the composite
   group `ZMod 6` (`ZMod.exists_subsumSet_composite_lt_zmod6`).

## Main declarations

- `Matrix.det_eval_descPochhammer`: falling-factorial matrix determinant identity over any
  commutative ring `R`.
- `Matrix.det_descFactorial`: falling-factorial matrix determinant identity for `t : Fin k → ℕ`
  over `ℤ`.
- `MvPolynomial.coeff_vandermonde_mul_sum_pow`: Vandermonde–multinomial monomial coefficient
  identity in `ℤ`.
- `ZMod.card_subsumSet_ge_dias_da_silva_hamidoune`: `ℤ`-valued Dias da Silva–Hamidoune lower bound
  in `ZMod p` for prime `p`.
- `ZMod.card_subsumSet_ge_dias_da_silva_hamidoune_of_le`: `ℕ`-valued Dias da Silva–Hamidoune lower
  bound in `ZMod p` when `k ≤ #A`.
- `AddCommGroup.card_subsumSet_ge_of_prime_card`: Dias da Silva–Hamidoune lower bound in any finite
  additive commutative group of prime cardinality.
- `ZMod.exists_subsumSet_tight_zmod7`: sharpness witness in `ZMod 7` attaining
  `#(A.val.subsumSet 2) = 5 = min 7 (2 * #A - 2 ^ 2 + 1)`.
- `ZMod.exists_subsumSet_composite_lt_zmod6`: composite-modulus counterexample in `ZMod 6` with
  `#(A.val.subsumSet 2) = 4 < 5 = min 6 (2 * #A - 2 ^ 2 + 1)`.

## References

* Shanshan Du, Hao Pan, *The restricted sumsets in finite abelian groups*, arXiv:2403.03549
  (2024) (source licensed under CC0 1.0).
-/

public section

open scoped Finset Matrix

/-! ### Falling-factorial determinant and Vandermonde–multinomial coefficient identity -/

namespace Matrix

/-- Over any commutative ring `R` and tuple `t : Fin k → R`, the determinant of the `k × k`
falling-factorial matrix `(descPochhammer R j).eval (t i)` equals the Vandermonde product
`∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (t j - t i)`. -/
theorem det_eval_descPochhammer {R : Type*} [CommRing R] {k : ℕ} (t : Fin k → R) :
    (Matrix.of fun i j : Fin k ↦ (descPochhammer R j).eval (t i)).det =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (t j - t i) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde t
      (fun j : Fin k ↦ descPochhammer R j)
      (fun j ↦ by
        rw [← descPochhammer_map (Int.castRingHom R) j,
          (monic_descPochhammer ℤ j).natDegree_map (Int.castRingHom R)]
        exact descPochhammer_natDegree ℤ j)
      (fun j ↦ by
        rw [← descPochhammer_map (Int.castRingHom R) j]
        exact (monic_descPochhammer ℤ j).map (Int.castRingHom R))
    rw [← h, Matrix.det_vandermonde]

/-- For any tuple `t : Fin k → ℕ`, the determinant of the `k × k` falling-factorial matrix
`((t i).descFactorial j : ℤ)` equals the Vandermonde product
`∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((t j : ℤ) - (t i : ℤ))`. -/
theorem det_descFactorial {k : ℕ} (t : Fin k → ℕ) :
    (Matrix.of fun i j : Fin k ↦ (Nat.descFactorial (t i) j : ℤ)).det =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((t j : ℤ) - (t i : ℤ)) := by
  have heval : (Matrix.of fun i j : Fin k ↦ (Nat.descFactorial (t i) j : ℤ)) =
      Matrix.of fun i j : Fin k ↦ (descPochhammer ℤ j).eval (t i : ℤ) := by
    ext i j
    simp [descPochhammer_eval_eq_descFactorial ℤ (t i) j]
  rw [heval, det_eval_descPochhammer (fun i : Fin k ↦ (t i : ℤ))]

end Matrix

private lemma sum_fin_val (k : ℕ) : ∑ i : Fin k, (i : ℕ) = k * (k - 1) / 2 := by
  rw [← Finset.sum_range (fun i ↦ i), Finset.sum_range_id]

namespace MvPolynomial

/-- **Vandermonde–multinomial coefficient identity**: for `t : Fin k → ℕ` satisfying
`∑ i : Fin k, t i = k * (k - 1) / 2 + m`, the coefficient of `∏ i, X_i ^ (t i)` in
`(∏_{i < j} (X_j - X_i)) * (∑ i, X_i) ^ m` over `ℤ`, multiplied by `∏ i, (t i)!`, equals
`m! * ∏_{i < j} (t_j - t_i)`. -/
theorem coeff_vandermonde_mul_sum_pow {k m : ℕ} {t : Fin k → ℕ}
    (ht : ∑ i : Fin k, t i = k * (k - 1) / 2 + m) :
    let Δ : MvPolynomial (Fin k) ℤ :=
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
    let S : MvPolynomial (Fin k) ℤ := ∑ i : Fin k, MvPolynomial.X i
    (∏ i : Fin k, ((t i).factorial : ℤ)) *
        (Δ * S ^ m).coeff (Finsupp.equivFunOnFinite.symm t) =
      (m.factorial : ℤ) * ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((t j : ℤ) - (t i : ℤ)) := by
  intro Δ S
  set τ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  let e : Equiv.Perm (Fin k) → (Fin k →₀ ℕ) :=
    fun σ ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (σ i : ℕ))
  have hΔ : Δ = ∑ σ : Equiv.Perm (Fin k),
      MvPolynomial.monomial (e σ) (Equiv.Perm.sign σ : ℤ) := by
    have hv : Δ = (Matrix.vandermonde (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℤ))ᵀ.det := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [hv, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hmon : (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (σ i : ℕ)) =
        MvPolynomial.monomial (e σ) (1 : ℤ) := by
      rw [MvPolynomial.prod_X_pow]
      refine congr_arg (fun d ↦ MvPolynomial.monomial d (1 : ℤ)) ?_
      ext i
      simp [e]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, hmon]
    have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) ℤ) =
        MvPolynomial.C (Equiv.Perm.sign σ : ℤ) :=
      (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin k) ℤ) (Equiv.Perm.sign σ : ℤ)).symm
    rw [hC, MvPolynomial.C_mul_monomial, mul_one]
  have hcoeff : (Δ * S ^ m).coeff τ =
      ∑ σ : Equiv.Perm (Fin k),
        if e σ ≤ τ then (Equiv.Perm.sign σ : ℤ) * (S ^ m).coeff (τ - e σ) else 0 := by
    rw [hΔ, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact MvPolynomial.coeff_monomial_mul' τ (e σ) (Equiv.Perm.sign σ : ℤ) (S ^ m)
  rw [hcoeff, Finset.mul_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∏ i : Fin k, ((t i).factorial : ℤ)) *
        (if e σ ≤ τ then (Equiv.Perm.sign σ : ℤ) * (S ^ m).coeff (τ - e σ) else 0) =
      (m.factorial : ℤ) * ((Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin k, (Nat.descFactorial (t i) (σ i) : ℤ)) := by
    intro σ
    by_cases hle : e σ ≤ τ
    · rw [ite_eq_left hle]
      have hle_pt : ∀ i : Fin k, (σ i : ℕ) ≤ t i := fun i ↦ hle i
      have hsum_σ : ∑ i : Fin k, (σ i : ℕ) = k * (k - 1) / 2 := by
        rw [Equiv.sum_comp σ (fun i : Fin k ↦ (i : ℕ)), sum_fin_val]
      have hsum_diff : ∑ i : Fin k, (t i - (σ i : ℕ)) = m := by
        have hadd : ∑ i : Fin k, (t i - (σ i : ℕ)) + ∑ i : Fin k, (σ i : ℕ) =
            ∑ i : Fin k, t i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle_pt i)
        omega
      have hdeg_diff : (τ - e σ).sum (fun _ n ↦ n) = m := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact hsum_diff
      have hSm : (S ^ m).coeff (τ - e σ) =
          (Nat.multinomial Finset.univ (fun i : Fin k ↦ t i - (σ i : ℕ)) : ℤ) := by
        dsimp only [S]
        rw [MvPolynomial.coeff_sum_X_pow_of_fintype, ite_eq_left hdeg_diff]
        congr 1
        rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
        exact Nat.multinomial_congr fun i _ ↦ rfl
      have hnat : (∏ i : Fin k, (t i).factorial) *
          Nat.multinomial Finset.univ (fun i : Fin k ↦ t i - (σ i : ℕ)) =
          m.factorial * ∏ i : Fin k, Nat.descFactorial (t i) (σ i) := by
        have hfac : (∏ i : Fin k, (t i).factorial) =
            (∏ i : Fin k, (t i - (σ i : ℕ)).factorial) *
              ∏ i : Fin k, Nat.descFactorial (t i) (σ i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ (Nat.factorial_mul_descFactorial (hle_pt i)).symm
        calc
          (∏ i : Fin k, (t i).factorial) *
              Nat.multinomial Finset.univ (fun i : Fin k ↦ t i - (σ i : ℕ))
              = (∏ i : Fin k, Nat.descFactorial (t i) (σ i)) *
                  ((∏ i : Fin k, (t i - (σ i : ℕ)).factorial) *
                    Nat.multinomial Finset.univ (fun i : Fin k ↦ t i - (σ i : ℕ))) := by
            rw [hfac]
            ring
          _ = (∏ i : Fin k, Nat.descFactorial (t i) (σ i)) * m.factorial := by
            rw [Nat.multinomial_spec, hsum_diff]
          _ = m.factorial * ∏ i : Fin k, Nat.descFactorial (t i) (σ i) := mul_comm _ _
      rw [hSm]
      have hcast : (∏ i : Fin k, ((t i).factorial : ℤ)) *
          (Nat.multinomial Finset.univ (fun i : Fin k ↦ t i - (σ i : ℕ)) : ℤ) =
          (m.factorial : ℤ) * ∏ i : Fin k, (Nat.descFactorial (t i) (σ i) : ℤ) := by
        exact_mod_cast hnat
      calc
        (∏ i : Fin k, ((t i).factorial : ℤ)) *
            ((Equiv.Perm.sign σ : ℤ) *
              (Nat.multinomial Finset.univ (fun i : Fin k ↦ t i - (σ i : ℕ)) : ℤ))
            = (Equiv.Perm.sign σ : ℤ) * ((∏ i : Fin k, ((t i).factorial : ℤ)) *
                (Nat.multinomial Finset.univ (fun i : Fin k ↦ t i - (σ i : ℕ)) : ℤ)) := by ring
        _ = (Equiv.Perm.sign σ : ℤ) *
              ((m.factorial : ℤ) * ∏ i : Fin k, (Nat.descFactorial (t i) (σ i) : ℤ)) := by
          rw [hcast]
        _ = (m.factorial : ℤ) * ((Equiv.Perm.sign σ : ℤ) *
              ∏ i : Fin k, (Nat.descFactorial (t i) (σ i) : ℤ)) := by ring
    · rw [ite_eq_right hle, mul_zero]
      have hex : ∃ i : Fin k, t i < (σ i : ℕ) := by
        by_contra! hall
        exact hle fun i ↦ hall i
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : (∏ i : Fin k, (Nat.descFactorial (t i) (σ i) : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.descFactorial_of_lt hi₀])
      rw [hzero, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.mul_sum]
  congr 1
  rw [← Matrix.det_descFactorial t, ← Matrix.det_transpose, Matrix.det_apply']
  simp

end MvPolynomial

private lemma prod_sub_C_eq_pow_add {σ R : Type*} [CommRing R] (S : MvPolynomial σ R)
    (hS : S.totalDegree ≤ 1) (B : Finset R) :
    ∃ Q : MvPolynomial σ R,
      (∏ c ∈ B, (S - MvPolynomial.C c)) = S ^ #B + Q ∧ ∀ d ∈ Q.support, d.degree < #B := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | insert c B hc ih =>
    obtain ⟨Q, hQ_eq, hQ_deg⟩ := ih
    rw [Finset.prod_insert hc, Finset.card_insert_of_notMem hc, hQ_eq]
    refine ⟨S * Q - MvPolynomial.C c * S ^ #B - MvPolynomial.C c * Q, by ring, ?_⟩
    intro d hd
    have hsub1 := MvPolynomial.support_sub σ _ _ hd
    rcases Finset.mem_union.mp hsub1 with hd12 | hd3
    · have hsub2 := MvPolynomial.support_sub σ _ _ hd12
      rcases Finset.mem_union.mp hsub2 with hd1 | hd2
      · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd1)
        have ha_deg : a.degree ≤ 1 := by
          rw [Finsupp.degree_apply]
          exact (MvPolynomial.le_totalDegree ha).trans hS
        have hb_deg : b.degree < #B := hQ_deg b hb
        rw [map_add]
        omega
      · have hd2_le : d.degree ≤ (MvPolynomial.C c * S ^ #B).totalDegree := by
          rw [Finsupp.degree_apply]
          exact MvPolynomial.le_totalDegree hd2
        have htot : (MvPolynomial.C c * S ^ #B).totalDegree ≤ #B := by
          calc
            (MvPolynomial.C c * S ^ #B).totalDegree
                ≤ (MvPolynomial.C c : MvPolynomial σ R).totalDegree + (S ^ #B).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
            _ ≤ 0 + #B * S.totalDegree :=
              Nat.add_le_add (MvPolynomial.totalDegree_C c).le (MvPolynomial.totalDegree_pow S #B)
            _ ≤ #B * 1 := by simpa using Nat.mul_le_mul_left #B hS
            _ = #B := Nat.mul_one #B
        omega
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd3)
      have ha_deg : a.degree = 0 := by
        have hle : a.degree ≤ (MvPolynomial.C c : MvPolynomial σ R).totalDegree := by
          rw [Finsupp.degree_apply]
          exact MvPolynomial.le_totalDegree ha
        rw [MvPolynomial.totalDegree_C] at hle
        omega
      have hb_deg : b.degree < #B := hQ_deg b hb
      rw [map_add, ha_deg]
      omega

private lemma exists_strictMono_exponents {k n m : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hm : m ≤ k * (n - k)) :
    ∃ t : Fin k → ℕ,
      StrictMono t ∧ (∀ i : Fin k, t i < n) ∧ ∑ i : Fin k, t i = k * (k - 1) / 2 + m := by
  let q : ℕ := m / k
  let r : ℕ := m % k
  have hr_lt : r < k := Nat.mod_lt m (by omega)
  have hqr : k * q + r = m := Nat.div_add_mod m k
  let t : Fin k → ℕ := fun i ↦ if (i : ℕ) < k - r then (i : ℕ) + q else (i : ℕ) + q + 1
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i j hij
    change i.val < j.val at hij
    dsimp only [t]
    split_ifs <;> omega
  · intro i
    have hi : (i : ℕ) < k := i.isLt
    dsimp only [t]
    rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hr_pos
    · have hq_le : q ≤ n - k := by
        have hkm : k * q ≤ k * (n - k) := by omega
        exact Nat.le_of_mul_le_mul_left hkm (by omega)
      rw [ite_eq_left (by omega : (i : ℕ) < k - r)]
      omega
    · have hq_lt : q < n - k := by
        have hkm : k * q < k * (n - k) := by omega
        exact Nat.lt_of_mul_lt_mul_left hkm
      split_ifs <;> omega
  · have ht_split : ∀ i : Fin k,
        t i = ((i : ℕ) + q) + if (i : ℕ) < k - r then 0 else 1 := by
      intro i
      dsimp only [t]
      split_ifs <;> omega
    have hite : ∑ i : Fin k, (if (i : ℕ) < k - r then 0 else 1) = r := by
      rw [← Finset.sum_range (fun i ↦ if i < k - r then 0 else 1)]
      have hfilt : ∑ i ∈ Finset.range k, (if i < k - r then 0 else 1) =
          #((Finset.range k).filter (fun i ↦ ¬ i < k - r)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
          mul_one]
      have hIco : (Finset.range k).filter (fun i ↦ ¬ i < k - r) = Finset.Ico (k - r) k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hfilt, hIco, Nat.card_Ico]
      omega
    calc
      ∑ i : Fin k, t i
          = ∑ i : Fin k, (((i : ℕ) + q) + if (i : ℕ) < k - r then 0 else 1) :=
        Finset.sum_congr rfl fun i _ ↦ ht_split i
      _ = (∑ i : Fin k, (i : ℕ)) + (∑ _i : Fin k, q) +
            ∑ i : Fin k, (if (i : ℕ) < k - r then 0 else 1) := by
        simp only [Finset.sum_add_distrib]
      _ = k * (k - 1) / 2 + k * q + r := by
        rw [sum_fin_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hite]
      _ = k * (k - 1) / 2 + m := by omega

private lemma totalDegree_vandermonde_le {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) R)).totalDegree ≤
      k * (k - 1) / 2 := by
  have h1 : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) R)).totalDegree ≤
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) R).totalDegree := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_finsetProd (Finset.Ioi i) _
  have h2 : ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) R).totalDegree ≤
      ∑ i : Fin k, #(Finset.Ioi i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      ∑ j ∈ Finset.Ioi i,
          (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) R).totalDegree
          ≤ ∑ _j ∈ Finset.Ioi i, 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (MvPolynomial.totalDegree_X j).le (MvPolynomial.totalDegree_X i).le)
      _ = #(Finset.Ioi i) := by simp
  have h3 : ∑ i : Fin k, #(Finset.Ioi i) = k * (k - 1) / 2 := by
    have hcard : ∀ i : Fin k, #(Finset.Ioi i) = k - 1 - (i : ℕ) := Fin.card_Ioi
    simp_rw [hcard, ← Finset.sum_range (fun i ↦ k - 1 - i),
      Finset.sum_range_reflect (fun i ↦ i) k, Finset.sum_range_id]
  exact (h1.trans h2).trans_eq h3

/-! ### The Dias da Silva–Hamidoune theorem in `ZMod p` and prime-order abelian groups -/

namespace ZMod

/-- **Dias da Silva–Hamidoune theorem**: for any prime `p`, nonempty subset `A : Finset (ZMod p)`,
and `k : ℕ`, the restricted `k`-fold sumset `A.val.subsumSet k` satisfies
`min (p : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤ (#(A.val.subsumSet k) : ℤ)`. -/
theorem card_subsumSet_ge_dias_da_silva_hamidoune {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (k : ℕ) :
    min (p : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤ (#(A.val.subsumSet k) : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hAp : #A ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Multiset.subsumSet_zero, Finset.card_singleton, Nat.cast_zero, zero_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add, Nat.cast_one]
    exact min_le_right _ _
  rcases lt_or_ge #A k with hk_gt | hkA
  · have hA_pos : 1 ≤ #A := hA.card_pos
    have hk2_int : (2 : ℤ) ≤ (k : ℤ) := by omega
    have hemp : A.val.subsumSet k = ∅ := Multiset.subsumSet_eq_empty_of_card_lt hk_gt
    have hle : (#A : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hmul : (k : ℤ) * (#A : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hneg : (k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1 < 0 := by linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact (min_le_right _ _).trans hneg.le
  rcases eq_or_ne k 1 with rfl | hk1
  · have hA1 : A.val.subsumSet 1 = A := by simp
    rw [hA1]
    simp only [Nat.cast_one, one_mul, one_pow, sub_add_cancel]
    exact min_le_right _ _
  have hk2 : 2 ≤ k := by omega
  by_contra! hlt_min
  set B : Finset (ZMod p) := A.val.subsumSet k
  set m : ℕ := #B
  have hmp : m < p := by
    have h1 : (m : ℤ) < (p : ℤ) := hlt_min.trans_le (min_le_left _ _)
    omega
  have hm_bound : m ≤ k * (#A - k) := by
    have h2 : (m : ℤ) < (k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1 :=
      hlt_min.trans_le (min_le_right _ _)
    have h3 : (m : ℤ) ≤ (k : ℤ) * ((#A : ℤ) - (k : ℤ)) := by
      have hring : (k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 = (k : ℤ) * ((#A : ℤ) - (k : ℤ)) := by ring
      omega
    have hcast : ((k * (#A - k) : ℕ) : ℤ) = (k : ℤ) * ((#A : ℤ) - (k : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hkA]
    omega
  obtain ⟨t, ht_strict, ht_lt_A, ht_sum⟩ := exists_strictMono_exponents hk2 hkA hm_bound
  set τ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have hτ_deg : τ.degree = k * (k - 1) / 2 + m := by
    rw [Finsupp.degree_eq_sum]
    exact ht_sum
  let Δℤ : MvPolynomial (Fin k) ℤ :=
    ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
  let Sℤ : MvPolynomial (Fin k) ℤ := ∑ i : Fin k, MvPolynomial.X i
  let Δ : MvPolynomial (Fin k) (ZMod p) :=
    ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
  let S : MvPolynomial (Fin k) (ZMod p) := ∑ i : Fin k, MvPolynomial.X i
  let P : MvPolynomial (Fin k) (ZMod p) := Δ * ∏ c ∈ B, (S - MvPolynomial.C c)
  have hS_deg : S.totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X i).le
  have hΔ_deg : Δ.totalDegree ≤ k * (k - 1) / 2 := totalDegree_vandermonde_le k
  have hB_deg : (∏ c ∈ B, (S - MvPolynomial.C c)).totalDegree ≤ m := by
    calc
      (∏ c ∈ B, (S - MvPolynomial.C c)).totalDegree
          ≤ ∑ c ∈ B, (S - MvPolynomial.C c).totalDegree :=
        MvPolynomial.totalDegree_finsetProd B _
      _ ≤ ∑ _c ∈ B, 1 := by
        exact Finset.sum_le_sum fun c _ ↦ (MvPolynomial.totalDegree_sub_C_le S c).trans hS_deg
      _ = m := by simp [m]
  have hP_deg_le : P.totalDegree ≤ τ.degree := by
    rw [hτ_deg]
    exact (MvPolynomial.totalDegree_mul Δ _).trans (Nat.add_le_add hΔ_deg hB_deg)
  have hP_coeff : P.coeff τ = ((Δℤ * Sℤ ^ m).coeff τ : ZMod p) := by
    obtain ⟨Q, hQ_eq, hQ_deg⟩ := prod_sub_C_eq_pow_add S hS_deg B
    have hP_split : P = Δ * S ^ m + Δ * Q := by
      dsimp only [P, m]
      rw [hQ_eq, mul_add]
    have hΔQ_zero : (Δ * Q).coeff τ = 0 := by
      by_contra hne
      have hmem : τ ∈ (Δ * Q).support := MvPolynomial.mem_support_iff.mpr hne
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (MvPolynomial.support_mul Δ Q hmem)
      have ha_deg : a.degree ≤ k * (k - 1) / 2 := by
        rw [Finsupp.degree_apply]
        exact (MvPolynomial.le_totalDegree ha).trans hΔ_deg
      have hb_deg : b.degree < m := hQ_deg b hb
      have hτ_lt : τ.degree < k * (k - 1) / 2 + m := by
        rw [← hab, map_add]
        omega
      omega
    have hmap : MvPolynomial.map (Int.castRingHom (ZMod p)) (Δℤ * Sℤ ^ m) = Δ * S ^ m := by
      simp [Δℤ, Sℤ, Δ, S, map_prod, map_sum]
    have hadd_coeff : (Δ * S ^ m + Δ * Q).coeff τ = (Δ * S ^ m).coeff τ + (Δ * Q).coeff τ := by
      simp
    rw [hP_split, hadd_coeff, hΔQ_zero, add_zero, ← hmap, MvPolynomial.coeff_map]
    rfl
  have hP_coeff_ne : P.coeff τ ≠ 0 := by
    have hid := MvPolynomial.coeff_vandermonde_mul_sum_pow ht_sum
    dsimp only at hid
    intro hzero
    have hid_mod : (((∏ i : Fin k, ((t i).factorial : ℤ)) *
        (Δℤ * Sℤ ^ m).coeff τ : ℤ) : ZMod p) =
        (((m.factorial : ℤ) *
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((t j : ℤ) - (t i : ℤ)) : ℤ) : ZMod p) :=
      congr_arg ((↑) : ℤ → ZMod p) hid
    rw [Int.cast_mul, ← hP_coeff, hzero, mul_zero, eq_comm, Int.cast_mul, Int.cast_natCast,
      mul_eq_zero] at hid_mod
    rcases hid_mod with hm_zero | hprod_zero
    · have hdvd : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff _ _).mp hm_zero
      have hle_m : p ≤ m := (hp.dvd_factorial).mp hdvd
      omega
    · rw [Int.cast_prod] at hprod_zero
      obtain ⟨i, _, hi_zero⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
      rw [Int.cast_prod] at hi_zero
      obtain ⟨j, hj_mem, hj_zero⟩ := Finset.prod_eq_zero_iff.mp hi_zero
      have hij : i < j := Finset.mem_Ioi.mp hj_mem
      have htij : t i < t j := ht_strict hij
      have hsub_nat : ((t j : ℤ) - (t i : ℤ) : ZMod p) = ((t j - t i : ℕ) : ZMod p) := by
        rw [← Int.cast_sub, ← Nat.cast_sub htij.le, Int.cast_natCast]
      rw [Int.cast_sub, hsub_nat] at hj_zero
      have hdvd : p ∣ (t j - t i) := (ZMod.natCast_eq_zero_iff _ _).mp hj_zero
      have hle_diff : p ≤ t j - t i := Nat.le_of_dvd (by omega) hdvd
      have htj_lt : t j < p := (ht_lt_A j).trans_le hAp
      omega
  have hP_deg : P.totalDegree = τ.degree := by
    refine le_antisymm hP_deg_le ?_
    rw [Finsupp.degree_apply]
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP_coeff_ne)
  obtain ⟨a, ha_mem, ha_eval⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    P τ hP_coeff_ne hP_deg (fun _ ↦ A) (fun i ↦ ht_lt_A i)
  have heval_eq : MvPolynomial.eval a P =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        ∏ c ∈ B, ((∑ i : Fin k, a i) - c) := by
    simp [P, Δ, S, map_prod, map_sum]
  rw [heval_eq] at ha_eval
  have hvand_ne : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (a j - a i)) ≠ 0 :=
    left_ne_zero_of_mul ha_eval
  have hprodB_ne : (∏ c ∈ B, ((∑ i : Fin k, a i) - c)) ≠ 0 :=
    right_ne_zero_of_mul ha_eval
  have ha_inj : Function.Injective a := by
    intro i j hij_eq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exfalso
      apply hvand_ne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) (sub_eq_zero.mpr hij_eq.symm)
    · rfl
    · exfalso
      apply hvand_ne
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hji) (sub_eq_zero.mpr hij_eq)
  have hsum_mem : ∑ i : Fin k, a i ∈ B :=
    Finset.mem_subsumSet_val_iff_exists_inj.mpr ⟨a, ha_inj, ha_mem, rfl⟩
  exact hprodB_ne (Finset.prod_eq_zero hsum_mem (sub_self _))

/-- Natural-number formulation of the **Dias da Silva–Hamidoune theorem**: for a prime `p`, a subset
`A : Finset (ZMod p)`, and `k ≤ #A`, `min p (k * #A - k ^ 2 + 1) ≤ #(A.val.subsumSet k)`. -/
theorem card_subsumSet_ge_dias_da_silva_hamidoune_of_le {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} {k : ℕ} (hk : k ≤ #A) :
    min p (k * #A - k ^ 2 + 1) ≤ #(A.val.subsumSet k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    have hsq : k ^ 2 ≤ k * #A := by
      rw [sq]
      exact Nat.mul_le_mul_left k hk
    have h := card_subsumSet_ge_dias_da_silva_hamidoune hp hA k
    have hcast : ((min p (k * #A - k ^ 2 + 1) : ℕ) : ℤ) =
        min (p : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) := by
      rw [Nat.cast_min, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    exact Int.ofNat_le.mp (hcast.trans_le h)

/-! ### Sharpness and composite-modulus witnesses -/

private lemma pair_mem_subsumSet_two {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {x y : G} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    x + y ∈ A.val.subsumSet 2 := by
  rw [Finset.subsumSet_val_eq_powersetCard_image, Finset.mem_image]
  refine ⟨{x, y}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, Finset.sum_pair hne⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact hx
  · exact Finset.mem_singleton.mp hz' ▸ hy

/-- Sharpness witness for the Dias da Silva–Hamidoune theorem in `ZMod 7`: the subset
`A = {0, 1, 2, 3}` with `k = 2` satisfies
`#(A.val.subsumSet 2) = 5 = min 7 (2 * #A - 2 ^ 2 + 1)`. -/
theorem exists_subsumSet_tight_zmod7 :
    ∃ A : Finset (ZMod 7), A.Nonempty ∧ 2 ≤ #A ∧
      #(A.val.subsumSet 2) = 5 ∧
      #(A.val.subsumSet 2) = min 7 (2 * #A - 2 ^ 2 + 1) := by
  let A : Finset (ZMod 7) := {0, 1, 2, 3}
  have hsub : A.val.subsumSet 2 = ({1, 2, 3, 4, 5} : Finset (ZMod 7)) := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, ha_inj, ha_mem, rfl⟩ := Finset.mem_subsumSet_val_iff_exists_inj.mp hg
      rw [Fin.sum_univ_two]
      have h0 : a 0 ∈ A := ha_mem 0
      have h1 : a 1 ∈ A := ha_mem 1
      have hne : a 0 ≠ a 1 := fun h ↦ Fin.zero_ne_one (ha_inj h)
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;>
        rw [h0, h1] at hne ⊢ <;> first | exact absurd rfl hne | decide
    · intro hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact pair_mem_subsumSet_two (x := 0) (y := 1) (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (x := 0) (y := 2) (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (x := 0) (y := 3) (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (x := 1) (y := 3) (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (x := 2) (y := 3) (by decide) (by decide) (by decide)
  refine ⟨A, by decide, by decide, ?_, ?_⟩
  · rw [hsub]; decide
  · rw [hsub]; decide

/-- Composite-modulus counterexample in `ZMod 6`: for `A = {0, 1, 3, 4}` (a union of two cosets of
`{0, 3}`) and `k = 2`, `#(A.val.subsumSet 2) = 4 < 5 = min 6 (2 * #A - 2 ^ 2 + 1)`, showing that
the primality hypothesis in `ZMod.card_subsumSet_ge_dias_da_silva_hamidoune` cannot be dropped. -/
theorem exists_subsumSet_composite_lt_zmod6 :
    ∃ A : Finset (ZMod 6), A.Nonempty ∧ 2 ≤ #A ∧
      #(A.val.subsumSet 2) = 4 ∧
      #(A.val.subsumSet 2) < min 6 (2 * #A - 2 ^ 2 + 1) := by
  let A : Finset (ZMod 6) := {0, 1, 3, 4}
  have hsub : A.val.subsumSet 2 = ({1, 3, 4, 5} : Finset (ZMod 6)) := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, ha_inj, ha_mem, rfl⟩ := Finset.mem_subsumSet_val_iff_exists_inj.mp hg
      rw [Fin.sum_univ_two]
      have h0 : a 0 ∈ A := ha_mem 0
      have h1 : a 1 ∈ A := ha_mem 1
      have hne : a 0 ≠ a 1 := fun h ↦ Fin.zero_ne_one (ha_inj h)
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;>
        rw [h0, h1] at hne ⊢ <;> first | exact absurd rfl hne | decide
    · intro hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact pair_mem_subsumSet_two (x := 0) (y := 1) (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (x := 0) (y := 3) (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (x := 0) (y := 4) (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (x := 1) (y := 4) (by decide) (by decide) (by decide)
  refine ⟨A, by decide, by decide, ?_, ?_⟩
  · rw [hsub]; decide
  · rw [hsub]; decide

end ZMod

namespace AddCommGroup

/-- **Dias da Silva–Hamidoune theorem** for finite additive commutative groups of prime cardinality:
if `(Fintype.card G).Prime`, `A : Finset G` is nonempty, and `k : ℕ`, then
`min (Fintype.card G : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤ (#(A.val.subsumSet k) : ℤ)`. -/
theorem card_subsumSet_ge_of_prime_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hp : (Fintype.card G).Prime) {A : Finset G} (hA : A.Nonempty) (k : ℕ) :
    min (Fintype.card G : ℤ) ((k : ℤ) * (#A : ℤ) - (k : ℤ) ^ 2 + 1) ≤
      (#(A.val.subsumSet k) : ℤ) := by
  have : Fact (Fintype.card G).Prime := ⟨hp⟩
  let e : G ≃+ ZMod (Fintype.card G) :=
    addEquivOfPrimeCardEq Nat.card_eq_fintype_card (Nat.card_zmod (Fintype.card G))
  have hcardA : #(A.image e) = #A := Finset.card_image_of_injective A e.injective
  have hcardSub : #((A.image e).val.subsumSet k) = #(A.val.subsumSet k) :=
    Finset.card_subsumSet_val_image_eq_of_injective e.injective A k
  have h := ZMod.card_subsumSet_ge_dias_da_silva_hamidoune hp (hA.image e) k
  rwa [hcardA, hcardSub] at h

end AddCommGroup
