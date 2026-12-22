module

public import PaperLib.InformationTheory.Coding.BerlekampMassey.Basic

import Mathlib.Algebra.CharP.Basic

/-!
# Characteristic-2 Binary Berlekamp–Massey Equivalence

This module develops Berlekamp's characteristic-$2$ odd-step discrepancy vanishing theorem and the
even-step binary Berlekamp–Massey iteration over characteristic-$2$ fields:

1. **Odd-discrepancy vanishing**: `InformationTheory.berlekampMasseyDisc_odd_eq_zero_of_charP_two`
   proves $d_{2r+1} = 0$ whenever $\mathrm{char}(F) = 2$ and $S_{2k+1} = S_k^2$ for all $k$.
2. **Binary Berlekamp--Massey iteration**: defines `InformationTheory.binaryBMStep`,
   `InformationTheory.binaryBMRun`, and `InformationTheory.binaryBMDisc` advancing by $2$ indices
   per step (updating the register length to $2\mu + 1 - L_{2\mu}$ at even index $k = 2\mu$ when
   $d_{2\mu} \neq 0$ and $L_{2\mu} \le \mu$), together with `@[simp, grind =]` transition equations.
3. **State and discrepancy equivalence**: proves
   `InformationTheory.binaryBMRun_eq_berlekampMasseyRun` and
   `InformationTheory.binaryBMDisc_eq_berlekampMasseyDisc`, alongside the concrete period-$3$
   witness `InformationTheory.fibZMod2_binaryBMRun_two` over `ZMod 2`.

## Main declarations

* `InformationTheory.berlekampMasseyDisc_odd_eq_zero_of_charP_two`: vanishing of all odd-indexed
  Berlekamp–Massey discrepancies in characteristic $2$ under $S_{2k+1} = S_k^2$.
* `InformationTheory.binaryBMStep`, `InformationTheory.binaryBMStep_def`,
  `InformationTheory.binaryBMStep_of_discrepancy_eq_zero`,
  `InformationTheory.binaryBMStep_of_discrepancy_ne_zero_of_le`,
  `InformationTheory.binaryBMStep_of_discrepancy_ne_zero_of_lt`,
  `InformationTheory.binaryBMRun`, `InformationTheory.binaryBMRun_def`,
  `InformationTheory.binaryBMRun_zero`, `InformationTheory.binaryBMRun_succ`,
  `InformationTheory.binaryBMDisc`, `InformationTheory.binaryBMDisc_def`,
  `InformationTheory.binaryBMDisc_zero`: even-step binary Berlekamp–Massey state and discrepancy.
* `InformationTheory.binaryBMRun_eq_berlekampMasseyRun`,
  `InformationTheory.binaryBMDisc_eq_berlekampMasseyDisc`,
  `InformationTheory.fibZMod2_binaryBMRun_two`: state/discrepancy equivalence with standard
  Berlekamp–Massey and concrete witness over `ZMod 2`.

## References

* Hong-fu Chou, *Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault
  Probability*, arXiv:2306.08533 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace InformationTheory

open Polynomial

/-! ### 1. Characteristic-$2$ Odd-Step Vanishing and Binary Iteration -/

section CharacteristicTwo

private lemma sum_range_eq_of_natDegree_le {F : Type*} [Semiring F] {P : F[X]} {L M : ℕ}
    (hdeg : P.natDegree ≤ L) (hLM : L ≤ M) (f : ℕ → F) :
    ∑ i ∈ Finset.range (M + 1), P.coeff i * f i =
      ∑ i ∈ Finset.range (L + 1), P.coeff i * f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLM
  rw [show L + d + 1 = (L + 1) + d by omega, Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range d, P.coeff (L + 1 + x) * f (L + 1 + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hzero, add_zero]

private lemma charTwo_add_self {F : Type*} [CommRing F] [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := (CharP.cast_eq_zero_iff F 2 2).mpr dvd_rfl
  calc
    x + x = 2 * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma charTwo_eq_of_add_eq_zero {F : Type*} [CommRing F] [CharP F 2] {x y : F}
    (h : x + y = 0) : x = y := by
  calc
    x = x + (y + y) := by rw [charTwo_add_self y, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma charTwo_add_sq {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [charTwo_add_self, add_zero]

private lemma charTwo_sum_sq {F ι : Type*} [CommRing F] [CharP F 2] (s : Finset ι)
    (f : ι → F) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, charTwo_add_sq, ih]

private lemma sum_range_two_mul_add_one_eq_zero_of_symm {F : Type*} [CommRing F] [CharP F 2]
    (f : ℕ → F) (m : ℕ) (hsymm : ∀ i ≤ 2 * m + 1, f (2 * m + 1 - i) = f i) :
    ∑ i ∈ Finset.range (2 * m + 2), f i = 0 := by
  rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (m + 1), f (m + 1 + x) = ∑ i ∈ Finset.range (m + 1), f i := by
    rw [← Finset.sum_range_reflect (fun x ↦ f (m + 1 + x)) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show m + 1 + (m + 1 - 1 - i) = 2 * m + 1 - i by omega]
    exact hsymm i (by omega)
  rw [h2, charTwo_add_self]

private lemma sum_range_two_mul_eq_mid_of_symm {F : Type*} [CommRing F] [CharP F 2]
    (f : ℕ → F) (m : ℕ) (hsymm : ∀ i ≤ 2 * m, f (2 * m - i) = f i) :
    ∑ i ∈ Finset.range (2 * m + 1), f i = f m := by
  rw [show 2 * m + 1 = m + (1 + m) by omega, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_one, add_zero]
  have h2 : ∑ x ∈ Finset.range m, f (m + (1 + x)) = ∑ i ∈ Finset.range m, f i := by
    rw [← Finset.sum_range_reflect (fun x ↦ f (m + (1 + x))) m]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [show m + (1 + (m - 1 - i)) = 2 * m - i by omega]
    exact hsymm i (by omega)
  rw [h2, add_comm (f m), ← add_assoc, charTwo_add_self, zero_add]

private lemma sum_range_two_mul_of_odd_zero {F : Type*} [CommRing F] (a b : ℕ → F) (m : ℕ)
    (hodd : ∀ j < m, b (2 * j + 1) = 0) :
    ∑ i ∈ Finset.range (2 * m + 1), a (2 * m - i) * b i =
      ∑ j ∈ Finset.range (m + 1), a (2 * (m - j)) * b (2 * j) := by
  induction m generalizing a with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_add]
    have h1 :
        ∑ i ∈ Finset.range (2 * k + 1), a (2 * (k + 1) - i) * b i =
          ∑ j ∈ Finset.range (k + 1), a (2 * (k + 1 - j)) * b (2 * j) := by
      have hcongr1 :
          ∑ i ∈ Finset.range (2 * k + 1), a (2 * (k + 1) - i) * b i =
            ∑ i ∈ Finset.range (2 * k + 1), a (2 * k - i + 2) * b i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hik : i < 2 * k + 1 := Finset.mem_range.mp hi
          rw [show 2 * (k + 1) - i = 2 * k - i + 2 by omega]
      rw [hcongr1, ih (fun x ↦ a (x + 2)) (fun j hj ↦ hodd j (by omega))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      rw [show 2 * (k - j) + 2 = 2 * (k + 1 - j) by omega]
    have h2 :
        ∑ x ∈ Finset.range 2, a (2 * (k + 1) - (2 * k + 1 + x)) * b (2 * k + 1 + x) =
          a (2 * (k + 1 - (k + 1))) * b (2 * (k + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, hodd k (Nat.lt_succ_self k), mul_zero,
        zero_add, show 2 * (k + 1) - (2 * k + 1 + 1) = 2 * (k + 1 - (k + 1)) by omega,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    rw [h1, h2]
    symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ]

private lemma sum_range_two_mul_of_odd_zero_left {F : Type*} [CommRing F] (a b : ℕ → F) (m : ℕ)
    (hodd : ∀ j < m, a (2 * j + 1) = 0) :
    ∑ i ∈ Finset.range (2 * m + 1), a i * b (2 * m - i) =
      ∑ j ∈ Finset.range (m + 1), a (2 * j) * b (2 * (m - j)) := by
  have hcongr :
      ∑ i ∈ Finset.range (2 * m + 1), a i * b (2 * m - i) =
        ∑ i ∈ Finset.range (2 * m + 1), b (2 * m - i) * a i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcongr, sum_range_two_mul_of_odd_zero b a m hodd]
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma charTwo_poly_sq_coeff_even {F : Type*} [CommRing F] [CharP F 2]
    (A : F[X]) (m : ℕ) :
    (A ^ 2).coeff (2 * m) = (A.coeff m) ^ 2 := by
  rw [sq, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * A.coeff j),
    Nat.succ_eq_add_one,
    sum_range_two_mul_eq_mid_of_symm _ m (fun i hi ↦ by
      rw [show 2 * m - (2 * m - i) = i by omega, mul_comm]),
    show 2 * m - m = m by omega]
  exact (sq (A.coeff m)).symm

private lemma charTwo_poly_sq_coeff_odd {F : Type*} [CommRing F] [CharP F 2]
    (A : F[X]) (m : ℕ) :
    (A ^ 2).coeff (2 * m + 1) = 0 := by
  rw [sq, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * A.coeff j),
    Nat.succ_eq_add_one]
  exact sum_range_two_mul_add_one_eq_zero_of_symm _ m (fun i hi ↦ by
    rw [show 2 * m + 1 - (2 * m + 1 - i) = i by omega, mul_comm])

private def seriesPoly {F : Type*} [Semiring F] (S : ℕ → F) (N : ℕ) : F[X] :=
  1 + ∑ m ∈ Finset.range N, Polynomial.C (S m) * Polynomial.X ^ (m + 1)

private lemma seriesPoly_coeff_zero {F : Type*} [Semiring F] (S : ℕ → F) (N : ℕ) :
    (seriesPoly S N).coeff 0 = 1 := by
  simp [seriesPoly]

private lemma seriesPoly_coeff_succ {F : Type*} [Semiring F] (S : ℕ → F) {N m : ℕ}
    (hm : m < N) :
    (seriesPoly S N).coeff (m + 1) = S m := by
  rw [seriesPoly, Polynomial.coeff_add]
  simp_rw [← Polynomial.lcoeff_apply (m + 1)]
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add, Nat.add_right_cancel_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · exfalso; exact hmem (Finset.mem_range.mpr hm)

private lemma mul_seriesPoly_coeff_succ {F : Type*} [Semiring F] (S : ℕ → F) (Λ : F[X])
    {N n : ℕ} (hn : n < N) :
    (Λ * seriesPoly S N).coeff (n + 1) =
      Λ.coeff (n + 1) + ∑ i ∈ Finset.range (n + 1), Λ.coeff i * S (n - i) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Λ.coeff i * (seriesPoly S N).coeff j),
    Nat.succ_eq_add_one, Finset.sum_range_succ, Nat.sub_self, seriesPoly_coeff_zero, mul_one,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n + 1 := Finset.mem_range.mp hi
  rw [show n + 1 - i = (n - i) + 1 by omega, seriesPoly_coeff_succ S (by omega)]

private lemma disc_eq_mul_seriesPoly_coeff {F : Type*} [Field F] (S : ℕ → F) {k N : ℕ}
    (hk : k < N) :
    berlekampMasseyDisc S k =
      ((berlekampMasseyRun S k).connPoly * seriesPoly S N).coeff (k + 1) := by
  have hlen : (berlekampMasseyRun S k).lfsrLen ≤ k := berlekampMasseyRun_lfsrLen_le S k
  have hdeg : (berlekampMasseyRun S k).connPoly.natDegree ≤ (berlekampMasseyRun S k).lfsrLen :=
    (berlekampMasseyRun_isLFSRGenerator S k).2.1
  rw [mul_seriesPoly_coeff_succ S _ hk,
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (by omega : (berlekampMasseyRun S k).connPoly.natDegree < k + 1),
    zero_add, berlekampMasseyDisc_def, BMState.discrepancy_def]
  exact (sum_range_eq_of_natDegree_le hdeg hlen (fun i ↦ S (k - i))).symm

private lemma charTwo_sq_mul_seriesPoly_coeff_even {F : Type*} [CommRing F] [CharP F 2]
    {S : ℕ → F} (hS : ∀ k, S (2 * k + 1) = (S k) ^ 2) (Λ : F[X]) {N m : ℕ}
    (h2m : 2 * m ≤ N) :
    (Λ ^ 2 * seriesPoly S N).coeff (2 * m) = ((Λ * seriesPoly S N).coeff m) ^ 2 := by
  cases m with
  | zero =>
    rw [mul_zero, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      show (0 : ℕ) = 2 * 0 from rfl, charTwo_poly_sq_coeff_even, seriesPoly_coeff_zero,
      mul_one, mul_one]
  | succ m =>
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (Λ ^ 2).coeff i * (seriesPoly S N).coeff j),
      Nat.succ_eq_add_one,
      sum_range_two_mul_of_odd_zero_left (fun i ↦ (Λ ^ 2).coeff i)
        (fun i ↦ (seriesPoly S N).coeff i) (m + 1) (fun j _ ↦ charTwo_poly_sq_coeff_odd Λ j),
      Finset.sum_range_succ, Nat.sub_self, seriesPoly_coeff_zero, mul_one,
      charTwo_poly_sq_coeff_even, add_comm, mul_seriesPoly_coeff_succ S Λ (by omega : m < N),
      charTwo_add_sq, charTwo_sum_sq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m + 1 := Finset.mem_range.mp hj
    rw [charTwo_poly_sq_coeff_even, show 2 * (m + 1 - j) = (2 * (m - j) + 1) + 1 by omega,
      seriesPoly_coeff_succ S (by omega), hS (m - j), mul_pow]

private lemma charTwo_hankel_mid_sum {F : Type*} [CommRing F] [CharP F 2] (H : F[X]) (k : ℕ)
    (hodd : ∀ j ≤ k, H.coeff (2 * j + 1) = 0) :
    ∑ x ∈ Finset.range k, H.coeff (2 * (k - x)) * H.coeff (2 * (x + 1)) =
      (H.coeff (k + 1)) ^ 2 := by
  rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hkt : k + 1 = 2 * t := by omega
    rw [hkt]
    cases t with
    | zero => omega
    | succ t =>
      rw [show k = 2 * t + 1 by omega]
      have hsymm := sum_range_two_mul_eq_mid_of_symm
        (fun x ↦ H.coeff (2 * (2 * t + 1 - x)) * H.coeff (2 * (x + 1))) t (fun i hi ↦ by
          rw [show 2 * (2 * t + 1 - (2 * t - i)) = 2 * (i + 1) by omega,
            show 2 * (2 * t - i + 1) = 2 * (2 * t + 1 - i) by omega, mul_comm])
      rw [hsymm, show 2 * (2 * t + 1 - t) = 2 * (t + 1) by omega, ← sq]
  · have hkt : k + 1 = 2 * t + 1 := by omega
    rw [hkt, hodd t (by omega), zero_pow (by omega)]
    cases t with
    | zero => simp [show k = 0 by omega]
    | succ t =>
      rw [show k = 2 * t + 2 by omega]
      exact sum_range_two_mul_add_one_eq_zero_of_symm
        (fun x ↦ H.coeff (2 * (2 * t + 2 - x)) * H.coeff (2 * (x + 1))) t (fun i hi ↦ by
          rw [show 2 * t + 2 - (2 * t + 1 - i) = i + 1 by omega,
            show 2 * t + 1 - i + 1 = 2 * t + 2 - i by omega, mul_comm])

private lemma charTwo_odd_coeff_zero_aux {F : Type*} [Field F] {S : ℕ → F} {r N : ℕ}
    (hodd : ∀ q < r, berlekampMasseyDisc S (2 * q + 1) = 0)
    (hN : 2 * r + 2 ≤ N) :
    ∀ k ≤ 2 * r + 1, ∀ j, 2 * j + 1 ≤ k →
      ((berlekampMasseyRun S k).connPoly * seriesPoly S N).coeff (2 * j + 1) = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro j hj
    cases k with
    | zero => omega
    | succ k =>
      rw [berlekampMasseyRun_succ]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · let st := berlekampMasseyRun S (m + m)
        let d := st.discrepancy S (m + m)
        have hd_eq : d = berlekampMasseyDisc S (m + m) := rfl
        by_cases hd : d = 0
        · rw [BMState.step_of_discrepancy_eq_zero hd]
          rcases Nat.lt_or_eq_of_le hj with hj_lt | hj_eq
          · exact ihk (m + m) (Nat.lt_succ_self _) (by omega) j (by omega)
          · have hjm : j = m := by omega
            dsimp only [st]
            rw [hjm, show 2 * m + 1 = (m + m) + 1 by omega,
              ← disc_eq_mul_seriesPoly_coeff S (by omega : m + m < N)]
            exact hd_eq.symm.trans hd
        · have hprev_ne := berlekampMasseyRun_prevDisc_ne S (m + m)
          have hsh_pos : 1 ≤ st.shift := berlekampMasseyRun_shift_pos S (m + m)
          have hprev_spec := berlekampMasseyRun_prev_spec S (m + m)
          have hpoly :
              (st.step S (m + m)).connPoly =
                st.connPoly -
                  Polynomial.C (d / st.prevDisc) * (Polynomial.X ^ st.shift * st.prevPoly) := by
            by_cases h2L : 2 * st.lfsrLen ≤ m + m
            · rw [BMState.step_of_discrepancy_ne_zero_of_le hd h2L]
            · rw [BMState.step_of_discrepancy_ne_zero_of_lt hd (Nat.lt_of_not_le h2L)]
          rw [hpoly, sub_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
          rcases Nat.lt_or_eq_of_le hj with hj_lt | hj_eq
          · have h1 : (st.connPoly * seriesPoly S N).coeff (2 * j + 1) = 0 :=
              ihk (m + m) (Nat.lt_succ_self _) (by omega) j (by omega)
            have h2 :
                ((Polynomial.X ^ st.shift * st.prevPoly) * seriesPoly S N).coeff (2 * j + 1) =
                  0 := by
              rcases hprev_spec with ⟨_, hB1, hsh, _, _⟩ |
                  ⟨_, hsh_le, _, hB, _, _, _, hb⟩
              · rw [hB1, mul_one, hsh, Polynomial.coeff_X_pow_mul']
                split_ifs with hle
                · exfalso; omega
                · rfl
              · let p := m + m - st.shift
                have hp_lt : p < m + m := by omega
                have hp_even : Even p := by
                  by_contra hp_odd
                  obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hp_odd
                  have hp_eq : m + m - (berlekampMasseyRun S (m + m)).shift = 2 * q + 1 := hq
                  rw [hp_eq] at hb
                  exact hprev_ne (hb.trans (hodd q (by omega)))
                rw [mul_assoc, Polynomial.coeff_X_pow_mul']
                split_ifs with hle
                · obtain ⟨t, ht⟩ := hp_even
                  have hodd_sub : ∃ j', 2 * j' + 1 = 2 * j + 1 - st.shift :=
                    ⟨(2 * j + 1 - st.shift) / 2, by omega⟩
                  obtain ⟨j', hj'⟩ := hodd_sub
                  rw [← hj', hB]
                  exact ihk p (Nat.lt_succ_of_lt hp_lt) (by omega) j' (by omega)
                · rfl
            rw [h1, h2, mul_zero, sub_zero]
          · have hjm : j = m := by omega
            have h1 : (st.connPoly * seriesPoly S N).coeff (2 * j + 1) = d := by
              rw [hjm, show 2 * m + 1 = (m + m) + 1 by omega,
                ← disc_eq_mul_seriesPoly_coeff S (by omega : m + m < N)]
              exact hd_eq.symm
            have h2 :
                ((Polynomial.X ^ st.shift * st.prevPoly) * seriesPoly S N).coeff (2 * j + 1) =
                  st.prevDisc := by
              rcases hprev_spec with ⟨_, hB1, hsh, hb1, _⟩ |
                  ⟨_, hsh_le, _, hB, _, _, _, hb⟩
              · rw [hB1, mul_one, hsh, hjm, show 2 * m + 1 = m + m + 1 by omega,
                  Polynomial.coeff_X_pow_mul']
                split_ifs with hle
                · rw [Nat.sub_self, seriesPoly_coeff_zero, hb1]
                · exfalso; exact hle le_rfl
              · let p := m + m - st.shift
                have hsh_le' : st.shift ≤ m + m := hsh_le
                rw [mul_assoc, hjm, Polynomial.coeff_X_pow_mul']
                split_ifs with hle
                · rw [show 2 * m + 1 - st.shift = p + 1 by omega, hB,
                    ← disc_eq_mul_seriesPoly_coeff S (by omega : p < N)]
                  exact hb.symm
                · exfalso; omega
            rw [h1, h2, div_mul_cancel₀ d hprev_ne, sub_self]
      · have hd0 : (berlekampMasseyRun S (2 * m + 1)).discrepancy S (2 * m + 1) = 0 :=
          hodd m (by omega)
        rw [BMState.step_of_discrepancy_eq_zero hd0]
        exact ihk (2 * m + 1) (Nat.lt_succ_self _) (by omega) j (by omega)

/-- In characteristic `2`, if `S (2 * k + 1) = (S k) ^ 2` for all `k`, then every odd-indexed
Berlekamp–Massey discrepancy `berlekampMasseyDisc S (2 * r + 1)` vanishes. -/
theorem berlekampMasseyDisc_odd_eq_zero_of_charP_two {F : Type*} [Field F] [CharP F 2]
    {S : ℕ → F} (hS : ∀ k, S (2 * k + 1) = (S k) ^ 2) (r : ℕ) :
    berlekampMasseyDisc S (2 * r + 1) = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ihr =>
    set N := 2 * r + 2
    set Λ := (berlekampMasseyRun S (2 * r + 1)).connPoly
    set G := seriesPoly S N
    set H := Λ * G
    have hodd : ∀ j ≤ r, H.coeff (2 * j + 1) = 0 := fun j hj ↦
      charTwo_odd_coeff_zero_aux ihr (le_refl N) (2 * r + 1) le_rfl j (by omega)
    have hH0 : H.coeff 0 = 1 := by
      rw [Polynomial.mul_coeff_zero, (berlekampMasseyRun_isLFSRGenerator S (2 * r + 1)).1,
        seriesPoly_coeff_zero, mul_one]
    have hreflect :
        ∀ (a b : ℕ → F) (m : ℕ),
          ∑ i ∈ Finset.range (2 * m + 1), a i * b (2 * m - i) =
            ∑ i ∈ Finset.range (2 * m + 1), a (2 * m - i) * b i := by
      intro a b m
      rw [← Finset.sum_range_reflect (fun i ↦ a i * b (2 * m - i)) (2 * m + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show 2 * m + 1 - 1 - i = 2 * m - i by omega,
        show 2 * m - (2 * m - i) = i by omega]
    have heven_eq : ∀ m ≤ r, Λ.coeff (2 * m) = H.coeff (2 * m) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm
        have hLH : (Λ * H).coeff (2 * m) = (H.coeff m) ^ 2 := by
          have hassoc : Λ * H = Λ ^ 2 * G := by ring
          rw [hassoc, charTwo_sq_mul_seriesPoly_coeff_even hS Λ (by omega : 2 * m ≤ N)]
        rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Λ.coeff i * H.coeff j),
          Nat.succ_eq_add_one, hreflect (fun i ↦ Λ.coeff i) (fun i ↦ H.coeff i) m,
          sum_range_two_mul_of_odd_zero (fun i ↦ Λ.coeff i) (fun i ↦ H.coeff i) m
            (fun j hj ↦ hodd j (by omega))] at hLH
        cases m with
        | zero =>
          rw [Finset.sum_range_one, mul_zero, Nat.sub_zero, hH0, mul_one, one_pow, mul_zero]
            at hLH
          rw [mul_zero, hLH, hH0]
        | succ k =>
          rw [Finset.sum_range_succ, Nat.sub_self, mul_zero,
            (berlekampMasseyRun_isLFSRGenerator S (2 * r + 1)).1, one_mul,
            Finset.sum_range_succ', Nat.sub_zero, hH0, mul_one] at hLH
          have hmid :
              ∑ x ∈ Finset.range k,
                  Λ.coeff (2 * (k + 1 - (x + 1))) * H.coeff (2 * (x + 1)) =
                (H.coeff (k + 1)) ^ 2 := by
            have hcongr :
                ∑ x ∈ Finset.range k,
                    Λ.coeff (2 * (k + 1 - (x + 1))) * H.coeff (2 * (x + 1)) =
                  ∑ x ∈ Finset.range k,
                    H.coeff (2 * (k - x)) * H.coeff (2 * (x + 1)) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hxk : x < k := Finset.mem_range.mp hx
              rw [show k + 1 - (x + 1) = k - x by omega, ihm (k - x) (by omega) (by omega)]
            rw [hcongr]
            exact charTwo_hankel_mid_sum H k (fun j hj ↦ hodd j (by omega))
          rw [hmid] at hLH
          have hcancel : Λ.coeff (2 * (k + 1)) + H.coeff (2 * (k + 1)) = 0 := by
            have h1 :
                (H.coeff (k + 1)) ^ 2 + (Λ.coeff (2 * (k + 1)) + H.coeff (2 * (k + 1))) =
                  (H.coeff (k + 1)) ^ 2 + 0 := by
              calc
                (H.coeff (k + 1)) ^ 2 + (Λ.coeff (2 * (k + 1)) + H.coeff (2 * (k + 1)))
                  = (H.coeff (k + 1)) ^ 2 + Λ.coeff (2 * (k + 1)) + H.coeff (2 * (k + 1)) := by
                    ring
                _ = (H.coeff (k + 1)) ^ 2 := hLH
                _ = (H.coeff (k + 1)) ^ 2 + 0 := (add_zero _).symm
            exact add_left_cancel h1
          exact charTwo_eq_of_add_eq_zero hcancel
    have hLH_top : (Λ * H).coeff (2 * (r + 1)) = (H.coeff (r + 1)) ^ 2 := by
      have hassoc : Λ * H = Λ ^ 2 * G := by ring
      rw [hassoc, charTwo_sq_mul_seriesPoly_coeff_even hS Λ (by omega : 2 * (r + 1) ≤ N)]
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Λ.coeff i * H.coeff j),
      Nat.succ_eq_add_one, hreflect (fun i ↦ Λ.coeff i) (fun i ↦ H.coeff i) (r + 1),
      sum_range_two_mul_of_odd_zero (fun i ↦ Λ.coeff i) (fun i ↦ H.coeff i) (r + 1)
        (fun j hj ↦ hodd j (by omega)),
      Finset.sum_range_succ, Nat.sub_self, mul_zero,
      (berlekampMasseyRun_isLFSRGenerator S (2 * r + 1)).1, one_mul,
      Finset.sum_range_succ'] at hLH_top
    have hdeg_top : Λ.natDegree < 2 * (r + 1) := by
      have h1 : Λ.natDegree ≤ (berlekampMasseyRun S (2 * r + 1)).lfsrLen :=
        (berlekampMasseyRun_isLFSRGenerator S (2 * r + 1)).2.1
      have h2 := berlekampMasseyRun_lfsrLen_le S (2 * r + 1)
      omega
    rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_top, zero_mul, add_zero]
      at hLH_top
    have hmid_top :
        ∑ x ∈ Finset.range r, Λ.coeff (2 * (r + 1 - (x + 1))) * H.coeff (2 * (x + 1)) =
          (H.coeff (r + 1)) ^ 2 := by
      have hcongr :
          ∑ x ∈ Finset.range r, Λ.coeff (2 * (r + 1 - (x + 1))) * H.coeff (2 * (x + 1)) =
            ∑ x ∈ Finset.range r, H.coeff (2 * (r - x)) * H.coeff (2 * (x + 1)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxr : x < r := Finset.mem_range.mp hx
        rw [show r + 1 - (x + 1) = r - x by omega, heven_eq (r - x) (by omega)]
      rw [hcongr]
      exact charTwo_hankel_mid_sum H r hodd
    rw [hmid_top] at hLH_top
    have hH_top : H.coeff (2 * r + 2) = 0 := by
      have h1 : (H.coeff (r + 1)) ^ 2 + H.coeff (2 * r + 2) = (H.coeff (r + 1)) ^ 2 + 0 := by
        calc
          (H.coeff (r + 1)) ^ 2 + H.coeff (2 * r + 2)
            = (H.coeff (r + 1)) ^ 2 + H.coeff (2 * (r + 1)) := by ring_nf
          _ = (H.coeff (r + 1)) ^ 2 := hLH_top
          _ = (H.coeff (r + 1)) ^ 2 + 0 := (add_zero _).symm
      exact add_left_cancel h1
    rw [disc_eq_mul_seriesPoly_coeff S (by omega : 2 * r + 1 < N)]
    exact hH_top

/-- Even-step transition of the binary Berlekamp–Massey iteration at index `2 * μ` in
characteristic `2`, advancing the shift counter by `2` and setting the updated register length
to `2 * μ + 1 - st.lfsrLen` when `st.lfsrLen ≤ μ`. -/
def binaryBMStep {F : Type*} [Field F] (S : ℕ → F) (μ : ℕ) (st : BMState F) : BMState F :=
  let _ := Classical.propDecidable
  let d := st.discrepancy S (2 * μ)
  if d = 0 then
    { st with shift := st.shift + 2 }
  else
    let nextPoly :=
      st.connPoly - Polynomial.C (d / st.prevDisc) * (Polynomial.X ^ st.shift * st.prevPoly)
    if st.lfsrLen ≤ μ then
      ⟨nextPoly, st.connPoly, 2 * μ + 1 - st.lfsrLen, 2, d⟩
    else
      { st with connPoly := nextPoly, shift := st.shift + 2 }

/-- Definitional equality unfolding `binaryBMStep`. -/
theorem binaryBMStep_def {F : Type*} [Field F] (S : ℕ → F) (μ : ℕ) (st : BMState F) :
    binaryBMStep S μ st =
      let _ := Classical.propDecidable
      let d := st.discrepancy S (2 * μ)
      if d = 0 then
        { st with shift := st.shift + 2 }
      else
        let nextPoly :=
          st.connPoly - Polynomial.C (d / st.prevDisc) * (Polynomial.X ^ st.shift * st.prevPoly)
        if st.lfsrLen ≤ μ then
          ⟨nextPoly, st.connPoly, 2 * μ + 1 - st.lfsrLen, 2, d⟩
        else
          { st with connPoly := nextPoly, shift := st.shift + 2 } :=
  rfl

/-- Transition of `binaryBMStep` when the discrepancy at `2 * μ` vanishes. -/
@[simp, grind =]
theorem binaryBMStep_of_discrepancy_eq_zero {F : Type*} [Field F] {S : ℕ → F} {μ : ℕ}
    {st : BMState F} (hd : st.discrepancy S (2 * μ) = 0) :
    binaryBMStep S μ st = { st with shift := st.shift + 2 } := by
  classical
  simp [binaryBMStep_def, hd]

/-- Transition of `binaryBMStep` when the discrepancy at `2 * μ` is nonzero and `st.lfsrLen ≤ μ`.
-/
@[simp, grind =]
theorem binaryBMStep_of_discrepancy_ne_zero_of_le {F : Type*} [Field F] {S : ℕ → F} {μ : ℕ}
    {st : BMState F} (hd : st.discrepancy S (2 * μ) ≠ 0) (hμ : st.lfsrLen ≤ μ) :
    binaryBMStep S μ st =
      ⟨st.connPoly -
          Polynomial.C (st.discrepancy S (2 * μ) / st.prevDisc) *
            (Polynomial.X ^ st.shift * st.prevPoly),
        st.connPoly, 2 * μ + 1 - st.lfsrLen, 2, st.discrepancy S (2 * μ)⟩ := by
  classical
  simp [binaryBMStep_def, hd, hμ]

/-- Transition of `binaryBMStep` when the discrepancy at `2 * μ` is nonzero and `μ < st.lfsrLen`.
-/
@[simp, grind =]
theorem binaryBMStep_of_discrepancy_ne_zero_of_lt {F : Type*} [Field F] {S : ℕ → F} {μ : ℕ}
    {st : BMState F} (hd : st.discrepancy S (2 * μ) ≠ 0) (hμ : μ < st.lfsrLen) :
    binaryBMStep S μ st =
      { st with
        connPoly :=
          st.connPoly -
            Polynomial.C (st.discrepancy S (2 * μ) / st.prevDisc) *
              (Polynomial.X ^ st.shift * st.prevPoly)
        shift := st.shift + 2 } := by
  classical
  have hnot : ¬ st.lfsrLen ≤ μ := Nat.not_le_of_gt hμ
  simp [binaryBMStep_def, hd, hnot]

/-- State of the binary Berlekamp–Massey iteration after `μ` even steps. -/
def binaryBMRun {F : Type*} [Field F] (S : ℕ → F) (μ : ℕ) : BMState F :=
  Nat.rec (BMState.init F) (fun k st ↦ binaryBMStep S k st) μ

/-- Definitional equality unfolding `binaryBMRun`. -/
theorem binaryBMRun_def {F : Type*} [Field F] (S : ℕ → F) (μ : ℕ) :
    binaryBMRun S μ = Nat.rec (BMState.init F) (fun k st ↦ binaryBMStep S k st) μ :=
  rfl

/-- At step `0`, `binaryBMRun` returns `BMState.init F`. -/
@[simp, grind =]
theorem binaryBMRun_zero {F : Type*} [Field F] (S : ℕ → F) :
    binaryBMRun S 0 = BMState.init F :=
  rfl

/-- At step `μ + 1`, `binaryBMRun` applies `binaryBMStep` to the state at step `μ`. -/
@[simp, grind =]
theorem binaryBMRun_succ {F : Type*} [Field F] (S : ℕ → F) (μ : ℕ) :
    binaryBMRun S (μ + 1) = binaryBMStep S μ (binaryBMRun S μ) :=
  rfl

/-- Even-step discrepancy `(binaryBMRun S μ).discrepancy S (2 * μ)` of the binary
Berlekamp–Massey iteration. -/
def binaryBMDisc {F : Type*} [Field F] (S : ℕ → F) (μ : ℕ) : F :=
  (binaryBMRun S μ).discrepancy S (2 * μ)

/-- Definitional equality unfolding `binaryBMDisc`. -/
theorem binaryBMDisc_def {F : Type*} [Field F] (S : ℕ → F) (μ : ℕ) :
    binaryBMDisc S μ = (binaryBMRun S μ).discrepancy S (2 * μ) :=
  rfl

/-- At step `0`, `binaryBMDisc` equals `S 0`. -/
@[simp, grind =]
theorem binaryBMDisc_zero {F : Type*} [Field F] (S : ℕ → F) :
    binaryBMDisc S 0 = S 0 := by
  simp [binaryBMDisc_def]

/-- In characteristic `2`, when `S (2 * k + 1) = (S k) ^ 2` for all `k`, the `μ`-th binary
Berlekamp–Massey state equals the `(2 * μ)`-th standard Berlekamp–Massey state. -/
theorem binaryBMRun_eq_berlekampMasseyRun {F : Type*} [Field F] [CharP F 2] {S : ℕ → F}
    (hS : ∀ k, S (2 * k + 1) = (S k) ^ 2) (μ : ℕ) :
    binaryBMRun S μ = berlekampMasseyRun S (2 * μ) := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [binaryBMRun_succ, ih, show 2 * (μ + 1) = (2 * μ + 1) + 1 by omega,
      berlekampMasseyRun_succ, berlekampMasseyRun_succ]
    set st := berlekampMasseyRun S (2 * μ)
    have hodd : (st.step S (2 * μ)).discrepancy S (2 * μ + 1) = 0 := by
      have h := berlekampMasseyDisc_odd_eq_zero_of_charP_two hS μ
      rw [berlekampMasseyDisc_def, berlekampMasseyRun_succ] at h
      exact h
    by_cases hd : st.discrepancy S (2 * μ) = 0
    · rw [BMState.step_of_discrepancy_eq_zero hd] at hodd ⊢
      rw [binaryBMStep_of_discrepancy_eq_zero hd, BMState.step_of_discrepancy_eq_zero hodd]
    · by_cases hμ : st.lfsrLen ≤ μ
      · have h2μ : 2 * st.lfsrLen ≤ 2 * μ := by omega
        rw [BMState.step_of_discrepancy_ne_zero_of_le hd h2μ] at hodd ⊢
        rw [binaryBMStep_of_discrepancy_ne_zero_of_le hd hμ,
          BMState.step_of_discrepancy_eq_zero hodd]
      · have hlt : μ < st.lfsrLen := Nat.lt_of_not_le hμ
        have h2lt : 2 * μ < 2 * st.lfsrLen := by omega
        rw [BMState.step_of_discrepancy_ne_zero_of_lt hd h2lt] at hodd ⊢
        rw [binaryBMStep_of_discrepancy_ne_zero_of_lt hd hlt,
          BMState.step_of_discrepancy_eq_zero hodd]

/-- In characteristic `2`, when `S (2 * k + 1) = (S k) ^ 2` for all `k`, the `μ`-th binary
Berlekamp–Massey discrepancy equals `berlekampMasseyDisc S (2 * μ)`. -/
theorem binaryBMDisc_eq_berlekampMasseyDisc {F : Type*} [Field F] [CharP F 2] {S : ℕ → F}
    (hS : ∀ k, S (2 * k + 1) = (S k) ^ 2) (μ : ℕ) :
    binaryBMDisc S μ = berlekampMasseyDisc S (2 * μ) := by
  rw [binaryBMDisc_def, binaryBMRun_eq_berlekampMasseyRun hS, berlekampMasseyDisc_def]

end CharacteristicTwo


/-! ### 2. Concrete Witness over `ZMod 2` -/

section Witnesses

/-- Characteristic-$2$ Frobenius property `fibZMod2 (2 * k + 1) = (fibZMod2 k) ^ 2` and binary
Berlekamp–Massey agreement `binaryBMRun fibZMod2 2 = berlekampMasseyRun fibZMod2 4`. -/
theorem fibZMod2_binaryBMRun_two :
    (∀ k, fibZMod2 (2 * k + 1) = (fibZMod2 k) ^ 2) ∧
      binaryBMRun fibZMod2 2 = berlekampMasseyRun fibZMod2 4 := by
  have hS : ∀ k, fibZMod2 (2 * k + 1) = (fibZMod2 k) ^ 2 := by
    intro k
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hk | hk | hk
    · simp only [fibZMod2_apply, hk, show (2 * k + 1) % 3 = 1 by omega]
      decide
    · simp only [fibZMod2_apply, hk, show (2 * k + 1) % 3 = 0 by omega]
      decide
    · simp only [fibZMod2_apply, hk, show (2 * k + 1) % 3 = 2 by omega]
      decide
  exact ⟨hS, binaryBMRun_eq_berlekampMasseyRun hS 2⟩

end Witnesses

end InformationTheory
