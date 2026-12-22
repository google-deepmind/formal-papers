/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Equidistribution
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.PolynomialLattice
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.Spectral.TorsionalRigidity.MultiplyConnected

/-!
# Binary Niederreiter–Sobol `(t, d)`-Sequences and Domain Equidistribution

This module constructs an explicit binary Niederreiter–Sobol `(t, d)`-sequence over
`(ZMod 2)[X]` with quality parameter `t = ∑ j : Fin d, j.1 = d * (d - 1) / 2`, proves that it is
a base-`2` `(t, d)`-sequence and hence uniformly equidistributed on `[0, 1)^d`, and deduces the
existence of Sobol-derived equidistributed sequences on arbitrary nonempty open boxes, bounded
null-frontier open sets, and bounded Lipschitz domains in `EuclideanSpace ℝ (Fin d)`. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

- `QMC.niederreiterPoly`: canonical monic irreducible polynomial over `ZMod 2` of degree `e`
  (for `1 ≤ e`, and `1` for `e = 0`).
- `QMC.niederreiterBit`: `i`-th binary direction digit (in `ZMod 2`) of the `j`-th coordinate of
  the Niederreiter–Sobol sequence at index `n`.
- `QMC.niederreiterSobolSeq`: explicit base-`2` Niederreiter–Sobol sequence in dimension `d`.

## Main results

- `QMC.isTSequence_niederreiterSobolSeq`: `QMC.niederreiterSobolSeq d` is a base-`2`
  `(t, d)`-sequence with `t = ∑ j : Fin d, j.1`.
- `QMC.isEquidistributedOn_niederreiterSobolSeq_unitHalfOpenBox`: equidistribution of
  `QMC.niederreiterSobolSeq d` on `[0, 1)^d`.
- `QMC.exists_sobolEquidistributedSeq_openBox`,
  `QMC.exists_sobolEquidistributedSeq_of_frontier_null`,
  `QMC.exists_sobolEquidistributedSeq_of_isLipschitzDomain`: existence of Sobol-derived
  equidistributed sequences on nonempty open boxes, bounded null-frontier open sets, and bounded
  Lipschitz domains.

## References

* H. Niederreiter, "Low-discrepancy and low-dispersion sequences", *J. Number Theory* **30**
  (1988), no. 1, 51–70.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (1992), CBMS-NSF
  Regional Conference Series in Applied Mathematics 63, SIAM, Philadelphia, PA, Chapter 4, Section
  4.5, ISBN 978-0-89871-295-7.
* J. Dick and F. Pillichshammer, *Digital Nets and Sequences: Discrepancy Theory and Quasi-Monte
  Carlo Integration* (2010), Cambridge University Press, Cambridge, Chapters 4 and 8, ISBN
  978-0-521-19159-3.
* L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences* (1974), Wiley-Interscience,
  New York.
* Fanze Kong, Zhouyuan Qin, Shuangquan Xie, *Energetic Variational Deep Learning for Solving
  High-Dimensional Stationary Fokker-Planck Equations*, arXiv:2610.03325 (2026) (source licensed
  under CC BY 4.0).

## Tags

quasi-Monte Carlo, Niederreiter sequence, Sobol sequence, (t, d)-sequence, equidistribution,
Lipschitz domain
-/

public section

open scoped BigOperators Polynomial
open MeasureTheory Metric Polynomial

namespace QMC

/-! ### 1. Polynomials, direction digits, and the Niederreiter–Sobol sequence -/

/-- Canonical monic irreducible polynomial over `ZMod 2` of degree `e` (for `1 ≤ e`,
`1` for `e = 0`) used in the binary Niederreiter–Sobol sequence construction. -/
@[expose] noncomputable def niederreiterPoly (e : ℕ) : (ZMod 2)[X] :=
  if he : 1 ≤ e then (exists_irreducible_zmod_natDegree 2 e he).choose else 1

/-- For `1 ≤ e`, `niederreiterPoly e` is monic. -/
lemma niederreiterPoly_monic {e : ℕ} (he : 1 ≤ e) : (niederreiterPoly e).Monic := by
  rw [niederreiterPoly, dite_eq_left he]
  exact (exists_irreducible_zmod_natDegree 2 e he).choose_spec.1

private lemma niederreiterPoly_ne_zero {e : ℕ} (he : 1 ≤ e) : niederreiterPoly e ≠ 0 :=
  (niederreiterPoly_monic he).ne_zero

/-- For `1 ≤ e`, `niederreiterPoly e` is irreducible over `ZMod 2`. -/
lemma niederreiterPoly_irreducible {e : ℕ} (he : 1 ≤ e) : Irreducible (niederreiterPoly e) := by
  rw [niederreiterPoly, dite_eq_left he]
  exact (exists_irreducible_zmod_natDegree 2 e he).choose_spec.2.1

/-- For `1 ≤ e`, `niederreiterPoly e` has natural degree `e`. -/
lemma niederreiterPoly_natDegree {e : ℕ} (he : 1 ≤ e) : (niederreiterPoly e).natDegree = e := by
  rw [niederreiterPoly, dite_eq_left he]
  exact (exists_irreducible_zmod_natDegree 2 e he).choose_spec.2.2

/-- The `i`-th binary direction digit (in `ZMod 2`) of the `j`-th coordinate of the
Niederreiter–Sobol sequence at index `n`. -/
@[expose] noncomputable def niederreiterBit (j n i : ℕ) : ZMod 2 :=
  ∑ r ∈ Finset.range (digitLen 2 n), laurentCoeff (niederreiterPoly (j + 1) ^ (i / (j + 1) + 1))
    (X ^ (i % (j + 1))) (r + 1) * (digit 2 n r : ZMod 2)

/-- Unfolding formula for `niederreiterBit` as a finite Laurent-digit inner product. -/
lemma niederreiterBit_def (j n i : ℕ) : niederreiterBit j n i =
    ∑ r ∈ Finset.range (digitLen 2 n), laurentCoeff (niederreiterPoly (j + 1) ^ (i / (j + 1) + 1))
      (X ^ (i % (j + 1))) (r + 1) * (digit 2 n r : ZMod 2) := rfl

/-- At index `n = 0`, every binary Niederreiter–Sobol direction digit vanishes. -/
@[simp, grind =] lemma niederreiterBit_zero (j i : ℕ) : niederreiterBit j 0 i = 0 := by
  simp [niederreiterBit]

/-- The defining sum of `niederreiterBit j n i` may be taken over any `Finset.range N` with
`digitLen 2 n ≤ N`. -/
lemma niederreiterBit_eq_sum_range {j n i N : ℕ} (hN : digitLen 2 n ≤ N) :
    niederreiterBit j n i = ∑ r ∈ Finset.range N,
      laurentCoeff (niederreiterPoly (j + 1) ^ (i / (j + 1) + 1))
        (X ^ (i % (j + 1))) (r + 1) * (digit 2 n r : ZMod 2) :=
  Finset.sum_subset (Finset.range_mono hN) fun _ _ hr ↦ by
    rw [Finset.mem_range, not_lt] at hr
    rw [digit_eq_zero_of_ge_digitLen (by decide) hr, Nat.cast_zero, mul_zero]

/-- All Niederreiter–Sobol direction digits vanish at fractional positions
`i ≥ digitLen 2 n + j + 1`. -/
lemma niederreiterBit_eq_zero_of_le {j n i : ℕ} (hi : digitLen 2 n + j + 1 ≤ i) :
    niederreiterBit j n i = 0 := by
  rw [niederreiterBit_def]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  set e := j + 1
  set q := i / e
  set u := i % e
  have he : 1 ≤ e := Nat.succ_pos j
  have hu : u < e := Nat.mod_lt i he
  have hid : q * e + u = i := by rw [mul_comm]; exact Nat.div_add_mod i e
  have hdeg_lt : u + (r + 1) < (q + 1) * e := by
    have h1 : u + (r + 1) + e ≤ u + digitLen 2 n + e := by omega
    have h2 : digitLen 2 n + e ≤ q * e + u := by omega
    nlinarith
  have hP_ne : niederreiterPoly e ^ (q + 1) ≠ 0 := ((niederreiterPoly_monic he).pow (q + 1)).ne_zero
  have hnum_deg : (X ^ u * X ^ (r + 1) : (ZMod 2)[X]).degree <
      (niederreiterPoly e ^ (q + 1)).degree := by
    rw [← pow_add, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP_ne,
      Polynomial.natDegree_pow, niederreiterPoly_natDegree he]
    exact_mod_cast hdeg_lt
  rw [laurentCoeff_def, (Polynomial.div_eq_zero_iff hP_ne).2 hnum_deg, Polynomial.coeff_zero,
    zero_mul]

/-- Carry-free block additivity of `niederreiterBit` on `r * 2 ^ m + a` when `a < 2 ^ m`. -/
lemma niederreiterBit_mul_pow_add (j m r : ℕ) {a : ℕ} (ha : a < 2 ^ m) (i : ℕ) :
    niederreiterBit j (r * 2 ^ m + a) i =
      niederreiterBit j (r * 2 ^ m) i + niederreiterBit j a i := by
  rw [niederreiterBit_eq_sum_range (le_max_left _ (max (digitLen 2 (r * 2 ^ m)) (digitLen 2 a))),
    niederreiterBit_eq_sum_range (le_trans (le_max_left _ _) (le_max_right _ _)),
    niederreiterBit_eq_sum_range (le_trans (le_max_right _ _) (le_max_right _ _)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_add, ← Nat.cast_add]
  congr 2
  rw [digit_mul_pow_add ha, digit_mul_pow (by decide : 0 < 2)]
  by_cases hum : u < m
  · simp [hum]
  · push Not at hum
    rw [digit_eq_zero_of_lt (ha.trans_le (Nat.pow_le_pow_right (by decide) hum))]
    simp

/-- Explicit Niederreiter–Sobol sequence in base `2` and dimension `d`, constructed from monic
irreducible polynomials over `ZMod 2` of degrees `1, 2, ..., d`. -/
@[expose] noncomputable def niederreiterSobolSeq (d : ℕ) (n : ℕ) (j : Fin d) : ℝ :=
  ∑ i ∈ Finset.range (digitLen 2 n + j.val + 1),
    ((niederreiterBit j.val n i).val : ℝ) / (2 : ℝ) ^ (i + 1)

/-- Unfolding formula for `niederreiterSobolSeq` as a finite binary expansion. -/
lemma niederreiterSobolSeq_def (d n : ℕ) (j : Fin d) : niederreiterSobolSeq d n j =
    ∑ i ∈ Finset.range (digitLen 2 n + j.val + 1),
      ((niederreiterBit j.val n i).val : ℝ) / (2 : ℝ) ^ (i + 1) := rfl

/-- At index `n = 0`, every coordinate of `niederreiterSobolSeq` vanishes. -/
@[simp, grind =] lemma niederreiterSobolSeq_zero (d : ℕ) (j : Fin d) :
    niederreiterSobolSeq d 0 j = 0 := by
  simp [niederreiterSobolSeq]

/-- Every coordinate of `niederreiterSobolSeq d n` lies in `[0, 1)`. -/
lemma niederreiterSobolSeq_mem_Ico (d n : ℕ) (j : Fin d) :
    niederreiterSobolSeq d n j ∈ Set.Ico (0 : ℝ) 1 :=
  sum_b_adic_mem_Ico (b := 2) (by decide) (fun i ↦ (niederreiterBit j.val n i).val)
    fun _ _ ↦ ZMod.val_lt _

/-- Every binary fractional digit of `niederreiterSobolSeq d n j` equals
`(niederreiterBit j.val n i).val`. -/
lemma realDigit_niederreiterSobolSeq (d n : ℕ) (j : Fin d) (i : ℕ) :
    realDigit 2 (niederreiterSobolSeq d n j) i = (niederreiterBit j.val n i).val :=
  realDigit_sum_b_adic (b := 2) (by decide) (fun u ↦ (niederreiterBit j.val n u).val)
    (fun _ _ ↦ ZMod.val_lt _) (fun _ hu ↦ by rw [niederreiterBit_eq_zero_of_le hu, ZMod.val_zero]) i

/-! ### 2. Surjectivity of the direction-digit linear map and `(t, d)`-sequence theorem -/

private lemma niederreiterSobolSeq_mem_cell_iff (d n : ℕ) (j : Fin d) {k c : ℕ} (hc : c < 2 ^ k) :
    niederreiterSobolSeq d n j ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ k) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) ↔
      ∀ i : Fin k, niederreiterBit j.val n i.val = (digit 2 c (k - 1 - i.val) : ZMod 2) := by
  constructor
  · rintro ⟨hx1, hx2⟩ i
    have hdig := realDigit_of_mem_cell (b := 2) (M := k) (c := c) (a := i.val) (by decide)
      i.isLt hx1 hx2
    rw [realDigit_niederreiterSobolSeq] at hdig
    simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod 2) hdig
  · intro hall
    have hy := niederreiterSobolSeq_mem_Ico d n j
    set y := niederreiterSobolSeq d n j
    set c' := Nat.floor (y * (2 : ℝ) ^ k)
    have hc'_lt : c' < 2 ^ k := by
      rw [Nat.floor_lt (mul_nonneg hy.1 (by positivity))]
      calc y * (2 : ℝ) ^ k < 1 * (2 : ℝ) ^ k := mul_lt_mul_of_pos_right hy.2 (by positivity)
        _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
    have hy_cell : (c' : ℝ) / (2 : ℝ) ^ k ≤ y ∧ y < ((c' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k :=
      ⟨(div_le_iff₀ (by positivity)).2 (Nat.floor_le (mul_nonneg hy.1 (by positivity))),
        (lt_div_iff₀ (by positivity)).2 (by push_cast; exact Nat.lt_floor_add_one _)⟩
    have hc'_eq : c' = c := by
      rw [← sum_digit_mul_pow (by decide : 1 < 2) hc'_lt,
        ← sum_digit_mul_pow (by decide : 1 < 2) hc]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      have hi_lt : k - 1 - u < k := by omega
      have h1 := realDigit_of_mem_cell (b := 2) (M := k) (c := c') (a := k - 1 - u)
        (by decide) hi_lt hy_cell.1 hy_cell.2
      rw [realDigit_niederreiterSobolSeq, show k - 1 - (k - 1 - u) = u by omega] at h1
      have h2 := congrArg ZMod.val (hall ⟨k - 1 - u, hi_lt⟩)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt (by decide : 0 < 2) c _),
        show k - 1 - (k - 1 - u) = u by omega] at h2
      rw [← h1, h2]
    rwa [← hc'_eq]

private lemma laurentCoeff_mul_right {b : ℕ} [Fact b.Prime] {P D : (ZMod b)[X]}
    (hP : P ≠ 0) (hD : D ≠ 0) (A : (ZMod b)[X]) (ℓ : ℕ) :
    laurentCoeff (P * D) (A * D) ℓ = laurentCoeff P A ℓ := by
  have h1 := EuclideanDomain.div_add_mod (A * X ^ ℓ) P
  have hdeg : ((A * X ^ ℓ) % P * D).degree < (P * D).degree := by
    have hrem_deg : ((A * X ^ ℓ) % P).degree < P.degree := EuclideanDomain.mod_lt _ hP
    by_cases hrem : (A * X ^ ℓ) % P = 0
    · simp only [hrem, zero_mul, Polynomial.degree_zero]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hP hD)]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_mul, Polynomial.degree_mul]
      exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.2 hD) hrem_deg
  have heq : A * D * X ^ ℓ = (P * D) * ((A * X ^ ℓ) / P) + ((A * X ^ ℓ) % P * D) := by
    calc A * D * X ^ ℓ = (A * X ^ ℓ) * D := by ring
      _ = (P * ((A * X ^ ℓ) / P) + (A * X ^ ℓ) % P) * D := by rw [h1]
      _ = (P * D) * ((A * X ^ ℓ) / P) + ((A * X ^ ℓ) % P * D) := by ring
  have hdiv : (A * D * X ^ ℓ) / (P * D) = (A * X ^ ℓ) / P := by
    have h2 := EuclideanDomain.div_add_mod (A * D * X ^ ℓ) (P * D)
    have hdiff : (P * D) * ((A * D * X ^ ℓ) / (P * D) - (A * X ^ ℓ) / P) =
        (A * X ^ ℓ) % P * D - (A * D * X ^ ℓ) % (P * D) := by linear_combination heq + h2
    by_contra hne
    have hle := Polynomial.degree_le_mul_left (P * D) (sub_ne_zero.2 hne)
    rw [hdiff] at hle
    exact not_lt_of_ge hle (lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt hdeg (EuclideanDomain.mod_lt _ (mul_ne_zero hP hD))))
  rw [laurentCoeff_def, laurentCoeff_def, hdiv]

private lemma forall_eq_zero_of_pow_dvd_sum {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0) :
    ∀ (M : ℕ) (B : ℕ → K[X]), (∀ u < M, (B u).degree < P.degree) →
      P ^ M ∣ ∑ u ∈ Finset.range M, B u * P ^ u → ∀ u < M, B u = 0
  | 0, _, _, _, _, hu => by omega
  | M + 1, B, hdeg, hdvd, u, hu => by
    rw [Finset.sum_range_succ'] at hdvd
    have hsplit : ∑ x ∈ Finset.range M, B (x + 1) * P ^ (x + 1) =
        P * ∑ x ∈ Finset.range M, B (x + 1) * P ^ x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ']; ring
    rw [pow_zero, mul_one, hsplit] at hdvd
    have hdvd0 : P ∣ B 0 :=
      (dvd_add_right (dvd_mul_right P _)).1 ((dvd_pow_self P (Nat.succ_ne_zero M)).trans hdvd)
    have hB0 : B 0 = 0 := by
      by_contra hne
      exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd0 hne) (hdeg 0 (Nat.succ_pos M))
    rw [hB0, add_zero, pow_succ'] at hdvd
    have hih := forall_eq_zero_of_pow_dvd_sum hP M (fun x ↦ B (x + 1))
      (fun x hx ↦ hdeg (x + 1) (by omega)) ((mul_dvd_mul_iff_left hP).1 hdvd)
    cases u with | zero => exact hB0 | succ v => exact hih v (by omega)

/-- The `ZMod 2`-linear map sending the first `m` binary digits of `a < 2 ^ m` to the direction
digit array `(niederreiterBit j a i)_{j < d, i < k j}`. -/
private noncomputable def directionMap (m d : ℕ) (k : Fin d → ℕ) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] ((p : (j : Fin d) × Fin (k j)) → ZMod 2) where
  toFun v p := ∑ u : Fin m,
    laurentCoeff (niederreiterPoly (p.1.val + 1) ^ (p.2.val / (p.1.val + 1) + 1))
      (X ^ (p.2.val % (p.1.val + 1))) (u.val + 1) * v u
  map_add' v₁ v₂ := by
    ext p
    change ∑ u : Fin m, _ * (v₁ u + v₂ u) = (∑ u : Fin m, _ * v₁ u) + ∑ u : Fin m, _ * v₂ u
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' s v := by
    ext p
    change ∑ u : Fin m, _ * (s * v u) = s * ∑ u : Fin m, _ * v u
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma directionMap_digits {m d : ℕ} (k : Fin d → ℕ) {a : ℕ} (ha : a < 2 ^ m)
    (p : (j : Fin d) × Fin (k j)) :
    directionMap m d k (fun u : Fin m ↦ (digit 2 a u.val : ZMod 2)) p =
      niederreiterBit p.1.val a p.2.val := by
  dsimp only [directionMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [niederreiterBit_eq_sum_range (digitLen_le_of_lt_pow ha),
    Fin.sum_univ_eq_sum_range (fun u ↦ laurentCoeff
      (niederreiterPoly (p.1.val + 1) ^ (p.2.val / (p.1.val + 1) + 1))
      (X ^ (p.2.val % (p.1.val + 1))) (u + 1) * (digit 2 a u : ZMod 2))]

private lemma isCoprime_niederreiterPoly_pow {d : ℕ} (M : Fin d → ℕ) (j : Fin d) :
    IsCoprime (niederreiterPoly (j.val + 1) ^ M j)
      (∏ j' ∈ Finset.univ.erase j, niederreiterPoly (j'.val + 1) ^ M j') :=
  IsCoprime.prod_right fun j' hj' ↦ by
    have hjne : j ≠ j' := (Finset.ne_of_mem_erase hj').symm
    have hirr := niederreiterPoly_irreducible (Nat.succ_pos j.val)
    have hndvd : ¬ niederreiterPoly (j.val + 1) ∣ niederreiterPoly (j'.val + 1) := by
      intro hdv
      rcases (niederreiterPoly_irreducible (Nat.succ_pos j'.val)).dvd_iff.1 hdv with
        hunit | hassoc
      · exact hirr.not_isUnit hunit
      · rcases hassoc.symm with ⟨u, hu⟩
        have hdeg_eq : (niederreiterPoly (j.val + 1)).natDegree =
            (niederreiterPoly (j'.val + 1)).natDegree := by
          rw [← hu, Polynomial.natDegree_mul (niederreiterPoly_ne_zero (Nat.succ_pos j.val))
              u.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
        rw [niederreiterPoly_natDegree (Nat.succ_pos j.val),
          niederreiterPoly_natDegree (Nat.succ_pos j'.val)] at hdeg_eq
        exact hjne (Fin.ext (by omega))
    exact (hirr.coprime_iff_not_dvd.2 hndvd).pow

private lemma aj_eq_pow_sum {d : ℕ} (k : Fin d → ℕ) (M : Fin d → ℕ)
    (w : (j : Fin d) → Fin (k j) → ZMod 2) (j₀ : Fin d) (i₀ : Fin (k j₀))
    (hM₀ : M j₀ = (k j₀ - 1) / (j₀.val + 1) + 1) :
    (∑ i : Fin (k j₀), C (w j₀ i) * X ^ (i.val % (j₀.val + 1)) *
        niederreiterPoly (j₀.val + 1) ^ (M j₀ - (i.val / (j₀.val + 1) + 1))) =
      ∑ u ∈ Finset.range (M j₀),
        (∑ s ∈ Finset.range (j₀.val + 1),
          if h : (M j₀ - 1 - u) * (j₀.val + 1) + s < k j₀ then
            C (w j₀ ⟨(M j₀ - 1 - u) * (j₀.val + 1) + s, h⟩) * X ^ s
          else 0) * niederreiterPoly (j₀.val + 1) ^ u := by
  set e := j₀.val + 1
  set M₀ := M j₀
  have he_pos : 0 < e := Nat.succ_pos j₀.val
  have hM₀_pos : 0 < M₀ := by rw [hM₀]; exact Nat.succ_pos _
  have hk₀_le : k j₀ ≤ M₀ * e := by
    have hdiv := Nat.lt_mul_div_succ (k j₀ - 1) he_pos
    rw [hM₀, mul_comm]
    omega
  let S_f := (Finset.range M₀ ×ˢ Finset.range e).filter fun p : ℕ × ℕ ↦
    (M₀ - 1 - p.1) * e + p.2 < k j₀
  have hrhs : ∑ u ∈ Finset.range M₀, (∑ s ∈ Finset.range e,
      if h : (M₀ - 1 - u) * e + s < k j₀ then
        C (w j₀ ⟨(M₀ - 1 - u) * e + s, h⟩) * X ^ s
      else 0) * niederreiterPoly e ^ u =
      ∑ p ∈ S_f, if h : (M₀ - 1 - p.1) * e + p.2 < k j₀ then
        C (w j₀ ⟨(M₀ - 1 - p.1) * e + p.2, h⟩) * X ^ p.2 * niederreiterPoly e ^ p.1
      else 0 := by
    simp_rw [Finset.sum_mul, dite_mul, zero_mul]
    rw [← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : (M₀ - 1 - p.1) * e + p.2 < k j₀ <;> simp [hp]
  have hidiv : ∀ i : Fin (k j₀), i.val / e < M₀ := fun i ↦
    (Nat.div_lt_iff_lt_mul he_pos).2 (i.isLt.trans_le hk₀_le)
  have hback : ∀ i : Fin (k j₀), (M₀ - 1 - (M₀ - 1 - i.val / e)) * e + i.val % e = i.val :=
    fun i ↦ by
      rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (hidiv i)), mul_comm, Nat.div_add_mod]
  rw [hrhs]
  refine Finset.sum_nbij' (fun i : Fin (k j₀) ↦ (M₀ - 1 - i.val / e, i.val % e))
    (fun p ↦ if h : (M₀ - 1 - p.1) * e + p.2 < k j₀ then
      ⟨(M₀ - 1 - p.1) * e + p.2, h⟩ else i₀) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hM₀_pos one_pos)),
        Finset.mem_range.2 (Nat.mod_lt i.val he_pos)⟩, (hback i).symm ▸ i.isLt⟩)
  · intro p _
    simp
  · intro i _
    rw [dite_eq_left ((hback i).symm ▸ i.isLt)]
    exact Fin.ext (hback i)
  · intro p hp
    rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp) with ⟨hp_prod, hp_lt⟩
    rcases Finset.mem_product.1 hp_prod with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2
    rw [dite_eq_left hp_lt]
    have hdiv : ((M₀ - 1 - p.1) * e + p.2) / e = M₀ - 1 - p.1 := by
      rw [mul_comm, Nat.mul_add_div he_pos, Nat.div_eq_zero_iff.2 (Or.inr hp2), add_zero]
    have hmod : ((M₀ - 1 - p.1) * e + p.2) % e = p.2 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
    ext <;> dsimp only
    · rw [hdiv, Nat.sub_sub_self (Nat.le_sub_one_of_lt hp1)]
    · exact hmod
  · intro i _
    have hlt : (M₀ - 1 - (M₀ - 1 - i.val / e)) * e + i.val % e < k j₀ := (hback i).symm ▸ i.isLt
    rw [dite_eq_left hlt]
    dsimp only
    have hw_eq : w j₀ ⟨(M₀ - 1 - (M₀ - 1 - i.val / e)) * e + i.val % e, hlt⟩ = w j₀ i :=
      congrArg (w j₀) (Fin.ext (hback i))
    rw [hw_eq, show M₀ - (i.val / e + 1) = M₀ - 1 - i.val / e by have := hidiv i; omega]

private lemma directionMap_surjective {m d : ℕ} {k : Fin d → ℕ}
    (hm : ∑ j : Fin d, j.val ≤ m) (hsum_k : ∑ j : Fin d, k j = m - ∑ j : Fin d, j.val) :
    Function.Surjective (directionMap m d k) := by
  classical
  -- Step 1: Pass to the dual map and suppose `φ ∈ ker (T^*)` is nonzero.
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro φ hφ
  by_contra hφ_ne
  let w : (j : Fin d) → Fin (k j) → ZMod 2 := fun j i ↦ φ (Pi.single ⟨j, i⟩ 1)
  have hw_ne : ∃ j i, w j i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ_ne
    apply LinearMap.ext
    intro y
    have hy : y = ∑ p : (j : Fin d) × Fin (k j), y p • Pi.single p (1 : ZMod 2) := by
      ext q
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single q (fun p _ hpq ↦ by simp [hpq.symm])
        (fun hq ↦ absurd (Finset.mem_univ q) hq)]
      simp
    conv_lhs => rw [hy]
    rw [map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [map_smul, show φ (Pi.single p 1) = w p.1 p.2 from rfl, hall p.1 p.2, smul_zero]
  -- Step 2: Translate `T^* φ = 0` into vanishing Laurent combinations on `Finset.range m`.
  have hlin : ∀ u ∈ Finset.range m, ∑ j : Fin d, ∑ i : Fin (k j),
      w j i * laurentCoeff (niederreiterPoly (j.val + 1) ^ (i.val / (j.val + 1) + 1))
        (X ^ (i.val % (j.val + 1))) (u + 1) = 0 := fun u hu ↦ by
    have hφ_u : φ (directionMap m d k (Pi.single ⟨u, Finset.mem_range.1 hu⟩ (1 : ZMod 2))) = 0 :=
      LinearMap.congr_fun hφ (Pi.single ⟨u, Finset.mem_range.1 hu⟩ (1 : ZMod 2))
    have hTu : directionMap m d k (Pi.single ⟨u, Finset.mem_range.1 hu⟩ (1 : ZMod 2)) =
        ∑ p : (j : Fin d) × Fin (k j),
          laurentCoeff (niederreiterPoly (p.1.val + 1) ^ (p.2.val / (p.1.val + 1) + 1))
            (X ^ (p.2.val % (p.1.val + 1))) (u + 1) • Pi.single p (1 : ZMod 2) := by
      ext p
      dsimp only [directionMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨u, Finset.mem_range.1 hu⟩ (fun v _ hvu ↦ by simp [hvu])
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one, Finset.sum_apply,
        Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hTu, map_sum] at hφ_u
    simp only [map_smul, smul_eq_mul] at hφ_u
    rw [← Fintype.sum_sigma']
    exact (Finset.sum_congr rfl fun p _ ↦ mul_comm _ _).trans hφ_u
  -- Step 3: Clear denominators into `P_all ∣ A_all` with `deg P_all ≤ m`.
  let M : Fin d → ℕ := fun j ↦ if k j = 0 then 0 else (k j - 1) / (j.val + 1) + 1
  let Pj : Fin d → (ZMod 2)[X] := fun j ↦ niederreiterPoly (j.val + 1) ^ M j
  have hPj_mon : ∀ j, (Pj j).Monic := fun j ↦
    (niederreiterPoly_monic (Nat.succ_pos j.val)).pow (M j)
  have hPj_ne : ∀ j, Pj j ≠ 0 := fun j ↦ (hPj_mon j).ne_zero
  let P_all : (ZMod 2)[X] := ∏ j : Fin d, Pj j
  have hPall_ne : P_all ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ hPj_mon j).ne_zero
  have hM_deg : ∀ j, M j * (j.val + 1) ≤ k j + j.val := fun j ↦ by
    dsimp only [M]
    split_ifs with hk0
    · simp
    · have h1 := Nat.div_mul_le_self (k j - 1) (j.val + 1)
      have h2 := Nat.pos_of_ne_zero hk0
      rw [add_mul, one_mul]
      omega
  have hPall_deg : P_all.natDegree ≤ m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ hPj_mon j]
    calc ∑ j : Fin d, (Pj j).natDegree
        = ∑ j : Fin d, M j * (j.val + 1) := Finset.sum_congr rfl fun j _ ↦ by
          rw [Polynomial.natDegree_pow, niederreiterPoly_natDegree (Nat.succ_pos j.val)]
      _ ≤ ∑ j : Fin d, (k j + j.val) := Finset.sum_le_sum fun j _ ↦ hM_deg j
      _ = m := by rw [Finset.sum_add_distrib, hsum_k]; exact Nat.sub_add_cancel hm
  let Aj : Fin d → (ZMod 2)[X] := fun j ↦ ∑ i : Fin (k j), C (w j i) * X ^ (i.val % (j.val + 1)) *
    niederreiterPoly (j.val + 1) ^ (M j - (i.val / (j.val + 1) + 1))
  let Dj : Fin d → (ZMod 2)[X] := fun j ↦ ∏ j' ∈ Finset.univ.erase j, Pj j'
  have hDj_ne : ∀ j, Dj j ≠ 0 := fun j ↦
    (Polynomial.monic_prod_of_monic _ _ fun j' _ ↦ hPj_mon j').ne_zero
  let A_all : (ZMod 2)[X] := ∑ j : Fin d, Aj j * Dj j
  have hlaur_all : ∀ u ∈ Finset.range m, laurentCoeff P_all A_all (u + 1) = 0 := fun u hu ↦ by
    dsimp only [A_all]
    rw [laurentCoeff_sum]
    refine Eq.trans ?_ (hlin u hu)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [P_all]
    rw [← Finset.mul_prod_erase Finset.univ Pj (Finset.mem_univ j),
      laurentCoeff_mul_right (hPj_ne j) (hDj_ne j)]
    dsimp only [Aj]
    rw [laurentCoeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_le : i.val / (j.val + 1) + 1 ≤ M j := by
      simp only [M, Nat.ne_zero_of_lt i.isLt, ↓reduceIte]
      exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_pred_of_lt i.isLt))
    have hsplit_P : Pj j = niederreiterPoly (j.val + 1) ^ (i.val / (j.val + 1) + 1) *
        niederreiterPoly (j.val + 1) ^ (M j - (i.val / (j.val + 1) + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hne_p : ∀ r, (niederreiterPoly (j.val + 1) ^ r) ≠ 0 := fun r ↦
      ((niederreiterPoly_monic (Nat.succ_pos j.val)).pow r).ne_zero
    rw [hsplit_P, laurentCoeff_mul_right (hne_p _) (hne_p _), laurentCoeff_smul]
  have hdvd_all : P_all ∣ A_all := by
    rw [dvd_iff_forall_laurentCoeff_eq_zero hPall_ne rfl]
    intro ℓ hℓ
    have hℓ_mem := Finset.mem_Icc.1 hℓ
    have h1 : ℓ - 1 + 1 = ℓ := by omega
    simpa [h1] using hlaur_all (ℓ - 1) (Finset.mem_range.2 (by omega))
  -- Step 4: Isolate `Pj j ∣ Aj j` via pairwise coprimality of distinct `niederreiterPoly`.
  have hdvd_j : ∀ j : Fin d, Pj j ∣ Aj j := fun j ↦ by
    have hd1 : Pj j ∣ A_all := (Finset.dvd_prod_of_mem Pj (Finset.mem_univ j)).trans hdvd_all
    have hd_others : Pj j ∣ ∑ j' ∈ Finset.univ.erase j, Aj j' * Dj j' :=
      Finset.dvd_sum fun j' hj' ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Pj
        (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj').symm, Finset.mem_univ j⟩)) _
    have hd_prod : Pj j ∣ Aj j * Dj j := by
      have hsplit := (Finset.add_sum_erase Finset.univ (fun j' ↦ Aj j' * Dj j')
        (Finset.mem_univ j)).symm
      change A_all = Aj j * Dj j + _ at hsplit
      rw [hsplit] at hd1
      exact (dvd_add_left hd_others).1 hd1
    exact (isCoprime_niederreiterPoly_pow M j).dvd_of_dvd_mul_right hd_prod
  -- Step 5: Expand `Aj j₀` in base `niederreiterPoly (j₀ + 1)` to force `w j₀ i₀ = 0`.
  rcases hw_ne with ⟨j₀, i₀, hwi₀⟩
  have hk₀_pos : 0 < k j₀ := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt i₀.isLt)
  set e := j₀.val + 1
  set M₀ := M j₀
  have he_pos : 0 < e := Nat.succ_pos j₀.val
  have hM₀_pos : 0 < M₀ := by simp [M₀, M, hk₀_pos.ne']
  have hM₀_eq : M₀ = (k j₀ - 1) / e + 1 := by simp [M₀, M, hk₀_pos.ne', e]
  have hk₀_le : k j₀ ≤ M₀ * e := by
    have hdiv := Nat.lt_mul_div_succ (k j₀ - 1) he_pos
    rw [hM₀_eq, mul_comm]
    omega
  let B : ℕ → (ZMod 2)[X] := fun u ↦ ∑ s ∈ Finset.range e,
    if h : (M₀ - 1 - u) * e + s < k j₀ then C (w j₀ ⟨(M₀ - 1 - u) * e + s, h⟩) * X ^ s else 0
  have hB_deg : ∀ u < M₀, (B u).degree < (niederreiterPoly e).degree := fun u _ ↦ by
    rw [Polynomial.degree_eq_natDegree (niederreiterPoly_ne_zero he_pos),
      niederreiterPoly_natDegree he_pos]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun s hs ↦ ?_)
    rw [Finset.mem_range] at hs
    split_ifs
    · calc (C (w j₀ _) * X ^ s).degree
          ≤ (C (w j₀ _)).degree + (X ^ s : (ZMod 2)[X]).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (s : WithBot ℕ) := by
            gcongr; exacts [Polynomial.degree_C_le, by rw [Polynomial.degree_X_pow]]
        _ < (e : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.2 hs
    · simp [WithBot.bot_lt_coe]
  have hdvd_sum : niederreiterPoly e ^ M₀ ∣ ∑ u ∈ Finset.range M₀,
      B u * niederreiterPoly e ^ u := by
    rw [← aj_eq_pow_sum k M w j₀ i₀ hM₀_eq]
    exact hdvd_j j₀
  have hB_zero := forall_eq_zero_of_pow_dvd_sum (niederreiterPoly_ne_zero he_pos) M₀ B
    hB_deg hdvd_sum
  have hi0_div : i₀.val / e < M₀ := (Nat.div_lt_iff_lt_mul he_pos).2 (i₀.isLt.trans_le hk₀_le)
  have hcoeff0 := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff (i₀.val % e))
    (hB_zero (M₀ - 1 - i₀.val / e)
      (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hM₀_pos one_pos)))
  dsimp only [B] at hcoeff0
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff0
  have heq_i : (M₀ - 1 - (M₀ - 1 - i₀.val / e)) * e + i₀.val % e = i₀.val := by
    rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt hi0_div), mul_comm, Nat.div_add_mod]
  have hsingle : (∑ s ∈ Finset.range e,
      (if h : (M₀ - 1 - (M₀ - 1 - i₀.val / e)) * e + s < k j₀ then
        C (w j₀ ⟨(M₀ - 1 - (M₀ - 1 - i₀.val / e)) * e + s, h⟩) * X ^ s else 0).coeff
        (i₀.val % e)) = w j₀ i₀ := by
    rw [Finset.sum_eq_single (i₀.val % e) (fun s _ hs ↦ by
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h ↦ absurd h.symm hs)]
      · simp) (fun hnot ↦ absurd (Finset.mem_range.2 (Nat.mod_lt i₀.val he_pos)) hnot)]
    have hlt_i : (M₀ - 1 - (M₀ - 1 - i₀.val / e)) * e + i₀.val % e < k j₀ := heq_i.symm ▸ i₀.isLt
    rw [dite_eq_left hlt_i, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
      show (⟨(M₀ - 1 - (M₀ - 1 - i₀.val / e)) * e + i₀.val % e, hlt_i⟩ : Fin (k j₀)) = i₀ from
        Fin.ext heq_i]
  rw [hsingle] at hcoeff0
  exact hwi₀ hcoeff0

/-- **Niederreiter–Sobol `(t, d)`-sequence theorem**: the explicit binary sequence
`QMC.niederreiterSobolSeq d` is a base-`2` `(t, d)`-sequence with quality parameter
`t = ∑ j : Fin d, j.val`. -/
theorem isTSequence_niederreiterSobolSeq (d : ℕ) :
    IsTSequence 2 (∑ j : Fin d, j.val) d (niederreiterSobolSeq d) := by
  classical
  refine ⟨fun n j ↦ niederreiterSobolSeq_mem_Ico d n j, ?_⟩
  intro m hm r k hsum_k c hc
  set t := ∑ j : Fin d, j.val
  -- Step 1: Obtain surjectivity of `directionMap m d k` and a preimage for the shifted box digits.
  let T := directionMap m d k
  have hT_surj : Function.Surjective T := directionMap_surjective hm hsum_k
  let target : (p : (j : Fin d) × Fin (k j)) → ZMod 2 := fun p ↦
    (digit 2 (c p.1) (k p.1 - 1 - p.2.val) : ZMod 2) - niederreiterBit p.1.val (r * 2 ^ m) p.2.val
  let Sa := (@Finset.filter ℕ (fun i ↦ ∀ j : Fin d, niederreiterSobolSeq d (r * 2 ^ m + i) j ∈
      Set.Ico ((c j : ℝ) / (2 : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k j))
    (Classical.decPred _) (Finset.range (2 ^ m)))
  let Sv := (Finset.univ : Finset (Fin m → ZMod 2)).filter fun v ↦ T v = target
  have hmem_Sa : ∀ a, a ∈ Sa ↔ a < 2 ^ m ∧ ∀ j : Fin d, niederreiterSobolSeq d (r * 2 ^ m + a) j ∈
      Set.Ico ((c j : ℝ) / (2 : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k j) := fun a ↦ by
    simp [Sa]
  -- Step 2: Match the elementary-interval count `Sa.card` bijectively with the fiber `Sv.card`.
  have hcard_eq : Sa.card = Sv.card := by
    refine Finset.card_nbij (fun a u ↦ (digit 2 a u.val : ZMod 2)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, hmem_Sa] at ha
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext p
      have hcell := (niederreiterSobolSeq_mem_cell_iff d (r * 2 ^ m + a) p.1 (hc p.1)).1
        (ha.2 p.1) p.2
      rw [niederreiterBit_mul_pow_add p.1.val m r ha.1 p.2.val] at hcell
      rw [directionMap_digits k ha.1 p]
      exact eq_sub_of_add_eq' hcell
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_coe, hmem_Sa] at ha₁ ha₂
      rw [← sum_digit_mul_pow (by decide : 1 < 2) ha₁.1,
        ← sum_digit_mul_pow (by decide : 1 < 2) ha₂.1]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      have hv := congrArg ZMod.val (congrFun heq ⟨u, hu⟩)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt (by decide : 0 < 2) _ _),
        Nat.mod_eq_of_lt (digit_lt (by decide : 0 < 2) _ _)] at hv
      rw [hv]
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      let d_fun : ℕ → ℕ := fun u ↦ if h : u < m then (v ⟨u, h⟩).val else 0
      let a : ℕ := ∑ u : Fin m, (v u).val * 2 ^ u.val
      have ha_eq : a = ∑ u ∈ Finset.range m, d_fun u * 2 ^ u := by
        dsimp only [a]
        rw [← Fin.sum_univ_eq_sum_range (fun u ↦ d_fun u * 2 ^ u)]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [d_fun, u.isLt]
      have ha_lt : a < 2 ^ m := ha_eq ▸ sum_lt_pow_of_digits_lt (by decide : 0 < 2) fun u hu ↦ by
        simpa [d_fun, hu] using ZMod.val_lt (v ⟨u, hu⟩)
      have hdig_a : ∀ u : Fin m, (digit 2 a u.val : ZMod 2) = v u := fun u ↦ by
        rw [ha_eq, digit_sum_mul_pow (by decide : 0 < 2)
          (fun w hw ↦ by simpa [d_fun, hw] using ZMod.val_lt (v ⟨w, hw⟩)) u.isLt]
        simp [d_fun, u.isLt]
      refine ⟨a, ?_, funext hdig_a⟩
      rw [Finset.mem_coe, hmem_Sa]
      refine ⟨ha_lt, fun j ↦ ?_⟩
      refine (niederreiterSobolSeq_mem_cell_iff d (r * 2 ^ m + a) j (hc j)).2 fun i ↦ ?_
      rw [niederreiterBit_mul_pow_add j.val m r ha_lt i.val, ← directionMap_digits k ha_lt ⟨j, i⟩,
        show (fun u : Fin m ↦ (digit 2 a u.val : ZMod 2)) = v from funext hdig_a,
        congrFun hv.2 ⟨j, i⟩]
      dsimp only [target]
      ring
  -- Step 3: Compute `Sv.card = (ker T).card = 2 ^ t` by rank-nullity.
  obtain ⟨v₀, hv₀⟩ := hT_surj target
  have hSv_eq : Sv = ((Finset.univ : Finset (Fin m → ZMod 2)).filter fun v ↦ T v = 0).image
      (fun v ↦ v + v₀) := by
    ext v
    simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hv ↦ ⟨v - v₀, by rw [map_sub, hv, hv₀, sub_self], sub_add_cancel v v₀⟩,
      by rintro ⟨w, hw, rfl⟩; rw [map_add, hw, zero_add, hv₀]⟩
  have hSv_card : Sv.card = ((Finset.univ : Finset (Fin m → ZMod 2)).filter fun v ↦
      v ∈ LinearMap.ker T).card := by
    rw [hSv_eq, Finset.card_image_of_injective _ (add_left_injective v₀)]
    congr 1
    ext v
    simp
  have hker_card : ((Finset.univ : Finset (Fin m → ZMod 2)).filter fun v ↦
      v ∈ LinearMap.ker T).card = 2 ^ t := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker T),
      ZMod.card]
    congr 1
    have hrank := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.2 hT_surj, finrank_top] at hrank
    have hfin_dom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := Module.finrank_fin_fun (ZMod 2)
    have hfin_cod : Module.finrank (ZMod 2) ((p : (j : Fin d) × Fin (k j)) → ZMod 2) = m - t := by
      rw [Module.finrank_pi, Fintype.card_sigma]
      simpa [Fintype.card_fin] using hsum_k
    omega
  exact hcard_eq.trans (hSv_card.trans hker_card)

/-! ### 3. Equidistribution on boxes, null-frontier open sets, and Lipschitz domains -/

/-- The concrete Niederreiter–Sobol sequence is equidistributed on `[0, 1)^d`. -/
theorem isEquidistributedOn_niederreiterSobolSeq_unitHalfOpenBox (d : ℕ) :
    IsEquidistributedOn d (unitHalfOpenBox d) (fun n ↦ WithLp.toLp 2 (niederreiterSobolSeq d n)) :=
  isEquidistributedOn_unitHalfOpenBox_of_isTSequence (by omega)
    (isTSequence_niederreiterSobolSeq d)

private lemma volume_frontier_unitOpenCube_eq_zero (d : ℕ) :
    volume (frontier (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  have hsub : frontier (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) ⊆
      unitClosedBox d \ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [(unitOpenCube d).isOpen.frontier_eq]
    exact Set.sdiff_subset_sdiff_left (closure_minimal (fun x hx j ↦
      let h := mem_unitOpenCube_iff.1 hx j; ⟨h.1.le, h.2.le⟩) (isClosed_unitClosedBox d))
  have hvol_cl : volume (unitClosedBox d) = 1 := by
    have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = unitClosedBox d := by
      ext x
      simp only [Set.pi_univ_Icc, Set.mem_preimage, MeasurableEquiv.toLp_symm_apply,
        Set.mem_Icc, Pi.le_def, mem_unitClosedBox_iff]
      exact forall_and.symm
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    rw [← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp
  refine measure_mono_null hsub ?_
  rw [measure_sdiff ((unitOpenCube_subset_unitHalfOpenBox d).trans
      (unitHalfOpenBox_subset_unitClosedBox d))
    (unitOpenCube d).isOpen.measurableSet.nullMeasurableSet
    (by rw [volume_unitOpenCube]; exact ENNReal.one_ne_top),
    hvol_cl, volume_unitOpenCube, tsub_self]

/-- **Sobol equidistribution on any nonempty open box**: for any `a b : Fin d → ℝ` with
`∀ i, a i < b i`, there exists an equidistributed sequence in `TauCeti.PDE.openBox a b`. -/
theorem exists_sobolEquidistributedSeq_openBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ X : ℕ → EuclideanSpace ℝ (Fin d),
      IsEquidistributedOn d (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))) X := by
  let X₀ : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ WithLp.toLp 2 (niederreiterSobolSeq d n)
  have hunit_open : IsEquidistributedOn d (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))
      (retainInSet X₀ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hbd : Bornology.IsBounded (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :=
      TauCeti.PDE.isBounded_openBox _ _
    have hpos : 0 < volume.real (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
      simp [Measure.real_def, volume_unitOpenCube]
    exact (tendsto_retained_of_isEquidistributedOn_of_frontier_null
      (isEquidistributedOn_niederreiterSobolSeq_unitHalfOpenBox d)
      (unitOpenCube_subset_unitHalfOpenBox d) hbd hpos
      (volume_frontier_unitOpenCube_eq_zero d)).2.2
  exact ⟨_, hunit_open.comp_affineBox hab⟩

/-- **Sobol equidistribution on any nonempty bounded open null-frontier domain**: every nonempty
bounded open set `Ω ⊆ EuclideanSpace ℝ (Fin d)` with `volume (frontier Ω) = 0` carries an
equidistributed sequence. -/
theorem exists_sobolEquidistributedSeq_of_frontier_null {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty) (hΩ_bd : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ_fr : volume (frontier Ω) = 0) :
    ∃ X : ℕ → EuclideanSpace ℝ (Fin d), IsEquidistributedOn d Ω X := by
  obtain ⟨R, hR⟩ := hΩ_bd.subset_closedBall 0
  let a : Fin d → ℝ := fun _ ↦ -(R + 1)
  let b : Fin d → ℝ := fun _ ↦ R + 1
  have hab : ∀ i, a i < b i := fun _ ↦ by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    have hR0 : 0 ≤ R := le_trans dist_nonneg (Metric.mem_closedBall.1 (hR hx₀))
    dsimp only [a, b]
    linarith
  have hsub : Ω ⊆ (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by
    rw [SetLike.mem_coe, TauCeti.PDE.mem_openBox_iff]
    intro i
    have hx_norm : ‖x‖ ≤ R := dist_zero_right x ▸ Metric.mem_closedBall.1 (hR hx)
    obtain ⟨h1, h2⟩ := abs_le.1 (show |x i| ≤ R by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx_norm)
    change -(R + 1) < x i ∧ x i < R + 1
    constructor <;> linarith
  have hΩ_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩ_open.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  obtain ⟨X₀, hX₀⟩ := exists_sobolEquidistributedSeq_openBox hab
  exact ⟨retainInSet X₀ Ω,
    (tendsto_retained_of_isEquidistributedOn_of_frontier_null hX₀ hsub hΩ_bd hΩ_pos hΩ_fr).2.2⟩

/-- **Sobol equidistribution on any nonempty bounded Lipschitz domain**: every nonempty bounded
Lipschitz domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` carries an equidistributed sequence. -/
theorem exists_sobolEquidistributedSeq_of_isLipschitzDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty) (hΩ_bd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1)))) :
    ∃ X : ℕ → EuclideanSpace ℝ (Fin d), IsEquidistributedOn d Ω X :=
  exists_sobolEquidistributedSeq_of_frontier_null hΩ_ne hΩ_bd hΩ_lip.isOpen
    (TauCeti.PDE.volume_frontier_eq_zero_of_isLipschitzDomain hΩ_bd hΩ_lip)

end QMC
