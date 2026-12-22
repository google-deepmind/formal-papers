module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Basic Hypergeometric Specializations, Terminating $q$-Pfaff--Saalschütz, and Heine (III)

This module develops basic hypergeometric specializations (`phi20`, `phi43`), the pole-free
Cauchy $q$-convolution and terminating $q$-Pfaff--Saalschütz summation, and Heine's third
($q$-Euler) transformation in both pole-free and standard ${}_2\phi_1$ forms.

## Main declarations

* `QCalculus.phi20`, `QCalculus.phi20_def`, `QCalculus.phi20_zero_right`, `QCalculus.phi20_eq_tsum`,
  `QCalculus.phi20_inv_pow_eq_sum_range`, `QCalculus.phi43`, `QCalculus.phi43_def`,
  `QCalculus.phi43_zero_right`, `QCalculus.phi43_eq_tsum`, `QCalculus.phi43_inv_pow_eq_sum_range`.
* `QCalculus.sum_cauchy_qConvolution_poleFree`, `QCalculus.sum_qPfaffSaalschutz`,
  `QCalculus.phi32_qPfaffSaalschutz`.
* `QCalculus.summable_norm_heine_third_poleFree_lhs`,
  `QCalculus.summable_heine_third_poleFree_lhs`,
  `QCalculus.summable_norm_heine_third_poleFree_rhs`,
  `QCalculus.summable_heine_third_poleFree_rhs`, `QCalculus.tsum_heine_third_poleFree`,
  `QCalculus.heine_third_transform_of_qPochhammer_ne_zero`,
  `QCalculus.heine_third_transform_witness`.

## References

* Ryu Sasaki, *Exactly solvable discrete time birth and death processes*, arXiv:2106.03284
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammerInf)

/-! ### 1. Basic hypergeometric specializations ${}_2\phi_0$ and ${}_4\phi_3$ -/

section Specializations

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Specialization ${}_2\phi_0(a_1, a_2; -; q, z)$ of the Gasper--Rahman basic hypergeometric
series. -/
noncomputable def phi20 (a₁ a₂ q z : 𝕜) : 𝕜 :=
  basicHypergeom ![a₁, a₂] ![] q z

theorem phi20_def (a₁ a₂ q z : 𝕜) :
    phi20 a₁ a₂ q z = basicHypergeom ![a₁, a₂] ![] q z := rfl

/-- Specialization ${}_4\phi_3(a_1, a_2, a_3, a_4; b_1, b_2, b_3; q, z)$ of the Gasper--Rahman
basic hypergeometric series. -/
noncomputable def phi43 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) : 𝕜 :=
  basicHypergeom ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃] q z

theorem phi43_def (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) :
    phi43 a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z =
      basicHypergeom ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃] q z := rfl

private lemma basicHypergeom_zero_right {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q : 𝕜) :
    basicHypergeom a b q 0 = 1 := by
  rw [basicHypergeom_def, tsum_eq_single 0]
  · exact basicHypergeomTerm_zero a b q 0
  · intro k hk; rw [basicHypergeomTerm_def, zero_pow hk, mul_zero]

@[simp, grind =]
theorem phi20_zero_right (a₁ a₂ q : 𝕜) : phi20 a₁ a₂ q 0 = 1 :=
  basicHypergeom_zero_right ![a₁, a₂] ![] q

@[simp, grind =]
theorem phi43_zero_right (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q : 𝕜) :
    phi43 a₁ a₂ a₃ a₄ b₁ b₂ b₃ q 0 = 1 :=
  basicHypergeom_zero_right ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃] q

private lemma basicHypergeomTerm_phi20 (a₁ a₂ q z : 𝕜) (k : ℕ) :
    basicHypergeomTerm ![a₁, a₂] ![] q z k =
      (qPochhammer a₁ q k * qPochhammer a₂ q k / qPochhammer q q k) *
        ((-1 : 𝕜) ^ k * (q ^ (k.choose 2))⁻¹) * z ^ k := by
  rw [basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_zero, mul_one]
  have hexp : ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = (-1 : ℤ) := rfl
  have hneg : ((-1 : 𝕜) ^ k)⁻¹ = (-1 : 𝕜) ^ k := by rw [← inv_pow, inv_neg, inv_one]
  rw [hexp, zpow_neg_one, mul_inv, hneg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma basicHypergeomTerm_phi43 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) (k : ℕ) :
    basicHypergeomTerm ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃] q z k =
      (qPochhammer a₁ q k * qPochhammer a₂ q k * qPochhammer a₃ q k * qPochhammer a₄ q k /
        (qPochhammer q q k * qPochhammer b₁ q k *
          qPochhammer b₂ q k * qPochhammer b₃ q k)) * z ^ k := by
  rw [basicHypergeomTerm_def, Fin.prod_univ_four, Fin.prod_univ_three]
  have hexp : ((1 : ℤ) + (3 : ℕ) - (4 : ℕ)) = (0 : ℤ) := rfl
  rw [hexp, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_assoc]

/-- Explicit `tsum` formula for ${}_2\phi_0(a_1, a_2; -; q, z)$. -/
theorem phi20_eq_tsum (a₁ a₂ q z : 𝕜) :
    phi20 a₁ a₂ q z =
      ∑' k : ℕ, (qPochhammer a₁ q k * qPochhammer a₂ q k / qPochhammer q q k) *
        ((-1 : 𝕜) ^ k * (q ^ (k.choose 2))⁻¹) * z ^ k :=
  tsum_congr (basicHypergeomTerm_phi20 a₁ a₂ q z)

/-- Explicit `tsum` formula for ${}_4\phi_3(a_1, a_2, a_3, a_4; b_1, b_2, b_3; q, z)$. -/
theorem phi43_eq_tsum (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) :
    phi43 a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z =
      ∑' k : ℕ, (qPochhammer a₁ q k * qPochhammer a₂ q k *
          qPochhammer a₃ q k * qPochhammer a₄ q k /
        (qPochhammer q q k * qPochhammer b₁ q k *
          qPochhammer b₂ q k * qPochhammer b₃ q k)) * z ^ k :=
  tsum_congr (basicHypergeomTerm_phi43 a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z)

/-- Terminating polynomial formula for ${}_2\phi_0(q^{-n}, a_2; -; q, z)$ when $q \ne 0$. -/
theorem phi20_inv_pow_eq_sum_range {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (a₂ z : 𝕜) :
    phi20 ((q ^ n)⁻¹) a₂ q z =
      ∑ k ∈ Finset.range (n + 1),
        (qPochhammer ((q ^ n)⁻¹) q k * qPochhammer a₂ q k / qPochhammer q q k) *
          ((-1 : 𝕜) ^ k * (q ^ (k.choose 2))⁻¹) * z ^ k := by
  rw [phi20_def, basicHypergeom_eq_sum_range_of_inv_pow _ hq z n 0 rfl]
  exact Finset.sum_congr rfl fun k _ ↦ basicHypergeomTerm_phi20 _ a₂ q z k

/-- Terminating polynomial formula for
${}_4\phi_3(q^{-n}, a_2, a_3, a_4; b_1, b_2, b_3; q, z)$ when $q \ne 0$. -/
theorem phi43_inv_pow_eq_sum_range {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (a₂ a₃ a₄ b₁ b₂ b₃ z : 𝕜) :
    phi43 ((q ^ n)⁻¹) a₂ a₃ a₄ b₁ b₂ b₃ q z =
      ∑ k ∈ Finset.range (n + 1),
        (qPochhammer ((q ^ n)⁻¹) q k * qPochhammer a₂ q k *
            qPochhammer a₃ q k * qPochhammer a₄ q k /
          (qPochhammer q q k * qPochhammer b₁ q k *
            qPochhammer b₂ q k * qPochhammer b₃ q k)) * z ^ k := by
  rw [phi43_def, basicHypergeom_eq_sum_range_of_inv_pow _ hq z n 0 rfl]
  exact Finset.sum_congr rfl fun k _ ↦ basicHypergeomTerm_phi43 _ a₂ a₃ a₄ b₁ b₂ b₃ q z k

end Specializations

/-! ### 2. Pole-free Cauchy $q$-convolution and terminating $q$-Pfaff--Saalschütz -/

section PfaffSaalschutz

private lemma qPochhammer_ne_zero_of_le_field {F : Type*} [Field F] {a q : F} {k m : ℕ}
    (hkm : k ≤ m) (hm : qPochhammer a q m ≠ 0) : qPochhammer a q k ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact left_ne_zero_of_mul (TauCeti.qPochhammer_add a q k r ▸ hm)

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma prod_neg_mul_pow {R : Type*} [CommRing R] (C q : R) (k : ℕ) :
    (∏ i ∈ Finset.range k, (-C * q ^ i)) = (-1 : R) ^ k * C ^ k * q ^ (k.choose 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, choose_two_succ, pow_add q, pow_succ (-1 : R) k, pow_succ C k]
    ring

private lemma prod_sub_eq_pow_mul_qPochhammer {F : Type*} [Field F] {u : F} (hu : u ≠ 0)
    (v q : F) (k : ℕ) :
    (∏ i ∈ Finset.range k, (u - v * q ^ i)) = u ^ k * qPochhammer (v / u) q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, TauCeti.qPochhammer_succ, pow_succ, ih]; field_simp [hu]

private lemma sum_range_triangular_swap {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1), f k j) =
      ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N - j + 1), f (j + r) j := by
  trans ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), if j ≤ k then f k j else 0
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_nbij (fun r ↦ j + r)
      (fun r hr ↦ by
        simp only [Finset.mem_range] at hr; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨k - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      (fun _ _ ↦ rfl)

private lemma sum_qBinom_qPochhammer_mul_prod {R : Type*} [CommRing R] (X Y q : R) (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
        QAnalogue.qBinom q m r * qPochhammer X q (m - r) *
          ∏ s ∈ Finset.range r, (X - Y * q ^ s)) =
      qPochhammer Y q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [QAnalogue.qBinom_zero_right, one_mul, Nat.sub_zero, Finset.range_zero,
      Finset.prod_empty, mul_one]
    have hsplit :
        (∑ r ∈ Finset.range (m + 1),
            QAnalogue.qBinom q (m + 1) (r + 1) * qPochhammer X q (m + 1 - (r + 1)) *
              ∏ s ∈ Finset.range (r + 1), (X - Y * q ^ s)) =
          (∑ r ∈ Finset.range (m + 1),
            QAnalogue.qBinom q m (r + 1) * qPochhammer X q (m - r) *
              ∏ s ∈ Finset.range (r + 1), (X - Y * q ^ s)) +
          (∑ r ∈ Finset.range (m + 1),
            q ^ (m - r) * QAnalogue.qBinom q m r * qPochhammer X q (m - r) *
              ∏ s ∈ Finset.range (r + 1), (X - Y * q ^ s)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Nat.succ_sub_succ, QAnalogue.qBinom_succ_succ']; ring
    have hfirst :
        (∑ r ∈ Finset.range (m + 1),
            QAnalogue.qBinom q m (r + 1) * qPochhammer X q (m - r) *
              ∏ s ∈ Finset.range (r + 1), (X - Y * q ^ s)) + qPochhammer X q (m + 1) =
          ∑ r ∈ Finset.range (m + 1),
            QAnalogue.qBinom q m r * qPochhammer X q (m + 1 - r) *
              ∏ s ∈ Finset.range r, (X - Y * q ^ s) := by
      rw [Finset.sum_range_succ _ m, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
        zero_mul, zero_mul, add_zero, Finset.sum_range_succ' _ m]
      simp only [QAnalogue.qBinom_zero_right, one_mul, Nat.sub_zero, Finset.range_zero,
        Finset.prod_empty, mul_one]
      exact congrArg (· + qPochhammer X q (m + 1))
        (Finset.sum_congr rfl fun r _ ↦ by rw [show m + 1 - (r + 1) = m - r by omega])
    rw [hsplit, add_right_comm, hfirst, ← Finset.sum_add_distrib]
    trans (∑ r ∈ Finset.range (m + 1),
        QAnalogue.qBinom q m r * qPochhammer X q (m - r) *
          (∏ s ∈ Finset.range r, (X - Y * q ^ s))) * (1 - Y * q ^ m)
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hpow : q ^ (m - r) * q ^ r = q ^ m := by rw [← pow_add, Nat.sub_add_cancel hrm]
      rw [show m + 1 - r = (m - r) + 1 by omega, TauCeti.qPochhammer_succ X q (m - r),
        Finset.prod_range_succ]
      linear_combination -Y * QAnalogue.qBinom q m r * qPochhammer X q (m - r) *
        (∏ s ∈ Finset.range r, (X - Y * q ^ s)) * hpow
    · rw [ih, TauCeti.qPochhammer_succ]

private lemma sum_qPochhammer_div_mul_prod {F : Type*} [Field F] (X Y : F) {q : F} {m : ℕ}
    (hqm : qPochhammer q q m ≠ 0) :
    (∑ r ∈ Finset.range (m + 1),
        qPochhammer X q (m - r) * (∏ s ∈ Finset.range r, (X - Y * q ^ s)) /
          (qPochhammer q q (m - r) * qPochhammer q q r)) =
      qPochhammer Y q m / qPochhammer q q m := by
  rw [← sum_qBinom_qPochhammer_mul_prod X Y q m, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have hqr := qPochhammer_ne_zero_of_le_field hrm hqm
  have hqmr := qPochhammer_ne_zero_of_le_field (Nat.sub_le m r) hqm
  rw [qBinom_eq_qPochhammer_div hrm hqr hqmr]; field_simp [hqm, hqr, hqmr]

private lemma prod_sub_div_eq_sum {F : Type*} [Field F] (B C : F) {q : F} {k : ℕ}
    (hqk : qPochhammer q q k ≠ 0) (hCk : qPochhammer C q k ≠ 0) :
    (∏ i ∈ Finset.range k, (B - C * q ^ i)) / (qPochhammer q q k * qPochhammer C q k) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : F) ^ j * q ^ (j.choose 2) * qPochhammer B q j * C ^ j * B ^ (k - j) /
          (qPochhammer q q (k - j) * qPochhammer q q j * qPochhammer C q j) := by
  by_cases hq : q = 0
  · subst hq
    cases k with
    | zero => simp
    | succ m =>
      have hC1 : 1 - C ≠ 0 := by simpa using hCk
      have hprod : (∏ i ∈ Finset.range (m + 1), (B - C * (0 : F) ^ i)) = (B - C) * B ^ m := by
        rw [Finset.prod_range_succ']; simp [zero_pow (Nat.succ_ne_zero _), mul_comm]
      rw [hprod, TauCeti.qPochhammer_base_zero_succ, TauCeti.qPochhammer_base_zero_succ,
        sub_zero, one_mul, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m]
      have htail : (∑ j ∈ Finset.range m,
          (-1 : F) ^ (j + 1 + 1) * (0 : F) ^ ((j + 1 + 1).choose 2) *
            qPochhammer B 0 (j + 1 + 1) * C ^ (j + 1 + 1) * B ^ (m + 1 - (j + 1 + 1)) /
            (qPochhammer 0 0 (m + 1 - (j + 1 + 1)) * qPochhammer 0 0 (j + 1 + 1) *
              qPochhammer C 0 (j + 1 + 1))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [zero_pow (by rw [choose_two_succ (j + 1)]; omega), mul_zero, zero_mul, zero_mul,
            zero_mul, zero_div]
      have hch1 : (1 : ℕ).choose 2 = 0 := rfl
      rw [htail, zero_add]
      simp only [hch1, pow_zero, Nat.choose_zero_succ, TauCeti.qPochhammer_zero,
        TauCeti.qPochhammer_zero_left, TauCeti.qPochhammer_base_zero_succ, mul_one, one_mul,
        Nat.sub_zero, Nat.add_sub_cancel]
      field_simp [hC1]; ring
  · by_cases hB : B = 0
    · subst hB
      have hprod : (∏ i ∈ Finset.range k, ((0 : F) - C * q ^ i)) =
          (-1 : F) ^ k * C ^ k * q ^ (k.choose 2) := by
        simpa [zero_sub, neg_mul] using prod_neg_mul_pow C q k
      rw [hprod, Finset.sum_range_succ]
      have hinit := Finset.sum_eq_zero (s := Finset.range k)
        (f := fun j ↦ (-1 : F) ^ j * q ^ (j.choose 2) * qPochhammer 0 q j * C ^ j *
          (0 : F) ^ (k - j) / (qPochhammer q q (k - j) * qPochhammer q q j * qPochhammer C q j))
        fun j hj ↦ by
          rw [zero_pow (by have := Finset.mem_range.mp hj; omega), mul_zero, zero_div]
      rw [hinit, zero_add, Nat.sub_self, pow_zero, TauCeti.qPochhammer_zero_left,
        TauCeti.qPochhammer_zero, one_mul, mul_one, mul_one]; ring
    · have hmul := congrArg (fun t ↦ B ^ k * t / qPochhammer q q k)
        (sum_qChuVandermonde hq hB hqk hCk)
      have h1 : B ^ k * (qPochhammer (C / B) q k / qPochhammer C q k) / qPochhammer q q k =
          (B ^ k * qPochhammer (C / B) q k) / (qPochhammer q q k * qPochhammer C q k) := by ring
      rw [prod_sub_eq_pow_mul_qPochhammer hB C q k, ← h1, ← hmul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hqj := qPochhammer_ne_zero_of_le_field hjk hqk
      have hqkj := qPochhammer_ne_zero_of_le_field (Nat.sub_le k j) hqk
      have hCj := qPochhammer_ne_zero_of_le_field hjk hCk
      have hBk : B ^ k = B ^ (k - j) * B ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [qPochhammer_inv_pow_eq hq hjk hqkj, div_pow, mul_pow, ← pow_mul, hBk]
      field_simp [hqk, hqj, hqkj, hCj, pow_ne_zero j hB, pow_ne_zero (k * j) hq]

private lemma choose_two_cancel_identity (s r : ℕ) :
    (s + r).choose 2 + s.choose 2 + s = r.choose 2 + (s + r) * s := by
  induction r with
  | zero =>
    rw [Nat.add_zero, Nat.choose_zero_succ, zero_add]
    have h2 : 2 * s.choose 2 = s * (s - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
    cases s with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel] at h2; nlinarith
  | succ r ih =>
    rw [show s + (r + 1) = (s + r) + 1 by omega, choose_two_succ (s + r), choose_two_succ r]
    linarith [ih]

private lemma sum_prod_sub_div_eq {F : Type*} [Field F] (A C : F) {q : F} {n : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (hCn : qPochhammer C q n ≠ 0) :
    (∑ j ∈ Finset.range (n + 1),
        (-1 : F) ^ j * q ^ (j.choose 2) * (∏ i ∈ Finset.range j, (A - C * q ^ i)) /
          (qPochhammer q q (n - j) * qPochhammer q q j * qPochhammer C q j)) =
      qPochhammer A q n / (qPochhammer q q n * qPochhammer C q n) := by
  by_cases hq : q = 0
  · subst hq
    cases n with
    | zero => simp
    | succ m =>
      have hC1 : 1 - C ≠ 0 := by simpa using hCn
      rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m]
      have htail : (∑ j ∈ Finset.range m,
          (-1 : F) ^ (j + 1 + 1) * (0 : F) ^ ((j + 1 + 1).choose 2) *
            (∏ i ∈ Finset.range (j + 1 + 1), (A - C * (0 : F) ^ i)) /
            (qPochhammer 0 0 (m + 1 - (j + 1 + 1)) * qPochhammer 0 0 (j + 1 + 1) *
              qPochhammer C 0 (j + 1 + 1))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [zero_pow (by rw [choose_two_succ (j + 1)]; omega), mul_zero, zero_mul, zero_div]
      have hch1 : (1 : ℕ).choose 2 = 0 := rfl
      rw [htail, zero_add]
      simp only [zero_add, hch1, pow_zero, Nat.choose_zero_succ, Finset.range_zero,
        Finset.prod_empty, Finset.prod_range_one, TauCeti.qPochhammer_zero,
        TauCeti.qPochhammer_zero_left, TauCeti.qPochhammer_one, TauCeti.qPochhammer_base_zero_succ,
        mul_one, one_mul, div_one]
      field_simp [hC1]; ring
  · trans ∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (j + 1),
        (qPochhammer A q s / (qPochhammer q q s * qPochhammer C q s)) *
          ((-1 : F) ^ j * (-1 : F) ^ s * q ^ (j.choose 2) * q ^ (s.choose 2) *
            (q ^ (j * s))⁻¹ * q ^ s / (qPochhammer q q (n - j) * qPochhammer q q (j - s)))
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hqj := qPochhammer_ne_zero_of_le_field hjn hqn
      have hqnj := qPochhammer_ne_zero_of_le_field (Nat.sub_le n j) hqn
      have hCj := qPochhammer_ne_zero_of_le_field hjn hCn
      calc _ = ((-1 : F) ^ j * q ^ (j.choose 2) / (qPochhammer q q (n - j) * qPochhammer q q j)) *
              ((∏ i ∈ Finset.range j, (A - C * q ^ i)) / qPochhammer C q j) := by ring
        _ = _ := by
          rw [← sum_qChuVandermonde_right hq A C hqj hCj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsj : s ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
          have hqjs := qPochhammer_ne_zero_of_le_field (Nat.sub_le j s) hqj
          have hqs := qPochhammer_ne_zero_of_le_field hsj hqj
          have hCs := qPochhammer_ne_zero_of_le_field hsj hCj
          rw [qPochhammer_inv_pow_eq hq hsj hqjs]
          field_simp [hqj, hqnj, hqjs, hqs, hCs]
    · rw [sum_range_triangular_swap]
      trans ∑ s ∈ Finset.range (n + 1),
          (qPochhammer A q s / (qPochhammer q q s * qPochhammer C q s)) *
            (qPochhammer 1 q (n - s) / qPochhammer q q (n - s))
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsn : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
        have hqns := qPochhammer_ne_zero_of_le_field (Nat.sub_le n s) hqn
        rw [← Finset.mul_sum, ← sum_qBinomial_finite (1 : F) hqns]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hsign : (-1 : F) ^ (s + r) * (-1 : F) ^ s = (-1 : F) ^ r := by
          rw [pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        have hqp : q ^ ((s + r).choose 2) * q ^ (s.choose 2) * (q ^ ((s + r) * s))⁻¹ * q ^ s =
            q ^ (r.choose 2) := by
          calc _ = q ^ ((s + r).choose 2 + s.choose 2 + s) * (q ^ ((s + r) * s))⁻¹ := by
                rw [pow_add, pow_add]; ring
            _ = q ^ (r.choose 2) * (q ^ ((s + r) * s) * (q ^ ((s + r) * s))⁻¹) := by
                rw [choose_two_cancel_identity s r, pow_add, mul_assoc]
            _ = q ^ (r.choose 2) := by rw [mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
        rw [Nat.add_sub_cancel_left, show n - (s + r) = n - s - r by omega, hsign]
        calc _ = (-1 : F) ^ r *
                (q ^ (s + r).choose 2 * q ^ s.choose 2 * (q ^ ((s + r) * s))⁻¹ * q ^ s) /
                (qPochhammer q q r * qPochhammer q q (n - s - r)) := by ring
          _ = _ := by rw [hqp, one_pow, mul_one]
      · rw [Finset.sum_range_succ]
        have hinit : (∑ s ∈ Finset.range n,
            (qPochhammer A q s / (qPochhammer q q s * qPochhammer C q s)) *
              (qPochhammer 1 q (n - s) / qPochhammer q q (n - s))) = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by
            have hlt : s < n := Finset.mem_range.mp hs
            rw [show n - s = (n - s - 1) + 1 by omega, TauCeti.qPochhammer_one_left, zero_div,
              mul_zero]
        rw [hinit, zero_add, Nat.sub_self, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero,
          div_self one_ne_zero, mul_one]

/-- **Pole-free Cauchy $q$-convolution identity** over any field `F`: valid for all `A, B, q : F`
(requiring neither `A ≠ 0`, `B ≠ 0`, nor `q ≠ 0`) whenever `(q; q)_n ≠ 0`, `(C; q)_n ≠ 0`, and
`C ≠ 0`. -/
theorem sum_cauchy_qConvolution_poleFree {F : Type*} [Field F] (A B : F) {C q : F} {n : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (hCn : qPochhammer C q n ≠ 0) (hC0 : C ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
        (qPochhammer (A * B / C) q (n - k) / qPochhammer q q (n - k)) *
          ((∏ i ∈ Finset.range k, (A - C * q ^ i)) *
              (∏ i ∈ Finset.range k, (B - C * q ^ i)) /
            (qPochhammer q q k * qPochhammer C q k * C ^ k))) =
      qPochhammer A q n * qPochhammer B q n / (qPochhammer q q n * qPochhammer C q n) := by
  trans ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      ((-1 : F) ^ j * q ^ (j.choose 2) * qPochhammer B q j *
          (∏ i ∈ Finset.range j, (A - C * q ^ i)) /
          (qPochhammer q q j * qPochhammer C q j)) *
        (qPochhammer (A * B / C) q (n - k) *
          ((B / C) ^ (k - j) * ∏ s ∈ Finset.range (k - j), (A - C * q ^ (j + s))) /
          (qPochhammer q q (n - k) * qPochhammer q q (k - j)))
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hqk := qPochhammer_ne_zero_of_le_field hkn hqn
    have hCk := qPochhammer_ne_zero_of_le_field hkn hCn
    calc _ = (qPochhammer (A * B / C) q (n - k) / qPochhammer q q (n - k)) *
            ((∏ i ∈ Finset.range k, (A - C * q ^ i)) / C ^ k) *
            ((∏ i ∈ Finset.range k, (B - C * q ^ i)) /
              (qPochhammer q q k * qPochhammer C q k)) := by ring
      _ = _ := by
        rw [prod_sub_div_eq_sum B C hqk hCk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hsplitA : (∏ i ∈ Finset.range k, (A - C * q ^ i)) =
            (∏ i ∈ Finset.range j, (A - C * q ^ i)) *
              ∏ s ∈ Finset.range (k - j), (A - C * q ^ (j + s)) := by
          conv_lhs => rw [show k = j + (k - j) by omega, Finset.prod_range_add]
        have hCk_split : C ^ k = C ^ j * C ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
        have hCj_cancel : C ^ j * (C ^ j)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero j hC0)
        rw [hsplitA, hCk_split, div_pow B C (k - j),
          div_eq_mul_inv _ (C ^ j * C ^ (k - j)), mul_inv (C ^ j) (C ^ (k - j)),
          div_eq_mul_inv (B ^ (k - j)) (C ^ (k - j))]
        linear_combination
          (qPochhammer (A * B / C) q (n - k) / qPochhammer q q (n - k)) *
            (∏ i ∈ Finset.range j, (A - C * q ^ i)) *
            (∏ s ∈ Finset.range (k - j), (A - C * q ^ (j + s))) *
            ((-1 : F) ^ j * q ^ j.choose 2 * qPochhammer B q j * B ^ (k - j) /
              (qPochhammer q q (k - j) * qPochhammer q q j * qPochhammer C q j)) *
            (C ^ (k - j))⁻¹ * hCj_cancel
  · rw [sum_range_triangular_swap]
    trans ∑ j ∈ Finset.range (n + 1),
        qPochhammer B q n *
          ((-1 : F) ^ j * q ^ (j.choose 2) * (∏ i ∈ Finset.range j, (A - C * q ^ i)) /
            (qPochhammer q q (n - j) * qPochhammer q q j * qPochhammer C q j))
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hqnj := qPochhammer_ne_zero_of_le_field (Nat.sub_le n j) hqn
      have hprod_BC : ∀ r : ℕ,
          (B / C) ^ r * (∏ s ∈ Finset.range r, (A - C * q ^ (j + s))) =
            ∏ s ∈ Finset.range r, (A * B / C - B * q ^ j * q ^ s) := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, pow_add q j r,
            show (B / C) ^ r * (B / C) * ((∏ s ∈ Finset.range r, (A - C * q ^ (j + s))) *
                (A - C * (q ^ j * q ^ r))) =
              ((B / C) ^ r * ∏ s ∈ Finset.range r, (A - C * q ^ (j + s))) *
                ((B / C) * (A - C * (q ^ j * q ^ r))) by ring, ih]
          congr 1; field_simp [hC0]
      rw [← Finset.mul_sum]
      have hsum_r :
          (∑ r ∈ Finset.range (n - j + 1),
              qPochhammer (A * B / C) q (n - (j + r)) *
                ((B / C) ^ (j + r - j) *
                  ∏ s ∈ Finset.range (j + r - j), (A - C * q ^ (j + s))) /
                (qPochhammer q q (n - (j + r)) * qPochhammer q q (j + r - j))) =
            qPochhammer (B * q ^ j) q (n - j) / qPochhammer q q (n - j) := by
        rw [← sum_qPochhammer_div_mul_prod (A * B / C) (B * q ^ j) hqnj]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Nat.add_sub_cancel_left, show n - (j + r) = n - j - r by omega, hprod_BC r]
      rw [hsum_r]
      have hBn : qPochhammer B q j * qPochhammer (B * q ^ j) q (n - j) = qPochhammer B q n := by
        rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hjn]
      calc _ = (qPochhammer B q j * qPochhammer (B * q ^ j) q (n - j)) *
              ((-1 : F) ^ j * q ^ j.choose 2 * (∏ i ∈ Finset.range j, (A - C * q ^ i)) /
                (qPochhammer q q (n - j) * qPochhammer q q j * qPochhammer C q j)) := by ring
        _ = _ := by rw [hBn]
    · rw [← Finset.mul_sum, sum_prod_sub_div_eq A C hqn hCn]; ring

/-- **Terminating $q$-Pfaff--Saalschütz summation** (finite sum form) over any field `F`:
for $q, a, b, c \ne 0$ with $(q; q)_n \ne 0$, $(c; q)_n \ne 0$, and $(c / (a b); q)_n \ne 0$,
$\sum_{k = 0}^n \frac{(q^{-n}; q)_k (a; q)_k (b; q)_k}{(q; q)_k (c; q)_k (a b q / (c q^n); q)_k}
q^k = \frac{(c / a; q)_n (c / b; q)_n}{(c; q)_n (c / (a b); q)_n}$. -/
theorem sum_qPfaffSaalschutz {F : Type*} [Field F] {a b c q : F} {n : ℕ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hqn : qPochhammer q q n ≠ 0) (hcn : qPochhammer c q n ≠ 0)
    (hcab : qPochhammer (c / (a * b)) q n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
        (qPochhammer ((q ^ n)⁻¹) q k * qPochhammer a q k * qPochhammer b q k /
          (qPochhammer q q k * qPochhammer c q k *
            qPochhammer (a * b * q / (c * q ^ n)) q k)) * q ^ k) =
      qPochhammer (c / a) q n * qPochhammer (c / b) q n /
        (qPochhammer c q n * qPochhammer (c / (a * b)) q n) := by
  have hconv := sum_cauchy_qConvolution_poleFree (c / a) (c / b) hqn hcn hc
  have hrat : (c / a) * (c / b) / c = c / (a * b) := by field_simp [ha, hb, hc]
  rw [hrat] at hconv
  have hdiv := congrArg (fun t ↦ t * (qPochhammer q q n / qPochhammer (c / (a * b)) q n)) hconv
  rw [Finset.sum_mul] at hdiv
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (hdiv.trans (by field_simp [hqn, hcn, hcab]))
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hqk := qPochhammer_ne_zero_of_le_field hkn hqn
  have hqnk := qPochhammer_ne_zero_of_le_field (Nat.sub_le n k) hqn
  have hck := qPochhammer_ne_zero_of_le_field hkn hcn
  have hca : c / a ≠ 0 := div_ne_zero hc ha
  have hcb : c / b ≠ 0 := div_ne_zero hc hb
  have hc_div_ca : c / (c / a) = a := by field_simp [ha, hc]
  have hc_div_cb : c / (c / b) = b := by field_simp [hb, hc]
  rw [prod_sub_eq_pow_mul_qPochhammer hca c q k, hc_div_ca,
    prod_sub_eq_pow_mul_qPochhammer hcb c q k, hc_div_cb]
  have hcab_split : qPochhammer (c / (a * b)) q n =
      qPochhammer (c / (a * b)) q (n - k) * qPochhammer (c / (a * b) * q ^ (n - k)) q k := by
    rw [← TauCeti.qPochhammer_add, Nat.sub_add_cancel hkn]
  have hcab_nk := left_ne_zero_of_mul (hcab_split ▸ hcab)
  have hcab_tail_ne := right_ne_zero_of_mul (hcab_split ▸ hcab)
  have ht : c / (a * b) * q ^ n ≠ 0 :=
    mul_ne_zero (div_ne_zero hc (mul_ne_zero ha hb)) (pow_ne_zero n hq)
  have hshift_t : c / (a * b) * q ^ (n - k) = (c / (a * b) * q ^ n) * (q ^ k)⁻¹ := by
    have hqn_split : q ^ n = q ^ (n - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hqn_split]; field_simp [pow_ne_zero k hq]
  have hqt : q / (c / (a * b) * q ^ n) = a * b * q / (c * q ^ n) := by
    field_simp [ha, hb, hc, pow_ne_zero n hq]
  have hrev := qPochhammer_mul_inv_pow_eq hq ht k
  rw [← hshift_t, hqt] at hrev
  have hd_ne := right_ne_zero_of_mul (hrev ▸ hcab_tail_ne)
  have hchoose_diff : q ^ ((k + 1).choose 2) = q ^ (k.choose 2) * q ^ k := by
    rw [choose_two_succ, pow_add]
  have hpow_nk : (c / (a * b) * q ^ n) ^ k =
      (c / a) ^ k * (c / b) ^ k / c ^ k * q ^ (n * k) := by
    have hbase : c / (a * b) = (c / a) * (c / b) / c := by field_simp [ha, hb, hc]
    rw [mul_pow, ← pow_mul, hbase, div_pow, mul_pow]
  rw [qPochhammer_inv_pow_eq hq hkn hqnk, hcab_split, hrev, hchoose_diff, hpow_nk]
  field_simp [hqk, hqnk, hck, hd_ne, hcab_nk, pow_ne_zero k hc, pow_ne_zero k ha,
    pow_ne_zero k hb, pow_ne_zero (n * k) hq, pow_ne_zero (k.choose 2) hq, pow_ne_zero k hq]
  rw [← pow_mul (-1 : F) k 2, mul_comm k 2, pow_mul (-1 : F) 2 k, neg_one_sq, one_pow, one_mul]

/-- **Terminating $q$-Pfaff--Saalschütz summation** in ${}_3\phi_2$ form over a normed field `𝕜`. -/
theorem phi32_qPfaffSaalschutz {𝕜 : Type*} [NormedField 𝕜] {a b c q : 𝕜} {n : ℕ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hqn : qPochhammer q q n ≠ 0) (hcn : qPochhammer c q n ≠ 0)
    (hcab : qPochhammer (c / (a * b)) q n ≠ 0) :
    phi32 ((q ^ n)⁻¹) a b c (a * b * q / (c * q ^ n)) q q =
      qPochhammer (c / a) q n * qPochhammer (c / b) q n /
        (qPochhammer c q n * qPochhammer (c / (a * b)) q n) := by
  rw [phi32_inv_pow_eq_sum_range hq n, ← sum_qPfaffSaalschutz hq ha hb hc hqn hcn hcab]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc (qPochhammer q q k)]

end PfaffSaalschutz

/-! ### 3. Heine's third ($q$-Euler) transformation (pole-free and standard ${}_2\phi_1$) -/

section HeineThird

private lemma mul_pow_ne_one_of_qPochhammer_ne_zero {F : Type*} [Field F] {C q : F}
    (hC : ∀ k : ℕ, qPochhammer C q k ≠ 0) (k : ℕ) : C * q ^ k ≠ 1 :=
  (TauCeti.qPochhammer_ne_zero_iff.mp (hC (k + 1))) k (Nat.lt_succ_self k)

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the left-hand series in Heine's third transformation. -/
theorem summable_norm_heine_third_poleFree_lhs (A B : 𝕜) {C q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hC : ∀ k : ℕ, qPochhammer C q k ≠ 0) :
    Summable fun n : ℕ ↦
      ‖(qPochhammer A q n * qPochhammer B q n /
          (qPochhammer q q n * qPochhammer C q n)) * z ^ n‖ :=
  summable_norm_phi21_term A B hq hz (mul_pow_ne_one_of_qPochhammer_ne_zero hC)

/-- Summability of the left-hand series in Heine's third transformation. -/
theorem summable_heine_third_poleFree_lhs (A B : 𝕜) {C q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hC : ∀ k : ℕ, qPochhammer C q k ≠ 0) :
    Summable fun n : ℕ ↦
      (qPochhammer A q n * qPochhammer B q n /
        (qPochhammer q q n * qPochhammer C q n)) * z ^ n :=
  (summable_norm_heine_third_poleFree_lhs A B hq hz hC).of_norm

private lemma summable_norm_zero_branch_heine_rhs (D z : 𝕜) {C q : 𝕜}
    (hq : ‖q‖ < 1) (hC0 : C ≠ 0) (hC : ∀ k : ℕ, qPochhammer C q k ≠ 0) :
    Summable fun k : ℕ ↦
      ‖((∏ i ∈ Finset.range k, ((0 : 𝕜) - C * q ^ i)) *
          (∏ i ∈ Finset.range k, (D - C * q ^ i)) /
        (qPochhammer q q k * qPochhammer C q k)) * (z / C) ^ k‖ := by
  have hC_inf := TauCeti.qPochhammerInf_ne_zero hq (mul_pow_ne_one_of_qPochhammer_ne_zero hC)
  let B_C : ℝ := (1 + ‖C‖) * Real.exp (‖C‖ / (1 - ‖q‖)) / ‖qPochhammerInf C q‖
  let R : ℝ := (‖D‖ + ‖C‖) * ‖z‖
  have heuler : Summable fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * R ^ k / ‖qPochhammer q q k‖ := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ k * R) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const R
    have hgeom : Summable fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * R ^ k := by
      refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
      filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      have hnn : 0 ≤ ‖q‖ ^ (k.choose 2) * R ^ k := by positivity
      have hnn1 : 0 ≤ ‖q‖ ^ ((k + 1).choose 2) * R ^ (k + 1) := by positivity
      rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, choose_two_succ, pow_add, pow_succ]
      calc _ = (‖q‖ ^ k * R) * (‖q‖ ^ (k.choose 2) * R ^ k) := by ring
        _ ≤ (1 / 2) * (‖q‖ ^ (k.choose 2) * R ^ k) := mul_le_mul_of_nonneg_right hk.le hnn
    have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hgeom.mul_left B_q)
    rw [div_eq_mul_inv, ← norm_inv, mul_comm _ ‖(qPochhammer q q k)⁻¹‖]
    exact mul_le_mul_of_nonneg_right (norm_inv_qPochhammer_le hq hq_inf k) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (heuler.mul_left B_C)
  have hprodD : ‖∏ i ∈ Finset.range k, (D - C * q ^ i)‖ ≤ (‖D‖ + ‖C‖) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : ‖D - C * q ^ m‖ ≤ ‖D‖ + ‖C‖ := by
        refine (norm_sub_le D (C * q ^ m)).trans ?_
        have hqm : ‖q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        rw [norm_mul, norm_pow]; linarith [mul_le_of_le_one_right (norm_nonneg C) hqm]
      rw [Finset.prod_range_succ, norm_mul, pow_succ]
      exact mul_le_mul ih hm (norm_nonneg _) (by positivity)
  have hprod0 : (∏ i ∈ Finset.range k, ((0 : 𝕜) - C * q ^ i)) =
      (-1 : 𝕜) ^ k * C ^ k * q ^ (k.choose 2) := by
    simpa [zero_sub, neg_mul] using prod_neg_mul_pow C q k
  have hterm : ((∏ i ∈ Finset.range k, ((0 : 𝕜) - C * q ^ i)) *
        (∏ i ∈ Finset.range k, (D - C * q ^ i)) /
      (qPochhammer q q k * qPochhammer C q k)) * (z / C) ^ k =
      (qPochhammer C q k)⁻¹ *
        ((-1 : 𝕜) ^ k * q ^ (k.choose 2) * (∏ i ∈ Finset.range k, (D - C * q ^ i)) * z ^ k /
          qPochhammer q q k) := by
    rw [hprod0, div_pow]; field_simp [pow_ne_zero k hC0]
  rw [hterm, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow (-1 : 𝕜), norm_neg,
    norm_one, one_pow, one_mul, norm_pow, norm_pow]
  have hBC := norm_inv_qPochhammer_le hq hC_inf k
  have hBC_nn : 0 ≤ B_C := by dsimp [B_C]; positivity
  calc _ ≤ B_C * (‖q‖ ^ k.choose 2 * (‖D‖ + ‖C‖) ^ k * ‖z‖ ^ k / ‖qPochhammer q q k‖) := by gcongr
    _ = B_C * (‖q‖ ^ k.choose 2 * R ^ k / ‖qPochhammer q q k‖) := by
          dsimp [R]; rw [mul_pow]; ring

/-- Absolute summability of the pole-free right-hand series in Heine's third transformation
(valid for all `A, B : 𝕜`, including `A = 0` or `B = 0`). -/
theorem summable_norm_heine_third_poleFree_rhs (A B : 𝕜) {C q z : 𝕜}
    (hq : ‖q‖ < 1) (habz : ‖A * B * z / C‖ < 1) (hC0 : C ≠ 0)
    (hC : ∀ k : ℕ, qPochhammer C q k ≠ 0) :
    Summable fun k : ℕ ↦
      ‖((∏ i ∈ Finset.range k, (A - C * q ^ i)) *
          (∏ i ∈ Finset.range k, (B - C * q ^ i)) /
        (qPochhammer q q k * qPochhammer C q k)) * (z / C) ^ k‖ := by
  by_cases hA : A = 0
  · subst hA; exact summable_norm_zero_branch_heine_rhs B z hq hC0 hC
  · by_cases hB : B = 0
    · subst hB
      refine (summable_norm_zero_branch_heine_rhs A z hq hC0 hC).congr fun k ↦ ?_
      rw [mul_comm (∏ i ∈ Finset.range k, ((0 : 𝕜) - C * q ^ i))]
    · refine (summable_norm_phi21_term (C / A) (C / B) hq habz
        (mul_pow_ne_one_of_qPochhammer_ne_zero hC)).congr fun k ↦ ?_
      rw [prod_sub_eq_pow_mul_qPochhammer hA C q k, prod_sub_eq_pow_mul_qPochhammer hB C q k]
      congr 1; rw [div_pow, div_pow, mul_pow, mul_pow]; field_simp [pow_ne_zero k hC0]

/-- Summability of the pole-free right-hand series in Heine's third transformation. -/
theorem summable_heine_third_poleFree_rhs (A B : 𝕜) {C q z : 𝕜}
    (hq : ‖q‖ < 1) (habz : ‖A * B * z / C‖ < 1) (hC0 : C ≠ 0)
    (hC : ∀ k : ℕ, qPochhammer C q k ≠ 0) :
    Summable fun k : ℕ ↦
      ((∏ i ∈ Finset.range k, (A - C * q ^ i)) *
          (∏ i ∈ Finset.range k, (B - C * q ^ i)) /
        (qPochhammer q q k * qPochhammer C q k)) * (z / C) ^ k :=
  (summable_norm_heine_third_poleFree_rhs A B hq habz hC0 hC).of_norm

/-- **Heine's third ($q$-Euler) transformation in pole-free form** over any complete normed field
`𝕜`: valid for all `A, B : 𝕜` (including `A = 0` or `B = 0`) whenever `‖q‖ < 1`, `‖z‖ < 1`,
`‖A * B * z / C‖ < 1`, `C ≠ 0`, and `∀ k, qPochhammer C q k ≠ 0`. -/
theorem tsum_heine_third_poleFree (A B : 𝕜) {C q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (habz : ‖A * B * z / C‖ < 1)
    (hC0 : C ≠ 0) (hC : ∀ k : ℕ, qPochhammer C q k ≠ 0) :
    (∑' n : ℕ, (qPochhammer A q n * qPochhammer B q n /
        (qPochhammer q q n * qPochhammer C q n)) * z ^ n) =
      (qPochhammerInf (A * B * z / C) q / qPochhammerInf z q) *
        ∑' k : ℕ, ((∏ i ∈ Finset.range k, (A - C * q ^ i)) *
            (∏ i ∈ Finset.range k, (B - C * q ^ i)) /
          (qPochhammer q q k * qPochhammer C q k)) * (z / C) ^ k := by
  let f : ℕ → 𝕜 := fun r ↦ qPochhammer (A * B / C) q r / qPochhammer q q r * z ^ r
  let g : ℕ → 𝕜 := fun k ↦
    ((∏ i ∈ Finset.range k, (A - C * q ^ i)) * (∏ i ∈ Finset.range k, (B - C * q ^ i)) /
      (qPochhammer q q k * qPochhammer C q k)) * (z / C) ^ k
  have hf := summable_norm_qBinomial_term (A * B / C) hq hz
  have hg := summable_norm_heine_third_poleFree_rhs A B hq habz hC0 hC
  have hbin : (∑' r : ℕ, f r) = qPochhammerInf (A * B * z / C) q / qPochhammerInf z q := by
    simpa only [f, div_mul_eq_mul_div] using tsum_qBinomial (A * B / C) hq hz
  rw [← hbin, mul_comm (∑' r, f r) (∑' k, g k),
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hg hf]
  refine tsum_congr fun n ↦ ?_
  rw [← sum_cauchy_qConvolution_poleFree A B (qPochhammer_self_ne_zero_of_norm_lt_one hq n)
    (hC n) hC0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hzn : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [div_pow z C k, div_eq_mul_inv (z ^ k) (C ^ k),
    div_eq_mul_inv _ (qPochhammer q q k * qPochhammer C q k * C ^ k),
    mul_inv (qPochhammer q q k * qPochhammer C q k) (C ^ k),
    div_eq_mul_inv _ (qPochhammer q q k * qPochhammer C q k), ← hzn]; ring

/-- **Heine's third ($q$-Euler) ${}_2\phi_1$ transformation** over any complete normed field `𝕜`:
for `‖q‖ < 1`, `‖z‖ < 1`, `‖A * B * z / C‖ < 1`, `A, B, C ≠ 0`, and `∀ k, qPochhammer C q k ≠ 0`,
${}_2\phi_1(A, B; C \mid q; z) = \frac{(A B z / C; q)_\infty}{(z; q)_\infty}
{}_2\phi_1(C / A, C / B; C \mid q; A B z / C)$. -/
theorem heine_third_transform_of_qPochhammer_ne_zero {A B C q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (habz : ‖A * B * z / C‖ < 1)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hC : ∀ k : ℕ, qPochhammer C q k ≠ 0) :
    phi21 A B C q z =
      (qPochhammerInf (A * B * z / C) q / qPochhammerInf z q) *
        phi21 (C / A) (C / B) C q (A * B * z / C) := by
  rw [phi21_eq_tsum, phi21_eq_tsum, tsum_heine_third_poleFree A B hq hz habz hC0 hC]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [prod_sub_eq_pow_mul_qPochhammer hA0 C q k, prod_sub_eq_pow_mul_qPochhammer hB0 C q k,
    div_pow z C k, div_pow (A * B * z) C k, mul_pow, mul_pow]
  field_simp [pow_ne_zero k hC0]

/-- Concrete non-vacuity witness for Heine's third transformation on $\mathbb{R}$ at
$(A, B, C, q, z) = (1 / 4, 1 / 4, -1 / 2, 1 / 2, 1 / 2)$ together with positivity of the sum. -/
theorem heine_third_transform_witness :
    phi21 (1 / 4 : ℝ) (1 / 4) (-1 / 2) (1 / 2) (1 / 2) =
      (qPochhammerInf (-1 / 16 : ℝ) (1 / 2) / qPochhammerInf (1 / 2) (1 / 2)) *
        phi21 (-2) (-2) (-1 / 2) (1 / 2) (-1 / 16) ∧
      0 < phi21 (1 / 4 : ℝ) (1 / 4) (-1 / 2) (1 / 2) (1 / 2) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have habz : ‖(1 / 4 : ℝ) * (1 / 4) * (1 / 2) / (-1 / 2)‖ < 1 := by norm_num
  have hC : ∀ k : ℕ, qPochhammer (-1 / 2 : ℝ) (1 / 2) k ≠ 0 := fun k ↦
    (TauCeti.qPochhammer_pos (a := -1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) k).ne'
  have h := heine_third_transform_of_qPochhammer_ne_zero
    (A := (1 / 4 : ℝ)) (B := 1 / 4) (C := -1 / 2) (q := 1 / 2)
    (z := 1 / 2) hq hq habz (by norm_num) (by norm_num) (by norm_num) hC
  rw [show (1 / 4 : ℝ) * (1 / 4) * (1 / 2) / (-1 / 2) = -1 / 16 by norm_num,
    show (-1 / 2 : ℝ) / (1 / 4) = -2 by norm_num] at h
  refine ⟨h, ?_⟩
  rw [phi21_eq_tsum]
  have hs := summable_heine_third_poleFree_lhs (1 / 4 : ℝ) (1 / 4) hq hq hC
  have h1 : 0 < qPochhammer (1 / 4 : ℝ) (1 / 2) 0 * qPochhammer (1 / 4 : ℝ) (1 / 2) 0 /
      (qPochhammer (1 / 2 : ℝ) (1 / 2) 0 * qPochhammer (-1 / 2 : ℝ) (1 / 2) 0) *
      (1 / 2 : ℝ) ^ 0 := by norm_num
  have hnn : ∀ n : ℕ, 0 ≤ qPochhammer (1 / 4 : ℝ) (1 / 2) n * qPochhammer (1 / 4) (1 / 2) n /
      (qPochhammer (1 / 2) (1 / 2) n * qPochhammer (-1 / 2) (1 / 2) n) * (1 / 2 : ℝ) ^ n :=
    fun n ↦ by
      have ha := TauCeti.qPochhammer_pos (a := (1 / 4 : ℝ)) (q := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) n
      have hq' := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) n
      have hc := TauCeti.qPochhammer_pos (a := (-1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) n
      positivity
  exact lt_of_lt_of_le h1 (hs.le_tsum 0 fun n _ ↦ hnn n)

end HeineThird

end QCalculus
