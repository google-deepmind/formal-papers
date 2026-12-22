module

public import PaperLib.Analysis.QCalculus.Basic

/-!
# Laguerre-Type $q$-Orthogonal Polynomials

Reusable Layer 3 development of the three classical Laguerre-type families of $q$-orthogonal
polynomials in the $q$-Askey scheme, built on `QCalculus.phi32`, `QCalculus.phi21`,
`QCalculus.phi11`, `QCalculus.qDeriv`, `QCalculus.qDerivInv`, `TauCeti.qPochhammer`,
`TauCeti.qPochhammerInf`, and `QAnalogue.qInt`:

1. **Big $q$-Laguerre** (`bigQLaguerre`, `bigQLaguerreWeight`):
   $p_n(x; a, b; q) = {}_3\phi_2(q^{-n}, 0, x; aq, bq \mid q; q)$ over a normed field `𝕜`,
   weight $w(x; a, b; q) = (x/a, x/b; q)_\infty / (x; q)_\infty$, finite-sum expansion,
   lowering/raising, weighted $D_q$, Type I integrating factor, and `IsQDiffSolutionI`.
2. **$q$-Laguerre** (`qLaguerre`, `qLaguerreWeight`):
   $L_n^{(\alpha)}(x; q) = (q; q)_n^{-1} {}_2\phi_1(q^{-n}, -x; 0 \mid q; q^{n+\alpha+1})$ on `ℝ`,
   weight $w(x; \alpha; q) = x^\alpha / (-x; q)_\infty$, finite-sum expansion, lowering/raising,
   weighted $D_q$, Type I integrating factor on $(0, \infty)$, and `IsQDiffSolutionI`.
3. **Stieltjes--Wigert** (`stieltjesWigert`):
   $S_n(x; q) = (q; q)_n^{-1} {}_1\phi_1(q^{-n}; 0 \mid q; -q^{n+1} x)$ over a normed field `𝕜`,
   finite-sum expansion, continuity, $D_{q^{-1}}$/$D_q$ lowering, difference/raising identities,
   and `IsQDiffSolutionI`.

## Main declarations

* `bigQLaguerre`, `bigQLaguerre_eq_sum_range`, `bigQLaguerre_zero`, `bigQLaguerre_one_right`,
  `bigQLaguerre_one`, `bigQLaguerre_raising_eq`, `qDerivInv_bigQLaguerre`, `qDeriv_bigQLaguerre`,
  `bigQLaguerre_qDiffEq`, `isQDiffSolutionI_bigQLaguerre`, `bigQLaguerreWeight`,
  `bigQLaguerreWeight_shift_param`, `bigQLaguerreWeight_shift_arg`,
  `qDeriv_bigQLaguerreWeight_mul`, `isQIntegratingFactorI_bigQLaguerre`.
* `qLaguerre`, `qLaguerre_eq_sum_range`, `qLaguerre_zero`, `qLaguerre_neg_one`, `qLaguerre_one`,
  `qLaguerre_raising_eq`, `qDerivInv_qLaguerre`, `qDeriv_qLaguerre`, `qLaguerre_qDiffEq`,
  `isQDiffSolutionI_qLaguerre`, `qLaguerreWeight`, `qDeriv_qLaguerreWeight_mul`,
  `isQIntegratingFactorI_qLaguerre`.
* `stieltjesWigert`, `stieltjesWigert_eq_sum_range`, `stieltjesWigert_zero`,
  `stieltjesWigert_zero_right`, `stieltjesWigert_one`, `continuous_stieltjesWigert`,
  `stieltjesWigert_raising_eq`, `qDerivInv_stieltjesWigert`, `qDeriv_stieltjesWigert`,
  `stieltjesWigert_sub_div`, `stieltjesWigert_qDiffEq`, `isQDiffSolutionI_stieltjesWigert`.

## References

* G. E. Heragy, Z. S. I. Mansour, K. M. Oraby, *Indefinite $q$-integrals from a method using
  $q$-Ricatti equations*, arXiv:2203.01739 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

/-! ### Private algebraic helpers -/

section Helpers

section NormedField
variable {𝕜 : Type*} [NormedField 𝕜]

private theorem basicHypergeom_eq_one_of_one {r s : ℕ} {a : Fin r → 𝕜} (b : Fin s → 𝕜)
    (q z : 𝕜) (i₀ : Fin r) (hi : a i₀ = 1) : basicHypergeom a b q z = 1 := by
  rw [basicHypergeom_def, tsum_eq_single 0 (fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [basicHypergeomTerm_def,
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi, TauCeti.qPochhammer_one_left]),
      zero_div, zero_mul, zero_mul])]
  exact basicHypergeomTerm_zero a b q z

private theorem basicHypergeom_zero_right {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q : 𝕜) :
    basicHypergeom a b q 0 = 1 := by
  rw [basicHypergeom_def, tsum_eq_single 0
    (fun k hk ↦ by rw [basicHypergeomTerm_def, zero_pow hk, mul_zero])]
  exact basicHypergeomTerm_zero a b q 0

end NormedField

section CommRing
variable {R : Type*} [CommRing R]

private theorem qPochhammer_self_succ (q : R) (j : ℕ) :
    TauCeti.qPochhammer q q (j + 1) = TauCeti.qPochhammer q q j * (1 - q ^ (j + 1)) := by
  rw [TauCeti.qPochhammer_succ, ← pow_succ']

private theorem sum_range_sub_shift (A B : ℕ → R) {n : ℕ} (hAn1 : A (n + 1) = 0) (c : R) :
    (∑ k ∈ Finset.range (n + 1), A k * B k) - c * (∑ k ∈ Finset.range (n + 1), A k * B (k + 1)) =
      A 0 * B 0 + ∑ j ∈ Finset.range (n + 1), (A (j + 1) - c * A j) * B (j + 1) := by
  have hpad : ∑ k ∈ Finset.range (n + 2), A k * B k = ∑ k ∈ Finset.range (n + 1), A k * B k := by
    rw [Finset.sum_range_succ, hAn1, zero_mul, add_zero]
  rw [← hpad, Finset.sum_range_succ', add_comm, Finset.mul_sum, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

end CommRing

section Domain
variable {R : Type*} [CommRing R] [IsDomain R]

private theorem one_sub_mul_pow_ne_zero_of_qPochhammer {a q : R} {n k : ℕ}
    (h : TauCeti.qPochhammer a q n ≠ 0) (hk : k < n) : 1 - a * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (TauCeti.qPochhammer_ne_zero_iff.mp h k hk))

private theorem one_sub_pow_ne_zero_of_qPochhammer {q : R} {n j : ℕ}
    (h : TauCeti.qPochhammer q q n ≠ 0) (hj : j < n) : 1 - q ^ (j + 1) ≠ 0 := by
  simpa [pow_succ'] using one_sub_mul_pow_ne_zero_of_qPochhammer h hj

private theorem one_sub_ne_zero_of_qPochhammer {a q : R} {n : ℕ}
    (h : TauCeti.qPochhammer a q (n + 1) ≠ 0) : 1 - a ≠ 0 := by
  simpa using one_sub_mul_pow_ne_zero_of_qPochhammer h (Nat.succ_pos n)

private theorem qPochhammer_ne_zero_of_le {a q : R} {n k : ℕ}
    (h : TauCeti.qPochhammer a q n ≠ 0) (hk : k ≤ n) : TauCeti.qPochhammer a q k ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦
    TauCeti.qPochhammer_ne_zero_iff.mp h j (lt_of_lt_of_le hj hk)

private theorem qPochhammer_shift_ne_zero {a q : R} {n j : ℕ}
    (h : TauCeti.qPochhammer a q n ≠ 0) (hj : j + 1 ≤ n) : TauCeti.qPochhammer (a * q) q j ≠ 0 :=
  fun h0 ↦ qPochhammer_ne_zero_of_le h hj (by rw [TauCeti.qPochhammer_succ', h0, mul_zero])

private theorem q_ne_one_of_qPochhammer_succ {q : R} {n : ℕ}
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) : q ≠ 1 :=
  (sub_ne_zero.mp (one_sub_ne_zero_of_qPochhammer hqq)).symm

end Domain

private theorem qPochhammer_inv_pow_succ_left {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (n j : ℕ) : TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (j + 1) =
      -((q ^ (n + 1))⁻¹ * (1 - q ^ (n + 1))) * TauCeti.qPochhammer ((q ^ n)⁻¹) q j := by
  rw [TauCeti.qPochhammer_succ',
    show (q ^ (n + 1))⁻¹ * q = (q ^ n)⁻¹ by rw [pow_succ]; field_simp,
    show 1 - (q ^ (n + 1))⁻¹ = -((q ^ (n + 1))⁻¹ * (1 - q ^ (n + 1))) by field_simp; ring]

private theorem one_sub_pow_mul_qPochhammer_inv {K : Type*} [Field K] {q : K} {n : ℕ}
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    (1 - q ^ (n + 1)) * (TauCeti.qPochhammer q q (n + 1))⁻¹ = (TauCeti.qPochhammer q q n)⁻¹ := by
  have hqn1 := one_sub_pow_ne_zero_of_qPochhammer hqq (Nat.lt_succ_self n)
  rw [qPochhammer_self_succ, mul_inv]; field_simp

private theorem qPochhammer_self_ne_zero_of_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _ hk; rw [← pow_succ'] at hk
  rcases lt_or_gt_of_ne hq₁ with hlt | hgt
  · exact (pow_lt_one₀ hq₀.le hlt (Nat.succ_ne_zero k)).ne hk
  · exact (one_lt_pow₀ hgt (Nat.succ_ne_zero k)).ne' hk

section NontriviallyNormed
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem qDerivInv_qPochhammer_linear {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (c : 𝕜)
    {x : 𝕜} (hx : x ≠ 0) (k : ℕ) :
    qDerivInv q (fun t ↦ TauCeti.qPochhammer (c * t) q (k + 1)) x =
      -c * QAnalogue.qInt q (k + 1) * TauCeti.qPochhammer (c * x) q k := by
  rw [qDerivInv_of_ne_zero hx, qInt_eq_one_sub_pow_div hq₁, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_succ' (c * (q⁻¹ * x)) q k,
    show c * (q⁻¹ * x) * q = c * x by field_simp]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hq₁).symm
  field_simp; rw [pow_succ']; ring

private theorem qDerivInv_sum_range_succ' (q : 𝕜) (f : ℕ → 𝕜 → 𝕜) (n : ℕ) {x : 𝕜} (hx : x ≠ 0)
    (h0 : ∃ c, f 0 = fun _ ↦ c) : qDerivInv q (fun t ↦ ∑ k ∈ Finset.range (n + 2), f k t) x =
      ∑ j ∈ Finset.range (n + 1), qDerivInv q (f (j + 1)) x := by
  obtain ⟨c, hc⟩ := h0
  rw [qDerivInv_fun_sum _ q _ hx, Finset.sum_range_succ', hc, qDerivInv_const, add_zero]

private theorem qDeriv_eq_add_qDerivInv_qDeriv {q : 𝕜} (hq₀ : q ≠ 0) (f : 𝕜 → 𝕜) {x : 𝕜}
    (hx : x ≠ 0) : qDeriv q f x =
      qDerivInv q f x + (q - 1) * x * (q⁻¹ * qDerivInv q (qDeriv q f) x) := by
  have hsub := sub_qDeriv_qDerivInv_eq q f hx hq₀
  rw [qDeriv_qDerivInv_comm q f hx hq₀] at hsub; linear_combination hsub

private theorem qDerivInv_qDeriv_const (q c x : 𝕜) : qDerivInv q (qDeriv q (fun _ ↦ c)) x = 0 := by
  rw [show qDeriv q (fun _ ↦ c) = fun _ ↦ (0 : 𝕜) from funext (qDeriv_const q c), qDerivInv_const]

end NontriviallyNormed

end Helpers

/-! ### Big $q$-Laguerre polynomials -/

section BigQLaguerreAlgebraic

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The big $q$-Laguerre polynomial
$p_n(x; a, b; q) = {}_3\phi_2(q^{-n}, 0, x; a q, b q \mid q; q)$ over a normed field `𝕜`. -/
noncomputable def bigQLaguerre (n : ℕ) (a b q x : 𝕜) : 𝕜 :=
  phi32 (q⁻¹ ^ n) 0 x (a * q) (b * q) q q

/-- Unfolding identity for `QCalculus.bigQLaguerre`. -/
theorem bigQLaguerre_def (n : ℕ) (a b q x : 𝕜) :
    bigQLaguerre n a b q x = phi32 (q⁻¹ ^ n) 0 x (a * q) (b * q) q q := rfl

/-- Degree-zero specialization $p_0(x; a, b; q) = 1$. -/
@[simp, grind =] theorem bigQLaguerre_zero (a b q x : 𝕜) : bigQLaguerre 0 a b q x = 1 := by
  rw [bigQLaguerre_def, phi32_def]; exact basicHypergeom_eq_one_of_one _ q q 0 (by simp)

/-- Evaluation at $x = 1$: $p_n(1; a, b; q) = 1$. -/
@[simp, grind =] theorem bigQLaguerre_one_right (n : ℕ) (a b q : 𝕜) :
    bigQLaguerre n a b q 1 = 1 := by
  rw [bigQLaguerre_def, phi32_def]; exact basicHypergeom_eq_one_of_one _ q q 2 rfl

/-- Terminating finite-sum formula for `QCalculus.bigQLaguerre` when $q \ne 0$. -/
theorem bigQLaguerre_eq_sum_range {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (a b x : 𝕜) :
    bigQLaguerre n a b q x =
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer x q k /
          (TauCeti.qPochhammer q q k *
            (TauCeti.qPochhammer (a * q) q k * TauCeti.qPochhammer (b * q) q k))) * q ^ k := by
  rw [bigQLaguerre_def, inv_pow, phi32_inv_pow_eq_sum_range hq]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Degree-one big $q$-Laguerre polynomial
$p_1(x; a, b; q) = 1 + \frac{x - 1}{(1 - aq)(1 - bq)}$. -/
theorem bigQLaguerre_one {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (a b x : 𝕜) :
    bigQLaguerre 1 a b q x = 1 + (x - 1) / ((1 - a * q) * (1 - b * q)) := by
  rw [bigQLaguerre_eq_sum_range hq₀, Finset.sum_range_succ, Finset.sum_range_one]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  simp only [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, pow_zero, pow_one, mul_one,
    div_one]; field_simp; ring

/-- Purely algebraic raising identity for big $q$-Laguerre polynomials:
$(aq - x)(bq - x) p_n(x; aq, bq; q) - ab q^2 (1 - x) p_n(qx; aq, bq; q) =
  (1 - aq)(1 - bq) x p_{n+1}(x; a, b; q)$. -/
theorem bigQLaguerre_raising_eq {q a b : 𝕜} (hq : q ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0)
    (haq : TauCeti.qPochhammer (a * q) q (n + 1) ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q (n + 1) ≠ 0) (x : 𝕜) :
    (a * q - x) * (b * q - x) * bigQLaguerre n (a * q) (b * q) q x -
        a * b * q ^ 2 * (1 - x) * bigQLaguerre n (a * q) (b * q) q (q * x) =
      (1 - a * q) * (1 - b * q) * x * bigQLaguerre (n + 1) a b q x := by
  let A : ℕ → 𝕜 := fun k ↦
    TauCeti.qPochhammer ((q ^ n)⁻¹) q k / (TauCeti.qPochhammer q q k *
      (TauCeti.qPochhammer (a * q * q) q k * TauCeti.qPochhammer (b * q * q) q k)) * q ^ k
  let C : ℕ → 𝕜 := fun k ↦ (1 - a * q) * (1 - b * q) *
    (TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q k / (TauCeti.qPochhammer q q k *
      (TauCeti.qPochhammer (a * q) q k * TauCeti.qPochhammer (b * q) q k)) * q ^ k)
  let M : ℕ → 𝕜 := fun k ↦ match k with | 0 => 0 | j + 1 => (q ^ j)⁻¹ * A j
  let T : ℕ → 𝕜 := fun k ↦ M k * (x * TauCeti.qPochhammer x q k)
  have hAn1 : A (n + 1) = 0 := by
    simp only [A, qPochhammer_inv_pow_eq_zero_of_lt hq (Nat.lt_succ_self n), zero_div, zero_mul]
  have hAC : ∀ k ≤ n + 1,
      M k + C k = (q ^ k)⁻¹ * (1 - a * q ^ (k + 1)) * (1 - b * q ^ (k + 1)) * A k := by
    intro k hk; cases k with
    | zero => simp [M, A, C]
    | succ j =>
      set cQ := 1 - q ^ (j + 1); set cA := 1 - a * q; set cB := 1 - b * q
      set Pq := TauCeti.qPochhammer q q j
      set Pa := TauCeti.qPochhammer (a * q * q) q j; set Pb := TauCeti.qPochhammer (b * q * q) q j
      have hqj : cQ ≠ 0 := one_sub_pow_ne_zero_of_qPochhammer hqq hk
      have ha0 : cA ≠ 0 := one_sub_ne_zero_of_qPochhammer haq
      have hb0 : cB ≠ 0 := one_sub_ne_zero_of_qPochhammer hbq
      have ha_ne : Pa ≠ 0 := qPochhammer_shift_ne_zero haq hk
      have hb_ne : Pb ≠ 0 := qPochhammer_shift_ne_zero hbq hk
      have hq_ne : Pq ≠ 0 := qPochhammer_ne_zero_of_le hqq (Nat.le_of_succ_le hk)
      have hC_eq : C (j + 1) = -((q ^ (n + 1))⁻¹ * (1 - q ^ (n + 1))) * q / cQ * A j := by
        simp only [A, C, qPochhammer_inv_pow_succ_left hq n j, qPochhammer_self_succ,
          TauCeti.qPochhammer_succ' (a * q), TauCeti.qPochhammer_succ' (b * q)]
        change cA * cB * (_ / (Pq * cQ * (cA * Pa * (cB * Pb))) * q ^ (j + 1)) =
          _ * (_ / (Pq * (Pa * Pb)) * q ^ j)
        rw [pow_succ q j]; field_simp
      by_cases hjn : j = n
      · subst hjn; rw [hAn1, mul_zero]; change (q ^ j)⁻¹ * A j + C (j + 1) = 0
        rw [hC_eq, show (1 - q ^ (j + 1)) = cQ from rfl, pow_succ q j]; field_simp; ring
      · have hj_lt : j < n := lt_of_le_of_ne (Nat.le_of_succ_le_succ hk) hjn
        set cA2 := 1 - a * q ^ (j + 2); set cB2 := 1 - b * q ^ (j + 2)
        have ha2 : cA2 ≠ 0 := by simpa [cA2, mul_assoc, ← pow_succ'] using
          one_sub_mul_pow_ne_zero_of_qPochhammer haq (Nat.succ_lt_succ hj_lt)
        have hb2 : cB2 ≠ 0 := by simpa [cB2, mul_assoc, ← pow_succ'] using
          one_sub_mul_pow_ne_zero_of_qPochhammer hbq (Nat.succ_lt_succ hj_lt)
        have hA_succ : A (j + 1) = (1 - (q ^ n)⁻¹ * q ^ j) * q / (cQ * cA2 * cB2) * A j := by
          simp only [A, TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q j, qPochhammer_self_succ,
            show TauCeti.qPochhammer (a * q * q) q (j + 1) = Pa * cA2 by
              rw [TauCeti.qPochhammer_succ]; simp only [Pa, cA2]; ring_nf,
            show TauCeti.qPochhammer (b * q * q) q (j + 1) = Pb * cB2 by
              rw [TauCeti.qPochhammer_succ]; simp only [Pb, cB2]; ring_nf]
          change _ / (Pq * cQ * (Pa * cA2 * (Pb * cB2))) * q ^ (j + 1) =
            _ * (_ / (Pq * (Pa * Pb)) * q ^ j)
          rw [pow_succ q j]; field_simp
        change (q ^ j)⁻¹ * A j + C (j + 1) = (q ^ (j + 1))⁻¹ * cA2 * cB2 * A (j + 1)
        rw [hC_eq, hA_succ, show (q ^ (j + 1))⁻¹ * cA2 * cB2 *
            ((1 - (q ^ n)⁻¹ * q ^ j) * q / (cQ * cA2 * cB2) * A j) =
            (q ^ (j + 1))⁻¹ * ((1 - (q ^ n)⁻¹ * q ^ j) * q / cQ) * A j by field_simp]
        have hcQ_eq : cQ = 1 - q ^ j * q := by simp only [cQ, pow_succ]
        rw [pow_succ q n, pow_succ q j]
        linear_combination (norm := (field_simp; ring)) (A j / (q ^ j * cQ)) * hcQ_eq
  have htele : ∑ k ∈ Finset.range (n + 2),
      (A k * ((a * q - x) * (b * q - x) * TauCeti.qPochhammer x q k -
          a * b * q ^ 2 * TauCeti.qPochhammer x q (k + 1)) -
        C k * (x * TauCeti.qPochhammer x q k)) = 0 := by
    calc _ = ∑ k ∈ Finset.range (n + 2), (T k - T (k + 1)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hcoeff := hAC k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            have h2 : (q ^ k)⁻¹ * (1 - a * q ^ (k + 1)) * (1 - b * q ^ (k + 1)) * x -
                (q ^ k)⁻¹ * x * (1 - x * q ^ k) =
                (a * q - x) * (b * q - x) - a * b * q ^ 2 * (1 - x * q ^ k) := by
              rw [pow_succ q k]; field_simp; ring
            simp only [T, M, TauCeti.qPochhammer_succ x q k]
            linear_combination (norm := ring)
              -(x * TauCeti.qPochhammer x q k) * hcoeff - A k * TauCeti.qPochhammer x q k * h2
      _ = T 0 - T (n + 2) := Finset.sum_range_sub' T (n + 2)
      _ = 0 := by simp [T, M, hAn1]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at htele
  have hLHS : (a * q - x) * (b * q - x) * bigQLaguerre n (a * q) (b * q) q x -
      a * b * q ^ 2 * (1 - x) * bigQLaguerre n (a * q) (b * q) q (q * x) =
      ∑ k ∈ Finset.range (n + 2), A k * ((a * q - x) * (b * q - x) * TauCeti.qPochhammer x q k -
        a * b * q ^ 2 * TauCeti.qPochhammer x q (k + 1)) := by
    rw [Finset.sum_range_succ, hAn1, zero_mul, add_zero,
      bigQLaguerre_eq_sum_range hq n (a * q) (b * q) x,
      bigQLaguerre_eq_sum_range hq n (a * q) (b * q) (q * x),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [A, TauCeti.qPochhammer_succ' x q k]; ring
  rw [hLHS, htele, bigQLaguerre_eq_sum_range hq (n + 1) a b x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [C]; ring

/-- The big $q$-Laguerre weight $w(x; a, b; q) = \frac{(x/a, x/b; q)_\infty}{(x; q)_\infty}$. -/
noncomputable def bigQLaguerreWeight (a b q x : 𝕜) : 𝕜 :=
  TauCeti.qPochhammerInf (x / a) q * TauCeti.qPochhammerInf (x / b) q /
    TauCeti.qPochhammerInf x q

/-- Unfolding identity for `QCalculus.bigQLaguerreWeight`. -/
theorem bigQLaguerreWeight_def (a b q x : 𝕜) :
    bigQLaguerreWeight a b q x = TauCeti.qPochhammerInf (x / a) q *
      TauCeti.qPochhammerInf (x / b) q / TauCeti.qPochhammerInf x q := rfl

/-- Evaluation at $x = 0$: $w(0; a, b; q) = 1$. -/
@[simp, grind =] theorem bigQLaguerreWeight_zero_right (a b q : 𝕜) :
    bigQLaguerreWeight a b q 0 = 1 := by simp [bigQLaguerreWeight_def]

end BigQLaguerreAlgebraic

section BigQLaguerreQDiff
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Backward $q$-derivative lowering identity for big $q$-Laguerre polynomials:
$D_{q^{-1}} p_{n+1}(x; a, b; q) = \frac{q^{-n} [n + 1]_q}{(1 - aq)(1 - bq)} p_n(x; aq, bq; q)$. -/
theorem qDerivInv_bigQLaguerre {q a b : 𝕜} (hq : q ≠ 0) {x : 𝕜} (hx : x ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0)
    (haq : TauCeti.qPochhammer (a * q) q (n + 1) ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q (n + 1) ≠ 0) :
    qDerivInv q (bigQLaguerre (n + 1) a b q) x =
      (q⁻¹ ^ n * QAnalogue.qInt q (n + 1)) / ((1 - a * q) * (1 - b * q)) *
        bigQLaguerre n (a * q) (b * q) q x := by
  have hq₁ := q_ne_one_of_qPochhammer_succ hqq
  have hfun : bigQLaguerre (n + 1) a b q = fun t ↦ ∑ k ∈ Finset.range (n + 2),
      (TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q k / (TauCeti.qPochhammer q q k *
        (TauCeti.qPochhammer (a * q) q k * TauCeti.qPochhammer (b * q) q k)) * q ^ k) *
        TauCeti.qPochhammer (1 * t) q k := by
    ext t; rw [bigQLaguerre_eq_sum_range hq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_mul]; ring
  rw [hfun, qDerivInv_sum_range_succ' q _ n hx ⟨1, by ext; simp⟩,
    bigQLaguerre_eq_sum_range hq n (a * q) (b * q) x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt := Finset.mem_range.mp hj
  set cQ := 1 - q ^ (j + 1); set cA := 1 - a * q; set cB := 1 - b * q
  set Pq := TauCeti.qPochhammer q q j
  set Pa := TauCeti.qPochhammer (a * q * q) q j; set Pb := TauCeti.qPochhammer (b * q * q) q j
  have hqj : cQ ≠ 0 := one_sub_pow_ne_zero_of_qPochhammer hqq hj_lt
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have ha0 : cA ≠ 0 := one_sub_ne_zero_of_qPochhammer haq
  have hb0 : cB ≠ 0 := one_sub_ne_zero_of_qPochhammer hbq
  have ha_ne : Pa ≠ 0 := qPochhammer_shift_ne_zero haq (Nat.succ_le_of_lt hj_lt)
  have hb_ne : Pb ≠ 0 := qPochhammer_shift_ne_zero hbq (Nat.succ_le_of_lt hj_lt)
  have hq_ne : Pq ≠ 0 := qPochhammer_ne_zero_of_le hqq (Nat.le_of_lt hj_lt)
  rw [qDerivInv_const_mul q _ _ hx, qDerivInv_qPochhammer_linear hq hq₁ 1 hx j, one_mul,
    qPochhammer_inv_pow_succ_left hq n j, qPochhammer_self_succ,
    TauCeti.qPochhammer_succ' (a * q), TauCeti.qPochhammer_succ' (b * q),
    qInt_eq_one_sub_pow_div hq₁ (j + 1), qInt_eq_one_sub_pow_div hq₁ (n + 1), inv_pow]
  change _ / (Pq * cQ * (cA * Pa * (cB * Pb))) * q ^ (j + 1) * (-1 * (cQ / (1 - q)) * _) =
    _ / (cA * cB) * (_ / (Pq * (Pa * Pb)) * q ^ j)
  rw [pow_succ q n, pow_succ q j]; field_simp

/-- Forward $q$-derivative lowering identity for big $q$-Laguerre polynomials:
$D_q p_{n+1}(x; a, b; q) = \frac{q^{-n} [n + 1]_q}{(1 - aq)(1 - bq)} p_n(qx; aq, bq; q)$. -/
theorem qDeriv_bigQLaguerre {q a b : 𝕜} (hq : q ≠ 0) {x : 𝕜} (hx : x ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0)
    (haq : TauCeti.qPochhammer (a * q) q (n + 1) ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q (n + 1) ≠ 0) :
    qDeriv q (bigQLaguerre (n + 1) a b q) x =
      (q⁻¹ ^ n * QAnalogue.qInt q (n + 1)) / ((1 - a * q) * (1 - b * q)) *
        bigQLaguerre n (a * q) (b * q) q (q * x) := by
  rw [qDeriv_eq_qDerivInv_mul q _ hx hq,
    qDerivInv_bigQLaguerre hq (mul_ne_zero hq hx) n hqq haq hbq]

/-- Second-order $q$-difference equation for big $q$-Laguerre polynomials:
$q^{-1} D_{q^{-1}} D_q p_n(x; a, b; q) +
  \frac{x - q(a + b - q a b)}{a b q^2 (1 - q)(1 - x)} D_{q^{-1}} p_n(x; a, b; q) -
  \frac{q^{-n - 1} [n]_q}{a b (1 - q)(1 - x)} p_n(x; a, b; q) = 0$. -/
theorem bigQLaguerre_qDiffEq {q a b : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    (ha : a ≠ 0) (hb : b ≠ 0) {x : 𝕜} (hx : x ≠ 0) (hx₁ : 1 - x ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q n ≠ 0)
    (haq : TauCeti.qPochhammer (a * q) q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0) :
    q⁻¹ * qDerivInv q (qDeriv q (bigQLaguerre n a b q)) x +
        ((x - q * (a + b - q * a * b)) / (a * b * q ^ 2 * (1 - q) * (1 - x))) *
          qDerivInv q (bigQLaguerre n a b q) x -
        ((q⁻¹ ^ (n + 1) * QAnalogue.qInt q n) / (a * b * (1 - q) * (1 - x))) *
          bigQLaguerre n a b q x = 0 := by
  cases n with
  | zero =>
    rw [show bigQLaguerre 0 a b q = fun _ ↦ (1 : 𝕜) from funext (bigQLaguerre_zero a b q),
      qDerivInv_qDeriv_const, qDerivInv_const]; simp
  | succ m =>
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
    have hqint : QAnalogue.qInt q (m + 1) ≠ 0 := by
      rw [qInt_eq_one_sub_pow_div hq₁]
      exact div_ne_zero (one_sub_pow_ne_zero_of_qPochhammer hqq (Nat.lt_succ_self m)) h1q
    set cA := 1 - a * q; set cB := 1 - b * q
    have ha0 : cA ≠ 0 := one_sub_ne_zero_of_qPochhammer haq
    have hb0 : cB ≠ 0 := one_sub_ne_zero_of_qPochhammer hbq
    have hraise := bigQLaguerre_raising_eq hq₀ m hqq haq hbq x
    have hpx : bigQLaguerre m (a * q) (b * q) q x = (cA * cB) /
        (q⁻¹ ^ m * QAnalogue.qInt q (m + 1)) * qDerivInv q (bigQLaguerre (m + 1) a b q) x := by
      rw [qDerivInv_bigQLaguerre hq₀ hx m hqq haq hbq]
      change _ = (cA * cB) / _ * (_ / (cA * cB) * _); field_simp
    have hpqx : bigQLaguerre m (a * q) (b * q) q (q * x) = (cA * cB) /
        (q⁻¹ ^ m * QAnalogue.qInt q (m + 1)) * qDeriv q (bigQLaguerre (m + 1) a b q) x := by
      rw [qDeriv_bigQLaguerre hq₀ hx m hqq haq hbq]
      change _ = (cA * cB) / _ * (_ / (cA * cB) * _); field_simp
    rw [hpx, hpqx, qDeriv_eq_add_qDerivInv_qDeriv hq₀ (bigQLaguerre (m + 1) a b q) hx] at hraise
    have hmul : (a * q - x) * (b * q - x) * qDerivInv q (bigQLaguerre (m + 1) a b q) x -
        a * b * q ^ 2 * (1 - x) * (qDerivInv q (bigQLaguerre (m + 1) a b q) x +
          (q - 1) * x * (q⁻¹ * qDerivInv q (qDeriv q (bigQLaguerre (m + 1) a b q)) x)) =
        q⁻¹ ^ m * QAnalogue.qInt q (m + 1) * x * bigQLaguerre (m + 1) a b q x := by
      apply mul_left_cancel₀ (mul_ne_zero ha0 hb0)
      apply mul_left_cancel₀ (inv_ne_zero (mul_ne_zero (pow_ne_zero m (inv_ne_zero hq₀)) hqint))
      linear_combination (norm := (field_simp; ring)) hraise
    rw [show q⁻¹ ^ (m + 1 + 1) = q⁻¹ ^ m * (q ^ 2)⁻¹ by rw [pow_succ, pow_succ, inv_pow]; ring]
    linear_combination (norm := (field_simp; ring))
      (1 / (a * b * q ^ 2 * (1 - q) * (1 - x) * x)) * hmul

/-- Type I $q$-difference equation witness `IsQDiffSolutionI` for big $q$-Laguerre polynomials on
any domain `I` avoiding `0` and `1`. -/
theorem isQDiffSolutionI_bigQLaguerre {q a b : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0)
    (haq : TauCeti.qPochhammer (a * q) q n ≠ 0) (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    {I : Set 𝕜} (hI0 : ∀ x ∈ I, x ≠ 0) (hI1 : ∀ x ∈ I, 1 - x ≠ 0) :
    IsQDiffSolutionI q
      (fun x ↦ (x - q * (a + b - q * a * b)) / (a * b * q ^ 2 * (1 - q) * (1 - x)))
      (fun x ↦ -((q⁻¹ ^ (n + 1) * QAnalogue.qInt q n) / (a * b * (1 - q) * (1 - x))))
      (bigQLaguerre n a b q) I := fun x hx ↦ by
  linear_combination bigQLaguerre_qDiffEq hq₀ hq₁ ha hb (hI0 x hx) (hI1 x hx) n hqq haq hbq

end BigQLaguerreQDiff

section BigQLaguerreWeight
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Parameter-shift identity $w(x; aq, bq; q) = (1 - \frac{x}{aq})(1 - \frac{x}{bq})
w(x; a, b; q)$ for the big $q$-Laguerre weight. -/
theorem bigQLaguerreWeight_shift_param {q a b : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (x : 𝕜) :
    bigQLaguerreWeight (a * q) (b * q) q x =
      (1 - x / (a * q)) * (1 - x / (b * q)) * bigQLaguerreWeight a b q x := by
  rw [bigQLaguerreWeight_def, bigQLaguerreWeight_def,
    TauCeti.qPochhammerInf_eq_mul_shift hq (x / (a * q)),
    TauCeti.qPochhammerInf_eq_mul_shift hq (x / (b * q)),
    show x / (a * q) * q = x / a by field_simp, show x / (b * q) * q = x / b by field_simp]; ring

/-- Argument-shift identity $w(qx; aq, bq; q) = (1 - x) w(x; a, b; q)$ when
$(x; q)_\infty \ne 0$. -/
theorem bigQLaguerreWeight_shift_arg {q a b : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) {x : 𝕜} (hpoch : TauCeti.qPochhammerInf x q ≠ 0) :
    bigQLaguerreWeight (a * q) (b * q) q (q * x) = (1 - x) * bigQLaguerreWeight a b q x := by
  have hsh := TauCeti.qPochhammerInf_eq_mul_shift hq x; rw [mul_comm x q] at hsh
  have hx1 : 1 - x ≠ 0 := fun h ↦ hpoch (by rw [hsh, h, zero_mul])
  rw [bigQLaguerreWeight_def, bigQLaguerreWeight_def, show q * x / (a * q) = x / a by field_simp,
    show q * x / (b * q) = x / b by field_simp, hsh]; field_simp

/-- Weighted $D_q$-derivative identity for big $q$-Laguerre polynomials:
$D_q\big(w(\cdot; aq, bq; q) p_n(\cdot; aq, bq; q)\big)(x) =
  \frac{(1 - aq)(1 - bq)}{a b q^2 (1 - q)} w(x; a, b; q) p_{n+1}(x; a, b; q)$. -/
theorem qDeriv_bigQLaguerreWeight_mul {q a b : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) {x : 𝕜} (hx : x ≠ 0) (hpoch : TauCeti.qPochhammerInf x q ≠ 0)
    (n : ℕ) (haq : TauCeti.qPochhammer (a * q) q (n + 1) ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q (n + 1) ≠ 0) :
    qDeriv q (fun t ↦ bigQLaguerreWeight (a * q) (b * q) q t *
        bigQLaguerre n (a * q) (b * q) q t) x =
      ((1 - a * q) * (1 - b * q) / (a * b * q ^ 2 * (1 - q))) *
        bigQLaguerreWeight a b q x * bigQLaguerre (n + 1) a b q x := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [qDeriv_of_ne_zero hx, bigQLaguerreWeight_shift_param hq hq₀ ha hb x,
    bigQLaguerreWeight_shift_arg hq hq₀ ha hb hpoch]
  have hraise := bigQLaguerre_raising_eq hq₀ n
    (qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)) haq hbq x
  set W := bigQLaguerreWeight a b q x
  linear_combination (norm := (field_simp; ring)) (W / (a * b * q ^ 2 * (1 - q) * x)) * hraise

/-- Type I $q$-integrating factor witness for the big $q$-Laguerre equation:
$f(x) = (1 - x) w(x; a, b; q)$ satisfies `IsQIntegratingFactorI`. -/
theorem isQIntegratingFactorI_bigQLaguerre {q a b : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) {I : Set 𝕜} (hI0 : ∀ x ∈ I, x ≠ 0) (hI1 : ∀ x ∈ I, 1 - x ≠ 0)
    (hpoch : ∀ x ∈ I, TauCeti.qPochhammerInf (x / q) q ≠ 0) :
    IsQIntegratingFactorI q
      (fun x ↦ (x - q * (a + b - q * a * b)) / (a * b * q ^ 2 * (1 - q) * (1 - x)))
      (fun x ↦ (1 - x) * bigQLaguerreWeight a b q x) I := by
  have hq₁ : q ≠ 1 := fun h ↦ (by simp [h] at hq); have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hq₁).symm
  intro x hx; have hx0 := hI0 x hx; have hx1 := hI1 x hx
  have hstep_x : TauCeti.qPochhammerInf (x / q) q = (1 - x / q) * TauCeti.qPochhammerInf x q := by
    simpa [div_mul_cancel₀ x hq₀] using TauCeti.qPochhammerInf_eq_mul_shift hq (x / q)
  have h1xq : 1 - x / q ≠ 0 := fun h ↦ hpoch x hx (by rw [hstep_x, h, zero_mul])
  have hstep_c : ∀ c : 𝕜, c ≠ 0 → TauCeti.qPochhammerInf (x / q / c) q =
      (1 - x / (c * q)) * TauCeti.qPochhammerInf (x / c) q := fun c hc ↦ by
    rw [div_div, mul_comm q c]; simpa [show x / (c * q) * q = x / c by field_simp] using
      TauCeti.qPochhammerInf_eq_mul_shift hq (x / (c * q))
  have hfxq : (1 - q⁻¹ * x) * bigQLaguerreWeight a b q (q⁻¹ * x) =
      (1 - x / (a * q)) * (1 - x / (b * q)) * bigQLaguerreWeight a b q x := by
    rw [inv_mul_eq_div, bigQLaguerreWeight_def, bigQLaguerreWeight_def,
      hstep_c a ha, hstep_c b hb, hstep_x, ← mul_div_assoc, mul_div_mul_left _ _ h1xq]; ring
  rw [qDerivInv_of_ne_zero hx0, hfxq]; field_simp; ring

end BigQLaguerreWeight

/-! ### $q$-Laguerre polynomials -/

/-- The $q$-Laguerre polynomial
$L_n^{(\alpha)}(x; q) = \frac{1}{(q; q)_n} {}_2\phi_1(q^{-n}, -x; 0 \mid q; q^{n + \alpha + 1})$
on `ℝ`. -/
noncomputable def qLaguerre (n : ℕ) (α q x : ℝ) : ℝ :=
  (TauCeti.qPochhammer q q n)⁻¹ * phi21 (q⁻¹ ^ n) (-x) 0 q (q ^ ((n : ℝ) + α + 1))

/-- Unfolding identity for `QCalculus.qLaguerre`. -/
theorem qLaguerre_def (n : ℕ) (α q x : ℝ) : qLaguerre n α q x =
    (TauCeti.qPochhammer q q n)⁻¹ * phi21 (q⁻¹ ^ n) (-x) 0 q (q ^ ((n : ℝ) + α + 1)) := rfl

/-- Degree-zero specialization $L_0^{(\alpha)}(x; q) = 1$. -/
@[simp, grind =] theorem qLaguerre_zero (α q x : ℝ) : qLaguerre 0 α q x = 1 := by
  rw [qLaguerre_def, phi21_def, TauCeti.qPochhammer_zero, inv_one, one_mul]
  exact basicHypergeom_eq_one_of_one _ q _ 0 (by simp)

/-- Evaluation at $x = -1$: $L_n^{(\alpha)}(-1; q) = (q; q)_n^{-1}$. -/
@[simp, grind =] theorem qLaguerre_neg_one (n : ℕ) (α q : ℝ) :
    qLaguerre n α q (-1) = (TauCeti.qPochhammer q q n)⁻¹ := by
  rw [qLaguerre_def, phi21_def, basicHypergeom_eq_one_of_one _ q _ 1 (by simp), mul_one]

/-- Terminating finite-sum formula for `QCalculus.qLaguerre` when $q \ne 0$. -/
theorem qLaguerre_eq_sum_range {q : ℝ} (hq : q ≠ 0) (n : ℕ) (α x : ℝ) :
    qLaguerre n α q x = (TauCeti.qPochhammer q q n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (-x) q k /
        TauCeti.qPochhammer q q k) * (q ^ ((n : ℝ) + α + 1)) ^ k := by
  rw [qLaguerre_def, inv_pow, phi21_inv_pow_eq_sum_range hq]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Degree-one $q$-Laguerre polynomial
$L_1^{(\alpha)}(x; q) = \frac{1 - q^{\alpha + 1}(1 + x)}{1 - q}$. -/
theorem qLaguerre_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (α x : ℝ) :
    qLaguerre 1 α q x = (1 - q ^ (α + 1) * (1 + x)) / (1 - q) := by
  rw [qLaguerre_eq_sum_range hq₀.ne', Finset.sum_range_succ, Finset.sum_range_one]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have hrpow : q ^ ((1 : ℕ) + α + 1) = q * q ^ (α + 1) := by
    rw [Nat.cast_one, show (1 : ℝ) + α + 1 = 1 + (α + 1) by ring, Real.rpow_add hq₀,
      Real.rpow_one]
  simp only [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, pow_zero, pow_one, mul_one,
    div_one, hrpow]; field_simp; ring

private theorem qLaguerre_rpow_split {q : ℝ} (hq₀ : 0 < q) (n : ℕ) (α : ℝ) :
    q ^ ((n : ℝ) + (α + 1) + 1) = q ^ (n + 1) * q ^ (α + 1) := by
  rw [show (n : ℝ) + (α + 1) + 1 = ((n + 1 : ℕ) : ℝ) + (α + 1) by push_cast; ring,
    Real.rpow_add hq₀, Real.rpow_natCast]

/-- Purely algebraic raising identity for $q$-Laguerre polynomials:
$L_n^{(\alpha + 1)}(x; q) - q^{\alpha + 1}(1 + x) L_n^{(\alpha + 1)}(qx; q) =
  (1 - q^{n + 1}) L_{n+1}^{(\alpha)}(x; q)$. -/
theorem qLaguerre_raising_eq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (n : ℕ) (α x : ℝ) :
    qLaguerre n (α + 1) q x - q ^ (α + 1) * (1 + x) * qLaguerre n (α + 1) q (q * x) =
      (1 - q ^ (n + 1)) * qLaguerre (n + 1) α q x := by
  have hq : q ≠ 0 := hq₀.ne'; have hqq := qPochhammer_self_ne_zero_of_pos hq₀ hq₁ (n + 1)
  have hexp : (((n + 1 : ℕ) : ℝ) + α + 1) = (n : ℝ) + (α + 1) + 1 := by push_cast; ring
  let A : ℕ → ℝ := fun k ↦ TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k *
    (q ^ ((n : ℝ) + (α + 1) + 1)) ^ k
  have hAn1 : A (n + 1) = 0 := by
    simp only [A, qPochhammer_inv_pow_eq_zero_of_lt hq (Nat.lt_succ_self n), zero_div, zero_mul]
  rw [qLaguerre_eq_sum_range hq n (α + 1) x, qLaguerre_eq_sum_range hq n (α + 1) (q * x),
    qLaguerre_eq_sum_range hq (n + 1) α x, hexp, ← mul_assoc (1 - q ^ (n + 1)),
    one_sub_pow_mul_qPochhammer_inv hqq, mul_left_comm (q ^ (α + 1) * (1 + x)),
    mul_assoc (q ^ (α + 1)), ← mul_sub]
  congr 1
  trans ((∑ k ∈ Finset.range (n + 1), A k * TauCeti.qPochhammer (-x) q k) -
      q ^ (α + 1) * ∑ k ∈ Finset.range (n + 1), A k * TauCeti.qPochhammer (-x) q (k + 1))
  · congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by simp only [A]; ring
    · rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [A, TauCeti.qPochhammer_succ' (-x) q k, show -x * q = -(q * x) by ring]; ring
  rw [sum_range_sub_shift A (fun k ↦ TauCeti.qPochhammer (-x) q k) hAn1 (q ^ (α + 1)),
    Finset.sum_range_succ' _ (n + 1), add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (by simp [A])
  have hqj_ne := qPochhammer_self_ne_zero_of_pos hq₀ hq₁ j; simp only [A]
  rw [qPochhammer_inv_pow_succ_left hq n j, TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q j,
    qPochhammer_self_succ, pow_succ (q ^ ((n : ℝ) + (α + 1) + 1)) j]
  set cQ := 1 - q ^ (j + 1); set P := TauCeti.qPochhammer ((q ^ n)⁻¹) q j
  set Pq := TauCeti.qPochhammer q q j; set Px := TauCeti.qPochhammer (-x) q (j + 1)
  set Z := (q ^ ((n : ℝ) + (α + 1) + 1)) ^ j
  have hqj : cQ ≠ 0 := one_sub_pow_ne_zero_of_qPochhammer hqq (Finset.mem_range.mp hj)
  have hcQ_eq : cQ = 1 - q ^ j * q := by simp only [cQ, pow_succ]
  rw [qLaguerre_rpow_split hq₀ n α, pow_succ q n]
  linear_combination (norm := (field_simp; ring)) -(q ^ (α + 1) * P * Px * Z / (Pq * cQ)) * hcQ_eq

/-- Backward $q$-derivative lowering identity for $q$-Laguerre polynomials:
$D_{q^{-1}} L_{n+1}^{(\alpha)}(x; q) = -\frac{q^{\alpha + 1}}{1 - q} L_n^{(\alpha + 1)}(x; q)$. -/
theorem qDerivInv_qLaguerre {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {x : ℝ} (hx : x ≠ 0)
    (n : ℕ) (α : ℝ) :
    qDerivInv q (qLaguerre (n + 1) α q) x =
      -(q ^ (α + 1) / (1 - q)) * qLaguerre n (α + 1) q x := by
  have hq : q ≠ 0 := hq₀.ne'; have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have hqq := qPochhammer_self_ne_zero_of_pos hq₀ hq₁ (n + 1)
  have hqn1 := one_sub_pow_ne_zero_of_qPochhammer hqq (Nat.lt_succ_self n)
  have hqpn := qPochhammer_self_ne_zero_of_pos hq₀ hq₁ n
  have hexp : (((n + 1 : ℕ) : ℝ) + α + 1) = (n : ℝ) + (α + 1) + 1 := by push_cast; ring
  have hfun : qLaguerre (n + 1) α q = fun t ↦ (TauCeti.qPochhammer q q (n + 1))⁻¹ *
      ∑ k ∈ Finset.range (n + 2), (TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q k /
        TauCeti.qPochhammer q q k * (q ^ ((n : ℝ) + (α + 1) + 1)) ^ k) *
        TauCeti.qPochhammer ((-1 : ℝ) * t) q k := by
    ext t; rw [qLaguerre_eq_sum_range hq, hexp]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_one_mul]; ring
  rw [hfun, qDerivInv_const_mul q _ _ hx, qDerivInv_sum_range_succ' q _ n hx ⟨1, by ext; simp⟩,
    qLaguerre_eq_sum_range hq n (α + 1) x, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hqj_ne := qPochhammer_self_ne_zero_of_pos hq₀ hq₁ j
  rw [qDerivInv_const_mul q _ _ hx, qDerivInv_qPochhammer_linear hq hq₁ (-1) hx j, neg_one_mul,
    qPochhammer_inv_pow_succ_left hq n j, qPochhammer_self_succ q j, qPochhammer_self_succ q n,
    qInt_eq_one_sub_pow_div hq₁ (j + 1), pow_succ (q ^ ((n : ℝ) + (α + 1) + 1)) j,
    qLaguerre_rpow_split hq₀ n α]
  have hqj := one_sub_pow_ne_zero_of_qPochhammer hqq (Finset.mem_range.mp hj)
  field_simp

/-- Forward $q$-derivative lowering identity for $q$-Laguerre polynomials:
$D_q L_{n+1}^{(\alpha)}(x; q) = -\frac{q^{\alpha + 1}}{1 - q} L_n^{(\alpha + 1)}(qx; q)$. -/
theorem qDeriv_qLaguerre {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {x : ℝ} (hx : x ≠ 0)
    (n : ℕ) (α : ℝ) :
    qDeriv q (qLaguerre (n + 1) α q) x =
      -(q ^ (α + 1) / (1 - q)) * qLaguerre n (α + 1) q (q * x) := by
  rw [qDeriv_eq_qDerivInv_mul q _ hx hq₀.ne',
    qDerivInv_qLaguerre hq₀ hq₁ (mul_ne_zero hq₀.ne' hx) n α]

/-- Second-order $q$-difference equation for $q$-Laguerre polynomials:
$q^{-1} D_{q^{-1}} D_q L_n^{(\alpha)}(x; q) +
  \frac{1 - q^{\alpha + 1}(1 + x)}{q^{\alpha + 1} x (1 + x)(1 - q)} D_{q^{-1}} L_n^{(\alpha)}(x; q)
  + \frac{[n]_q}{x (1 - q)(1 + x)} L_n^{(\alpha)}(x; q) = 0$. -/
theorem qLaguerre_qDiffEq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {x : ℝ} (hx : x ≠ 0)
    (hx₁ : 1 + x ≠ 0) (n : ℕ) (α : ℝ) :
    q⁻¹ * qDerivInv q (qDeriv q (qLaguerre n α q)) x +
        ((1 - q ^ (α + 1) * (1 + x)) / (q ^ (α + 1) * x * (1 + x) * (1 - q))) *
          qDerivInv q (qLaguerre n α q) x +
        (QAnalogue.qInt q n / (x * (1 - q) * (1 + x))) * qLaguerre n α q x = 0 := by
  cases n with
  | zero =>
    rw [show qLaguerre 0 α q = fun _ ↦ (1 : ℝ) from funext (qLaguerre_zero α q),
      qDerivInv_qDeriv_const, qDerivInv_const]; simp
  | succ m =>
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
    have hqa : q ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hq₀ (α + 1)).ne'
    have hraise := qLaguerre_raising_eq hq₀ hq₁ m α x
    have hlx : qLaguerre m (α + 1) q x =
        -((1 - q) / q ^ (α + 1)) * qDerivInv q (qLaguerre (m + 1) α q) x := by
      rw [qDerivInv_qLaguerre hq₀ hq₁ hx m α]; field_simp
    have hlqx : qLaguerre m (α + 1) q (q * x) =
        -((1 - q) / q ^ (α + 1)) * qDeriv q (qLaguerre (m + 1) α q) x := by
      rw [qDeriv_qLaguerre hq₀ hq₁ hx m α]; field_simp
    rw [hlx, hlqx, qDeriv_eq_add_qDerivInv_qDeriv hq₀.ne' (qLaguerre (m + 1) α q) hx] at hraise
    rw [qInt_eq_one_sub_pow_div hq₁ (m + 1)]
    linear_combination (norm := (field_simp; ring)) -(1 / ((1 - q) ^ 2 * x * (1 + x))) * hraise

/-- Type I $q$-difference equation witness `IsQDiffSolutionI` for $q$-Laguerre polynomials on any
domain `I` avoiding `0` and `-1`. -/
theorem isQDiffSolutionI_qLaguerre {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (n : ℕ) (α : ℝ)
    {I : Set ℝ} (hI0 : ∀ x ∈ I, x ≠ 0) (hI1 : ∀ x ∈ I, 1 + x ≠ 0) :
    IsQDiffSolutionI q
      (fun x ↦ (1 - q ^ (α + 1) * (1 + x)) / (q ^ (α + 1) * x * (1 + x) * (1 - q)))
      (fun x ↦ QAnalogue.qInt q n / (x * (1 - q) * (1 + x))) (qLaguerre n α q) I :=
  fun x hx ↦ qLaguerre_qDiffEq hq₀ hq₁ (hI0 x hx) (hI1 x hx) n α

/-- The $q$-Laguerre weight $w(x; \alpha; q) = \frac{x^\alpha}{(-x; q)_\infty}$ on `ℝ`. -/
noncomputable def qLaguerreWeight (α q x : ℝ) : ℝ := x ^ α / TauCeti.qPochhammerInf (-x) q

/-- Unfolding identity for `QCalculus.qLaguerreWeight`. -/
theorem qLaguerreWeight_def (α q x : ℝ) :
    qLaguerreWeight α q x = x ^ α / TauCeti.qPochhammerInf (-x) q := rfl

private theorem qPochhammerInf_neg_ne_zero {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    TauCeti.qPochhammerInf (-x) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero (by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁)
    fun k hk ↦ by linarith [mul_pos hx (pow_pos hq₀ k)]

/-- Weighted $D_q$-derivative identity for $q$-Laguerre polynomials:
$D_q\big(w(\cdot; \alpha + 1; q) L_n^{(\alpha + 1)}(\cdot; q)\big)(x) =
  [n + 1]_q w(x; \alpha; q) L_{n+1}^{(\alpha)}(x; q)$ for $0 < q < 1$ and $0 < x$. -/
theorem qDeriv_qLaguerreWeight_mul {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {x : ℝ} (hx : 0 < x)
    (n : ℕ) (α : ℝ) :
    qDeriv q (fun t ↦ qLaguerreWeight (α + 1) q t * qLaguerre n (α + 1) q t) x =
      QAnalogue.qInt q (n + 1) * qLaguerreWeight α q x * qLaguerre (n + 1) α q x := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne'; have h1x : 1 + x ≠ 0 := by linarith
  have hpoch := qPochhammerInf_neg_ne_zero hq₀ hq₁ hx
  have hsh : TauCeti.qPochhammerInf (-x) q = (1 + x) * TauCeti.qPochhammerInf (-(q * x)) q := by
    simpa [sub_neg_eq_add, show -x * q = -(q * x) by ring] using
      TauCeti.qPochhammerInf_eq_mul_shift hq (-x)
  have hw1 : qLaguerreWeight (α + 1) q x = x * qLaguerreWeight α q x := by
    rw [qLaguerreWeight_def, qLaguerreWeight_def, Real.rpow_add hx, Real.rpow_one]; ring
  have hw2 : qLaguerreWeight (α + 1) q (q * x) =
      q ^ (α + 1) * x * (1 + x) * qLaguerreWeight α q x := by
    rw [qLaguerreWeight_def, qLaguerreWeight_def, Real.mul_rpow hq₀.le hx.le,
      Real.rpow_add hx, Real.rpow_one, hsh]; field_simp
  rw [qDeriv_of_ne_zero hx.ne', hw1, hw2, qInt_eq_one_sub_pow_div hq₁.ne (n + 1)]
  have hraise := qLaguerre_raising_eq hq₀ hq₁.ne n α x; set W := qLaguerreWeight α q x
  linear_combination (norm := (field_simp [hx.ne', h1q]; ring)) (W / (1 - q)) * hraise

/-- Type I $q$-integrating factor witness for the $q$-Laguerre equation on $(0, \infty)$:
$f(x) = x(1 + x) w(x; \alpha; q)$ satisfies `IsQIntegratingFactorI`. -/
theorem isQIntegratingFactorI_qLaguerre {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (α : ℝ) :
    IsQIntegratingFactorI q
      (fun x ↦ (1 - q ^ (α + 1) * (1 + x)) / (q ^ (α + 1) * x * (1 + x) * (1 - q)))
      (fun x ↦ x * (1 + x) * qLaguerreWeight α q x) (Set.Ioi 0) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne'
  have hqa : q ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hq₀ (α + 1)).ne'
  have hqa' : q ^ α ≠ 0 := (Real.rpow_pos_of_pos hq₀ α).ne'
  have h1qi : 1 - q⁻¹ = -(1 - q) / q := by field_simp [hq₀.ne']; ring
  intro x hx; have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  have hx0 : x ≠ 0 := hx_pos.ne'; have hx1 : 1 + x ≠ 0 := by linarith
  have h1xq : 1 + x / q ≠ 0 := by linarith [div_pos hx_pos hq₀]
  have hpoch := qPochhammerInf_neg_ne_zero hq₀ hq₁ hx_pos
  have hstep : TauCeti.qPochhammerInf (-(x / q)) q =
      (1 + x / q) * TauCeti.qPochhammerInf (-x) q := by
    simpa [sub_neg_eq_add, show -(x / q) * q = -x by field_simp [hq₀.ne']] using
      TauCeti.qPochhammerInf_eq_mul_shift hq (-(x / q))
  have hfxq : (q⁻¹ * x) * (1 + q⁻¹ * x) * qLaguerreWeight α q (q⁻¹ * x) =
      (q ^ (α + 1))⁻¹ * x * qLaguerreWeight α q x := by
    rw [inv_mul_eq_div, qLaguerreWeight_def, qLaguerreWeight_def, hstep,
      Real.div_rpow hx_pos.le hq₀.le, Real.rpow_add hq₀, Real.rpow_one]
    field_simp [hq₀.ne', hqa', h1xq, hpoch]
  rw [qDerivInv_of_ne_zero hx0, hfxq, h1qi]; field_simp [hq₀.ne', h1q, hx0, hx1, hqa]; ring

/-! ### Stieltjes--Wigert polynomials -/

section StieltjesWigertAlgebraic
variable {𝕜 : Type*} [NormedField 𝕜]

/-- The Stieltjes--Wigert polynomial
$S_n(x; q) = \frac{1}{(q; q)_n} {}_1\phi_1(q^{-n}; 0 \mid q; -q^{n + 1} x)$ over `𝕜`. -/
noncomputable def stieltjesWigert (n : ℕ) (q x : 𝕜) : 𝕜 :=
  (TauCeti.qPochhammer q q n)⁻¹ * phi11 (q⁻¹ ^ n) 0 q (-(q ^ (n + 1) * x))

/-- Unfolding identity for `QCalculus.stieltjesWigert`. -/
theorem stieltjesWigert_def (n : ℕ) (q x : 𝕜) : stieltjesWigert n q x =
    (TauCeti.qPochhammer q q n)⁻¹ * phi11 (q⁻¹ ^ n) 0 q (-(q ^ (n + 1) * x)) := rfl

/-- Degree-zero specialization $S_0(x; q) = 1$. -/
@[simp, grind =] theorem stieltjesWigert_zero (q x : 𝕜) : stieltjesWigert 0 q x = 1 := by
  rw [stieltjesWigert_def, phi11_def, TauCeti.qPochhammer_zero, inv_one, one_mul]
  exact basicHypergeom_eq_one_of_one _ q _ 0 (by simp)

/-- Evaluation at $x = 0$: $S_n(0; q) = (q; q)_n^{-1}$. -/
@[simp, grind =] theorem stieltjesWigert_zero_right (n : ℕ) (q : 𝕜) :
    stieltjesWigert n q 0 = (TauCeti.qPochhammer q q n)⁻¹ := by
  rw [stieltjesWigert_def, phi11_def, mul_zero, neg_zero, basicHypergeom_zero_right, mul_one]

/-- Terminating finite-sum formula for `QCalculus.stieltjesWigert` when $q \ne 0$. -/
theorem stieltjesWigert_eq_sum_range {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (x : 𝕜) :
    stieltjesWigert n q x = (TauCeti.qPochhammer q q n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k) *
        q ^ k.choose 2 * (q ^ (n + 1) * x) ^ k := by
  rw [stieltjesWigert_def, inv_pow, phi11_inv_pow_eq_sum_range hq]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsign : ((-1 : 𝕜) ^ k * q ^ k.choose 2) * (-(q ^ (n + 1) * x)) ^ k =
      q ^ k.choose 2 * (q ^ (n + 1) * x) ^ k := by
    rw [mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, mul_comm]
  rw [TauCeti.qPochhammer_zero_left, mul_one, mul_assoc, hsign, ← mul_assoc]

/-- Degree-one Stieltjes--Wigert polynomial $S_1(x; q) = \frac{1 - q x}{1 - q}$. -/
theorem stieltjesWigert_one {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (x : 𝕜) :
    stieltjesWigert 1 q x = (1 - q * x) / (1 - q) := by
  rw [stieltjesWigert_eq_sum_range hq₀, Finset.sum_range_succ, Finset.sum_range_one]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have hc0 : Nat.choose 0 2 = 0 := rfl; have hc1 : Nat.choose 1 2 = 0 := rfl
  simp only [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, hc0, hc1, pow_zero, pow_one,
    mul_one, div_one]; field_simp; ring

/-- Continuity of the Stieltjes--Wigert polynomial $x \mapsto S_n(x; q)$ when $q \ne 0$. -/
theorem continuous_stieltjesWigert {q : 𝕜} (hq : q ≠ 0) (n : ℕ) :
    Continuous (stieltjesWigert n q) := by
  rw [show stieltjesWigert n q = fun x ↦ (TauCeti.qPochhammer q q n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
        TauCeti.qPochhammer q q k) * q ^ k.choose 2 * (q ^ (n + 1) * x) ^ k from
      funext (stieltjesWigert_eq_sum_range hq n)]; fun_prop

/-- Purely algebraic raising identity for Stieltjes--Wigert polynomials:
$S_n(qx; q) - q x S_n(q^2 x; q) = (1 - q^{n + 1}) S_{n+1}(x; q)$. -/
theorem stieltjesWigert_raising_eq {q : 𝕜} (hq : q ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) (x : 𝕜) :
    stieltjesWigert n q (q * x) - q * x * stieltjesWigert n q (q ^ 2 * x) =
      (1 - q ^ (n + 1)) * stieltjesWigert (n + 1) q x := by
  let A : ℕ → 𝕜 := fun k ↦ (TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k) *
    q ^ k.choose 2 * (q ^ (n + 2)) ^ k
  have hAn1 : A (n + 1) = 0 := by
    simp only [A, qPochhammer_inv_pow_eq_zero_of_lt hq (Nat.lt_succ_self n), zero_div, zero_mul]
  rw [stieltjesWigert_eq_sum_range hq n (q * x), stieltjesWigert_eq_sum_range hq n (q ^ 2 * x),
    stieltjesWigert_eq_sum_range hq (n + 1) x, ← mul_assoc (1 - q ^ (n + 1)),
    one_sub_pow_mul_qPochhammer_inv hqq, mul_left_comm (q * x), ← mul_sub]
  congr 1
  trans ((∑ k ∈ Finset.range (n + 1), A k * x ^ k) -
      ∑ k ∈ Finset.range (n + 1), A k * (q * x) ^ (k + 1))
  · congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [A]; rw [← mul_assoc (q ^ (n + 1)), ← pow_succ, mul_pow]; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [A]
      rw [show q ^ (n + 1) * (q ^ 2 * x) = q ^ (n + 2) * (q * x) by rw [pow_succ, sq]; ring,
        mul_pow, pow_succ (q * x) k]; ring
  have hpad : ∑ k ∈ Finset.range (n + 2), A k * x ^ k = ∑ k ∈ Finset.range (n + 1), A k * x ^ k :=
    by rw [Finset.sum_range_succ, hAn1, zero_mul, add_zero]
  rw [← hpad, Finset.sum_range_succ', add_comm, add_sub_assoc, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ' _ (n + 1), add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (by simp [A])
  have hj_lt := Finset.mem_range.mp hj
  have hqj_ne := qPochhammer_ne_zero_of_le hqq (Nat.le_of_lt hj_lt)
  simp only [A]
  rw [qPochhammer_inv_pow_succ_left hq n j, TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q j,
    qPochhammer_self_succ, Nat.choose_succ_succ, Nat.choose_one_right,
    pow_add q j (j.choose 2), mul_pow q x (j + 1), mul_pow (q ^ (n + 2)) x (j + 1),
    pow_succ (q ^ (n + 2)) j]
  set cQ := 1 - q ^ (j + 1); set P := TauCeti.qPochhammer ((q ^ n)⁻¹) q j
  set Pq := TauCeti.qPochhammer q q j; set Z := (q ^ (n + 2)) ^ j
  have hqj : cQ ≠ 0 := one_sub_pow_ne_zero_of_qPochhammer hqq hj_lt
  have hcQ_eq : cQ = 1 - q ^ j * q := by simp only [cQ, pow_succ]
  rw [pow_succ q (n + 1), pow_succ q n, pow_succ q j]
  linear_combination (norm := (field_simp; ring))
    -(P * q ^ j.choose 2 * Z * q ^ j * q * x ^ (j + 1) / (Pq * cQ)) * hcQ_eq

end StieltjesWigertAlgebraic

section StieltjesWigertQDiff
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Backward $q$-derivative lowering identity for Stieltjes--Wigert polynomials:
$D_{q^{-1}} S_{n+1}(x; q) = \frac{-q}{1 - q} S_n(qx; q)$. -/
theorem qDerivInv_stieltjesWigert {q : 𝕜} (hq : q ≠ 0) {x : 𝕜} (hx : x ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    qDerivInv q (stieltjesWigert (n + 1) q) x = (-q / (1 - q)) * stieltjesWigert n q (q * x) := by
  have hq₁ := q_ne_one_of_qPochhammer_succ hqq; have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have hqn1 := one_sub_pow_ne_zero_of_qPochhammer hqq (Nat.lt_succ_self n)
  have hqpn := qPochhammer_ne_zero_of_le hqq (Nat.le_succ n)
  have hfun : stieltjesWigert (n + 1) q = fun t ↦ (TauCeti.qPochhammer q q (n + 1))⁻¹ *
      ∑ k ∈ Finset.range (n + 2), ((TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q k /
        TauCeti.qPochhammer q q k) * q ^ k.choose 2 * (q ^ (n + 2)) ^ k) * t ^ k := by
    ext t; rw [stieltjesWigert_eq_sum_range hq]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
  rw [hfun, qDerivInv_const_mul q _ _ hx, qDerivInv_sum_range_succ' q _ n hx ⟨1, by ext; simp⟩,
    stieltjesWigert_eq_sum_range hq n (q * x), ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt := Finset.mem_range.mp hj
  have hqj_ne := qPochhammer_ne_zero_of_le hqq (Nat.le_of_lt hj_lt)
  have hqIntInv : QAnalogue.qInt q⁻¹ (j + 1) = (q ^ j)⁻¹ * ((1 - q ^ (j + 1)) / (1 - q)) := by
    rw [qInt_eq_one_sub_pow_div (inv_ne_one.mpr hq₁), inv_pow,
      show 1 - q⁻¹ = -(1 - q) / q by field_simp; ring,
      show 1 - (q ^ (j + 1))⁻¹ = -((q ^ (j + 1))⁻¹ * (1 - q ^ (j + 1))) by field_simp; ring,
      pow_succ q j]; field_simp
  rw [qDerivInv_const_mul q _ _ hx, qDerivInv_pow hq₁ (j + 1) x, Nat.succ_sub_one, hqIntInv,
    qPochhammer_inv_pow_succ_left hq n j, qPochhammer_self_succ q j, qPochhammer_self_succ q n,
    Nat.choose_succ_succ, Nat.choose_one_right, pow_add q j (j.choose 2),
    show q ^ (n + 1) * (q * x) = q ^ (n + 2) * x by rw [pow_succ]; ring, mul_pow,
    pow_succ (q ^ (n + 2)) j, pow_succ q (n + 1)]
  have hqj := one_sub_pow_ne_zero_of_qPochhammer hqq hj_lt; field_simp

/-- Forward $q$-derivative lowering identity for Stieltjes--Wigert polynomials:
$D_q S_{n+1}(x; q) = \frac{-q}{1 - q} S_n(q^2 x; q)$. -/
theorem qDeriv_stieltjesWigert {q : 𝕜} (hq : q ≠ 0) {x : 𝕜} (hx : x ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    qDeriv q (stieltjesWigert (n + 1) q) x = (-q / (1 - q)) * stieltjesWigert n q (q ^ 2 * x) := by
  rw [qDeriv_eq_qDerivInv_mul q _ hx hq,
    qDerivInv_stieltjesWigert hq (mul_ne_zero hq hx) n hqq, ← mul_assoc, sq]

/-- Backward difference identity $S_{n+1}(x; q) - S_{n+1}(x / q; q) = x S_n(q x; q)$, valid for
all `x : 𝕜`. -/
theorem stieltjesWigert_sub_div {q : 𝕜} (hq : q ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) (x : 𝕜) :
    stieltjesWigert (n + 1) q x - stieltjesWigert (n + 1) q (x / q) =
      x * stieltjesWigert n q (q * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (q_ne_one_of_qPochhammer_succ hqq).symm
    have hsh := apply_div_eq_add_qDerivInv hq (stieltjesWigert (n + 1) q) x
    rw [qDerivInv_stieltjesWigert hq hx n hqq] at hsh
    linear_combination (norm := (field_simp; ring)) -hsh

/-- Second-order $q$-difference equation for Stieltjes--Wigert polynomials:
$q^{-1} D_{q^{-1}} D_q S_n(x; q) + \frac{1 - q x}{q x^2 (1 - q)} D_{q^{-1}} S_n(x; q) +
  \frac{[n]_q}{x^2 (1 - q)} S_n(x; q) = 0$. -/
theorem stieltjesWigert_qDiffEq {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) {x : 𝕜} (hx : x ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    q⁻¹ * qDerivInv q (qDeriv q (stieltjesWigert n q)) x +
        ((1 - q * x) / (q * x ^ 2 * (1 - q))) * qDerivInv q (stieltjesWigert n q) x +
        (QAnalogue.qInt q n / (x ^ 2 * (1 - q))) * stieltjesWigert n q x = 0 := by
  cases n with
  | zero =>
    rw [show stieltjesWigert 0 q = fun _ ↦ (1 : 𝕜) from funext (stieltjesWigert_zero q),
      qDerivInv_qDeriv_const, qDerivInv_const]; simp
  | succ m =>
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
    have hraise := stieltjesWigert_raising_eq hq₀ m hqq x
    have hsx : stieltjesWigert m q (q * x) =
        -((1 - q) / q) * qDerivInv q (stieltjesWigert (m + 1) q) x := by
      rw [qDerivInv_stieltjesWigert hq₀ hx m hqq]; field_simp
    have hsqx : stieltjesWigert m q (q ^ 2 * x) =
        -((1 - q) / q) * qDeriv q (stieltjesWigert (m + 1) q) x := by
      rw [qDeriv_stieltjesWigert hq₀ hx m hqq]; field_simp
    rw [hsx, hsqx, qDeriv_eq_add_qDerivInv_qDeriv hq₀ (stieltjesWigert (m + 1) q) hx] at hraise
    rw [qInt_eq_one_sub_pow_div hq₁ (m + 1)]
    linear_combination (norm := (field_simp; ring)) -(1 / ((1 - q) ^ 2 * x ^ 2)) * hraise

/-- Type I $q$-difference equation witness `IsQDiffSolutionI` for Stieltjes--Wigert polynomials on
any domain `I` avoiding `0`. -/
theorem isQDiffSolutionI_stieltjesWigert {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) {I : Set 𝕜} (hI0 : ∀ x ∈ I, x ≠ 0) :
    IsQDiffSolutionI q
      (fun x ↦ (1 - q * x) / (q * x ^ 2 * (1 - q)))
      (fun x ↦ QAnalogue.qInt q n / (x ^ 2 * (1 - q))) (stieltjesWigert n q) I :=
  fun x hx ↦ stieltjesWigert_qDiffEq hq₀ hq₁ (hI0 x hx) n hqq

end StieltjesWigertQDiff

end QCalculus
