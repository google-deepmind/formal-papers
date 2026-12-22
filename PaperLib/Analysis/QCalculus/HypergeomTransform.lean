module

public import PaperLib.Analysis.QCalculus.QGauss

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.ThreePhiTwo
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Analytic Basic Hypergeometric Transformations: Heine II/III and ${}_3\phi_2$ Convergence

This module develops nonterminating basic hypergeometric transformation formulas and series
convergence criteria on `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QCalculus.phi21`, and
`QCalculus.phi32` over any complete normed field under standard Lean axioms, building on the
finite $q$-Chu--Vandermonde and Pfaff--Saalschütz convolutions in
`PaperLib.Analysis.QCalculus.ThreePhiTwo`:

1. **Heine's second and third ${}_2\phi_1$ transformations (`phi21_heine_second`,
   `phi21_heine_third`)**: over any complete normed field, Heine's second transformation and
   Euler's $q$-transformation without auxiliary $\lVert b \rVert < 1$ or non-resonance restrictions,
   proved via Heine's $q$-Gauss summation, triangular Fubini interchange, and
   `QCalculus.sum_qVandermonde_conv` / `QCalculus.sum_qSaalschutz_conv`.
2. **Convergence of ${}_3\phi_2$ (`summable_norm_phi32_term`, `summable_phi32_term`)**: absolute
   and ordinary summability of ${}_3\phi_2(a, b, c; d, e \mid q; z)$ on the open unit disk.
3. **Complex non-vacuity witness (`phi21_heine_second_third_witness`)**: concrete nonterminating
   evaluation on $\mathbb{C}$ jointly instantiating both Heine transformations with strictly
   nonzero series values.

## Main declarations

* `QCalculus.phi21_heine_second`: Heine's second ${}_2\phi_1$ transformation.
* `QCalculus.phi21_heine_third`: Heine's third ${}_2\phi_1$ transformation (Euler's
  $q$-transformation).
* `QCalculus.summable_norm_phi32_term`, `QCalculus.summable_phi32_term`: absolute and ordinary
  summability of ${}_3\phi_2$ for $\lVert q \rVert < 1$ and $\lVert z \rVert < 1$.
* `QCalculus.phi21_heine_second_third_witness`: joint non-vacuity and nonvanishing witness on
  $\mathbb{C}$.

## Source correspondence

* Gasper and Rahman (2004), *Basic Hypergeometric Series*, 2nd ed., Cambridge University Press,
  Equations `(III.2)` and `(III.3)`.

## References

* Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji, *Generalization of five q-series
  identities of Ramanujan and unexplored weighted partition identities*, arXiv:2011.07767 (2020)
  (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Heine's ${}_2\phi_1$ transformations and ${}_3\phi_2$ convergence -/

section AnalyticTransformations

private lemma phi21_zero_right {𝕜 : Type*} [NormedField 𝕜] (a b c q : 𝕜) :
    phi21 a b c q 0 = 1 := by
  rw [phi21_eq_tsum, tsum_eq_single 0]
  · simp
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma qPochhammerInf_pow_div {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (a * q ^ m) q / TauCeti.qPochhammerInf a q =
      (TauCeti.qPochhammer a q m)⁻¹ := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m
  rw [hfac]
  field_simp [left_ne_zero_of_mul (hfac ▸ ha), right_ne_zero_of_mul (hfac ▸ ha)]

private lemma qPochhammerInf_mul_pow_ne_zero' {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (a * q ^ m) q ≠ 0 :=
  right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m ▸ ha)

/-- Heine's second ${}_2\phi_1$ transformation over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$, $\lVert z \rVert < 1$, $\lVert c / b \rVert < 1$, $b \ne 0$, $c \ne 0$,
and nonvanishing denominator factors $c q^k \ne 1$ and $b z q^k \ne 1$,
${}_2\phi_1(a, b; c \mid q; z) =
\frac{(c / b; q)_\infty (b z; q)_\infty}{(c; q)_\infty (z; q)_\infty}
\,{}_2\phi_1(a b z / c, b; b z \mid q; c / b)$. -/
theorem phi21_heine_second (a : 𝕜) {b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hcb : ‖c / b‖ < 1) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hc : ∀ k : ℕ, c * q ^ k ≠ 1)
    (hbz : ∀ k : ℕ, b * z * q ^ k ≠ 1) :
    phi21 a b c q z =
      (TauCeti.qPochhammerInf (c / b) q * TauCeti.qPochhammerInf (b * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        phi21 (a * b * z / c) b (b * z) q (c / b) := by
  have hc_inf := TauCeti.qPochhammerInf_ne_zero hq hc
  have hbz_inf := TauCeti.qPochhammerInf_ne_zero hq hbz
  have hz_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have hcb_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hcb
  by_cases hz0 : z = 0
  · subst hz0
    rw [phi21_zero_right, mul_zero, mul_zero, zero_div, TauCeti.qPochhammerInf_zero_left,
      mul_one, mul_one, phi21_eq_tsum]
    have hbin :
        (∑' k : ℕ, TauCeti.qPochhammer 0 q k * TauCeti.qPochhammer b q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer 0 q k) * (c / b) ^ k) =
          TauCeti.qPochhammerInf c q / TauCeti.qPochhammerInf (c / b) q := by
      simpa [TauCeti.qPochhammer_zero_left, mul_div_cancel₀ c hb0] using
        tsum_qBinomial b hq hcb
    rw [hbin]
    field_simp [hc_inf, hcb_inf]
  set G : ℕ → ℕ → 𝕜 := fun m k ↦
    (TauCeti.qPochhammer b q (m + k) / TauCeti.qPochhammer c q (m + k)) *
      (TauCeti.qPochhammer (a * b * z / c) q m / TauCeti.qPochhammer q q m * (c / b) ^ m) *
      (TauCeti.qPochhammer (c / (b * z)) q k / TauCeti.qPochhammer q q k * z ^ k)
  have hG_sum : Summable (Function.uncurry G) := by
    let C : ℝ := Real.exp (‖b‖ / (1 - ‖q‖)) *
      ((1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf c q‖)
    have hprod := (summable_norm_qBinomial_term (a * b * z / c) hq hcb).mul_of_nonneg
      (summable_norm_qBinomial_term (c / (b * z)) hq hz)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded (hprod.mul_left C) fun p ↦ ?_
    dsimp only [Function.uncurry, G]
    rw [norm_mul, norm_mul, div_eq_mul_inv (TauCeti.qPochhammer b q _), norm_mul, mul_assoc]
    refine mul_le_mul ?_ le_rfl (by positivity) (by dsimp only [C]; positivity)
    exact mul_le_mul (norm_qPochhammer_le_exp b hq (p.1 + p.2))
      (norm_inv_qPochhammer_le hq hc_inf (p.1 + p.2)) (norm_nonneg _) (by positivity)
  set F : ℕ → ℕ → 𝕜 := fun N m ↦ G m (N - m)
  have hF_sum : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1 :=
    hG_sum.congr fun p ↦ by dsimp only [Function.uncurry, F]; rw [Nat.add_sub_cancel_left]
  have hdiag : ∀ N : ℕ,
      (∑ m ∈ Finset.range (N + 1), F N m) =
        TauCeti.qPochhammer a q N * TauCeti.qPochhammer b q N /
          (TauCeti.qPochhammer q q N * TauCeti.qPochhammer c q N) * z ^ N := fun N ↦ by
    have hqN := qPochhammer_self_ne_zero_of_norm_lt_one hq N
    have hrew :
        (∑ m ∈ Finset.range (N + 1), F N m) =
          (TauCeti.qPochhammer b q N / TauCeti.qPochhammer c q N * z ^ N) *
            ∑ m ∈ Finset.range (N + 1),
              TauCeti.qPochhammer (a * b * z / c) q m *
                TauCeti.qPochhammer (c / (b * z)) q (N - m) * (c / (b * z)) ^ m /
                (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (N - m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [F, G]
      have hpow : (c / b) ^ m * z ^ (N - m) = z ^ N * (c / (b * z)) ^ m := by
        have hcb_eq : c / b = (c / (b * z)) * z := by field_simp [hb0, hz0]
        rw [hcb_eq, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hmN, mul_comm]
      rw [Nat.add_sub_of_le hmN]
      calc TauCeti.qPochhammer b q N / TauCeti.qPochhammer c q N *
              (TauCeti.qPochhammer (a * b * z / c) q m /
                TauCeti.qPochhammer q q m * (c / b) ^ m) *
              (TauCeti.qPochhammer (c / (b * z)) q (N - m) /
                TauCeti.qPochhammer q q (N - m) * z ^ (N - m))
          = (TauCeti.qPochhammer b q N / TauCeti.qPochhammer c q N) *
              (TauCeti.qPochhammer (a * b * z / c) q m *
                TauCeti.qPochhammer (c / (b * z)) q (N - m) /
                (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (N - m))) *
              ((c / b) ^ m * z ^ (N - m)) := by ring
        _ = _ := by rw [hpow]; ring
    rw [hrew, sum_qVandermonde_conv _ _ q hqN,
      show a * b * z / c * (c / (b * z)) = a by field_simp [hb0, hc0, hz0]]
    ring
  have hrow : ∀ m : ℕ,
      (∑' k : ℕ, F (m + k) m) =
        (TauCeti.qPochhammerInf (c / b) q * TauCeti.qPochhammerInf (b * z) q) /
          (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
          (TauCeti.qPochhammer (a * b * z / c) q m * TauCeti.qPochhammer b q m /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (b * z) q m) * (c / b) ^ m) :=
    fun m ↦ by
      have hcm_inf := qPochhammerInf_mul_pow_ne_zero' hq hc_inf m
      have hcm := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hc_inf m
      have hbzm := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hbz_inf m
      have habx : b * q ^ m * (c / (b * z)) * z = c * q ^ m := by field_simp [hb0, hz0]
      have hterm : (fun k : ℕ ↦ F (m + k) m) = fun k : ℕ ↦
          (TauCeti.qPochhammer b q m / TauCeti.qPochhammer c q m *
            (TauCeti.qPochhammer (a * b * z / c) q m /
              TauCeti.qPochhammer q q m * (c / b) ^ m)) *
            (TauCeti.qPochhammer (b * q ^ m) q k * TauCeti.qPochhammer (c / (b * z)) q k /
              (TauCeti.qPochhammer q q k *
                TauCeti.qPochhammer (b * q ^ m * (c / (b * z)) * z) q k) * z ^ k) :=
        funext fun k ↦ by
          dsimp only [F, G]
          rw [Nat.add_sub_cancel_left, TauCeti.qPochhammer_add b q m k,
            TauCeti.qPochhammer_add c q m k, habx]
          ring
      rw [hterm, tsum_mul_left, tsum_qGauss (b * q ^ m) (c / (b * z)) hq hz (habx.symm ▸ hcm_inf),
        habx, show b * q ^ m * z = b * z * q ^ m by ring,
        show c / (b * z) * z = c / b by field_simp [hb0, hz0]]
      have hfac_c := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c m
      have hfac_bz := qPochhammerInf_pow_div hq hbz_inf m
      calc (TauCeti.qPochhammer b q m / TauCeti.qPochhammer c q m *
              (TauCeti.qPochhammer (a * b * z / c) q m /
                TauCeti.qPochhammer q q m * (c / b) ^ m)) *
              (TauCeti.qPochhammerInf (b * z * q ^ m) q * TauCeti.qPochhammerInf (c / b) q /
                (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (c * q ^ m) q))
          = (TauCeti.qPochhammerInf (c / b) q * TauCeti.qPochhammerInf (b * z) q) /
              (TauCeti.qPochhammer c q m * TauCeti.qPochhammerInf (c * q ^ m) q *
                TauCeti.qPochhammerInf z q) *
              (TauCeti.qPochhammerInf (b * z * q ^ m) q / TauCeti.qPochhammerInf (b * z) q) *
              (TauCeti.qPochhammer (a * b * z / c) q m * TauCeti.qPochhammer b q m /
                TauCeti.qPochhammer q q m * (c / b) ^ m) := by
            field_simp [hcm, hcm_inf, hz_inf, hbz_inf]
        _ = _ := by rw [← hfac_c, hfac_bz]; field_simp [hbzm]
  rw [phi21_eq_tsum, phi21_eq_tsum, ← tsum_congr hdiag, tsum_range_triangular hF_sum,
    tsum_congr hrow, tsum_mul_left]

/-- Heine's third ${}_2\phi_1$ transformation (Euler's $q$-transformation) over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$, $\lVert z \rVert < 1$, $\lVert a b z / c \rVert < 1$,
$a \ne 0$, $b \ne 0$, $c \ne 0$, and $c q^k \ne 1$,
${}_2\phi_1(a, b; c \mid q; z) =
\frac{(a b z / c; q)_\infty}{(z; q)_\infty}\,{}_2\phi_1(c / a, c / b; c \mid q; a b z / c)$. -/
theorem phi21_heine_third {a b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (habz : ‖a * b * z / c‖ < 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) :
    phi21 a b c q z =
      (TauCeti.qPochhammerInf (a * b * z / c) q / TauCeti.qPochhammerInf z q) *
        phi21 (c / a) (c / b) c q (a * b * z / c) := by
  have hc_inf := TauCeti.qPochhammerInf_ne_zero hq hc
  have hbin :
      TauCeti.qPochhammerInf (a * b * z / c) q / TauCeti.qPochhammerInf z q =
        ∑' k : ℕ, TauCeti.qPochhammer (a * b / c) q k / TauCeti.qPochhammer q q k * z ^ k := by
    rw [show a * b * z / c = (a * b / c) * z by ring, ← tsum_qBinomial (a * b / c) hq hz]
  rw [hbin, phi21_eq_tsum (c / a), mul_comm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_phi21_term (c / a) (c / b) hq habz hc)
      (summable_norm_qBinomial_term (a * b / c) hq hz),
    phi21_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hqn := qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hcn := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hc_inf n
  have hconv :
      (∑ m ∈ Finset.range (n + 1),
          (TauCeti.qPochhammer (c / a) q m * TauCeti.qPochhammer (c / b) q m /
              (TauCeti.qPochhammer q q m * TauCeti.qPochhammer c q m) * (a * b * z / c) ^ m) *
            (TauCeti.qPochhammer (a * b / c) q (n - m) /
              TauCeti.qPochhammer q q (n - m) * z ^ (n - m))) =
        (∑ m ∈ Finset.range (n + 1),
          TauCeti.qPochhammer (c / a) q m * TauCeti.qPochhammer (c / b) q m *
            TauCeti.qPochhammer (a * b / c) q (n - m) * (a * b / c) ^ m /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer c q m *
              TauCeti.qPochhammer q q (n - m))) * z ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow : (a * b * z / c) ^ m * z ^ (n - m) = (a * b / c) ^ m * z ^ n := by
      rw [show a * b * z / c = (a * b / c) * z by ring, mul_pow, mul_assoc, ← pow_add,
        Nat.add_sub_of_le hmn]
    calc (TauCeti.qPochhammer (c / a) q m * TauCeti.qPochhammer (c / b) q m /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer c q m) * (a * b * z / c) ^ m) *
            (TauCeti.qPochhammer (a * b / c) q (n - m) /
              TauCeti.qPochhammer q q (n - m) * z ^ (n - m))
        = (TauCeti.qPochhammer (c / a) q m * TauCeti.qPochhammer (c / b) q m *
            TauCeti.qPochhammer (a * b / c) q (n - m) /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer c q m *
              TauCeti.qPochhammer q q (n - m))) * ((a * b * z / c) ^ m * z ^ (n - m)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [hconv, sum_qSaalschutz_conv ha0 hb0 hc0 hqn hcn]

/-- Absolute summability of the ${}_3\phi_2(a, b, c; d, e \mid q; z)$ series for
$\lVert q \rVert < 1$, $\lVert z \rVert < 1$, $d q^k \ne 1$, and $e q^k \ne 1$. -/
theorem summable_norm_phi32_term (a b c : 𝕜) {d e q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (he : ∀ k : ℕ, e * q ^ k ≠ 1) :
    Summable fun k : ℕ ↦
      ‖TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k * TauCeti.qPochhammer c q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k *
          TauCeti.qPochhammer e q k) * z ^ k‖ := by
  refine (summable_norm_basicHypergeomTerm_of_eq_succ (r := 3) (s := 2) rfl ![a, b, c]
    (b := ![d, e]) hq hz fun j k ↦ by fin_cases j <;> [exact hd k; exact he k]).congr fun k ↦ ?_
  rw [basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_two,
    show ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_assoc]

/-- Summability of the ${}_3\phi_2(a, b, c; d, e \mid q; z)$ series for $\lVert q \rVert < 1$,
$\lVert z \rVert < 1$, $d q^k \ne 1$, and $e q^k \ne 1$. -/
theorem summable_phi32_term (a b c : 𝕜) {d e q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (he : ∀ k : ℕ, e * q ^ k ≠ 1) :
    Summable fun k : ℕ ↦
      TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k * TauCeti.qPochhammer c q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer d q k *
          TauCeti.qPochhammer e q k) * z ^ k :=
  (summable_norm_phi32_term a b c hq hz hd he).of_norm

end AnalyticTransformations

/-! ### Non-vacuity and nonvanishing witness on $\mathbb{C}$ -/

section Witness

private lemma mul_pow_ne_one_of_norm_lt_one {w q : ℂ} (hw : ‖w‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) :
    w * q ^ k ≠ 1 := fun h ↦ by
  have hlt : ‖w * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hw
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma phi21_ofReal_pos {a b c q z : ℝ} (ha : a < 1) (hb : b < 1) (hc : c < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 < phi21 a b c q z := by
  rw [phi21_eq_tsum]
  have hqn : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hzn : ‖z‖ < 1 := by rw [Real.norm_of_nonneg hz0]; exact hz1
  have hck : ∀ k : ℕ, c * q ^ k ≠ 1 := fun k h ↦ by
    by_cases hc0 : c ≤ 0
    · have : c * q ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (pow_nonneg hq0 k)
      linarith
    · push Not at hc0
      have : c * q ^ k < 1 :=
        (mul_le_of_le_one_right hc0.le (pow_le_one₀ hq0 hq1.le)).trans_lt hc
      linarith
  refine Summable.tsum_pos (summable_phi21_term a b hqn hzn hck) (fun k ↦ ?_) 0 (by simp)
  have h1 := TauCeti.qPochhammer_pos ha hq0 hq1.le k
  have h2 := TauCeti.qPochhammer_pos hb hq0 hq1.le k
  have h3 := TauCeti.qPochhammer_pos hq1 hq0 hq1.le k
  have h4 := TauCeti.qPochhammer_pos hc hq0 hq1.le k
  positivity

/-- Concrete non-vacuity and nonvanishing witness on $\mathbb{C}$ simultaneously instantiating
Heine's second and third ${}_2\phi_1$ transformations at $(a, b, c, q, z) =
(1 / 2, 3 / 4, 1 / 4, 1 / 2, 1 / 2)$ on nonterminating series with nonzero values. -/
theorem phi21_heine_second_third_witness :
    phi21 (1 / 2 : ℂ) (3 / 4) (1 / 4) (1 / 2) (1 / 2) =
      (TauCeti.qPochhammerInf (1 / 3 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf (3 / 8 : ℂ) (1 / 2)) /
        (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) *
        phi21 (3 / 4 : ℂ) (3 / 4) (3 / 8) (1 / 2) (1 / 3) ∧
    phi21 (1 / 2 : ℂ) (3 / 4) (1 / 4) (1 / 2) (1 / 2) =
      (TauCeti.qPochhammerInf (3 / 4 : ℂ) (1 / 2) /
          TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) *
        phi21 (1 / 2 : ℂ) (1 / 3) (1 / 4) (1 / 2) (3 / 4) ∧
    phi21 (1 / 2 : ℂ) (3 / 4) (1 / 4) (1 / 2) (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h1 :
      phi21 (1 / 2 : ℂ) (3 / 4) (1 / 4) (1 / 2) (1 / 2) =
        (TauCeti.qPochhammerInf (1 / 3 : ℂ) (1 / 2) *
            TauCeti.qPochhammerInf (3 / 8 : ℂ) (1 / 2)) /
          (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
            TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) *
          phi21 (3 / 4 : ℂ) (3 / 4) (3 / 8) (1 / 2) (1 / 3) := by
    have hh := phi21_heine_second (1 / 2 : ℂ) (b := 3 / 4) (c := 1 / 4) (q := 1 / 2)
      (z := 1 / 2) hq hq (by norm_num) (by norm_num) (by norm_num)
      (mul_pow_ne_one_of_norm_lt_one (by norm_num) hq)
      (mul_pow_ne_one_of_norm_lt_one (by norm_num) hq)
    norm_num at hh ⊢
    exact hh
  have h2 :
      phi21 (1 / 2 : ℂ) (3 / 4) (1 / 4) (1 / 2) (1 / 2) =
        (TauCeti.qPochhammerInf (3 / 4 : ℂ) (1 / 2) /
            TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)) *
          phi21 (1 / 2 : ℂ) (1 / 3) (1 / 4) (1 / 2) (3 / 4) := by
    have hh := phi21_heine_third (a := (1 / 2 : ℂ)) (b := 3 / 4) (c := 1 / 4) (q := 1 / 2)
      (z := 1 / 2) hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (mul_pow_ne_one_of_norm_lt_one (by norm_num) hq)
    norm_num at hh ⊢
    exact hh
  have h3 : phi21 (1 / 2 : ℂ) (3 / 4) (1 / 4) (1 / 2) (1 / 2) ≠ 0 := by
    have hpos := phi21_ofReal_pos (a := 1 / 2) (b := 3 / 4) (c := 1 / 4) (q := 1 / 2) (z := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have hcast :
        phi21 (1 / 2 : ℂ) (3 / 4) (1 / 4) (1 / 2) (1 / 2) =
          ((phi21 (1 / 2 : ℝ) (3 / 4) (1 / 4) (1 / 2) (1 / 2) : ℝ) : ℂ) := by
      rw [phi21_eq_tsum, phi21_eq_tsum, Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      have hp (x y : ℝ) :
          TauCeti.qPochhammer (x : ℂ) (y : ℂ) k =
            ((TauCeti.qPochhammer x y k : ℝ) : ℂ) :=
        (TauCeti.map_qPochhammer Complex.ofRealHom x y k).symm
      have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      have h34 : ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) := by push_cast; rfl
      have h14 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
      rw [← h12, ← h34, ← h14, hp, hp, hp]
      push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact ⟨h1, h2, h3⟩

end Witness

end QCalculus
