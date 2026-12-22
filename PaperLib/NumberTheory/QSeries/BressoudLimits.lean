module

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.RingTheory.HabiroRing.BressoudPositivity
public import PaperLib.RingTheory.HabiroRing.PositivityTransforms

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Analytic $q$-Binomial Limits, Quadratic Jacobi Triple Product, and Tannery Transforms

This module provides analytic infrastructure under standard Lean axioms for limiting Gaussian
$q$-binomial identities and positivity-preserving $C$/$W$/$O$ series over complete normed fields
`𝕜` with $\lVert q \rVert < 1$, together with strict positivity of infinite $q$-Pochhammer symbols
over `ℝ`:

1. **Finite/infinite $q$-Pochhammer bridges and real positivity**: identification of
   `QAnalogue.qPochhammer` and `QAnalogue.qPochhammerZ` with `TauCeti.qPochhammer`, and strict
   positivity $(a; q)_\infty > 0$ over `ℝ` for $a < 1$ and $0 \le q < 1$.
2. **Uniform norm bounds and $q$-binomial limits**: uniform bounds on $\lVert (q; q)_n^{-1} \rVert$,
   $\lVert \binom{u}{v}_q \rVert$, and $\lVert T_q(L, m, n) \rVert$, together with
   $\lim_{L \to \infty} \binom{L}{m}_q = (q; q)_m^{-1}$,
   $\lim_{L \to \infty} T_q(L, m, n) = (q; q)_m^{-1} (q; q)_n^{-1}$,
   shifted column limits $\binom{M + u}{c}_q \to (q; q)_c^{-1}$, and
   diagonal/double limits $\binom{L + M}{L}_q \to (q; q)_\infty^{-1}$ and
   $\binom{2 L + c_1}{L + c_2}_q \to (q; q)_\infty^{-1}$, plus a zero-radius analytic-to-polynomial
   lifting principle `QSeries.eq_of_aeval_complex_norm_lt_one`.
3. **Square-base Jacobi triple product and quadratic $\theta$-series**:
   $\sum_{j \in \mathbb{Z}} (-1)^j z^j q^{j^2} = (q^2; q^2)_\infty (q/z; q^2)_\infty
   (z q; q^2)_\infty$ for all $\lVert q \rVert < 1$ (including $q = 0$) and $z \ne 0$, and the
   explicit modulus-$2A$ theta product specialization
   $\sum_{j \in \mathbb{Z}} (-1)^j q^{A j^2 + B j} = (q^{2 A}; q^{2 A})_\infty
   (q^{A - B}; q^{2 A})_\infty (q^{A + B}; q^{2 A})_\infty$ for $0 < A$ and $|B| < A$.
4. **Tannery limits for Berkovich–Warnaar $C$/$W$/$O$ transformations**: dominated-convergence
   passage $L \to \infty$ for `QAnalogue.cTransform`, `QAnalogue.wTransform`, and
   `QAnalogue.oTransform` against arbitrary uniformly bounded sequences and explicit
   $(q; q)_\infty^{-1} \sum \alpha(j) q^{\cdots}$ identities (`tsum` over $\mathbb{N} \times
   \mathbb{N}$ and iterated $\sum_{m} \sum_{k}$ forms).

## Main declarations

- `QSeries.qAnalogue_qPochhammer_eq_tauCeti`, `QSeries.qAnalogue_qPochhammerZ_natCast_eq_tauCeti`,
  `QSeries.qAnalogue_qPochhammerZ_neg_eq_inv_tauCeti`, `QSeries.qPochhammerInf_pos_of_lt_one`.
- `QSeries.exists_norm_inv_qPochhammer_le`, `QSeries.exists_norm_qBinom_le`,
  `QSeries.exists_norm_qBinomZ_le`, `QSeries.exists_norm_qTrinomPair_le`,
  `QSeries.tendsto_qBinom_atTop`, `QSeries.tendsto_qTrinomPair_atTop`,
  `QSeries.tendsto_qBinomZ_add_const_left_atTop`, `QSeries.tendsto_qBinomZ_of_tendsto_sub`,
  `QSeries.tendsto_qBinom_add_atTop`, `QSeries.tendsto_qBinomZ_two_mul_add_atTop`,
  `QSeries.eq_of_aeval_complex_norm_lt_one`.
- `QSeries.summable_norm_jacobi_triple_product_sq`, `QSeries.tsum_jacobi_triple_product_sq`,
  `QSeries.summable_norm_pow_quad_add_linear`,
  `QSeries.tsum_neg_one_pow_pow_quad_eq_qPochhammerInf`.
- `QSeries.summable_pow_mul`, `QSeries.summable_pow_fin_sum`, `QSeries.summable_pow_prod_fin_sum`,
  `QSeries.summable_norm_cTransform_mul`, `QSeries.tendsto_sum_cTransform_mul`,
  `QSeries.summable_norm_wTransform_mul`, `QSeries.tendsto_sum_wTransform_mul`,
  `QSeries.summable_norm_oTransform_mul`, `QSeries.tendsto_sum_oTransform_mul`,
  `QSeries.tsum_cTransform_eq_inv_qPochhammerInf_mul`,
  `QSeries.tsum_wTransform_eq_inv_qPochhammerInf_mul`,
  `QSeries.tsum_oTransform_eq_inv_qPochhammerInf_mul`,
  `QSeries.tsum_cTransform_iter_eq_inv_qPochhammerInf_mul`,
  `QSeries.tsum_wTransform_iter_eq_inv_qPochhammerInf_mul`,
  `QSeries.tsum_oTransform_iter_eq_inv_qPochhammerInf_mul`.
- `QSeries.tsum_jacobi_triple_product_sq_witness`,
  `QSeries.not_tsum_jacobi_triple_product_sq_zero_left`,
  `QSeries.tsum_wTransform_witness`, `QSeries.not_tendsto_qBinom_atTop_one`.

## References

* Alexander Berkovich, *Bressoud's identities for even moduli. New companions and related
  positivity results*, arXiv:2111.13994 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QSeries

/-! ### Finite/infinite $q$-Pochhammer bridges and real positivity -/

section QPochhammerBridge

/-- Over any commutative ring `A`, `QAnalogue.qPochhammer` agrees with `TauCeti.qPochhammer`. -/
theorem qAnalogue_qPochhammer_eq_tauCeti {A : Type*} [CommRing A] (a q : A) (n : ℕ) :
    QAnalogue.qPochhammer a q n = TauCeti.qPochhammer a q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [QAnalogue.qPochhammer_succ_right, TauCeti.qPochhammer_succ, ih]

/-- Over any field `K`, nonnegative `QAnalogue.qPochhammerZ` agrees with `TauCeti.qPochhammer`. -/
theorem qAnalogue_qPochhammerZ_natCast_eq_tauCeti {K : Type*} [Field K] (a q : K) (n : ℕ) :
    QAnalogue.qPochhammerZ a q (n : ℤ) = TauCeti.qPochhammer a q n := by
  rw [QAnalogue.qPochhammerZ_natCast, qAnalogue_qPochhammer_eq_tauCeti]

/-- Over any field `K`, negative-indexed `QAnalogue.qPochhammerZ` equals
`(TauCeti.qPochhammer (a / q) q⁻¹ n)⁻¹`. -/
theorem qAnalogue_qPochhammerZ_neg_eq_inv_tauCeti {K : Type*} [Field K] (a q : K) (n : ℕ) :
    QAnalogue.qPochhammerZ a q (-(n : ℤ)) = (TauCeti.qPochhammer (a / q) q⁻¹ n)⁻¹ := by
  rw [QAnalogue.qPochhammerZ_neg_natCast, qAnalogue_qPochhammer_eq_tauCeti]

/-- Over `ℝ`, the infinite $q$-Pochhammer symbol $(a; q)_\infty$ is strictly positive whenever
$a < 1$ and $0 \le q < 1$. -/
theorem qPochhammerInf_pos_of_lt_one {a q : ℝ} (ha : a < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, hq1⟩
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq a)
      (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha hq0 hq1.le m).le)
  have hne : TauCeti.qPochhammerInf a q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
    rcases le_or_gt 0 a with ha0 | ha0
    · have hlt : a * q ^ k < 1 :=
        (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1.le)).trans_lt ha
      linarith
    · have hle : a * q ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0.le (pow_nonneg hq0 k)
      linarith
  exact lt_of_le_of_ne hnonneg hne.symm

end QPochhammerBridge

/-! ### Uniform norm bounds, finite-parameter limits, and polynomial lifting -/

section FiniteParameterLimits

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Uniform upper bound on $\lVert (q; q)_n^{-1} \rVert$ over `ℕ` for $\lVert q \rVert < 1$. -/
theorem exists_norm_inv_qPochhammer_le {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ C := by
  have hlim := ((TauCeti.tendsto_qPochhammer hq q).inv₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)).norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ one_pos))
  let C0 : ℝ := ‖(TauCeti.qPochhammerInf q q)⁻¹‖ + 1
  let C : ℝ := max C0 (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ ‖(TauCeti.qPochhammer q q n)⁻¹‖)
  refine ⟨C, lt_of_lt_of_le (by positivity : (0 : ℝ) < C0) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact le_trans (Finset.le_sup' (fun k ↦ ‖(TauCeti.qPochhammer q q k)⁻¹‖)
      (Finset.mem_range.mpr hn)) (le_max_right _ _)
  · have hball := hN n (by omega)
    rw [Real.dist_eq] at hball
    exact le_trans (by linarith [(abs_lt.mp hball).2] : ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ C0)
      (le_max_left _ _)

/-- Uniform upper bound on $\lVert \binom{u}{v}_q \rVert$ over $\mathbb{N} \times \mathbb{N}$
for $\lVert q \rVert < 1$. -/
theorem exists_norm_qBinom_le {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u v : ℕ, ‖QAnalogue.qBinom q u v‖ ≤ B := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_inv_qPochhammer_le hq
  let E : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  have hE_pos : 0 < E := Real.exp_pos _
  refine ⟨E * C * C, by positivity, fun u v ↦ ?_⟩
  by_cases hvu : v ≤ u
  · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hvu, div_eq_mul_inv, mul_inv,
      norm_mul, norm_mul]
    exact (mul_le_mul (QCalculus.norm_qPochhammer_le_exp q hq u)
      (mul_le_mul (hC v) (hC (u - v)) (norm_nonneg _) hC_pos.le)
      (by positivity) hE_pos.le).trans_eq (by ring)
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge hvu), norm_zero]
    positivity

/-- Uniform upper bound on $\lVert \binom{u}{v}_q \rVert$ over $\mathbb{Z} \times \mathbb{Z}$
for $\lVert q \rVert < 1$. -/
theorem exists_norm_qBinomZ_le {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u v : ℤ, ‖QAnalogue.qBinomZ q u v‖ ≤ B := by
  obtain ⟨B, hB_pos, hB⟩ := exists_norm_qBinom_le hq
  refine ⟨B, hB_pos, fun u v ↦ ?_⟩
  rw [QAnalogue.qBinomZ_def]
  split_ifs
  · exact hB u.natAbs v.natAbs
  · rw [norm_zero]; exact hB_pos.le

/-- Uniform upper bound on $\lVert T_q(L, m, n) \rVert$ over $\mathbb{Z}^3$ for
$\lVert q \rVert < 1$. -/
theorem exists_norm_qTrinomPair_le {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ L m n : ℤ, ‖QAnalogue.qTrinomPair q L m n‖ ≤ B := by
  obtain ⟨B, hB_pos, hB⟩ := exists_norm_qBinomZ_le hq
  refine ⟨B * B, by positivity, fun L m n ↦ ?_⟩
  rw [QAnalogue.qTrinomPair_def, norm_mul]
  exact mul_le_mul (hB L m) (hB (L - m) n) (norm_nonneg _) hB_pos.le

/-- Limit of Gaussian $q$-binomial coefficients $\lim_{L \to \infty} \binom{L}{m}_q =
(q; q)_m^{-1}$ for $\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem tendsto_qBinom_atTop {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ QAnalogue.qBinom q L m) Filter.atTop
      (nhds (TauCeti.qPochhammer q q m)⁻¹) := by
  have hP_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hnum : Filter.Tendsto (fun L : ℕ ↦ TauCeti.qPochhammer q q L) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)) := TauCeti.tendsto_qPochhammer hq q
  have hden_sub : Filter.Tendsto (fun L : ℕ ↦ TauCeti.qPochhammer q q (L - m)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)) :=
    (TauCeti.tendsto_qPochhammer hq q).comp (Filter.tendsto_sub_atTop_nat m)
  have hden : Filter.Tendsto
      (fun L : ℕ ↦ TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (L - m)) Filter.atTop
      (nhds (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf q q)) :=
    tendsto_const_nhds.mul hden_sub
  have hm_ne : TauCeti.qPochhammer q q m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hlim : Filter.Tendsto
      (fun L : ℕ ↦ TauCeti.qPochhammer q q L /
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (L - m)))
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf q q))) :=
    hnum.div hden (mul_ne_zero hm_ne hP_ne)
  have hlim_eq : TauCeti.qPochhammerInf q q /
      (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf q q) =
      (TauCeti.qPochhammer q q m)⁻¹ := by
    field_simp [hm_ne, hP_ne]
  rw [hlim_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with L hL
  exact (QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hL).symm

/-- Limit of trinomial factor pairs $\lim_{L \to \infty} \binom{L}{m}_q \binom{L - m}{n}_q =
(q; q)_m^{-1} (q; q)_n^{-1}$ for $\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem tendsto_qTrinomPair_atTop {q : 𝕜} (hq : ‖q‖ < 1) (m n : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ QAnalogue.qTrinomPair q (L : ℤ) (m : ℤ) (n : ℤ))
      Filter.atTop (nhds (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q n)⁻¹) := by
  have h1 := tendsto_qBinom_atTop hq m
  have h2 := (tendsto_qBinom_atTop hq n).comp (Filter.tendsto_sub_atTop_nat m)
  have hmul : Filter.Tendsto (fun L : ℕ ↦ QAnalogue.qBinom q L m * QAnalogue.qBinom q (L - m) n)
      Filter.atTop (nhds ((TauCeti.qPochhammer q q m)⁻¹ * (TauCeti.qPochhammer q q n)⁻¹)) :=
    h1.mul h2
  rw [← mul_inv] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with L hL
  rw [QAnalogue.qTrinomPair_def, QAnalogue.qBinomZ_natCast,
    show (L : ℤ) - (m : ℤ) = ((L - m : ℕ) : ℤ) by omega, QAnalogue.qBinomZ_natCast]

/-- Shifted constant-lower-index limit $\lim_{M \to \infty} \binom{M + u}{c}_q =
(q; q)_c^{-1}$ when $0 \le c$ and $0$ when $c < 0$. -/
theorem tendsto_qBinomZ_add_const_left_atTop {q : 𝕜} (hq : ‖q‖ < 1) (u c : ℤ) :
    Filter.Tendsto (fun M : ℕ ↦ QAnalogue.qBinomZ q ((M : ℤ) + u) c) Filter.atTop
      (nhds (if 0 ≤ c then (TauCeti.qPochhammer q q c.toNat)⁻¹ else 0)) := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]
    have hsh : Filter.Tendsto (fun M : ℕ ↦ ((M : ℤ) + u).toNat) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + u.natAbs, fun M hM ↦ by omega⟩
    refine ((tendsto_qBinom_atTop hq c.toNat).comp hsh).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop u.natAbs] with M hM
    dsimp only [Function.comp_def]
    conv_rhs =>
      rw [show (M : ℤ) + u = (((M : ℤ) + u).toNat : ℤ) by omega,
        show c = (c.toNat : ℤ) by omega, QAnalogue.qBinomZ_natCast]
  · simp only [hc, ↓reduceIte]
    have hcneg : c < 0 := not_le.mp hc
    exact tendsto_const_nhds.congr fun M ↦ (QAnalogue.qBinomZ_of_neg_right q _ hcneg).symm

/-- General diagonal limit: if $v(x) \to \infty$ and $u(x) - v(x) \to \infty$ along a filter `l`,
then $\binom{u(x)}{v(x)}_q \to (q; q)_\infty^{-1}$ for $\lVert q \rVert < 1$. -/
theorem tendsto_qBinomZ_of_tendsto_sub {α : Type*} {l : Filter α} {q : 𝕜} (hq : ‖q‖ < 1)
    {u v : α → ℤ} (hv : Filter.Tendsto v l Filter.atTop)
    (huv : Filter.Tendsto (fun x ↦ u x - v x) l Filter.atTop) :
    Filter.Tendsto (fun x ↦ QAnalogue.qBinomZ q (u x) (v x)) l
      (nhds (TauCeti.qPochhammerInf q q)⁻¹) := by
  have hu : Filter.Tendsto u l Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ by
      have h1 := Filter.tendsto_atTop.mp hv N
      have h2 := Filter.tendsto_atTop.mp huv 0
      filter_upwards [h1, h2] with x hx1 hx2
      omega
  have htoNat : ∀ {w : α → ℤ}, Filter.Tendsto w l Filter.atTop →
      Filter.Tendsto (fun x ↦ TauCeti.qPochhammer q q (w x).toNat) l
        (nhds (TauCeti.qPochhammerInf q q)) := fun hw ↦
    (TauCeti.tendsto_qPochhammer hq q).comp
      (Filter.tendsto_atTop.mpr fun N ↦ by
        filter_upwards [Filter.tendsto_atTop.mp hw (N : ℤ)] with x hx; omega)
  have hP_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hdiv : Filter.Tendsto
      (fun x ↦ TauCeti.qPochhammer q q (u x).toNat /
        (TauCeti.qPochhammer q q (v x).toNat * TauCeti.qPochhammer q q (u x - v x).toNat))
      l (nhds (TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q))) :=
    (htoNat hu).div ((htoNat hv).mul (htoNat huv)) (mul_ne_zero hP_ne hP_ne)
  have heq : TauCeti.qPochhammerInf q q /
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q) =
      (TauCeti.qPochhammerInf q q)⁻¹ := by field_simp [hP_ne]
  rw [heq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.tendsto_atTop.mp hv 0, Filter.tendsto_atTop.mp huv 0] with x hxv hxuv
  have hle : (v x).toNat ≤ (u x).toNat := by omega
  have hsub : (u x).toNat - (v x).toNat = (u x - v x).toNat := by omega
  conv_rhs =>
    rw [show u x = ((u x).toNat : ℤ) by omega, show v x = ((v x).toNat : ℤ) by omega,
      QAnalogue.qBinomZ_natCast, QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hle, hsub]

/-- Limit $\lim_{L, M \to \infty} \binom{L + M}{L}_q = (q; q)_\infty^{-1}$ along the product
filter `Filter.atTop ×ˢ Filter.atTop` for $\lVert q \rVert < 1$. -/
theorem tendsto_qBinom_add_atTop {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ QAnalogue.qBinom q (p.1 + p.2) p.1)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (TauCeti.qPochhammerInf q q)⁻¹) := by
  have hv : Filter.Tendsto (fun p : ℕ × ℕ ↦ (p.1 : ℤ)) (Filter.atTop ×ˢ Filter.atTop)
      Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp Filter.tendsto_fst
  have huv : Filter.Tendsto (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℤ) - (p.1 : ℤ))
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop :=
    (tendsto_natCast_atTop_atTop.comp Filter.tendsto_snd).congr fun p ↦ by
      dsimp only [Function.comp_def]; omega
  exact (tendsto_qBinomZ_of_tendsto_sub hq hv huv).congr fun p ↦ QAnalogue.qBinomZ_natCast q _ _

/-- Double-central limit $\lim_{L \to \infty} \binom{2 L + c_1}{L + c_2}_q = (q; q)_\infty^{-1}$
for any integers $c_1, c_2 \in \mathbb{Z}$ and $\lVert q \rVert < 1$. -/
theorem tendsto_qBinomZ_two_mul_add_atTop {q : 𝕜} (hq : ‖q‖ < 1) (c₁ c₂ : ℤ) :
    Filter.Tendsto (fun L : ℕ ↦ QAnalogue.qBinomZ q (2 * (L : ℤ) + c₁) ((L : ℤ) + c₂))
      Filter.atTop (nhds (TauCeti.qPochhammerInf q q)⁻¹) := by
  refine tendsto_qBinomZ_of_tendsto_sub hq ?_ ?_
  · exact Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨(N - c₂).toNat, fun L hL ↦ by omega⟩
  · exact Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨(N - (c₁ - c₂)).toNat, fun L hL ↦ by omega⟩

end FiniteParameterLimits

section PolynomialLift

open scoped Polynomial

/-- Polynomial identity criterion from the complex open unit disk: if two integer polynomials
$P, Q \in \mathbb{Z}[X]$ evaluate equally at every $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
then $P = Q$ in $\mathbb{Z}[X]$. -/
theorem eq_of_aeval_complex_norm_lt_one {P Q : ℤ[X]}
    (h : ∀ q : ℂ, ‖q‖ < 1 → Polynomial.aeval q P = Polynomial.aeval q Q) : P = Q := by
  let S : Set ℂ := Set.range fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ)⁻¹
  have hS_inf : S.Infinite := by
    refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have hnat : ((m + 2 : ℕ) : ℂ) = ((n + 2 : ℕ) : ℂ) := inv_inj.mp hmn
    exact Nat.add_right_cancel (Nat.cast_injective hnat)
  have hroot : ∀ x ∈ S, ((P - Q).map (Int.castRingHom ℂ)).IsRoot x := by
    rintro x ⟨n, rfl⟩
    have hnorm : ‖((n + 2 : ℕ) : ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by norm_cast; omega)
    have hev := h _ hnorm
    rw [Polynomial.IsRoot, Polynomial.eval_map,
      Subsingleton.elim (Int.castRingHom ℂ) (algebraMap ℤ ℂ), ← Polynomial.aeval_def, map_sub,
      hev, sub_self]
  have hzero : (P - Q).map (Int.castRingHom ℂ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (hS_inf.mono hroot)
  exact sub_eq_zero.mp (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    (by simpa only [Polynomial.map_zero] using hzero))

end PolynomialLift

/-! ### Square-base Jacobi triple product and modulus-$2 A$ theta products -/

section JacobiTripleProductSq

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the square-base Jacobi triple product series
$\sum_{j \in \mathbb{Z}} (-1)^j z^j q^{j^2}$ for $\lVert q \rVert < 1$ and $z \ne 0$. -/
theorem summable_norm_jacobi_triple_product_sq {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun j : ℤ ↦ ‖(-1 : 𝕜) ^ j * z ^ j * q ^ (j ^ 2)‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by simpa using hj
    have hpos : (j ^ 2 : ℤ) ≠ 0 := pow_ne_zero 2 hj0
    simp [zero_zpow _ hpos]
  · have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hzq : z * q ≠ 0 := mul_ne_zero hz hq0
    refine (QCalculus.summable_norm_jacobi_triple_product hq2 hzq).congr fun n ↦ ?_
    obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
    have hexp : 2 * (n * (n - 1) / 2) + n = n ^ 2 := by
      rw [show n * (n - 1) / 2 = m by omega]; linarith
    have hpow : (q ^ 2) ^ (n * (n - 1) / 2) * (z * q) ^ n = z ^ n * q ^ (n ^ 2) := by
      rw [← zpow_natCast q 2, ← zpow_mul, mul_zpow, Nat.cast_ofNat,
        mul_left_comm (q ^ (2 * (n * (n - 1) / 2))) (z ^ n) (q ^ n), ← zpow_add₀ hq0, hexp]
    rw [mul_assoc ((-1 : 𝕜) ^ n), hpow, ← mul_assoc]

/-- Square-base Jacobi triple product identity over any complete normed field `𝕜`: for all
$\lVert q \rVert < 1$ (including $q = 0$) and $z \ne 0$,
$\sum_{j \in \mathbb{Z}} (-1)^j z^j q^{j^2} =
(q^2; q^2)_\infty (q / z; q^2)_\infty (z q; q^2)_\infty$. -/
theorem tsum_jacobi_triple_product_sq {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' j : ℤ, (-1 : 𝕜) ^ j * z ^ j * q ^ (j ^ 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q / z) (q ^ 2) *
        TauCeti.qPochhammerInf (z * q) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro j hj
      have hpos : (j ^ 2 : ℤ) ≠ 0 := pow_ne_zero 2 hj
      rw [zero_zpow _ hpos, mul_zero]
  · have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hzq : z * q ≠ 0 := mul_ne_zero hz hq0
    have hjtp := QCalculus.tsum_jacobi_triple_product hq2 hzq
    rw [show q ^ 2 / (z * q) = q / z by field_simp [hq0, hz]] at hjtp
    have hL : (∑' j : ℤ, (-1 : 𝕜) ^ j * z ^ j * q ^ (j ^ 2)) =
        ∑' j : ℤ, (-1 : 𝕜) ^ j * (q ^ 2) ^ (j * (j - 1) / 2) * (z * q) ^ j := by
      refine tsum_congr fun n ↦ ?_
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
      have hexp : 2 * (n * (n - 1) / 2) + n = n ^ 2 := by
        rw [show n * (n - 1) / 2 = m by omega]; linarith
      calc
        (-1 : 𝕜) ^ n * z ^ n * q ^ (n ^ 2)
            = (-1 : 𝕜) ^ n * z ^ n * (q ^ (2 * (n * (n - 1) / 2)) * q ^ n) := by
                rw [← zpow_add₀ hq0, hexp]
        _ = (-1 : 𝕜) ^ n * (q ^ 2) ^ (n * (n - 1) / 2) * (z * q) ^ n := by
            rw [← zpow_natCast q 2, ← zpow_mul, mul_zpow, Nat.cast_ofNat]
            ring
    rw [hL, hjtp]
    ring

/-- Integer-exponent sign identity `(-1) ^ j.natAbs = (-1) ^ j` over any field `K`. -/
lemma neg_one_pow_natAbs_eq_zpow {K : Type*} [Field K] (j : ℤ) :
    (-1 : K) ^ j.natAbs = (-1 : K) ^ j := by
  cases j with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow,
      inv_neg, inv_one]

/-- Absolute summability of $\sum_{j \in \mathbb{Z}} (-1)^j q^{A j^2 + B j}$ for
$\lVert q \rVert < 1$, $0 < A$, and $B \in \mathbb{Z}$. -/
theorem summable_norm_pow_quad_add_linear {q : 𝕜} (hq : ‖q‖ < 1) {A : ℕ} (hA : 0 < A) (B : ℤ) :
    Summable fun j : ℤ ↦ ‖(-1 : 𝕜) ^ j * q ^ ((A : ℤ) * j ^ 2 + B * j)‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := Finset.Icc (-B.natAbs : ℤ) B.natAbs) fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hA1 : (1 : ℤ) ≤ (A : ℤ) := by omega
    have hpos : (A : ℤ) * j ^ 2 + B * j ≠ 0 := by
      rcases lt_or_ge j (-B.natAbs : ℤ) with hlt | hge
      · have hj_pos : (0 : ℤ) < -j := by omega
        have hAj : -j ≤ (A : ℤ) * (-j) := le_mul_of_one_le_left hj_pos.le hA1
        have hgt : (0 : ℤ) < (-j) * ((A : ℤ) * (-j) - B) := mul_pos hj_pos (by omega)
        linarith [show (-j) * ((A : ℤ) * (-j) - B) = (A : ℤ) * j ^ 2 + B * j by ring]
      · have hlt2 : (B.natAbs : ℤ) < j := by omega
        have hj_pos : (0 : ℤ) < j := by omega
        have hAj : j ≤ (A : ℤ) * j := le_mul_of_one_le_left hj_pos.le hA1
        have hgt : (0 : ℤ) < j * ((A : ℤ) * j + B) := mul_pos hj_pos (by omega)
        linarith [show j * ((A : ℤ) * j + B) = (A : ℤ) * j ^ 2 + B * j by ring]
    rw [zero_zpow _ hpos, mul_zero, norm_zero]
  · have hqA : ‖q ^ A‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hA.ne'
    have hqB : q ^ B ≠ 0 := zpow_ne_zero B hq0
    refine (summable_norm_jacobi_triple_product_sq hqA hqB).congr fun j ↦ ?_
    congr 1
    calc
      (-1 : 𝕜) ^ j * (q ^ B) ^ j * (q ^ A) ^ (j ^ 2)
          = (-1 : 𝕜) ^ j * (q ^ (B * j) * q ^ ((A : ℤ) * j ^ 2)) := by
              rw [← zpow_natCast q A, ← zpow_mul, ← zpow_mul, mul_assoc]
      _ = (-1 : 𝕜) ^ j * q ^ ((A : ℤ) * j ^ 2 + B * j) := by
          rw [← zpow_add₀ hq0, add_comm (B * j)]

/-- Quadratic theta evaluation via the square-base Jacobi triple product: for all $\lVert q \rVert
< 1$ (including $q = 0$), $0 < A$, and $-A < B < A$,
$\sum_{j \in \mathbb{Z}} (-1)^j q^{A j^2 + B j} =
(q^{2 A}; q^{2 A})_\infty (q^{A - B}; q^{2 A})_\infty (q^{A + B}; q^{2 A})_\infty$. -/
theorem tsum_neg_one_pow_pow_quad_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) {A : ℕ} (hA : 0 < A)
    (B : ℤ) (hB : -(A : ℤ) < B ∧ B < (A : ℤ)) :
    (∑' j : ℤ, (-1 : 𝕜) ^ j * q ^ ((A : ℤ) * j ^ 2 + B * j)) =
      TauCeti.qPochhammerInf (q ^ (2 * A)) (q ^ (2 * A)) *
        TauCeti.qPochhammerInf (q ^ (A - B).toNat) (q ^ (2 * A)) *
        TauCeti.qPochhammerInf (q ^ (A + B).toNat) (q ^ (2 * A)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h2A : 2 * A ≠ 0 := by omega
    have hsub : (A - B).toNat ≠ 0 := by omega
    have hadd : (A + B).toNat ≠ 0 := by omega
    rw [tsum_eq_single (0 : ℤ)]
    · simp [zero_pow h2A, zero_pow hsub, zero_pow hadd]
    · intro j hj
      have hpos : (A : ℤ) * j ^ 2 + B * j ≠ 0 := by
        rcases lt_or_gt_of_ne hj with hjneg | hjpos
        · have hgt : (0 : ℤ) < (-j) * ((A : ℤ) * (-j) - B) :=
            mul_pos (by omega) (by nlinarith)
          linarith [show (-j) * ((A : ℤ) * (-j) - B) = (A : ℤ) * j ^ 2 + B * j by ring]
        · have hgt : (0 : ℤ) < j * ((A : ℤ) * j + B) :=
            mul_pos hjpos (by nlinarith)
          linarith [show j * ((A : ℤ) * j + B) = (A : ℤ) * j ^ 2 + B * j by ring]
      rw [zero_zpow _ hpos, mul_zero]
  · have hqA : ‖q ^ A‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hA.ne'
    have hqB : q ^ B ≠ 0 := zpow_ne_zero B hq0
    have hjtp := tsum_jacobi_triple_product_sq hqA hqB
    have hsq : (q ^ A) ^ 2 = q ^ (2 * A) := by rw [← pow_mul]; ring
    have hsub_eq : (A : ℤ) - B = ((A - B).toNat : ℤ) := by omega
    have hadd_eq : B + (A : ℤ) = ((A + B).toNat : ℤ) := by omega
    have hq_div : q ^ A / q ^ B = q ^ (A - B).toNat := by
      calc
        q ^ A / q ^ B = q ^ ((A : ℤ) - B) := by rw [← zpow_natCast q A, ← zpow_sub₀ hq0]
        _ = q ^ (A - B).toNat := by conv_lhs => rw [hsub_eq, zpow_natCast]
    have hq_mul : q ^ B * q ^ A = q ^ (A + B).toNat := by
      calc
        q ^ B * q ^ A = q ^ (B + (A : ℤ)) := by rw [← zpow_natCast q A, ← zpow_add₀ hq0]
        _ = q ^ (A + B).toNat := by conv_lhs => rw [hadd_eq, zpow_natCast]
    rw [hsq, hq_div, hq_mul] at hjtp
    rw [← hjtp]
    refine tsum_congr fun j ↦ ?_
    calc
      (-1 : 𝕜) ^ j * q ^ ((A : ℤ) * j ^ 2 + B * j)
          = (-1 : 𝕜) ^ j * (q ^ (B * j) * q ^ ((A : ℤ) * j ^ 2)) := by
              rw [← zpow_add₀ hq0, add_comm (B * j)]
      _ = (-1 : 𝕜) ^ j * (q ^ B) ^ j * (q ^ A) ^ (j ^ 2) := by
          rw [← zpow_natCast q A, ← zpow_mul, ← zpow_mul, mul_assoc]

end JacobiTripleProductSq

/-! ### Tannery series limits for $C$, $W$, and $O$ transformations -/

section TannerySeriesLimits

/-- Two-dimensional geometric series summability on $\mathbb{N} \times \mathbb{N}$ for
$0 \le r < 1$. -/
theorem summable_pow_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun p : ℕ × ℕ ↦ r ^ (p.1 + p.2) := by
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hgn : Summable fun n : ℕ ↦ ‖r ^ n‖ :=
    hg.congr fun n ↦ (Real.norm_of_nonneg (pow_nonneg hr0 n)).symm
  exact (summable_mul_of_summable_norm hgn hgn).congr fun p ↦ (pow_add r p.1 p.2).symm

/-- Multi-dimensional geometric series summability on $\mathrm{Fin}\,d \to \mathbb{N}$ for
$0 \le r < 1$. -/
theorem summable_pow_fin_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable fun n : Fin d → ℕ ↦ r ^ (∑ i : Fin d, n i) := by
  induction d with
  | zero => exact .of_finite
  | succ d ih =>
    let e : (Fin d → ℕ) × ℕ ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2
        invFun := fun n ↦ (Fin.init n, n (Fin.last d))
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun n ↦ Fin.snoc_init_self n }
    rw [← e.summable_iff]
    have hg := summable_geometric_of_lt_one hr0 hr1
    have hgn : Summable fun u : ℕ ↦ ‖r ^ u‖ :=
      hg.congr fun u ↦ (Real.norm_of_nonneg (pow_nonneg hr0 u)).symm
    have ihn : Summable fun n : Fin d → ℕ ↦ ‖r ^ (∑ i : Fin d, n i)‖ :=
      ih.congr fun n ↦ (Real.norm_of_nonneg (pow_nonneg hr0 _)).symm
    refine (summable_mul_of_summable_norm ihn hgn).congr fun p ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk, Function.comp_def]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, pow_add]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ (Fin.snoc_castSucc (α := fun _ ↦ ℕ) p.2 p.1 i).symm

/-- Combined geometric series summability on $\mathbb{N} \times \mathbb{N} \times
(\mathrm{Fin}\,d \to \mathbb{N})$ for $0 \le r < 1$. -/
theorem summable_pow_prod_fin_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable fun p : ℕ × ℕ × (Fin d → ℕ) ↦ r ^ (p.1 + p.2.1 + ∑ i : Fin d, p.2.2 i) := by
  have h1 : Summable fun m : ℕ ↦ ‖r ^ m‖ := (summable_geometric_of_lt_one hr0 hr1).congr fun m ↦
    (Real.norm_of_nonneg (pow_nonneg hr0 m)).symm
  have h2 : Summable fun q : ℕ × (Fin d → ℕ) ↦ ‖r ^ (q.1 + ∑ i : Fin d, q.2 i)‖ := by
    have hg := (summable_geometric_of_lt_one hr0 hr1).congr fun k ↦
      (Real.norm_of_nonneg (pow_nonneg hr0 k)).symm
    have hf := (summable_pow_fin_sum hr0 hr1 d).congr fun n ↦
      (Real.norm_of_nonneg (pow_nonneg hr0 _)).symm
    exact (summable_mul_of_summable_norm hg hf).congr fun q ↦ by
      rw [← pow_add, Real.norm_of_nonneg (pow_nonneg hr0 _)]
  exact (summable_mul_of_summable_norm h1 h2).congr fun p ↦ by simp_rw [pow_add]; ring

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private theorem tendsto_tsum_trinomPair_kernel {q : 𝕜} (hq : ‖q‖ < 1)
    (e : ℕ → ℕ → ℕ) (he : ∀ m k, m + k ≤ e m k) (s : ℕ → ℕ)
    {F : ℕ → 𝕜} {M : ℝ} (hF : ∀ k, ‖F k‖ ≤ M) :
    Summable (fun p : ℕ × ℕ ↦
      ‖q ^ e p.1 p.2 * (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (s p.2))⁻¹ *
        F p.2‖) ∧
    Filter.Tendsto
      (fun L : ℕ ↦ ∑ k ∈ Finset.range (L + 1),
        (∑ m ∈ Finset.range (L + 1), q ^ e m k * QAnalogue.qTrinomPair q L m (s k)) * F k)
      Filter.atTop
      (nhds (∑' p : ℕ × ℕ,
        q ^ e p.1 p.2 * (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (s p.2))⁻¹ *
          F p.2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_inv_qPochhammer_le hq
  obtain ⟨B, hB_pos, hB⟩ := exists_norm_qTrinomPair_le hq
  let M' : ℝ := max 0 M
  have hM' : ∀ k, ‖F k‖ ≤ M' := fun k ↦ (hF k).trans (le_max_right 0 M)
  have hbound_inf : Summable (fun p : ℕ × ℕ ↦ (C * C * M') * ‖q‖ ^ (p.1 + p.2)) :=
    (summable_pow_mul (norm_nonneg q) hq).mul_left (C * C * M')
  have hsumm_norm : Summable (fun p : ℕ × ℕ ↦
      ‖q ^ e p.1 p.2 * (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (s p.2))⁻¹ *
        F p.2‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hbound_inf
    rw [norm_mul, norm_mul, norm_pow, mul_inv, norm_mul]
    have hqpow : ‖q‖ ^ e p.1 p.2 ≤ ‖q‖ ^ (p.1 + p.2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (he p.1 p.2)
    calc ‖q‖ ^ e p.1 p.2 * (‖(TauCeti.qPochhammer q q p.1)⁻¹‖ *
            ‖(TauCeti.qPochhammer q q (s p.2))⁻¹‖) * ‖F p.2‖
        ≤ ‖q‖ ^ (p.1 + p.2) * (C * C) * M' := by
          gcongr
          · exact hC p.1
          · exact hC (s p.2)
          · exact hM' p.2
      _ = (C * C * M') * ‖q‖ ^ (p.1 + p.2) := by ring
  let g : ℕ → ℕ × ℕ → 𝕜 := fun L p ↦
    if p.1 ≤ L ∧ p.2 ≤ L then q ^ e p.1 p.2 * QAnalogue.qTrinomPair q L p.1 (s p.2) * F p.2
    else 0
  have hrewrite : ∀ L : ℕ,
      (∑ k ∈ Finset.range (L + 1),
        (∑ m ∈ Finset.range (L + 1), q ^ e m k * QAnalogue.qTrinomPair q L m (s k)) * F k) =
      ∑' p : ℕ × ℕ, g L p := fun L ↦ by
    rw [tsum_eq_sum (s := Finset.range (L + 1) ×ˢ Finset.range (L + 1))]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmL : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [g, hmL, hkL]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      simp [g, show ¬ (p.1 ≤ L ∧ p.2 ≤ L) by omega]
  simp_rw [hrewrite]
  refine ⟨hsumm_norm, tendsto_tsum_of_dominated_convergence
    ((summable_pow_mul (norm_nonneg q) hq).mul_left (B * M')) ?_ ?_⟩
  · intro p
    have htr := ((tendsto_const_nhds (x := q ^ e p.1 p.2)).mul
      (tendsto_qTrinomPair_atTop hq p.1 (s p.2))).mul_const (F p.2)
    refine htr.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max p.1 p.2)] with L hL
    have hp1 : p.1 ≤ L := le_trans (le_max_left _ _) hL
    have hp2 : p.2 ≤ L := le_trans (le_max_right _ _) hL
    simp [g, hp1, hp2]
  · refine Filter.Eventually.of_forall fun L p ↦ ?_
    dsimp only [g]
    split_ifs
    · rw [norm_mul, norm_mul, norm_pow]
      have hqpow : ‖q‖ ^ e p.1 p.2 ≤ ‖q‖ ^ (p.1 + p.2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (he p.1 p.2)
      calc ‖q‖ ^ e p.1 p.2 * ‖QAnalogue.qTrinomPair q (L : ℤ) (p.1 : ℤ) (s p.2 : ℤ)‖ * ‖F p.2‖
          ≤ ‖q‖ ^ (p.1 + p.2) * B * M' := by
            gcongr
            · exact hB (L : ℤ) (p.1 : ℤ) (s p.2 : ℤ)
            · exact hM' p.2
        _ = (B * M') * ‖q‖ ^ (p.1 + p.2) := by ring
    · rw [norm_zero]
      positivity

private lemma add_le_choose_two_add (m k : ℕ) :
    m + k ≤ (m + 1).choose 2 + (m + k + 1).choose 2 := by
  have h1 : ∀ x : ℕ, x ≤ (x + 1).choose 2 := fun x ↦ by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : 2 * x ≤ (x + 1) * x := by
      cases x with
      | zero => simp
      | succ x => nlinarith
    omega
  exact (h1 (m + k)).trans (Nat.le_add_left ((m + k + 1).choose 2) ((m + 1).choose 2))

private lemma add_le_add_sq_add_sq (m k : ℕ) : m + k ≤ (m + k) ^ 2 + k ^ 2 := by
  have h : m + k ≤ (m + k) ^ 2 := Nat.le_self_pow (by decide) (m + k)
  omega

private lemma add_le_two_mul_tri_add (m k : ℕ) :
    m + k ≤ (m + k) * (m + k + 1) + k * (k + 1) := by
  have h : m + k ≤ (m + k) * (m + k + 1) := Nat.le_mul_of_pos_right (m + k) (by omega)
  omega

/-- Absolute summability of the limiting Berkovich $C$-transformation double series for
$\lVert q \rVert < 1$ and uniformly bounded `F : ℕ → 𝕜`. -/
theorem summable_norm_cTransform_mul {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} {M : ℝ}
    (hF : ∀ k, ‖F k‖ ≤ M) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ ((p.1 + 1).choose 2 + (p.1 + p.2 + 1).choose 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)⁻¹ * F p.2‖ :=
  (tendsto_tsum_trinomPair_kernel hq (fun m k ↦ (m + 1).choose 2 + (m + k + 1).choose 2)
    add_le_choose_two_add id hF).1

/-- Tannery limit of Berkovich's $C$-transformation sum $\sum_{k = 0}^L C_{L, k}(q) F_k$ as
$L \to \infty$ for $\lVert q \rVert < 1$ and uniformly bounded `F : ℕ → 𝕜`. -/
theorem tendsto_sum_cTransform_mul {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} {M : ℝ}
    (hF : ∀ k, ‖F k‖ ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ ∑ k ∈ Finset.range (L + 1), QAnalogue.cTransform q L k * F k)
      Filter.atTop
      (nhds (∑' p : ℕ × ℕ,
        q ^ ((p.1 + 1).choose 2 + (p.1 + p.2 + 1).choose 2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)⁻¹ * F p.2)) := by
  have h := (tendsto_tsum_trinomPair_kernel hq
    (fun m k ↦ (m + 1).choose 2 + (m + k + 1).choose 2) add_le_choose_two_add id hF).2
  simpa only [QAnalogue.cTransform_def, id_eq] using h

/-- Absolute summability of the limiting Warnaar $W$-transformation double series for
$\lVert q \rVert < 1$ and uniformly bounded `F : ℕ → 𝕜`. -/
theorem summable_norm_wTransform_mul {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} {M : ℝ}
    (hF : ∀ k, ‖F k‖ ≤ M) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2))⁻¹ * F p.2‖ :=
  (tendsto_tsum_trinomPair_kernel hq (fun m k ↦ (m + k) ^ 2 + k ^ 2)
    add_le_add_sq_add_sq (fun k ↦ 2 * k) hF).1

/-- Tannery limit of Warnaar's $W$-transformation sum $\sum_{k = 0}^L W_{L, k}(q) F_k$ as
$L \to \infty$ for $\lVert q \rVert < 1$ and uniformly bounded `F : ℕ → 𝕜`. -/
theorem tendsto_sum_wTransform_mul {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} {M : ℝ}
    (hF : ∀ k, ‖F k‖ ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ ∑ k ∈ Finset.range (L + 1), QAnalogue.wTransform q L k * F k)
      Filter.atTop
      (nhds (∑' p : ℕ × ℕ,
        q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2))⁻¹ * F p.2)) := by
  have h := (tendsto_tsum_trinomPair_kernel hq (fun m k ↦ (m + k) ^ 2 + k ^ 2)
    add_le_add_sq_add_sq (fun k ↦ 2 * k) hF).2
  simpa only [QAnalogue.wTransform_def, Nat.cast_mul, Nat.cast_ofNat] using h

/-- Absolute summability of the limiting Berkovich–Warnaar odd $O$-transformation double series for
$\lVert q \rVert < 1$ and uniformly bounded `F : ℕ → 𝕜`. -/
theorem summable_norm_oTransform_mul {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} {M : ℝ}
    (hF : ∀ k, ‖F k‖ ≤ M) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))⁻¹ * F p.2‖ :=
  (tendsto_tsum_trinomPair_kernel hq (fun m k ↦ (m + k) * (m + k + 1) + k * (k + 1))
    add_le_two_mul_tri_add (fun k ↦ 2 * k + 1) hF).1

/-- Tannery limit of the odd $O$-transformation sum $\sum_{k = 0}^L O_{L, k}(q) F_k$ as
$L \to \infty$ for $\lVert q \rVert < 1$ and uniformly bounded `F : ℕ → 𝕜`. -/
theorem tendsto_sum_oTransform_mul {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} {M : ℝ}
    (hF : ∀ k, ‖F k‖ ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ ∑ k ∈ Finset.range (L + 1), QAnalogue.oTransform q L k * F k)
      Filter.atTop
      (nhds (∑' p : ℕ × ℕ,
        q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1)) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))⁻¹ * F p.2)) := by
  have h := (tendsto_tsum_trinomPair_kernel hq
    (fun m k ↦ (m + k) * (m + k + 1) + k * (k + 1))
    add_le_two_mul_tri_add (fun k ↦ 2 * k + 1) hF).2
  simpa only [QAnalogue.oTransform_def, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] using h

private lemma exists_norm_sum_qBinomZ_le {q : 𝕜} (hq : ‖q‖ < 1) (B : ℕ) (α : ℤ → 𝕜)
    (v : ℕ → ℤ → ℤ) (u : ℕ → ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ,
      ‖∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * QAnalogue.qBinomZ q (u k) (v k j)‖ ≤ M := by
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := exists_norm_qBinomZ_le hq
  let A₀ : ℝ := ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖α j‖
  refine ⟨A₀ * B₀, by positivity, fun k ↦ ?_⟩
  calc ‖∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * QAnalogue.qBinomZ q (u k) (v k j)‖
      ≤ ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖α j‖ * ‖QAnalogue.qBinomZ q (u k) (v k j)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        simp_rw [norm_mul]
    _ ≤ ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖α j‖ * B₀ := by
        refine Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hB₀ (u k) (v k j)) (norm_nonneg _)
    _ = A₀ * B₀ := by rw [← Finset.sum_mul]

private lemma tendsto_finset_sum_qBinomZ_two_mul_add {q : 𝕜} (hq : ‖q‖ < 1) (B : ℕ) (α : ℤ → 𝕜)
    (e : ℤ → ℕ) (c₁ : ℤ) (c₂ : ℤ → ℤ) :
    Filter.Tendsto
      (fun L : ℕ ↦ ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * q ^ e j * QAnalogue.qBinomZ q (2 * (L : ℤ) + c₁) ((L : ℤ) + c₂ j))
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * q ^ e j)) := by
  have hsum : Filter.Tendsto
      (fun L : ℕ ↦ ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * q ^ e j * QAnalogue.qBinomZ q (2 * (L : ℤ) + c₁) ((L : ℤ) + c₂ j))
      Filter.atTop
      (nhds (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        (α j * q ^ e j) * (TauCeti.qPochhammerInf q q)⁻¹)) :=
    tendsto_finsetSum _ fun j _ ↦
      tendsto_const_nhds.mul (tendsto_qBinomZ_two_mul_add_atTop hq c₁ (c₂ j))
  rwa [← Finset.sum_mul, mul_comm _ (TauCeti.qPochhammerInf q q)⁻¹] at hsum

/-- Analytic Berkovich $C$-transformation identity: if
$F_k = \sum_{j = -B}^B \alpha(j) \binom{k}{\lfloor (k - j) / 2 \rfloor}_q$ for all $k \in
\mathbb{N}$, then for all $\lVert q \rVert < 1$,
$\sum_{m, k \ge 0} \frac{q^{T(m) + T(m + k)}}{(q; q)_m (q; q)_k} F_k =
(q; q)_\infty^{-1} \sum_{j = -B}^B \alpha(j) q^{T(j)}$. -/
theorem tsum_cTransform_eq_inv_qPochhammerInf_mul {q : 𝕜} (hq : ‖q‖ < 1) (B : ℕ)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hF : ∀ k : ℕ, F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * QAnalogue.qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) :
    (∑' p : ℕ × ℕ, q ^ ((p.1 + 1).choose 2 + (p.1 + p.2 + 1).choose 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * q ^ (QAnalogue.triInt j).natAbs := by
  obtain ⟨M, _, hM⟩ := exists_norm_sum_qBinomZ_le hq B α (fun k j ↦ ((k : ℤ) - j) / 2)
    (fun k ↦ (k : ℤ))
  have hF_bd : ∀ k, ‖F k‖ ≤ M := fun k ↦ by rw [hF k]; exact hM k
  have hlim1 := tendsto_sum_cTransform_mul hq hF_bd
  have hlim2 := (tendsto_finset_sum_qBinomZ_two_mul_add hq B α (fun j ↦ (QAnalogue.triInt j).natAbs)
    1 (fun j ↦ -j)).congr fun L ↦ by
      simp_rw [← sub_eq_add_neg]
      exact (QAnalogue.sum_cTransform_mul_sum q L B α F fun k _ ↦ hF k).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Iterated-sum form of the analytic Berkovich $C$-transformation identity. -/
theorem tsum_cTransform_iter_eq_inv_qPochhammerInf_mul {q : 𝕜} (hq : ‖q‖ < 1) (B : ℕ)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hF : ∀ k : ℕ, F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * QAnalogue.qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) :
    (∑' m : ℕ, ∑' k : ℕ, q ^ ((m + 1).choose 2 + (m + k + 1).choose 2) *
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q k)⁻¹ * F k) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * q ^ (QAnalogue.triInt j).natAbs := by
  obtain ⟨M, _, hM⟩ := exists_norm_sum_qBinomZ_le hq B α (fun k j ↦ ((k : ℤ) - j) / 2)
    (fun k ↦ (k : ℤ))
  have hF_bd : ∀ k, ‖F k‖ ≤ M := fun k ↦ by rw [hF k]; exact hM k
  have hs := (summable_norm_cTransform_mul hq hF_bd).of_norm
  exact hs.tsum_prod.symm.trans (tsum_cTransform_eq_inv_qPochhammerInf_mul hq B α F hF)

/-- Analytic Warnaar $W$-transformation identity: if
$F_k = \sum_{j = -B}^B \alpha(j) \binom{2 k}{k - j}_q$ for all $k \in \mathbb{N}$, then for all
$\lVert q \rVert < 1$,
$\sum_{m, k \ge 0} \frac{q^{(m + k)^2 + k^2}}{(q; q)_m (q; q)_{2 k}} F_k =
(q; q)_\infty^{-1} \sum_{j = -B}^B \alpha(j) q^{2 j^2}$. -/
theorem tsum_wTransform_eq_inv_qPochhammerInf_mul {q : 𝕜} (hq : ‖q‖ < 1) (B : ℕ)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hF : ∀ k : ℕ, F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * QAnalogue.qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) :
    (∑' p : ℕ × ℕ, q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2))⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * q ^ (2 * j * j).natAbs := by
  obtain ⟨M, _, hM⟩ := exists_norm_sum_qBinomZ_le hq B α (fun k j ↦ (k : ℤ) - j)
    (fun k ↦ 2 * (k : ℤ))
  have hF_bd : ∀ k, ‖F k‖ ≤ M := fun k ↦ by rw [hF k]; exact hM k
  have hlim1 := tendsto_sum_wTransform_mul hq hF_bd
  have hlim2 := (tendsto_finset_sum_qBinomZ_two_mul_add hq B α (fun j ↦ (2 * j * j).natAbs)
    0 (fun j ↦ -(2 * j))).congr fun L ↦ by
      simp_rw [add_zero, ← sub_eq_add_neg]
      exact (QAnalogue.sum_wTransform_mul_sum q L B α F fun k _ ↦ hF k).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Iterated-sum form of the analytic Warnaar $W$-transformation identity. -/
theorem tsum_wTransform_iter_eq_inv_qPochhammerInf_mul {q : 𝕜} (hq : ‖q‖ < 1) (B : ℕ)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hF : ∀ k : ℕ, F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * QAnalogue.qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) :
    (∑' m : ℕ, ∑' k : ℕ, q ^ ((m + k) ^ 2 + k ^ 2) *
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (2 * k))⁻¹ * F k) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * q ^ (2 * j * j).natAbs := by
  obtain ⟨M, _, hM⟩ := exists_norm_sum_qBinomZ_le hq B α (fun k j ↦ (k : ℤ) - j)
    (fun k ↦ 2 * (k : ℤ))
  have hF_bd : ∀ k, ‖F k‖ ≤ M := fun k ↦ by rw [hF k]; exact hM k
  have hs := (summable_norm_wTransform_mul hq hF_bd).of_norm
  exact hs.tsum_prod.symm.trans (tsum_wTransform_eq_inv_qPochhammerInf_mul hq B α F hF)

/-- Analytic Berkovich–Warnaar odd $O$-transformation identity: if
$F_k = \sum_{j = -B}^B \alpha(j) \binom{2 k + 1}{k - j}_q$ for all $k \in \mathbb{N}$, then for
all $\lVert q \rVert < 1$,
$\sum_{m, k \ge 0} \frac{q^{2 T(m + k) + 2 T(k)}}{(q; q)_m (q; q)_{2 k + 1}} F_k =
(q; q)_\infty^{-1} \sum_{j = -B}^B \alpha(j) q^{2 j^2 + 2 j}$. -/
theorem tsum_oTransform_eq_inv_qPochhammerInf_mul {q : 𝕜} (hq : ‖q‖ < 1) (B : ℕ)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hF : ∀ k : ℕ, F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * QAnalogue.qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) :
    (∑' p : ℕ × ℕ, q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * q ^ (4 * (QAnalogue.triInt j).natAbs) := by
  obtain ⟨M, _, hM⟩ := exists_norm_sum_qBinomZ_le hq B α (fun k j ↦ (k : ℤ) - j)
    (fun k ↦ 2 * (k : ℤ) + 1)
  have hF_bd : ∀ k, ‖F k‖ ≤ M := fun k ↦ by rw [hF k]; exact hM k
  have hlim1 := tendsto_sum_oTransform_mul hq hF_bd
  have hlim2 := (tendsto_finset_sum_qBinomZ_two_mul_add hq B α
    (fun j ↦ 4 * (QAnalogue.triInt j).natAbs) 0 (fun j ↦ -(2 * j + 1))).congr fun L ↦ by
      simp_rw [add_zero, show ∀ j : ℤ, (L : ℤ) + -(2 * j + 1) = (L : ℤ) - 2 * j - 1 from
        fun j ↦ by ring]
      exact (QAnalogue.sum_oTransform_mul_sum q L B α F fun k _ ↦ hF k).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Iterated-sum form of the analytic Berkovich–Warnaar odd $O$-transformation identity. -/
theorem tsum_oTransform_iter_eq_inv_qPochhammerInf_mul {q : 𝕜} (hq : ‖q‖ < 1) (B : ℕ)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hF : ∀ k : ℕ, F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * QAnalogue.qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) :
    (∑' m : ℕ, ∑' k : ℕ, q ^ ((m + k) * (m + k + 1) + k * (k + 1)) *
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (2 * k + 1))⁻¹ * F k) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * q ^ (4 * (QAnalogue.triInt j).natAbs) := by
  obtain ⟨M, _, hM⟩ := exists_norm_sum_qBinomZ_le hq B α (fun k j ↦ (k : ℤ) - j)
    (fun k ↦ 2 * (k : ℤ) + 1)
  have hF_bd : ∀ k, ‖F k‖ ≤ M := fun k ↦ by rw [hF k]; exact hM k
  have hs := (summable_norm_oTransform_mul hq hF_bd).of_norm
  exact hs.tsum_prod.symm.trans (tsum_oTransform_eq_inv_qPochhammerInf_mul hq B α F hF)

end TannerySeriesLimits

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `QSeries.tsum_jacobi_triple_product_sq` on $\mathbb{C}$ at
$(q, z) = (1 / 2, 1 / 3)$ together with nonvanishing of its sum. -/
theorem tsum_jacobi_triple_product_sq_witness :
    (∑' j : ℤ, (-1 : ℂ) ^ j * (1 / 3 : ℂ) ^ j * (1 / 2 : ℂ) ^ (j ^ 2)) =
      TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) *
        TauCeti.qPochhammerInf (3 / 2 : ℂ) (1 / 4) *
        TauCeti.qPochhammerInf (1 / 6 : ℂ) (1 / 4) ∧
      (∑' j : ℤ, (-1 : ℂ) ^ j * (1 / 3 : ℂ) ^ j * (1 / 2 : ℂ) ^ (j ^ 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hz : (1 / 3 : ℂ) ≠ 0 := by norm_num
  have h14 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have h16 : ‖(1 / 6 : ℂ)‖ < 1 := by norm_num
  have heq := tsum_jacobi_triple_product_sq hq hz
  rw [show (1 / 2 : ℂ) ^ 2 = 1 / 4 by norm_num,
    show (1 / 2 : ℂ) / (1 / 3) = 3 / 2 by norm_num,
    show (1 / 3 : ℂ) * (1 / 2) = 1 / 6 by norm_num] at heq
  refine ⟨heq, heq ▸ mul_ne_zero (mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h14 h14) ?_)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h14 h16)⟩
  refine TauCeti.qPochhammerInf_ne_zero h14 fun k hk ↦ ?_
  rcases k with _ | k
  · norm_num at hk
  · have hnorm := congrArg norm hk
    have hlt : ‖(3 / 2 : ℂ) * (1 / 4 : ℂ) ^ (k + 1)‖ < 1 := by
      rw [norm_mul, norm_pow, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num,
        show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      have hpow : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1) (Nat.succ_pos k)
      linarith
    rw [hnorm, norm_one] at hlt
    exact lt_irrefl 1 hlt

/-- Sharpness of $z \ne 0$ in `QSeries.tsum_jacobi_triple_product_sq`: at $q = 1 / 2$ and $z = 0$
on $\mathbb{R}$, the left-hand sum equals $1$ while the right-hand product equals
$(1/4; 1/4)_\infty < 1$. -/
theorem not_tsum_jacobi_triple_product_sq_zero_left :
    (∑' j : ℤ, (-1 : ℝ) ^ j * (0 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j ^ 2)) ≠
      TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) *
        TauCeti.qPochhammerInf ((1 / 2 : ℝ) / 0) ((1 / 2 : ℝ) ^ 2) *
        TauCeti.qPochhammerInf ((0 : ℝ) * (1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 2) := by
  have hlhs : (∑' j : ℤ, (-1 : ℝ) ^ j * (0 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j ^ 2)) = 1 := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro j hj
      rw [zero_zpow j hj, mul_zero, zero_mul]
  have hrhs_lt : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) < 1 := by
    have h14 : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
    have hpos : 0 < TauCeti.qPochhammerInf ((1 / 4 : ℝ) * (1 / 4) ^ 1) (1 / 4) :=
      qPochhammerInf_pos_of_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul h14 (1 / 4 : ℝ) 1
    have hle : TauCeti.qPochhammerInf ((1 / 4 : ℝ) * (1 / 4) ^ 1) (1 / 4) ≤ 1 := by
      have hq4 : 0 ≤ (1 / 4 : ℝ) := by norm_num
      have ht :
          Filter.Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer ((1 / 4 : ℝ) * (1 / 4) ^ 1) (1 / 4) m)
            Filter.atTop (nhds (TauCeti.qPochhammerInf ((1 / 4 : ℝ) * (1 / 4) ^ 1) (1 / 4))) :=
        TauCeti.tendsto_qPochhammer h14 _
      refine le_of_tendsto ht (Filter.Eventually.of_forall fun m ↦ ?_)
      induction m with
      | zero => simp
      | succ m ih =>
        rw [TauCeti.qPochhammer_succ]
        have hpow_le : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ hq4 (by norm_num)
        have hpow_ge : 0 ≤ (1 / 4 : ℝ) ^ m := pow_nonneg hq4 m
        have hfac_nonneg : 0 ≤ 1 - (1 / 4 : ℝ) * (1 / 4) ^ 1 * (1 / 4) ^ m := by linarith
        exact (mul_le_mul_of_nonneg_right ih hfac_nonneg).trans (by linarith)
    rw [hfac, TauCeti.qPochhammer_one]
    nlinarith
  rw [hlhs, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_zero, zero_mul,
    TauCeti.qPochhammerInf_zero_left, mul_one, mul_one]
  exact ne_of_gt hrhs_lt

/-- Concrete non-vacuity witness for `QSeries.tsum_wTransform_eq_inv_qPochhammerInf_mul` at
$q = 0$, $B = 0$, and $\alpha(0) = 1$, where both sides evaluate to $1$. -/
theorem tsum_wTransform_witness :
    (∑' p : ℕ × ℕ, (0 : ℂ) ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
        (TauCeti.qPochhammer (0 : ℂ) 0 p.1 * TauCeti.qPochhammer (0 : ℂ) 0 (2 * p.2))⁻¹ *
        QAnalogue.qBinomZ (0 : ℂ) (2 * (p.2 : ℤ)) (p.2 : ℤ)) = 1 := by
  have hq : ‖(0 : ℂ)‖ < 1 := by norm_num
  let α : ℤ → ℂ := fun j ↦ if j = 0 then 1 else 0
  let F : ℕ → ℂ := fun k ↦ QAnalogue.qBinomZ (0 : ℂ) (2 * (k : ℤ)) (k : ℤ)
  have hF : ∀ k : ℕ, F k = ∑ j ∈ Finset.Icc (-(0 : ℤ)) (0 : ℤ),
      α j * QAnalogue.qBinomZ (0 : ℂ) (2 * (k : ℤ)) ((k : ℤ) - j) := fun k ↦ by
    simp [α, F]
  have heq := tsum_wTransform_eq_inv_qPochhammerInf_mul hq 0 α F hF
  simpa [α, F] using heq

/-- Sharpness of $\lVert q \rVert < 1$ in `QSeries.tendsto_qBinom_atTop`: at $q = 1 \in \mathbb{R}$
and $m = 1$, $\binom{L}{1}_1 = L$ diverges as $L \to \infty$ rather than converging to
$(1; 1)_1^{-1}$. -/
theorem not_tendsto_qBinom_atTop_one :
    ¬ Filter.Tendsto (fun L : ℕ ↦ QAnalogue.qBinom (1 : ℝ) L 1) Filter.atTop
      (nhds (TauCeti.qPochhammer (1 : ℝ) 1 1)⁻¹) := by
  intro h
  have heq : (fun L : ℕ ↦ QAnalogue.qBinom (1 : ℝ) L 1) = fun L : ℕ ↦ (L : ℝ) := by
    funext L
    rw [QAnalogue.qBinom_one_left, Nat.choose_one_right]
  rw [heq] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (h.eventually (Metric.ball_mem_nhds (TauCeti.qPochhammer (1 : ℝ) 1 1)⁻¹ one_pos))
  let K : ℕ := max N (Nat.ceil (|(TauCeti.qPochhammer (1 : ℝ) 1 1)⁻¹| + 2))
  have hball := hN K (le_max_left _ _)
  rw [Real.dist_eq] at hball
  have hle : (K : ℝ) ≤ |(TauCeti.qPochhammer (1 : ℝ) 1 1)⁻¹| + 1 := by
    linarith [(abs_lt.mp hball).2, le_abs_self (TauCeti.qPochhammer (1 : ℝ) 1 1)⁻¹]
  have hge : |(TauCeti.qPochhammer (1 : ℝ) 1 1)⁻¹| + 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N _)
  linarith

end Witnesses

end QSeries
