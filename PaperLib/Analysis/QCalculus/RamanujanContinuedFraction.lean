module

public import PaperLib.Analysis.QCalculus.RogersRamanujan
public import Mathlib.Algebra.ContinuedFractions.Basic
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Symmetric Heine Transformations and Ramanujan's General Continued Fraction

Foundational development of Heine's fourth and fifth ${}_2\phi_1$ transformations, confluent
${}_2\phi_1$ limits, Ramanujan's $q$-series $G(a, \lambda; b, q)$ and its denominator-cleared
counterpart $F(a, \lambda; b, q)$, their three-term contiguous relations, and the convergence of
Ramanujan's general continued fraction over any complete normed field:

1. **Symmetric Heine transformations**: Heine's fourth and fifth ${}_2\phi_1$ transformations
   obtained by upper-parameter symmetry from Heine's first and second transformations.
2. **Confluent ${}_2\phi_1$ limit and Ramanujan's $q$-series**: dominated convergence for the
   confluent limit $\tau \to 0$ of ${}_2\phi_1(-q x / \tau, \beta; c; q, \tau)$, specializing to
   Ramanujan's series $G(a, \lambda; b, q)$, its shift identity, and the Rogers--Ramanujan
   specializations.
3. **Denominator-cleared series $F(a, \lambda; b, q)$ and contiguous identities**: the
   singularity-free series $F(a, \lambda; b, q)$ agreeing with
   $(-b q; q)_\infty G(a, \lambda; b, q)$ away from denominator zeros, its two exact three-term
   contiguous relations, and its limit as $(a, \lambda, b) \to (0, 0, 0)$.
4. **Ramanujan's general continued fraction**: the generalized continued fraction
   `GenContFract.ramanujanCF a lam b q`, its continuant recurrences, convergence of its numerators
   and denominators to $F(a q, \lambda q; b, q)$ and $F(a, \lambda; b, q)$, convergence of its
   convergents to $G(a q, \lambda q; b, q) / G(a, \lambda; b, q)$, and concrete non-vacuity
   witnesses on $\mathbb{R}$.

All results are proved under standard Lean axioms.

## Main declarations

* `QCalculus.heine_fourth_transform`, `QCalculus.heine_fifth_transform`.
* `QCalculus.tendsto_phi21_confluent`, `QCalculus.ramanujanG`, `QCalculus.ramanujanG_def`,
  `QCalculus.summable_norm_ramanujanG_term`, `QCalculus.summable_ramanujanG_term`,
  `QCalculus.ramanujanG_shift`, `QCalculus.ramanujanG_zero_one_zero`,
  `QCalculus.ramanujanG_zero_self_zero`, `QCalculus.ramanujanG_zero_left_zero_right`,
  `QCalculus.tendsto_phi21_ramanujanG`.
* `QCalculus.ramanujanF`, `QCalculus.ramanujanF_def`, `QCalculus.summable_norm_ramanujanF_term`,
  `QCalculus.summable_ramanujanF_term`, `QCalculus.ramanujanF_eq_qPochhammerInf_mul_ramanujanG`,
  `QCalculus.ramanujanF_zero_third`, `QCalculus.ramanujanF_sub_shift`,
  `QCalculus.ramanujanF_shift_sub`, `QCalculus.tendsto_ramanujanF_zero`.
* `GenContFract.ramanujanCFCoeff`, `GenContFract.ramanujanCF`,
  `GenContFract.tendsto_nums_ramanujanCF`, `GenContFract.tendsto_dens_ramanujanCF`,
  `GenContFract.tendsto_convs_ramanujanCF_F`, `GenContFract.tendsto_convs_ramanujanCF`,
  `GenContFract.tendsto_convs_ramanujanCF_rogersRamanujan_witness`,
  `GenContFract.tendsto_convs_ramanujanCF_generic_witness`.

## References

* Kiyoshi Sogo, *Divergent series in Gauss's diary and their extensions*, arXiv:2601.08456
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Symmetric Heine transformations -/

section HeineSymmetric

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Heine's fourth ${}_2\phi_1$ transformation over any complete normed field `𝕜`, obtained by
swapping the upper parameters in Heine's first transformation:
$${}_2\phi_1(a, b; c; q, z) = \frac{(a; q)_\infty (b z; q)_\infty}{(c; q)_\infty (z; q)_\infty}
\,{}_2\phi_1(c / a, z; b z; q, a).$$ -/
theorem heine_fourth_transform {a : 𝕜} (b : 𝕜) {c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hc : ∀ k : ℕ, c * q ^ k ≠ 1)
    (hbz : ∀ k : ℕ, b * z * q ^ k ≠ 1) :
    phi21 a b c q z =
      (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (b * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        phi21 (c / a) z (b * z) q a := by
  rw [phi21_comm]
  exact heine_first_transform b hq hz ha ha0 hc hbz

/-- Heine's fifth ${}_2\phi_1$ transformation over any complete normed field `𝕜`, obtained by
swapping the upper parameters in Heine's second transformation:
$${}_2\phi_1(a, b; c; q, z) =
  \frac{(c / a; q)_\infty (a z; q)_\infty}{(c; q)_\infty (z; q)_\infty}
  \,{}_2\phi_1(a b z / c, a; a z; q, c / a).$$ -/
theorem heine_fifth_transform {a : 𝕜} (b : 𝕜) {c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hca : ‖c / a‖ < 1) (hc0 : c ≠ 0)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (hbz : ∀ k : ℕ, b * z * q ^ k ≠ 1) :
    phi21 a b c q z =
      (TauCeti.qPochhammerInf (c / a) q * TauCeti.qPochhammerInf (a * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        phi21 (a * b * z / c) a (a * z) q (c / a) := by
  rw [phi21_comm]
  simpa only [mul_comm b a] using heine_second_transform b hq hz ha ha0 hca hc0 hc hbz

end HeineSymmetric

/-! ### Confluent ${}_2\phi_1$ limit and Ramanujan's $q$-series -/

section RamanujanSeries

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_qPochhammer_le' {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (n : ℕ) :
    ‖TauCeti.qPochhammer a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  rw [TauCeti.qPochhammer_def, norm_prod]
  have hle : ∏ k ∈ Finset.range n, ‖1 - a * q ^ k‖ ≤
      ∏ k ∈ Finset.range n, Real.exp (‖a‖ * ‖q‖ ^ k) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    calc ‖1 - a * q ^ k‖ ≤ ‖(1 : 𝕜)‖ + ‖a * q ^ k‖ := norm_sub_le 1 _
      _ = 1 + ‖a‖ * ‖q‖ ^ k := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ Real.exp (‖a‖ * ‖q‖ ^ k) := by linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ k)]
  refine hle.trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [← Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range n, ‖q‖ ^ k ≤ (1 - ‖q‖)⁻¹ := by
    have hgs := summable_geometric_of_lt_one (norm_nonneg q) hq
    rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq]
    exact hgs.sum_le_tsum (Finset.range n) (fun _ _ ↦ pow_nonneg (norm_nonneg q) _)
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsum (norm_nonneg a)

private lemma norm_qPochhammerInf_mul_pow_le' {q : 𝕜} (hq : ‖q‖ < 1) (c : 𝕜) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (c * q ^ n) q‖ ≤
      (1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) := by
  have hcn : ‖c * q ^ n‖ ≤ ‖c‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)
  have h1 : ‖1 - c * q ^ n‖ ≤ 1 + ‖c‖ :=
    (norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖c * q ^ n‖ / (1 - ‖q‖) ≤ ‖c‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hcn) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (c * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma norm_inv_qPochhammer_le' [CompleteSpace 𝕜] {c q : 𝕜} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    ‖(TauCeti.qPochhammer c q n)⁻¹‖ ≤
      (1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf c q‖ := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n
  have hinv : (TauCeti.qPochhammer c q n)⁻¹ =
      TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammerInf c q := by
    rw [hfac]
    field_simp [left_ne_zero_of_mul (hfac ▸ hc), right_ne_zero_of_mul (hfac ▸ hc)]
  rw [hinv, norm_div]
  exact div_le_div_of_nonneg_right (norm_qPochhammerInf_mul_pow_le' hq c n) (norm_nonneg _)

private lemma summable_tri_pow_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℝ) (hM : 0 ≤ M) :
    Summable fun n : ℕ ↦ r ^ (n * (n + 1) / 2) * M ^ n := by
  have htend : Filter.Tendsto (fun K : ℕ ↦ r ^ K * M) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const M
  rcases (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists with ⟨K, hK⟩
  have hgeo : Summable fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hgeo ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * K)] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : K * n ≤ n * (n + 1) / 2 := by
    have h2 : 2 * (K * n) ≤ n * (n + 1) := by nlinarith
    omega
  have hrpow : r ^ (n * (n + 1) / 2) ≤ (r ^ K) ^ n := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hr0 hr1.le hexp
  calc r ^ (n * (n + 1) / 2) * M ^ n ≤ (r ^ K) ^ n * M ^ n :=
        mul_le_mul_of_nonneg_right hrpow (pow_nonneg hM n)
    _ = (r ^ K * M) ^ n := (mul_pow _ _ n).symm
    _ ≤ ((1 : ℝ) / 2) ^ n := pow_le_pow_left₀ (by positivity) hK.le n

private lemma tri_succ (m : ℕ) : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have h : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma tri_add_self (n : ℕ) : n * (n + 1) / 2 + n = n * (n + 3) / 2 := by
  have h : n * (n + 3) = n * (n + 1) + 2 * n := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma tri_add_tri_pred (n : ℕ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have h2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have hmul : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2
    have hsq : m * (m + 1) + (m + 1) = (m + 1) ^ 2 := by ring
    rw [hsub, show m + 1 + 1 = m + 2 from rfl, tri_succ, show (m + 1) * m = m * (m + 1) by ring]
    omega

private lemma sum_range_succ_eq_tri (n : ℕ) :
    ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, show m + 1 + 1 = m + 2 from rfl, tri_succ]

private lemma tendsto_prod_range {α : Type*} {l : Filter α} {f : ℕ → α → 𝕜} {g : ℕ → 𝕜}
    (n : ℕ) (h : ∀ k < n, Filter.Tendsto (f k) l (nhds (g k))) :
    Filter.Tendsto (fun x ↦ ∏ k ∈ Finset.range n, f k x) l (nhds (∏ k ∈ Finset.range n, g k)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)).mul (h m (Nat.lt_succ_self m))

private lemma prod_add_mul_pow_eq (x q τ : 𝕜) (hτ : τ ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (-q * x / τ) q n * τ ^ n =
      ∏ k ∈ Finset.range n, (τ + x * q ^ (k + 1)) := by
  have hpow : τ ^ n = ∏ _k ∈ Finset.range n, τ := by rw [Finset.prod_const, Finset.card_range]
  rw [TauCeti.qPochhammer_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ']
  field_simp [hτ]
  ring

private lemma prod_mul_pow_succ_eq (x q : 𝕜) (n : ℕ) :
    ∏ k ∈ Finset.range n, (x * q ^ (k + 1)) = q ^ (n * (n + 1) / 2) * x ^ n := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
    sum_range_succ_eq_tri, mul_comm]

/-- General confluent limit of ${}_2\phi_1(-q x / \tau, \beta; c; q, \tau)$ as $\tau \to 0$
along $\tau \ne 0$ over any complete normed field `𝕜`:
$$\lim_{\tau \to 0} {}_2\phi_1(-q x / \tau, \beta; c; q, \tau)
  = \sum_{n=0}^\infty \frac{q^{n(n+1)/2}}{(q; q)_n} \frac{(\beta; q)_n}{(c; q)_n} x^n.$$ -/
theorem tendsto_phi21_confluent [CompleteSpace 𝕜] (x β : 𝕜) {c q : 𝕜} (hq : ‖q‖ < 1)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) :
    Filter.Tendsto (fun τ : 𝕜 ↦ phi21 (-q * x / τ) β c q τ)
      (nhdsWithin 0 {(0 : 𝕜)}ᶜ)
      (nhds (∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        (TauCeti.qPochhammer β q n / TauCeti.qPochhammer c q n) * x ^ n)) := by
  have hqq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hc_inf := TauCeti.qPochhammerInf_ne_zero hq hc
  let Cβ : ℝ := Real.exp (‖β‖ / (1 - ‖q‖))
  let Cq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let Cc : ℝ := (1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf c q‖
  have hCβ : 0 ≤ Cβ := Real.exp_nonneg _
  have hCq : 0 ≤ Cq := by positivity
  have hCc : 0 ≤ Cc := by positivity
  have htend_xq : Filter.Tendsto (fun k : ℕ ↦ ‖x‖ * ‖q‖ ^ (k + 1)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, mul_zero] using h1.const_mul ‖x‖
  rcases (htend_xq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists with ⟨K, hK⟩
  have hK_all : ∀ k ≥ K, ‖x‖ * ‖q‖ ^ (k + 1) ≤ 1 / 4 := by
    intro k hk
    have hpow : ‖q‖ ^ (k + 1) ≤ ‖q‖ ^ (K + 1) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.add_le_add_right hk 1)
    exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg x)).trans hK.le
  let M : ℝ := max (3 / 4) (1 / 2 + ‖x‖)
  have hR_ge : (1 : ℝ) ≤ M / (3 / 4) := by rw [one_le_div (by norm_num)]; exact le_max_left _ _
  let bound : ℕ → ℝ := fun n ↦ (Cβ * Cq * Cc * (M / (3 / 4)) ^ K) * ((3 : ℝ) / 4) ^ n
  have hbound_sum : Summable bound :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hF_eq : (fun τ : 𝕜 ↦ phi21 (-q * x / τ) β c q τ) =
      fun τ ↦ ∑' n : ℕ, TauCeti.qPochhammer (-q * x / τ) q n * TauCeti.qPochhammer β q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n) * τ ^ n := by
    funext τ; exact phi21_eq_tsum _ _ _ _ _
  rw [hF_eq]
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
  · have hprod_tend : Filter.Tendsto (fun τ : 𝕜 ↦ ∏ k ∈ Finset.range n, (τ + x * q ^ (k + 1)))
        (nhdsWithin 0 {(0 : 𝕜)}ᶜ) (nhds (∏ k ∈ Finset.range n, ((0 : 𝕜) + x * q ^ (k + 1)))) :=
      tendsto_prod_range n fun k _ ↦
        (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    have ht0 : Filter.Tendsto (fun τ : 𝕜 ↦
        (∏ k ∈ Finset.range n, (τ + x * q ^ (k + 1))) *
          (TauCeti.qPochhammer β q n / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n)))
        (nhdsWithin 0 {(0 : 𝕜)}ᶜ)
        (nhds (q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
          (TauCeti.qPochhammer β q n / TauCeti.qPochhammer c q n) * x ^ n)) := by
      have hval : (∏ k ∈ Finset.range n, ((0 : 𝕜) + x * q ^ (k + 1))) *
            (TauCeti.qPochhammer β q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n)) =
          q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
            (TauCeti.qPochhammer β q n / TauCeti.qPochhammer c q n) * x ^ n := by
        simp only [zero_add, prod_mul_pow_succ_eq]; ring
      rw [← hval]
      exact hprod_tend.mul_const _
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [← prod_add_mul_pow_eq x q τ hτ n]; ring
  · have hmem : Metric.ball (0 : 𝕜) (1 / 2) ∈ nhds (0 : 𝕜) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with τ hτ_ball hτ_ne n
    have hτ_lt : ‖τ‖ < 1 / 2 := mem_ball_zero_iff.mp hτ_ball
    have hrew : TauCeti.qPochhammer (-q * x / τ) q n * TauCeti.qPochhammer β q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n) * τ ^ n =
        (∏ k ∈ Finset.range n, (τ + x * q ^ (k + 1))) * TauCeti.qPochhammer β q n *
          (TauCeti.qPochhammer q q n)⁻¹ * (TauCeti.qPochhammer c q n)⁻¹ := by
      rw [← prod_add_mul_pow_eq x q τ hτ_ne n]; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_prod]
    have hprod_le : ∏ k ∈ Finset.range n, ‖τ + x * q ^ (k + 1)‖ ≤
        (M / (3 / 4)) ^ K * ((3 : ℝ) / 4) ^ n := by
      have hfactor : ∀ k ∈ Finset.range n, ‖τ + x * q ^ (k + 1)‖ ≤
          (if k < K then M / (3 / 4) else 1) * ((3 : ℝ) / 4) := by
        intro k _
        have htri : ‖τ + x * q ^ (k + 1)‖ ≤ 1 / 2 + ‖x‖ * ‖q‖ ^ (k + 1) := by
          calc ‖τ + x * q ^ (k + 1)‖ ≤ ‖τ‖ + ‖x * q ^ (k + 1)‖ := norm_add_le _ _
            _ ≤ 1 / 2 + ‖x‖ * ‖q‖ ^ (k + 1) := by rw [norm_mul, norm_pow]; linarith
        split_ifs with hk
        · have hle : 1 / 2 + ‖x‖ * ‖q‖ ^ (k + 1) ≤ M := by
            have hx1 : ‖x‖ * ‖q‖ ^ (k + 1) ≤ ‖x‖ :=
              mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq.le)
            exact (by linarith : 1 / 2 + ‖x‖ * ‖q‖ ^ (k + 1) ≤ 1 / 2 + ‖x‖).trans
              (le_max_right _ _)
          rw [div_mul_cancel₀ _ (by norm_num)]
          exact htri.trans hle
        · rw [one_mul]
          exact htri.trans (by linarith [hK_all k (Nat.not_lt.mp hk)])
      calc ∏ k ∈ Finset.range n, ‖τ + x * q ^ (k + 1)‖
          ≤ ∏ k ∈ Finset.range n, ((if k < K then M / (3 / 4) else 1) * ((3 : ℝ) / 4)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor
        _ = (∏ k ∈ Finset.range n, if k < K then M / (3 / 4) else 1) * ((3 : ℝ) / 4) ^ n := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ ≤ (M / (3 / 4)) ^ K * ((3 : ℝ) / 4) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc ∏ k ∈ Finset.range n, (if k < K then M / (3 / 4) else 1)
                = ∏ _k ∈ (Finset.range n).filter (· < K), (M / (3 / 4)) := by
                  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
              _ = (M / (3 / 4)) ^ ((Finset.range n).filter (· < K)).card := Finset.prod_const _
              _ ≤ (M / (3 / 4)) ^ K := by
                  refine pow_le_pow_right₀ hR_ge ?_
                  have hsub : (Finset.range n).filter (· < K) ⊆ Finset.range K :=
                    fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    have h1 := norm_qPochhammer_le' hq β n
    have h2 := norm_inv_qPochhammer_le' hq hqq_inf n
    have h3 := norm_inv_qPochhammer_le' hq hc_inf n
    calc (∏ k ∈ Finset.range n, ‖τ + x * q ^ (k + 1)‖) * ‖TauCeti.qPochhammer β q n‖ *
          ‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer c q n)⁻¹‖
        ≤ ((M / (3 / 4)) ^ K * ((3 : ℝ) / 4) ^ n) * Cβ * Cq * Cc := by gcongr
      _ = bound n := by simp only [bound]; ring

/-- Ramanujan's $q$-series
$$G(a, \lambda; b, q) = \sum_{n=0}^\infty \frac{q^{n(n+1)/2}}{(q; q)_n}
  \frac{\prod_{k=0}^{n-1} (a + \lambda q^k)}{(-b q; q)_n}.$$ -/
noncomputable def ramanujanG (a lam b q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
    ((∏ k ∈ Finset.range n, (a + lam * q ^ k)) / TauCeti.qPochhammer (-b * q) q n)

/-- Defining series representation of `QCalculus.ramanujanG`. -/
theorem ramanujanG_def (a lam b q : 𝕜) :
    ramanujanG a lam b q =
      ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        ((∏ k ∈ Finset.range n, (a + lam * q ^ k)) / TauCeti.qPochhammer (-b * q) q n) := by
  rfl

private lemma norm_prod_add_mul_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (a lam : 𝕜) (n : ℕ) :
    ‖∏ k ∈ Finset.range n, (a + lam * q ^ k)‖ ≤ (‖a‖ + ‖lam‖) ^ n := by
  rw [norm_prod]
  calc ∏ k ∈ Finset.range n, ‖a + lam * q ^ k‖
      ≤ ∏ _k ∈ Finset.range n, (‖a‖ + ‖lam‖) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        calc ‖a + lam * q ^ k‖ ≤ ‖a‖ + ‖lam * q ^ k‖ := norm_add_le _ _
          _ = ‖a‖ + ‖lam‖ * ‖q‖ ^ k := by rw [norm_mul, norm_pow]
          _ ≤ ‖a‖ + ‖lam‖ := by
            linarith [mul_le_of_le_one_right (norm_nonneg lam)
              (pow_le_one₀ (norm_nonneg q) hq.le : ‖q‖ ^ k ≤ 1)]
    _ = (‖a‖ + ‖lam‖) ^ n := by rw [Finset.prod_const, Finset.card_range]

/-- Absolute summability of the series defining `QCalculus.ramanujanG`. -/
theorem summable_norm_ramanujanG_term [CompleteSpace 𝕜] (a lam : 𝕜) {b q : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, (-b * q) * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        ((∏ k ∈ Finset.range n, (a + lam * q ^ k)) / TauCeti.qPochhammer (-b * q) q n)‖ := by
  have hqq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hbq_inf := TauCeti.qPochhammerInf_ne_zero hq hb
  let Cq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let Cb : ℝ := (1 + ‖-b * q‖) * Real.exp (‖-b * q‖ / (1 - ‖q‖)) /
    ‖TauCeti.qPochhammerInf (-b * q) q‖
  have hs := (summable_tri_pow_mul (norm_nonneg q) hq (‖a‖ + ‖lam‖) (by positivity)).mul_left
    (Cq * Cb)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
  have hrew : q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        ((∏ k ∈ Finset.range n, (a + lam * q ^ k)) / TauCeti.qPochhammer (-b * q) q n) =
      q ^ (n * (n + 1) / 2) * (∏ k ∈ Finset.range n, (a + lam * q ^ k)) *
        (TauCeti.qPochhammer q q n)⁻¹ * (TauCeti.qPochhammer (-b * q) q n)⁻¹ := by ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := norm_prod_add_mul_pow_le hq a lam n
  have h2 := norm_inv_qPochhammer_le' hq hqq_inf n
  have h3 := norm_inv_qPochhammer_le' hq hbq_inf n
  have hCq : 0 ≤ Cq := by positivity
  have hCb : 0 ≤ Cb := by positivity
  calc ‖q‖ ^ (n * (n + 1) / 2) * ‖∏ k ∈ Finset.range n, (a + lam * q ^ k)‖ *
        ‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer (-b * q) q n)⁻¹‖
      ≤ ‖q‖ ^ (n * (n + 1) / 2) * (‖a‖ + ‖lam‖) ^ n * Cq * Cb := by gcongr
    _ = Cq * Cb * (‖q‖ ^ (n * (n + 1) / 2) * (‖a‖ + ‖lam‖) ^ n) := by ring

/-- Summability of the series defining `QCalculus.ramanujanG`. -/
theorem summable_ramanujanG_term [CompleteSpace 𝕜] (a lam : 𝕜) {b q : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, (-b * q) * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        ((∏ k ∈ Finset.range n, (a + lam * q ^ k)) / TauCeti.qPochhammer (-b * q) q n) :=
  (summable_norm_ramanujanG_term a lam hq hb).of_norm

private lemma prod_mul_q_eq (a lam q : 𝕜) (n : ℕ) :
    ∏ k ∈ Finset.range n, (a * q + lam * q * q ^ k) =
      q ^ n * ∏ k ∈ Finset.range n, (a + lam * q ^ k) := by
  have h : ∀ k, a * q + lam * q * q ^ k = q * (a + lam * q ^ k) := fun k ↦ by ring
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Shift identity for `QCalculus.ramanujanG` under $(a, \lambda) \mapsto (a q, \lambda q)$. -/
theorem ramanujanG_shift (a lam b q : 𝕜) :
    ramanujanG (a * q) (lam * q) b q =
      ∑' n : ℕ, q ^ (n * (n + 3) / 2) / TauCeti.qPochhammer q q n *
        ((∏ k ∈ Finset.range n, (a + lam * q ^ k)) / TauCeti.qPochhammer (-b * q) q n) := by
  rw [ramanujanG_def]
  refine tsum_congr fun n ↦ ?_
  rw [prod_mul_q_eq, ← tri_add_self n, pow_add]
  ring

/-- First Rogers--Ramanujan specialization `ramanujanG 0 1 0 q`. -/
theorem ramanujanG_zero_one_zero (q : 𝕜) :
    ramanujanG 0 1 0 q = ∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n := by
  rw [ramanujanG_def]
  refine tsum_congr fun n ↦ ?_
  simp only [zero_add, one_mul, neg_zero, zero_mul, TauCeti.qPochhammer_zero_left, div_one]
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, div_mul_eq_mul_div, ← pow_add,
    tri_add_tri_pred]

/-- Second Rogers--Ramanujan specialization `ramanujanG 0 q 0 q`. -/
theorem ramanujanG_zero_self_zero (q : 𝕜) :
    ramanujanG 0 q 0 q = ∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n := by
  have h := ramanujanG_shift (0 : 𝕜) 1 0 q
  simp only [zero_mul, one_mul] at h
  rw [h]
  refine tsum_congr fun n ↦ ?_
  simp only [zero_add, neg_zero, zero_mul, TauCeti.qPochhammer_zero_left, div_one]
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, div_mul_eq_mul_div, ← pow_add,
    ← tri_add_self n,
    show n * (n + 1) / 2 + n + n * (n - 1) / 2 = n * (n + 1) / 2 + n * (n - 1) / 2 + n by omega,
    tri_add_tri_pred]

/-- Combined Rogers--Ramanujan specializations of `QCalculus.ramanujanG` at $(a, b) = (0, 0)$. -/
theorem ramanujanG_zero_left_zero_right (q : 𝕜) :
    ramanujanG 0 1 0 q = (∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n) ∧
      ramanujanG 0 q 0 q = (∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n) :=
  ⟨ramanujanG_zero_one_zero q, ramanujanG_zero_self_zero q⟩

/-- Confluent ${}_2\phi_1$ limit yielding Ramanujan's series `QCalculus.ramanujanG`: for
$\lVert q \rVert < 1$, $a \ne 0$, and $(-b q) q^k \ne 1$,
$$\lim_{\tau \to 0} {}_2\phi_1(-a q / \tau, -\lambda / a; -b q; q, \tau)
  = G(a, \lambda; b, q).$$ -/
theorem tendsto_phi21_ramanujanG [CompleteSpace 𝕜] {a : 𝕜} (lam : 𝕜) {b q : 𝕜} (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : ∀ k : ℕ, (-b * q) * q ^ k ≠ 1) :
    Filter.Tendsto (fun τ : 𝕜 ↦ phi21 (-a * q / τ) (-lam / a) (-b * q) q τ)
      (nhdsWithin 0 {(0 : 𝕜)}ᶜ) (nhds (ramanujanG a lam b q)) := by
  have h := tendsto_phi21_confluent a (-lam / a) hq hb
  have hfn : (fun τ : 𝕜 ↦ phi21 (-q * a / τ) (-lam / a) (-b * q) q τ) =
      fun τ : 𝕜 ↦ phi21 (-a * q / τ) (-lam / a) (-b * q) q τ := by
    funext τ; congr 1; ring
  have hlim : (∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        (TauCeti.qPochhammer (-lam / a) q n / TauCeti.qPochhammer (-b * q) q n) * a ^ n) =
      ramanujanG a lam b q := by
    rw [ramanujanG_def]
    refine tsum_congr fun n ↦ ?_
    have hprod : TauCeti.qPochhammer (-lam / a) q n * a ^ n =
        ∏ k ∈ Finset.range n, (a + lam * q ^ k) := by
      have hpow : a ^ n = ∏ _k ∈ Finset.range n, a := by rw [Finset.prod_const, Finset.card_range]
      rw [TauCeti.qPochhammer_def, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      field_simp [ha]
      ring
    rw [← hprod]; ring
  rwa [hfn, hlim] at h

/-! ### Denominator-cleared series $F(a, \lambda; b, q)$ and three-term contiguous relations -/

/-- Denominator-cleared Ramanujan $q$-series
$$F(a, \lambda; b, q) = \sum_{n=0}^\infty \frac{q^{n(n+1)/2}}{(q; q)_n}
  \left(\prod_{k=0}^{n-1} (a + \lambda q^k)\right) (-b q^{n+1}; q)_\infty,$$
which agrees with $(-b q; q)_\infty G(a, \lambda; b, q)$ whenever $(-b q) q^k \ne 1$ and remains
well-defined without nonvanishing hypotheses on $(-b q; q)_\infty$. -/
noncomputable def ramanujanF (a lam b q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
    (∏ k ∈ Finset.range n, (a + lam * q ^ k)) *
    TauCeti.qPochhammerInf (-b * q ^ (n + 1)) q

/-- Defining series representation of `QCalculus.ramanujanF`. -/
theorem ramanujanF_def (a lam b q : 𝕜) :
    ramanujanF a lam b q =
      ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        (∏ k ∈ Finset.range n, (a + lam * q ^ k)) *
        TauCeti.qPochhammerInf (-b * q ^ (n + 1)) q := by
  rfl

/-- Absolute summability of the series defining `QCalculus.ramanujanF` for $\lVert q \rVert < 1$. -/
theorem summable_norm_ramanujanF_term [CompleteSpace 𝕜] (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        (∏ k ∈ Finset.range n, (a + lam * q ^ k)) *
        TauCeti.qPochhammerInf (-b * q ^ (n + 1)) q‖ := by
  have hqq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let Cq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let Cb : ℝ := (1 + ‖-b * q‖) * Real.exp (‖-b * q‖ / (1 - ‖q‖))
  have hs := (summable_tri_pow_mul (norm_nonneg q) hq (‖a‖ + ‖lam‖) (by positivity)).mul_left
    (Cq * Cb)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
  have hrew : q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        (∏ k ∈ Finset.range n, (a + lam * q ^ k)) *
        TauCeti.qPochhammerInf (-b * q ^ (n + 1)) q =
      q ^ (n * (n + 1) / 2) * (∏ k ∈ Finset.range n, (a + lam * q ^ k)) *
        (TauCeti.qPochhammer q q n)⁻¹ * TauCeti.qPochhammerInf ((-b * q) * q ^ n) q := by
    rw [show (-b * q) * q ^ n = -b * q ^ (n + 1) by rw [pow_succ']; ring]; ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := norm_prod_add_mul_pow_le hq a lam n
  have h2 := norm_inv_qPochhammer_le' hq hqq_inf n
  have h3 := norm_qPochhammerInf_mul_pow_le' hq (-b * q) n
  have hCq : 0 ≤ Cq := by positivity
  have hCb : 0 ≤ Cb := by positivity
  calc ‖q‖ ^ (n * (n + 1) / 2) * ‖∏ k ∈ Finset.range n, (a + lam * q ^ k)‖ *
        ‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖TauCeti.qPochhammerInf ((-b * q) * q ^ n) q‖
      ≤ ‖q‖ ^ (n * (n + 1) / 2) * (‖a‖ + ‖lam‖) ^ n * Cq * Cb := by gcongr
    _ = Cq * Cb * (‖q‖ ^ (n * (n + 1) / 2) * (‖a‖ + ‖lam‖) ^ n) := by ring

/-- Summability of the series defining `QCalculus.ramanujanF` for $\lVert q \rVert < 1$. -/
theorem summable_ramanujanF_term [CompleteSpace 𝕜] (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        (∏ k ∈ Finset.range n, (a + lam * q ^ k)) *
        TauCeti.qPochhammerInf (-b * q ^ (n + 1)) q :=
  (summable_norm_ramanujanF_term a lam b hq).of_norm

/-- Factorization $F(a, \lambda; b, q) = (-b q; q)_\infty G(a, \lambda; b, q)$ away from
denominator zeros. -/
theorem ramanujanF_eq_qPochhammerInf_mul_ramanujanG [CompleteSpace 𝕜] (a lam : 𝕜) {b q : 𝕜}
    (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, (-b * q) * q ^ k ≠ 1) :
    ramanujanF a lam b q = TauCeti.qPochhammerInf (-b * q) q * ramanujanG a lam b q := by
  rw [ramanujanF_def, ramanujanG_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-b * q) n
  have hne : TauCeti.qPochhammer (-b * q) q n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb k
  have hmul : (-b * q) * q ^ n = -b * q ^ (n + 1) := by rw [pow_succ']; ring
  rw [hmul] at hfac
  rw [hfac, show TauCeti.qPochhammer (-b * q) q n * TauCeti.qPochhammerInf (-b * q ^ (n + 1)) q *
      (q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        ((∏ k ∈ Finset.range n, (a + lam * q ^ k)) / TauCeti.qPochhammer (-b * q) q n)) =
      q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
        (∏ k ∈ Finset.range n, (a + lam * q ^ k)) *
        TauCeti.qPochhammerInf (-b * q ^ (n + 1)) q *
        (TauCeti.qPochhammer (-b * q) q n / TauCeti.qPochhammer (-b * q) q n) by ring,
    div_self hne, mul_one]

/-- At $b = 0$, `ramanujanF` coincides identically with `ramanujanG`. -/
@[simp, grind =]
theorem ramanujanF_zero_third (a lam q : 𝕜) :
    ramanujanF a lam 0 q = ramanujanG a lam 0 q := by
  rw [ramanujanF_def, ramanujanG_def]
  refine tsum_congr fun n ↦ ?_
  simp [TauCeti.qPochhammerInf_zero_left, TauCeti.qPochhammer_zero_left]

private lemma qPochhammer_self_succ_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    1 - q ^ (m + 1) ≠ 0 := by
  intro h
  have h1 : q ^ (m + 1) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  rw [h1, norm_one] at hn
  exact lt_irrefl 1 hn

private lemma prod_add_mul_pow_succ (a lam q : 𝕜) (m : ℕ) :
    ∏ k ∈ Finset.range (m + 1), (a + lam * q ^ k) =
      (a + lam) * ∏ k ∈ Finset.range m, (a + lam * q * q ^ k) := by
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one, mul_comm _ (a + lam)]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ']; ring

/-- First three-term contiguous relation for `QCalculus.ramanujanF`:
$$F(a, \lambda; b, q) - F(a q, \lambda q; b, q)
  = (a q + \lambda q) F(a q, \lambda q^2; b q, q).$$ -/
theorem ramanujanF_sub_shift [CompleteSpace 𝕜] (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanF a lam b q - ramanujanF (a * q) (lam * q) b q =
      (a * q + lam * q) * ramanujanF (a * q) (lam * q ^ 2) (b * q) q := by
  have hs1 := summable_ramanujanF_term a lam b hq
  have hs2 := summable_ramanujanF_term (a * q) (lam * q) b hq
  rw [ramanujanF_def, ramanujanF_def, ← hs1.tsum_sub hs2, (hs1.sub hs2).tsum_eq_zero_add]
  have h0 : q ^ (0 * (0 + 1) / 2) / TauCeti.qPochhammer q q 0 *
        (∏ k ∈ Finset.range 0, (a + lam * q ^ k)) * TauCeti.qPochhammerInf (-b * q ^ (0 + 1)) q -
      q ^ (0 * (0 + 1) / 2) / TauCeti.qPochhammer q q 0 *
        (∏ k ∈ Finset.range 0, (a * q + lam * q * q ^ k)) *
        TauCeti.qPochhammerInf (-b * q ^ (0 + 1)) q = 0 := by simp
  rw [h0, zero_add, ramanujanF_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [prod_mul_q_eq a lam q (m + 1)]
  have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := tri_succ m
  have hpoch : TauCeti.qPochhammer q q (m + 1) =
      TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
    rw [TauCeti.qPochhammer_succ, pow_succ']
  have hne : 1 - q ^ (m + 1) ≠ 0 := qPochhammer_self_succ_ne_zero hq m
  have hprod1 : q ^ (m + 1) * ∏ k ∈ Finset.range (m + 1), (a + lam * q ^ k) =
      (a * q + lam * q) * ∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k) := by
    rw [prod_add_mul_pow_succ, pow_succ']
    have hmid : q ^ m * ∏ k ∈ Finset.range m, (a + lam * q * q ^ k) =
        ∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k) := by
      rw [← prod_mul_q_eq a (lam * q) q m]
      refine Finset.prod_congr rfl fun k _ ↦ by ring
    rw [← hmid]; ring
  have hbq : -(b * q) * q ^ (m + 1) = -b * q ^ (m + 1 + 1) := by rw [pow_succ']; ring
  have hcancel : ∀ u : 𝕜,
      u / (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))) * (1 - q ^ (m + 1)) =
        u / TauCeti.qPochhammer q q m := fun u ↦ by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hne]
  rw [htri, pow_add, hpoch, hbq]
  calc q ^ (m * (m + 1) / 2) * q ^ (m + 1) / (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))) *
          (∏ k ∈ Finset.range (m + 1), (a + lam * q ^ k)) *
          TauCeti.qPochhammerInf (-b * q ^ (m + 1 + 1)) q -
        q ^ (m * (m + 1) / 2) * q ^ (m + 1) / (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))) *
          (q ^ (m + 1) * ∏ k ∈ Finset.range (m + 1), (a + lam * q ^ k)) *
          TauCeti.qPochhammerInf (-b * q ^ (m + 1 + 1)) q
      = (q ^ (m * (m + 1) / 2) * (q ^ (m + 1) * ∏ k ∈ Finset.range (m + 1), (a + lam * q ^ k)) *
          TauCeti.qPochhammerInf (-b * q ^ (m + 1 + 1)) q) /
          (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))) * (1 - q ^ (m + 1)) := by ring
    _ = (q ^ (m * (m + 1) / 2) * (q ^ (m + 1) * ∏ k ∈ Finset.range (m + 1), (a + lam * q ^ k)) *
          TauCeti.qPochhammerInf (-b * q ^ (m + 1 + 1)) q) / TauCeti.qPochhammer q q m :=
        hcancel _
    _ = (a * q + lam * q) *
          (q ^ (m * (m + 1) / 2) / TauCeti.qPochhammer q q m *
            (∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k)) *
            TauCeti.qPochhammerInf (-b * q ^ (m + 1 + 1)) q) := by
        rw [hprod1]; ring

private lemma prod_sub_shift_lam (a lam q : 𝕜) (m : ℕ) :
    (∏ k ∈ Finset.range (m + 1), (a * q + lam * q * q ^ k)) -
      (∏ k ∈ Finset.range (m + 1), (a * q + lam * q ^ 2 * q ^ k)) =
      lam * q * (1 - q ^ (m + 1)) * ∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k) := by
  have h1 : ∏ k ∈ Finset.range (m + 1), (a * q + lam * q * q ^ k) =
      (a * q + lam * q) * ∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k) := by
    rw [prod_add_mul_pow_succ]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ by ring
  have h2 : ∏ k ∈ Finset.range (m + 1), (a * q + lam * q ^ 2 * q ^ k) =
      (∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k)) * (a * q + lam * q ^ 2 * q ^ m) :=
    Finset.prod_range_succ _ m
  rw [h1, h2, show lam * q ^ 2 * q ^ m = lam * q * q ^ (m + 1) by rw [pow_succ']; ring]
  ring

/-- Second three-term contiguous relation for `QCalculus.ramanujanF`:
$$F(a q, \lambda q; b, q) - F(a q, \lambda q^2; b q, q)
  = (b q + \lambda q^2) F(a q^2, \lambda q^3; b q, q).$$ -/
theorem ramanujanF_shift_sub [CompleteSpace 𝕜] (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanF (a * q) (lam * q) b q - ramanujanF (a * q) (lam * q ^ 2) (b * q) q =
      (b * q + lam * q ^ 2) * ramanujanF (a * q ^ 2) (lam * q ^ 3) (b * q) q := by
  have hs1 := summable_ramanujanF_term (a * q) (lam * q) b hq
  have hs2 := summable_ramanujanF_term (a * q) (lam * q ^ 2) (b * q) hq
  have hs3 := summable_ramanujanF_term (a * q ^ 2) (lam * q ^ 3) (b * q) hq
  suffices hsub :
      ramanujanF (a * q) (lam * q) b q - ramanujanF (a * q) (lam * q ^ 2) (b * q) q -
        b * q * ramanujanF (a * q ^ 2) (lam * q ^ 3) (b * q) q =
      lam * q ^ 2 * ramanujanF (a * q ^ 2) (lam * q ^ 3) (b * q) q by
    linear_combination hsub
  have hs3' := hs3.mul_left (b * q)
  rw [ramanujanF_def, ramanujanF_def, ramanujanF_def, ← tsum_mul_left, ← hs1.tsum_sub hs2,
    ← (hs1.sub hs2).tsum_sub hs3', ((hs1.sub hs2).sub hs3').tsum_eq_zero_add]
  have h0 : q ^ (0 * (0 + 1) / 2) / TauCeti.qPochhammer q q 0 *
        (∏ k ∈ Finset.range 0, (a * q + lam * q * q ^ k)) *
        TauCeti.qPochhammerInf (-b * q ^ (0 + 1)) q -
      q ^ (0 * (0 + 1) / 2) / TauCeti.qPochhammer q q 0 *
        (∏ k ∈ Finset.range 0, (a * q + lam * q ^ 2 * q ^ k)) *
        TauCeti.qPochhammerInf (-(b * q) * q ^ (0 + 1)) q -
      b * q * (q ^ (0 * (0 + 1) / 2) / TauCeti.qPochhammer q q 0 *
        (∏ k ∈ Finset.range 0, (a * q ^ 2 + lam * q ^ 3 * q ^ k)) *
        TauCeti.qPochhammerInf (-(b * q) * q ^ (0 + 1)) q) = 0 := by
    simp only [Nat.zero_div, pow_zero, TauCeti.qPochhammer_zero, div_one,
      Finset.prod_range_zero, mul_one, zero_add, pow_one]
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-b * q)
    rw [show -b * q * q = -(b * q) * q by ring] at hshift
    rw [hshift]; ring
  rw [h0, zero_add, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hshift1 : TauCeti.qPochhammerInf (-b * q ^ (m + 1 + 1)) q =
      (1 + b * q ^ (m + 2)) * TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1 + 1)) q := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq (-b * q ^ (m + 1 + 1))
    rw [show 1 - -b * q ^ (m + 1 + 1) = 1 + b * q ^ (m + 2) by ring,
      show -b * q ^ (m + 1 + 1) * q = -(b * q) * q ^ (m + 1 + 1) by rw [pow_succ']; ring] at h
    exact h
  have hshift2 : (1 + b * q ^ (m + 2)) * TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1 + 1)) q =
      TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1)) q := by
    rw [← hshift1]; congr 1; rw [pow_succ']; ring
  have hprod_q : ∏ k ∈ Finset.range (m + 1), (a * q ^ 2 + lam * q ^ 3 * q ^ k) =
      q ^ (m + 1) * ∏ k ∈ Finset.range (m + 1), (a * q + lam * q ^ 2 * q ^ k) := by
    rw [← prod_mul_q_eq (a * q) (lam * q ^ 2) q (m + 1)]
    refine Finset.prod_congr rfl fun k _ ↦ by ring
  have hprod_m : q ^ m * ∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k) =
      ∏ k ∈ Finset.range m, (a * q ^ 2 + lam * q ^ 3 * q ^ k) := by
    rw [← prod_mul_q_eq (a * q) (lam * q ^ 2) q m]
    refine Finset.prod_congr rfl fun k _ ↦ by ring
  have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := tri_succ m
  have hpoch : TauCeti.qPochhammer q q (m + 1) =
      TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
    rw [TauCeti.qPochhammer_succ, pow_succ']
  have hne : 1 - q ^ (m + 1) ≠ 0 := qPochhammer_self_succ_ne_zero hq m
  have hdiff := prod_sub_shift_lam a lam q m
  have hcomb :
      q ^ ((m + 1) * (m + 1 + 1) / 2) / TauCeti.qPochhammer q q (m + 1) *
          (∏ k ∈ Finset.range (m + 1), (a * q + lam * q * q ^ k)) *
          TauCeti.qPochhammerInf (-b * q ^ (m + 1 + 1)) q -
        q ^ ((m + 1) * (m + 1 + 1) / 2) / TauCeti.qPochhammer q q (m + 1) *
          (∏ k ∈ Finset.range (m + 1), (a * q + lam * q ^ 2 * q ^ k)) *
          TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1 + 1)) q -
        b * q * (q ^ ((m + 1) * (m + 1 + 1) / 2) / TauCeti.qPochhammer q q (m + 1) *
          (∏ k ∈ Finset.range (m + 1), (a * q ^ 2 + lam * q ^ 3 * q ^ k)) *
          TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1 + 1)) q) =
      q ^ ((m + 1) * (m + 1 + 1) / 2) / TauCeti.qPochhammer q q (m + 1) *
        ((∏ k ∈ Finset.range (m + 1), (a * q + lam * q * q ^ k)) -
          (∏ k ∈ Finset.range (m + 1), (a * q + lam * q ^ 2 * q ^ k))) *
        ((1 + b * q ^ (m + 2)) * TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1 + 1)) q) := by
    rw [hshift1, hprod_q, show q ^ (m + 2) = q * q ^ (m + 1) by rw [pow_succ']]
    ring
  have hcancel : ∀ u : 𝕜,
      u / (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))) * (1 - q ^ (m + 1)) =
        u / TauCeti.qPochhammer q q m := fun u ↦ by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hne]
  rw [hcomb, hdiff, hshift2, htri, pow_add, hpoch]
  calc q ^ (m * (m + 1) / 2) * q ^ (m + 1) / (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))) *
          (lam * q * (1 - q ^ (m + 1)) * ∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k)) *
          TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1)) q
      = (q ^ (m * (m + 1) / 2) * q ^ (m + 1) * lam * q *
          (∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k)) *
          TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1)) q) /
          (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))) * (1 - q ^ (m + 1)) := by ring
    _ = (q ^ (m * (m + 1) / 2) * q ^ (m + 1) * lam * q *
          (∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k)) *
          TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1)) q) / TauCeti.qPochhammer q q m :=
        hcancel _
    _ = lam * q ^ 2 * (q ^ (m * (m + 1) / 2) / TauCeti.qPochhammer q q m *
          (q ^ m * ∏ k ∈ Finset.range m, (a * q + lam * q ^ 2 * q ^ k)) *
          TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1)) q) := by
        rw [pow_succ]; ring
    _ = lam * q ^ 2 * (q ^ (m * (m + 1) / 2) / TauCeti.qPochhammer q q m *
          (∏ k ∈ Finset.range m, (a * q ^ 2 + lam * q ^ 3 * q ^ k)) *
          TauCeti.qPochhammerInf (-(b * q) * q ^ (m + 1)) q) := by
        rw [hprod_m]

/-- Limit of `QCalculus.ramanujanF` as its three parameters $(a, \lambda, b)$ tend to $(0, 0, 0)$
along any filter `l` when $\lVert q \rVert < 1$: $F(a_x, \lambda_x; b_x, q) \to 1$. -/
theorem tendsto_ramanujanF_zero [CompleteSpace 𝕜] {α : Type*} {l : Filter α} {q : 𝕜}
    (hq : ‖q‖ < 1) {aSeq lamSeq bSeq : α → 𝕜}
    (ha : Filter.Tendsto aSeq l (nhds 0)) (hlam : Filter.Tendsto lamSeq l (nhds 0))
    (hb : Filter.Tendsto bSeq l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ramanujanF (aSeq x) (lamSeq x) (bSeq x) q) l (nhds 1) := by
  have hqq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let Cq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let Cb : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖))
  let bound : ℕ → ℝ := fun n ↦ Cq * Cb * (‖q‖ ^ (n * (n + 1) / 2) * (2 : ℝ) ^ n)
  have hbound_sum : Summable bound :=
    (summable_tri_pow_mul (norm_nonneg q) hq 2 (by norm_num)).mul_left (Cq * Cb)
  have h1_eq : (1 : 𝕜) = ∑' n : ℕ, (if n = 0 then (1 : 𝕜) else 0) := by
    rw [tsum_eq_single 0] <;> simp
  simp_rw [ramanujanF_def]
  rw [h1_eq]
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
  · have hbq : Filter.Tendsto (fun x ↦ -bSeq x * q ^ (n + 1)) l (nhds 0) := by
      simpa only [neg_zero, zero_mul] using hb.neg.mul_const (q ^ (n + 1))
    have hinf : Filter.Tendsto (fun x ↦ TauCeti.qPochhammerInf (-bSeq x * q ^ (n + 1)) q)
        l (nhds 1) :=
      TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq hbq
    cases n with
    | zero =>
      simpa only [Nat.zero_mul, Nat.zero_div, pow_zero, TauCeti.qPochhammer_zero, div_one,
        Finset.prod_range_zero, mul_one, one_mul, ↓reduceIte] using hinf
    | succ m =>
      have hprod : Filter.Tendsto (fun x ↦ ∏ k ∈ Finset.range (m + 1), (aSeq x + lamSeq x * q ^ k))
          l (nhds 0) := by
        have h0 : (∏ k ∈ Finset.range (m + 1), ((0 : 𝕜) + 0 * q ^ k)) = 0 := by simp
        rw [← h0]
        exact tendsto_prod_range (m + 1) fun k _ ↦ ha.add (hlam.mul_const (q ^ k))
      have hmul := (hprod.const_mul (q ^ ((m + 1) * (m + 1 + 1) / 2) /
        TauCeti.qPochhammer q q (m + 1))).mul hinf
      simpa only [mul_zero, zero_mul, Nat.succ_ne_zero, ↓reduceIte] using hmul
  · have ha1 : ∀ᶠ x in l, ‖aSeq x‖ ≤ 1 :=
      (ha.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun x hx ↦
        (mem_ball_zero_iff.mp hx).le
    have hlam1 : ∀ᶠ x in l, ‖lamSeq x‖ ≤ 1 :=
      (hlam.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun x hx ↦
        (mem_ball_zero_iff.mp hx).le
    have hb1 : ∀ᶠ x in l, ‖bSeq x‖ ≤ 1 :=
      (hb.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun x hx ↦
        (mem_ball_zero_iff.mp hx).le
    filter_upwards [ha1, hlam1, hb1] with x hax hlamx hbx n
    have hrew : q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
          (∏ k ∈ Finset.range n, (aSeq x + lamSeq x * q ^ k)) *
          TauCeti.qPochhammerInf (-bSeq x * q ^ (n + 1)) q =
        q ^ (n * (n + 1) / 2) * (∏ k ∈ Finset.range n, (aSeq x + lamSeq x * q ^ k)) *
          (TauCeti.qPochhammer q q n)⁻¹ * TauCeti.qPochhammerInf ((-bSeq x * q) * q ^ n) q := by
      rw [show (-bSeq x * q) * q ^ n = -bSeq x * q ^ (n + 1) by rw [pow_succ']; ring]; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_pow]
    have h1 : ‖∏ k ∈ Finset.range n, (aSeq x + lamSeq x * q ^ k)‖ ≤ (2 : ℝ) ^ n :=
      (norm_prod_add_mul_pow_le hq (aSeq x) (lamSeq x) n).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) n)
    have h2 := norm_inv_qPochhammer_le' hq hqq_inf n
    have hbxq : ‖-bSeq x * q‖ ≤ ‖q‖ := by
      rw [norm_mul, norm_neg]
      exact mul_le_of_le_one_left (norm_nonneg q) hbx
    have h3 : ‖TauCeti.qPochhammerInf ((-bSeq x * q) * q ^ n) q‖ ≤ Cb := by
      refine (norm_qPochhammerInf_mul_pow_le' hq (-bSeq x * q) n).trans ?_
      have hdiv : ‖-bSeq x * q‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
        div_le_div_of_nonneg_right hbxq (sub_pos.mpr hq).le
      exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hdiv) (Real.exp_nonneg _) (by positivity)
    have hCq : 0 ≤ Cq := by positivity
    have hCb : 0 ≤ Cb := by positivity
    calc ‖q‖ ^ (n * (n + 1) / 2) * ‖∏ k ∈ Finset.range n, (aSeq x + lamSeq x * q ^ k)‖ *
          ‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖TauCeti.qPochhammerInf ((-bSeq x * q) * q ^ n) q‖
        ≤ ‖q‖ ^ (n * (n + 1) / 2) * (2 : ℝ) ^ n * Cq * Cb := by gcongr
      _ = bound n := by simp only [bound]; ring

end RamanujanSeries

end QCalculus

/-! ### Ramanujan's general continued fraction -/

namespace GenContFract

section Semiring

variable {R : Type*} [Semiring R]

/-- Partial numerators of Ramanujan's general continued fraction:
`0 ↦ 1`, `2 * m + 1 ↦ a * q ^ (m + 1) + lam * q ^ (2 * m + 1)`, and
`2 * (m + 1) ↦ b * q ^ (m + 1) + lam * q ^ (2 * (m + 1))`. -/
def ramanujanCFCoeff (a lam b q : R) : ℕ → R
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      a * q ^ (n / 2 + 1) + lam * q ^ (n + 1)
    else
      b * q ^ ((n + 1) / 2) + lam * q ^ (n + 1)

/-- Zeroth partial numerator of `GenContFract.ramanujanCF` equals `1`. -/
@[simp, grind =]
theorem ramanujanCFCoeff_zero (a lam b q : R) :
    ramanujanCFCoeff a lam b q 0 = 1 := by
  rfl

/-- Odd-indexed partial numerator of `GenContFract.ramanujanCF`. -/
@[simp, grind =]
theorem ramanujanCFCoeff_two_mul_add_one (a lam b q : R) (m : ℕ) :
    ramanujanCFCoeff a lam b q (2 * m + 1) = a * q ^ (m + 1) + lam * q ^ (2 * m + 1) := by
  simp [ramanujanCFCoeff]

/-- Positive even-indexed partial numerator of `GenContFract.ramanujanCF`. -/
@[simp, grind =]
theorem ramanujanCFCoeff_two_mul_succ (a lam b q : R) (m : ℕ) :
    ramanujanCFCoeff a lam b q (2 * (m + 1)) = b * q ^ (m + 1) + lam * q ^ (2 * (m + 1)) := by
  have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h, ramanujanCFCoeff]
  split_ifs with hmod
  · omega
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

/-- At $(a, \lambda, b) = (0, 1, 0)$, the partial numerators reduce to $q^n$ (the
Rogers--Ramanujan continued fraction). -/
@[simp, grind =]
theorem ramanujanCFCoeff_zero_one_zero (q : R) (n : ℕ) :
    ramanujanCFCoeff 0 1 0 q n = q ^ n := by
  cases n with
  | zero => simp
  | succ k => simp [ramanujanCFCoeff]

/-- Ramanujan's general continued fraction
$$0 + \cfrac{1}{1 + \cfrac{a q + \lambda q}{1 + \cfrac{b q + \lambda q^2}{1 + \cdots}}}.$$ -/
def ramanujanCF (a lam b q : R) : GenContFract R :=
  { h := 0, s := Stream'.Seq.ofStream fun n ↦ ⟨ramanujanCFCoeff a lam b q n, 1⟩ }

/-- Defining representation of `GenContFract.ramanujanCF`. -/
theorem ramanujanCF_def (a lam b q : R) :
    ramanujanCF a lam b q =
      { h := 0, s := Stream'.Seq.ofStream fun n ↦ ⟨ramanujanCFCoeff a lam b q n, 1⟩ } := by
  rfl

/-- The head term of `GenContFract.ramanujanCF` is `0`. -/
@[simp, grind =]
theorem ramanujanCF_h (a lam b q : R) : (ramanujanCF a lam b q).h = 0 := by
  rfl

/-- The $n$-th partial numerator-denominator pair of `GenContFract.ramanujanCF`. -/
@[simp, grind =]
theorem ramanujanCF_s_get? (a lam b q : R) (n : ℕ) :
    (ramanujanCF a lam b q).s.get? n = some ⟨ramanujanCFCoeff a lam b q n, 1⟩ := by
  rfl

/-- Partial numerator-denominator pairs of `ramanujanCF 0 1 0 q` match the Rogers--Ramanujan
continued fraction `⟨q ^ n, 1⟩`. -/
theorem ramanujanCF_zero_one_zero_s_get? (q : R) (n : ℕ) :
    (ramanujanCF 0 1 0 q).s.get? n = some ⟨q ^ n, 1⟩ := by
  rw [ramanujanCF_s_get?, ramanujanCFCoeff_zero_one_zero]

end Semiring

section ContinuantsField

variable {K : Type*} [Field K]

/-- Zeroth continuant numerator of `GenContFract.ramanujanCF` equals `0`. -/
theorem nums_ramanujanCF_zero (a lam b q : K) :
    (ramanujanCF a lam b q).nums 0 = 0 := by
  simp [zeroth_num_eq_h]

/-- First continuant numerator of `GenContFract.ramanujanCF` equals `1`. -/
@[simp, grind =]
theorem nums_ramanujanCF_one (a lam b q : K) :
    (ramanujanCF a lam b q).nums 1 = 1 := by
  rw [first_num_eq (ramanujanCF_s_get? a lam b q 0)]; simp

/-- Zeroth continuant denominator of `GenContFract.ramanujanCF` equals `1`. -/
@[simp, grind =]
theorem dens_ramanujanCF_zero (a lam b q : K) :
    (ramanujanCF a lam b q).dens 0 = 1 :=
  zeroth_den_eq_one

/-- First continuant denominator of `GenContFract.ramanujanCF` equals `1`. -/
@[simp, grind =]
theorem dens_ramanujanCF_one (a lam b q : K) :
    (ramanujanCF a lam b q).dens 1 = 1 :=
  first_den_eq (ramanujanCF_s_get? a lam b q 0)

/-- Three-term recurrence for the continuant numerators of `ramanujanCF`. -/
theorem nums_ramanujanCF_add_two (a lam b q : K) (n : ℕ) :
    (ramanujanCF a lam b q).nums (n + 2) =
      (ramanujanCF a lam b q).nums (n + 1) +
        ramanujanCFCoeff a lam b q (n + 1) * (ramanujanCF a lam b q).nums n := by
  rw [nums_recurrence (ramanujanCF_s_get? a lam b q (n + 1)) rfl rfl, one_mul]

/-- Three-term recurrence for the continuant denominators of `ramanujanCF`. -/
theorem dens_ramanujanCF_add_two (a lam b q : K) (n : ℕ) :
    (ramanujanCF a lam b q).dens (n + 2) =
      (ramanujanCF a lam b q).dens (n + 1) +
        ramanujanCFCoeff a lam b q (n + 1) * (ramanujanCF a lam b q).dens n := by
  rw [dens_recurrence (ramanujanCF_s_get? a lam b q (n + 1)) rfl rfl, one_mul]

end ContinuantsField

section Convergence

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma summable_norm_ramanujanCFCoeff (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖ramanujanCFCoeff a lam b q n‖ := by
  let r : ℝ := Real.sqrt ‖q‖
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (norm_nonneg q) hq
  let C : ℝ := ‖a‖ + ‖b‖ + ‖lam‖
  have hgeo : Summable fun n : ℕ ↦ C * r ^ (n - 1) := by
    have hs := (summable_geometric_of_lt_one hr0 hr1).mul_left C
    refine (summable_nat_add_iff 1).mp ?_
    simpa only [Nat.add_sub_cancel] using hs
  refine Summable.of_norm_bounded_eventually_nat hgeo ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  have hle_half : ∀ j : ℕ, (k + 1) / 2 ≤ j → ‖q‖ ^ j ≤ r ^ k := by
    intro j hj
    have hq_eq : ‖q‖ = r ^ 2 := (Real.sq_sqrt (norm_nonneg q)).symm
    rw [hq_eq, ← pow_mul]
    exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
  simp only [Nat.add_sub_cancel, ramanujanCFCoeff]
  split_ifs with hmod
  · calc ‖a * q ^ (k / 2 + 1) + lam * q ^ (k + 1)‖
        ≤ ‖a‖ * ‖q‖ ^ (k / 2 + 1) + ‖lam‖ * ‖q‖ ^ (k + 1) := by
          simpa only [norm_mul, norm_pow] using
            norm_add_le (a * q ^ (k / 2 + 1)) (lam * q ^ (k + 1))
      _ ≤ ‖a‖ * r ^ k + ‖lam‖ * r ^ k := by
          gcongr
          · exact hle_half (k / 2 + 1) (by omega)
          · exact hle_half (k + 1) (by omega)
      _ ≤ C * r ^ k := by
          have hb0 : 0 ≤ ‖b‖ * r ^ k := by positivity
          simp only [C]; linarith
  · calc ‖b * q ^ ((k + 1) / 2) + lam * q ^ (k + 1)‖
        ≤ ‖b‖ * ‖q‖ ^ ((k + 1) / 2) + ‖lam‖ * ‖q‖ ^ (k + 1) := by
          simpa only [norm_mul, norm_pow] using
            norm_add_le (b * q ^ ((k + 1) / 2)) (lam * q ^ (k + 1))
      _ ≤ ‖b‖ * r ^ k + ‖lam‖ * r ^ k := by
          gcongr
          · exact hle_half ((k + 1) / 2) le_rfl
          · exact hle_half (k + 1) (by omega)
      _ ≤ C * r ^ k := by
          have ha0 : 0 ≤ ‖a‖ * r ^ k := by positivity
          simp only [C]; linarith

private lemma exists_tendsto_of_recurrence {d U : ℕ → 𝕜}
    (hd : Summable fun n : ℕ ↦ ‖d n‖)
    (hrec : ∀ n : ℕ, U (n + 2) = U (n + 1) + d (n + 1) * U n) :
    ∃ L : 𝕜, Filter.Tendsto U Filter.atTop (nhds L) := by
  let M : ℕ → ℝ := fun n ↦ max ‖U n‖ ‖U (n + 1)‖
  have hM_step : ∀ n : ℕ, M (n + 1) ≤ Real.exp ‖d (n + 1)‖ * M n := by
    intro n
    have hM_nn : 0 ≤ M n := le_trans (norm_nonneg (U n)) (le_max_left _ _)
    have h1 : ‖U (n + 1)‖ ≤ (1 + ‖d (n + 1)‖) * M n :=
      calc ‖U (n + 1)‖ ≤ 1 * M n := by rw [one_mul]; exact le_max_right _ _
        _ ≤ (1 + ‖d (n + 1)‖) * M n := by gcongr; linarith [norm_nonneg (d (n + 1))]
    have h2 : ‖U (n + 2)‖ ≤ (1 + ‖d (n + 1)‖) * M n := by
      rw [hrec n]
      calc ‖U (n + 1) + d (n + 1) * U n‖ ≤ ‖U (n + 1)‖ + ‖d (n + 1)‖ * ‖U n‖ := by
            simpa only [norm_mul] using norm_add_le (U (n + 1)) (d (n + 1) * U n)
        _ ≤ M n + ‖d (n + 1)‖ * M n := by
            gcongr
            · exact le_max_right _ _
            · exact le_max_left _ _
        _ = (1 + ‖d (n + 1)‖) * M n := by ring
    exact (max_le h1 h2).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖d (n + 1)‖]) hM_nn)
  have hM_bound : ∀ n : ℕ, M n ≤ M 0 * Real.exp (∑ k ∈ Finset.range n, ‖d (k + 1)‖) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Real.exp_add]
      calc M (m + 1) ≤ Real.exp ‖d (m + 1)‖ * M m := hM_step m
        _ ≤ Real.exp ‖d (m + 1)‖ * (M 0 * Real.exp (∑ k ∈ Finset.range m, ‖d (k + 1)‖)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
        _ = M 0 * (Real.exp (∑ k ∈ Finset.range m, ‖d (k + 1)‖) * Real.exp ‖d (m + 1)‖) := by ring
  let C : ℝ := M 0 * Real.exp (∑' k : ℕ, ‖d (k + 1)‖)
  have hd1 : Summable fun k : ℕ ↦ ‖d (k + 1)‖ := (summable_nat_add_iff 1).mpr hd
  have hU_bound : ∀ n : ℕ, ‖U n‖ ≤ C := by
    intro n
    have hsum : ∑ k ∈ Finset.range n, ‖d (k + 1)‖ ≤ ∑' k : ℕ, ‖d (k + 1)‖ :=
      hd1.sum_le_tsum (Finset.range n) (fun _ _ ↦ norm_nonneg _)
    have hM0 : 0 ≤ M 0 := le_trans (norm_nonneg (U 0)) (le_max_left _ _)
    exact (le_max_left _ _).trans <| (hM_bound n).trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hM0
  have hdiff_norm : Summable fun n : ℕ ↦ ‖U (n + 2) - U (n + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hd1.mul_left C)
    have hsub : U (n + 2) - U (n + 1) = d (n + 1) * U n := by rw [hrec n]; ring
    rw [hsub, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hU_bound n) (norm_nonneg _)
  have hdiff : Summable fun n : ℕ ↦ U (n + 2) - U (n + 1) := hdiff_norm.of_norm
  refine ⟨U 1 + ∑' n : ℕ, (U (n + 2) - U (n + 1)), ?_⟩
  have hsum_tend := hdiff.hasSum.tendsto_sum_nat
  have htelesc : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (U (k + 2) - U (k + 1))) =
      fun n : ℕ ↦ U (n + 1) - U 1 := by
    funext n
    simpa only [show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun _ ↦ rfl] using
      Finset.sum_range_sub (fun k ↦ U (k + 1)) n
  rw [htelesc] at hsum_tend
  have hshift : Filter.Tendsto (fun n : ℕ ↦ U (n + 1)) Filter.atTop
      (nhds (U 1 + ∑' n : ℕ, (U (n + 2) - U (n + 1)))) := by
    simpa only [add_sub_cancel] using hsum_tend.const_add (U 1)
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

private noncomputable def ramanujanTail (a lam b q : 𝕜) (k : ℕ) : 𝕜 :=
  QCalculus.ramanujanF (a * q ^ ((k + 1) / 2)) (lam * q ^ k) (b * q ^ (k / 2)) q

omit [CompleteSpace 𝕜] in
private lemma ramanujanTail_zero (a lam b q : 𝕜) :
    ramanujanTail a lam b q 0 = QCalculus.ramanujanF a lam b q := by
  simp [ramanujanTail]

omit [CompleteSpace 𝕜] in
private lemma ramanujanTail_one (a lam b q : 𝕜) :
    ramanujanTail a lam b q 1 = QCalculus.ramanujanF (a * q) (lam * q) b q := by
  simp [ramanujanTail]

omit [CompleteSpace 𝕜] in
private lemma ramanujanTail_two_mul (a lam b q : 𝕜) (m : ℕ) :
    ramanujanTail a lam b q (2 * m) =
      QCalculus.ramanujanF (a * q ^ m) (lam * q ^ (2 * m)) (b * q ^ m) q := by
  simp only [ramanujanTail, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]

omit [CompleteSpace 𝕜] in
private lemma ramanujanTail_two_mul_add_one (a lam b q : 𝕜) (m : ℕ) :
    ramanujanTail a lam b q (2 * m + 1) =
      QCalculus.ramanujanF (a * q ^ (m + 1)) (lam * q ^ (2 * m + 1)) (b * q ^ m) q := by
  simp only [ramanujanTail, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show (2 * m + 1) / 2 = m by omega]

private lemma ramanujanTail_rec (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ramanujanTail a lam b q k =
      ramanujanTail a lam b q (k + 1) +
        ramanujanCFCoeff a lam b q (k + 1) * ramanujanTail a lam b q (k + 2) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 := QCalculus.ramanujanF_sub_shift (a * q ^ m) (lam * q ^ (2 * m)) (b * q ^ m) hq
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, ramanujanTail_two_mul,
      ramanujanTail_two_mul_add_one, ramanujanTail_two_mul, ramanujanCFCoeff_two_mul_add_one]
    have ha1 : a * q ^ m * q = a * q ^ (m + 1) := by rw [pow_succ]; ring
    have hlam1 : lam * q ^ (2 * m) * q = lam * q ^ (2 * m + 1) := by rw [pow_succ]; ring
    have hlam2 : lam * q ^ (2 * m) * q ^ 2 = lam * q ^ (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    have hb1 : b * q ^ m * q = b * q ^ (m + 1) := by rw [pow_succ]; ring
    rw [ha1, hlam1, hlam2, hb1] at h1
    linear_combination h1
  · have h2 := QCalculus.ramanujanF_shift_sub (a * q ^ m) (lam * q ^ (2 * m)) (b * q ^ m) hq
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
      ramanujanTail_two_mul_add_one, ramanujanTail_two_mul, ramanujanTail_two_mul_add_one,
      ramanujanCFCoeff_two_mul_succ]
    have ha1 : a * q ^ m * q = a * q ^ (m + 1) := by rw [pow_succ]; ring
    have ha2 : a * q ^ m * q ^ 2 = a * q ^ (m + 1 + 1) := by
      rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring
    have hlam1 : lam * q ^ (2 * m) * q = lam * q ^ (2 * m + 1) := by rw [pow_succ]; ring
    have hlam2 : lam * q ^ (2 * m) * q ^ 2 = lam * q ^ (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    have hlam3 : lam * q ^ (2 * m) * q ^ 3 = lam * q ^ (2 * (m + 1) + 1) := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, pow_add]; ring
    have hb1 : b * q ^ m * q = b * q ^ (m + 1) := by rw [pow_succ]; ring
    rw [ha1, ha2, hlam1, hlam2, hlam3, hb1] at h2
    linear_combination h2

private lemma tendsto_ramanujanTail_one (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (ramanujanTail a lam b q) Filter.atTop (nhds 1) := by
  have hq0 : Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hdiv2 : Filter.Tendsto (fun k : ℕ ↦ k / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N; refine ⟨2 * N, fun k hk ↦ by omega⟩
  have hdiv2' : Filter.Tendsto (fun k : ℕ ↦ (k + 1) / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N; refine ⟨2 * N, fun k hk ↦ by omega⟩
  have ha : Filter.Tendsto (fun k : ℕ ↦ a * q ^ ((k + 1) / 2)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (hq0.comp hdiv2').const_mul a
  have hlam : Filter.Tendsto (fun k : ℕ ↦ lam * q ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hq0.const_mul lam
  have hb : Filter.Tendsto (fun k : ℕ ↦ b * q ^ (k / 2)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (hq0.comp hdiv2).const_mul b
  exact QCalculus.tendsto_ramanujanF_zero hq ha hlam hb

omit [CompleteSpace 𝕜] in
private lemma pincherle_invariant {d H U : ℕ → 𝕜}
    (hH : ∀ k : ℕ, H k = H (k + 1) + d (k + 1) * H (k + 2))
    (hU : ∀ n : ℕ, U (n + 2) = U (n + 1) + d (n + 1) * U n) (n : ℕ) :
    U (n + 1) * H (n + 1) + d (n + 1) * U n * H (n + 2) =
      U 1 * H 1 + d 1 * U 0 * H 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    calc U (m + 2) * H (m + 2) + d (m + 2) * U (m + 1) * H (m + 3)
        = (U (m + 1) + d (m + 1) * U m) * H (m + 2) + d (m + 2) * U (m + 1) * H (m + 3) := by
          rw [hU m]
      _ = U (m + 1) * (H (m + 2) + d (m + 2) * H (m + 3)) + d (m + 1) * U m * H (m + 2) := by
          ring
      _ = U (m + 1) * H (m + 1) + d (m + 1) * U m * H (m + 2) := by rw [← hH (m + 1)]
      _ = U 1 * H 1 + d 1 * U 0 * H 2 := ih

private lemma tendsto_of_pincherle {d H U : ℕ → 𝕜}
    (hd : Summable fun n : ℕ ↦ ‖d n‖)
    (hH_rec : ∀ k : ℕ, H k = H (k + 1) + d (k + 1) * H (k + 2))
    (hH_lim : Filter.Tendsto H Filter.atTop (nhds 1))
    (hU : ∀ n : ℕ, U (n + 2) = U (n + 1) + d (n + 1) * U n) :
    Filter.Tendsto U Filter.atTop (nhds (U 1 * H 1 + d 1 * U 0 * H 2)) := by
  rcases exists_tendsto_of_recurrence hd hU with ⟨L, hL⟩
  have hd0 : Filter.Tendsto d Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hd.tendsto_atTop_zero
  have h1 : Filter.Tendsto (fun n : ℕ ↦ U (n + 1) * H (n + 1) + d (n + 1) * U n * H (n + 2))
      Filter.atTop (nhds (L * 1 + 0 * L * 1)) := by
    have hU1 := hL.comp (Filter.tendsto_add_atTop_nat 1)
    have hH1 := hH_lim.comp (Filter.tendsto_add_atTop_nat 1)
    have hH2 := hH_lim.comp (Filter.tendsto_add_atTop_nat 2)
    have hd1 := hd0.comp (Filter.tendsto_add_atTop_nat 1)
    exact (hU1.mul hH1).add ((hd1.mul hL).mul hH2)
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦ U (n + 1) * H (n + 1) + d (n + 1) * U n * H (n + 2))
      Filter.atTop (nhds (U 1 * H 1 + d 1 * U 0 * H 2)) := by
    simp_rw [pincherle_invariant hH_rec hU]
    exact tendsto_const_nhds
  have hLeq : L = U 1 * H 1 + d 1 * U 0 * H 2 := by
    have h := tendsto_nhds_unique h1 hconst
    simpa only [mul_one, zero_mul, add_zero] using h
  rwa [← hLeq]

/-- Convergence of the continuant numerators of `GenContFract.ramanujanCF` to
$F(a q, \lambda q; b, q)$ over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tendsto_nums_ramanujanCF (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (ramanujanCF a lam b q).nums Filter.atTop
      (nhds (QCalculus.ramanujanF (a * q) (lam * q) b q)) := by
  have h := tendsto_of_pincherle
    (summable_norm_ramanujanCFCoeff a lam b hq)
    (ramanujanTail_rec a lam b hq)
    (tendsto_ramanujanTail_one a lam b hq)
    (nums_ramanujanCF_add_two a lam b q)
  simpa only [nums_ramanujanCF_one, nums_ramanujanCF_zero, one_mul, mul_zero, zero_mul, add_zero,
    ramanujanTail_one] using h

/-- Convergence of the continuant denominators of `GenContFract.ramanujanCF` to
$F(a, \lambda; b, q)$ over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tendsto_dens_ramanujanCF (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (ramanujanCF a lam b q).dens Filter.atTop
      (nhds (QCalculus.ramanujanF a lam b q)) := by
  have h := tendsto_of_pincherle
    (summable_norm_ramanujanCFCoeff a lam b hq)
    (ramanujanTail_rec a lam b hq)
    (tendsto_ramanujanTail_one a lam b hq)
    (dens_ramanujanCF_add_two a lam b q)
  have h0 := ramanujanTail_rec a lam b hq 0
  rw [ramanujanTail_zero] at h0
  simpa only [dens_ramanujanCF_one, dens_ramanujanCF_zero, one_mul, mul_one, ← h0] using h

/-- Convergence of the convergents of `GenContFract.ramanujanCF` to
$F(a q, \lambda q; b, q) / F(a, \lambda; b, q)$ whenever $\lVert q \rVert < 1$ and
$F(a, \lambda; b, q) \ne 0$. -/
theorem tendsto_convs_ramanujanCF_F (a lam b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hF : QCalculus.ramanujanF a lam b q ≠ 0) :
    Filter.Tendsto (ramanujanCF a lam b q).convs Filter.atTop
      (nhds (QCalculus.ramanujanF (a * q) (lam * q) b q / QCalculus.ramanujanF a lam b q)) := by
  have hconvs : (ramanujanCF a lam b q).convs =
      fun n ↦ (ramanujanCF a lam b q).nums n / (ramanujanCF a lam b q).dens n := by
    funext n; exact conv_eq_num_div_den
  rw [hconvs]
  exact (tendsto_nums_ramanujanCF a lam b hq).div (tendsto_dens_ramanujanCF a lam b hq) hF

/-- Convergence of Ramanujan's general continued fraction to the ratio
$G(a q, \lambda q; b, q) / G(a, \lambda; b, q)$ over any complete normed field `𝕜` for
$\lVert q \rVert < 1$, $(-b q) q^k \ne 1$, and $G(a, \lambda; b, q) \ne 0$. -/
theorem tendsto_convs_ramanujanCF (a lam : 𝕜) {b q : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, (-b * q) * q ^ k ≠ 1) (hG : QCalculus.ramanujanG a lam b q ≠ 0) :
    Filter.Tendsto (ramanujanCF a lam b q).convs Filter.atTop
      (nhds (QCalculus.ramanujanG (a * q) (lam * q) b q / QCalculus.ramanujanG a lam b q)) := by
  have hinf : TauCeti.qPochhammerInf (-b * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq hb
  have hF0 : QCalculus.ramanujanF a lam b q =
      TauCeti.qPochhammerInf (-b * q) q * QCalculus.ramanujanG a lam b q :=
    QCalculus.ramanujanF_eq_qPochhammerInf_mul_ramanujanG a lam hq hb
  have hF1 : QCalculus.ramanujanF (a * q) (lam * q) b q =
      TauCeti.qPochhammerInf (-b * q) q * QCalculus.ramanujanG (a * q) (lam * q) b q :=
    QCalculus.ramanujanF_eq_qPochhammerInf_mul_ramanujanG (a * q) (lam * q) hq hb
  have hFne : QCalculus.ramanujanF a lam b q ≠ 0 := by
    rw [hF0]; exact mul_ne_zero hinf hG
  have h := tendsto_convs_ramanujanCF_F a lam b hq hFne
  rw [hF0, hF1, mul_div_mul_left _ _ hinf] at h
  exact h

end Convergence

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for the Rogers--Ramanujan specialization
$(a, \lambda, b, q) = (0, 1, 0, 1/2)$ on $\mathbb{R}$. -/
theorem tendsto_convs_ramanujanCF_rogersRamanujan_witness :
    QCalculus.ramanujanG (0 : ℝ) 1 0 (1 / 2) ≠ 0 ∧
      Filter.Tendsto (ramanujanCF (0 : ℝ) 1 0 (1 / 2)).convs Filter.atTop
        (nhds (QCalculus.ramanujanG (0 : ℝ) (1 / 2) 0 (1 / 2) /
          QCalculus.ramanujanG (0 : ℝ) 1 0 (1 / 2))) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hb : ∀ k : ℕ, (-(0 : ℝ) * (1 / 2)) * (1 / 2) ^ k ≠ 1 := by intro k; norm_num
  have hsum := QCalculus.summable_ramanujanG_term (0 : ℝ) 1 hq hb
  have hpos : 0 < QCalculus.ramanujanG (0 : ℝ) 1 0 (1 / 2) := by
    rw [QCalculus.ramanujanG_def]
    have h0 : (1 : ℝ) ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n * (n + 1) / 2) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) n *
        ((∏ k ∈ Finset.range n, ((0 : ℝ) + 1 * (1 / 2) ^ k)) /
          TauCeti.qPochhammer (-0 * (1 / 2)) (1 / 2) n) := by
      have hle := hsum.le_tsum 0 (fun n _ ↦ ?_)
      · simpa only [Nat.zero_mul, Nat.zero_div, pow_zero, TauCeti.qPochhammer_zero, div_one,
          Finset.prod_range_zero, mul_one] using hle
      · have hp1 : 0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n :=
          TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n
        have hp2 : 0 < TauCeti.qPochhammer (-(0 : ℝ) * (1 / 2)) (1 / 2) n :=
          TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n
        have hprod : 0 ≤ ∏ k ∈ Finset.range n, ((0 : ℝ) + 1 * (1 / 2 : ℝ) ^ k) :=
          Finset.prod_nonneg fun k _ ↦ by positivity
        positivity
    linarith
  have hne : QCalculus.ramanujanG (0 : ℝ) 1 0 (1 / 2) ≠ 0 := hpos.ne'
  refine ⟨hne, ?_⟩
  simpa only [zero_mul, one_mul] using tendsto_convs_ramanujanCF (0 : ℝ) 1 hq hb hne

/-- Concrete non-vacuity witness with all four parameters nonzero:
$(a, \lambda, b, q) = (1/2, 1/2, 1/2, 1/2)$ on $\mathbb{R}$. -/
theorem tendsto_convs_ramanujanCF_generic_witness :
    QCalculus.ramanujanG (1 / 2 : ℝ) (1 / 2) (1 / 2) (1 / 2) ≠ 0 ∧
      Filter.Tendsto (ramanujanCF (1 / 2 : ℝ) (1 / 2) (1 / 2) (1 / 2)).convs Filter.atTop
        (nhds (QCalculus.ramanujanG (1 / 4 : ℝ) (1 / 4) (1 / 2) (1 / 2) /
          QCalculus.ramanujanG (1 / 2 : ℝ) (1 / 2) (1 / 2) (1 / 2))) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hb : ∀ k : ℕ, (-(1 / 2 : ℝ) * (1 / 2)) * (1 / 2) ^ k ≠ 1 := by
    intro k
    have hlt : (-(1 / 2 : ℝ) * (1 / 2)) * (1 / 2) ^ k ≤ 0 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      linarith
    linarith
  have hsum := QCalculus.summable_ramanujanG_term (1 / 2 : ℝ) (1 / 2) hq hb
  have hpos : 0 < QCalculus.ramanujanG (1 / 2 : ℝ) (1 / 2) (1 / 2) (1 / 2) := by
    rw [QCalculus.ramanujanG_def]
    have h0 : (1 : ℝ) ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n * (n + 1) / 2) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) n *
        ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (1 / 2) * (1 / 2) ^ k)) /
          TauCeti.qPochhammer (-(1 / 2) * (1 / 2)) (1 / 2) n) := by
      have hle := hsum.le_tsum 0 (fun n _ ↦ ?_)
      · simpa only [Nat.zero_mul, Nat.zero_div, pow_zero, TauCeti.qPochhammer_zero, div_one,
          Finset.prod_range_zero, mul_one] using hle
      · have hp1 : 0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n :=
          TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n
        have hp2 : 0 < TauCeti.qPochhammer (-(1 / 2 : ℝ) * (1 / 2)) (1 / 2) n :=
          TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n
        have hprod : 0 ≤ ∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 / 2) ^ k) :=
          Finset.prod_nonneg fun k _ ↦ by positivity
        positivity
    linarith
  have hne : QCalculus.ramanujanG (1 / 2 : ℝ) (1 / 2) (1 / 2) (1 / 2) ≠ 0 := hpos.ne'
  refine ⟨hne, ?_⟩
  have h := tendsto_convs_ramanujanCF (1 / 2 : ℝ) (1 / 2) hq hb hne
  norm_num at h ⊢
  exact h

end Witnesses

end GenContFract
