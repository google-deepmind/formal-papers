module

public import PaperLib.Analysis.QCalculus.Basic

/-!
# The $q$-Airy and Ramanujan Entire Functions

Foundational development of the $q$-Airy function $\mathrm{Ai}_q(x) = {}_1\phi_1(0; -q; q, -x)$ and
Ramanujan's entire function $A_q(x) = {}_0\phi_1(-; 0; q, -qx)$ over complete nontrivially normed
fields $\mathbb{k}$ (covering both $\mathbb{R}$ and $\mathbb{C}$):

1. **$q$-Pochhammer nonvanishing for $\lVert q \rVert < 1$**: uniform nonvanishing of $(a; q)_n$
   for $\lVert a \rVert < 1$ and $\lVert q \rVert < 1$, specializing to $(-q; q)_n \ne 0$.
2. **The $q$-Airy function $\mathrm{Ai}_q$**: definition `qAiry`, explicit series expansion
   `qAiry_eq_tsum`, evaluations at $x = 0$ and $q = 0$, entire convergence (`summable_qAiry_term`),
   continuity and differentiability at $0$, the three-term $q$-shift relation
   $\mathrm{Ai}_q(q^2 x) + x \mathrm{Ai}_q(q x) - \mathrm{Ai}_q(x) = 0$, forward and backward
   Jackson $q$-derivatives in terms of ${}_1\phi_1(0; -q^2; q, \cdot)$, and the Type I
   second-order $q$-difference equation (`qAiry_qDiffEq`, `isQDiffSolutionI_qAiry`).
3. **The Ramanujan entire function $A_q$**: definition `ramanujanAq`, explicit series expansion
   `ramanujanAq_eq_tsum`, evaluations at $x = 0$ and $q = 0$, entire convergence
   (`summable_ramanujanAq_term`), continuity and differentiability at $0$, the fundamental
   $q$-shift relation $A_q(x) - A_q(q x) = -q x A_q(q^2 x)$, forward and backward Jackson
   $q$-derivatives $D_q A_q(x) = -\frac{q}{1 - q} A_q(q^2 x)$ and
   $D_{q^{-1}} A_q(x) = -\frac{q}{1 - q} A_q(q x)$, and the Type I second-order $q$-difference
   equation (`ramanujanAq_qDiffEq`, `isQDiffSolutionI_ramanujanAq`).

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.QCalculus.qPochhammer_ne_zero_of_norm_lt_one`,
  `PaperLib.QCalculus.qPochhammer_neg_self_ne_zero_of_norm_lt_one`.
* `PaperLib.QCalculus.qAiry`, `PaperLib.QCalculus.qAiry_def`, `PaperLib.QCalculus.qAiry_eq_tsum`,
  `PaperLib.QCalculus.qAiry_zero`, `PaperLib.QCalculus.qAiry_zero_left`,
  `PaperLib.QCalculus.summable_qAiry_term`, `PaperLib.QCalculus.qAiry_pos`,
  `PaperLib.QCalculus.continuous_qAiry`, `PaperLib.QCalculus.continuousAt_qAiry_zero`,
  `PaperLib.QCalculus.tendsto_qAiry_zero`, `PaperLib.QCalculus.hasDerivAt_qAiry_zero`,
  `PaperLib.QCalculus.qAiry_shift_relation`, `PaperLib.QCalculus.qAiry_shift_div`,
  `PaperLib.QCalculus.qDeriv_qAiry`, `PaperLib.QCalculus.qDerivInv_qAiry`,
  `PaperLib.QCalculus.qAiry_qDiffEq`, `PaperLib.QCalculus.isQDiffSolutionI_qAiry`.
* `PaperLib.QCalculus.ramanujanAq`, `PaperLib.QCalculus.ramanujanAq_def`,
  `PaperLib.QCalculus.ramanujanAq_eq_tsum`, `PaperLib.QCalculus.ramanujanAq_zero`,
  `PaperLib.QCalculus.ramanujanAq_zero_left`, `PaperLib.QCalculus.summable_ramanujanAq_term`,
  `PaperLib.QCalculus.ramanujanAq_neg_pos`, `PaperLib.QCalculus.continuous_ramanujanAq`,
  `PaperLib.QCalculus.continuousAt_ramanujanAq_zero`, `PaperLib.QCalculus.tendsto_ramanujanAq_zero`,
  `PaperLib.QCalculus.hasDerivAt_ramanujanAq_zero`, `PaperLib.QCalculus.ramanujanAq_shift_relation`,
  `PaperLib.QCalculus.qDeriv_ramanujanAq`, `PaperLib.QCalculus.qDerivInv_ramanujanAq`,
  `PaperLib.QCalculus.ramanujanAq_qDiffEq`, `PaperLib.QCalculus.isQDiffSolutionI_ramanujanAq`.

## References

* G. E. Heragy, Z. S. I. Mansour, K. M. Oraby, *Indefinite $q$-integrals from a method using
  $q$-Ricatti equations*, arXiv:2203.01739 (2022) (source licensed under CC BY 4.0).
-/

public section

open QCalculus

namespace PaperLib.QCalculus

/-! ### $q$-Pochhammer nonvanishing and entire power-series convergence helpers -/

section Helpers

/-- Nonvanishing $(a; q)_n \ne 0$ for `‖a‖ < 1` and `‖q‖ < 1` in any normed field `𝕜`. -/
theorem qPochhammer_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) : TauCeti.qPochhammer a q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_of_norm_lt_one ha hq.le n

/-- Nonvanishing $(-q; q)_n \ne 0$ for `‖q‖ < 1` in any normed field `𝕜`. -/
theorem qPochhammer_neg_self_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) : TauCeti.qPochhammer (-q) q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_of_norm_lt_one (by simpa using hq) hq.le n

private theorem norm_inv_qPochhammer_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(TauCeti.qPochhammer a q n)⁻¹‖ ≤
      (1 + ‖a‖) * Real.exp (‖q‖ * ‖a‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf a q‖ := by
  have hinf : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n
  have hne : TauCeti.qPochhammer a q n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_of_norm_lt_one ha hq.le n
  have hinv : (TauCeti.qPochhammer a q n)⁻¹ =
      TauCeti.qPochhammerInf (a * q ^ n) q / TauCeti.qPochhammerInf a q := by
    rw [eq_div_iff hinf, hfac, inv_mul_cancel_left₀ hne]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have haqn : ‖a * q ^ n‖ ≤ ‖a‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)
  refine (TauCeti.norm_qPochhammerInf_le hq (a * q ^ n)).trans ?_
  refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity)
  · calc ‖1 - a * q ^ n‖ ≤ ‖(1 : 𝕜)‖ + ‖a * q ^ n‖ := norm_sub_le _ _
      _ ≤ 1 + ‖a‖ := by rw [norm_one]; linarith
  · refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hq.le))
    exact mul_le_mul_of_nonneg_left haqn (norm_nonneg q)

private theorem summable_norm_pow_choose_two_mul {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ ‖q‖ ^ n.choose 2 * R ^ n := by
  have ht : Filter.Tendsto (fun M : ℕ ↦ ‖q‖ ^ M * R) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const R
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    ?_
  rw [Filter.eventually_atTop]
  refine ⟨2 * M + 1, fun n hn ↦ ?_⟩
  have hle : n * M ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le zero_lt_two]
    have h1 : 2 * M ≤ n - 1 := by omega
    calc n * M * 2 = n * (2 * M) := by ring
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h1
  have hqM : 0 ≤ ‖q‖ ^ M * R := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖q‖ ^ n.choose 2 * R ^ n
      ≤ ‖q‖ ^ (n * M) * R ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle) (by positivity)
    _ = (‖q‖ ^ M * R) ^ n := by rw [mul_comm n M, pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hqM hM.le n

private theorem continuous_tsum_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {c : ℕ → 𝕜} (hc : ∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) :
    Continuous fun x : 𝕜 ↦ ∑' n : ℕ, c n * x ^ n := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set R : ℝ := ‖x₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have hcon : ContinuousOn (fun x : 𝕜 ↦ ∑' n : ℕ, c n * x ^ n) (Metric.closedBall 0 R) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ ‖c n‖ * R ^ n)
      (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn) (hc R hR) fun n x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx n) (norm_nonneg _)
  exact hcon.continuousAt (Metric.closedBall_mem_nhds_of_mem (by
    rw [Metric.mem_ball, dist_zero_right]; linarith))

private theorem hasDerivAt_tsum_pow_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {c : ℕ → 𝕜} (hc : Summable fun n : ℕ ↦ ‖c n‖) :
    HasDerivAt (fun x : 𝕜 ↦ ∑' n : ℕ, c n * x ^ n) (c 1) 0 := by
  have h0 : (∑' n : ℕ, c n * (0 : 𝕜) ^ n) = c 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  have htail : Summable fun m : ℕ ↦ ‖c (m + 2)‖ := (summable_nat_add_iff 2).mpr hc
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set C : ℝ := ∑' m : ℕ, ‖c (m + 2)‖
  have hC : 0 ≤ C := tsum_nonneg fun m ↦ norm_nonneg _
  set δ : ℝ := min 1 (ε / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 δ \ {0},
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ) {0}, fun x hx ↦ ?_⟩
  rcases hx with ⟨hxδ, hx0⟩
  rw [Metric.mem_ball, dist_zero_right] at hxδ
  rw [Set.mem_singleton_iff] at hx0
  have hx1 : ‖x‖ ≤ 1 := hxδ.le.trans (min_le_left _ _)
  have hsum_x : Summable fun n : ℕ ↦ c n * x ^ n := by
    refine Summable.of_norm_bounded hc fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg x) hx1)
  have hsplit : (∑' n : ℕ, c n * x ^ n) - c 0 - x * c 1 =
      ∑' m : ℕ, c (m + 2) * x ^ (m + 2) := by
    have h1 := hsum_x.tsum_eq_zero_add
    have hsum1 : Summable fun n : ℕ ↦ c (n + 1) * x ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr hsum_x
    have h2 := hsum1.tsum_eq_zero_add
    rw [h1, h2, pow_zero, mul_one, pow_one]
    ring
  have hrem_norm : Summable fun m : ℕ ↦ ‖c (m + 2) * x ^ (m + 2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htail
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg x) hx1)
  have hbound : ‖(∑' n : ℕ, c n * x ^ n) - c 0 - x * c 1‖ ≤ ‖x‖ ^ 2 * C := by
    rw [hsplit]
    calc ‖∑' m : ℕ, c (m + 2) * x ^ (m + 2)‖
        ≤ ∑' m : ℕ, ‖c (m + 2) * x ^ (m + 2)‖ := norm_tsum_le_tsum_norm hrem_norm
      _ ≤ ∑' m : ℕ, ‖x‖ ^ 2 * ‖c (m + 2)‖ := by
          refine hrem_norm.tsum_le_tsum (fun m ↦ ?_) (htail.mul_left _)
          rw [norm_mul, norm_pow, pow_add,
            show ‖c (m + 2)‖ * (‖x‖ ^ m * ‖x‖ ^ 2) = ‖x‖ ^ 2 * (‖c (m + 2)‖ * ‖x‖ ^ m) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg x) hx1))
            (by positivity)
      _ = ‖x‖ ^ 2 * C := tsum_mul_left
  rw [dist_eq_norm, zero_add, h0, smul_eq_mul]
  have hrew : x⁻¹ * ((∑' n : ℕ, c n * x ^ n) - c 0) - c 1 =
      x⁻¹ * ((∑' n : ℕ, c n * x ^ n) - c 0 - x * c 1) := by field_simp
  rw [hrew, norm_mul, norm_inv]
  calc ‖x‖⁻¹ * ‖(∑' n : ℕ, c n * x ^ n) - c 0 - x * c 1‖
      ≤ ‖x‖⁻¹ * (‖x‖ ^ 2 * C) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ‖x‖ * C := by
        have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        field_simp
    _ ≤ ‖x‖ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg x)
    _ < δ * (C + 1) := mul_lt_mul_of_pos_right hxδ (by linarith)
    _ ≤ (ε / (C + 1)) * (C + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    _ = ε := div_mul_cancel₀ ε (by linarith)

private theorem one_sub_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) : 1 - q ^ (m + 1) ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem one_add_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) : 1 + q ^ (m + 1) ≠ 0 := fun h ↦ by
  have hqeq : q ^ (m + 1) = -1 := eq_neg_of_add_eq_zero_right h
  have hlt : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  rw [hqeq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem tsum_sub_eq_tsum_succ {𝕜 : Type*} [NormedField 𝕜] {f g : ℕ → 𝕜}
    (hf : Summable f) (hg : Summable g) (h0 : f 0 = g 0) :
    (∑' n : ℕ, f n) - ∑' n : ℕ, g n = ∑' m : ℕ, (f (m + 1) - g (m + 1)) := by
  rw [← hf.tsum_sub hg, (hf.sub hg).tsum_eq_zero_add, h0, sub_self, zero_add]

end Helpers

/-! ### The $q$-Airy function $\mathrm{Ai}_q(x)$ -/

section QAiry

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $q$-Airy function $\mathrm{Ai}_q(x) = {}_1\phi_1(0; -q; q, -x)$ over a normed field `𝕜`. -/
@[expose] noncomputable def qAiry (q x : 𝕜) : 𝕜 := phi11 0 (-q) q (-x)

/-- Definitional unfolding of `qAiry q x` as `phi11 0 (-q) q (-x)`. -/
theorem qAiry_def (q x : 𝕜) : qAiry q x = phi11 0 (-q) q (-x) := rfl

/-- Explicit power-series expansion of the $q$-Airy function:
$\mathrm{Ai}_q(x) = \sum_{n=0}^\infty \frac{q^{\binom{n}{2}} x^n}{(-q; q)_n (q; q)_n}$. -/
theorem qAiry_eq_tsum (q x : 𝕜) :
    qAiry q x =
      ∑' n : ℕ, q ^ n.choose 2 * x ^ n /
        (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n) := by
  rw [qAiry_def, phi11_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left]
  have hneg : (-1 : 𝕜) ^ n * (-x) ^ n = x ^ n := by rw [← mul_pow]; simp
  calc (1 / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (-q) q n)) *
        ((-1 : 𝕜) ^ n * q ^ n.choose 2) * (-x) ^ n
      = q ^ n.choose 2 * ((-1 : 𝕜) ^ n * (-x) ^ n) /
          (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n) := by ring
    _ = q ^ n.choose 2 * x ^ n /
          (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n) := by rw [hneg]

/-- Evaluation of the $q$-Airy function at $x = 0$: $\mathrm{Ai}_q(0) = 1$. -/
@[simp, grind =] theorem qAiry_zero (q : 𝕜) : qAiry q 0 = 1 := by
  rw [qAiry_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Specialization of the $q$-Airy function at $q = 0$: $\mathrm{Ai}_0(x) = 1 + x$. -/
@[simp, grind =] theorem qAiry_zero_left (x : 𝕜) : qAiry 0 x = 1 + x := by
  rw [qAiry_eq_tsum, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hch : n.choose 2 ≠ 0 := by
      have hpos : 0 < n.choose 2 := Nat.choose_pos hn
      exact hpos.ne'
    simp [zero_pow hch]

end NormedField

section Complete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private theorem summable_norm_qAiry_coeff_mul {q : 𝕜} (hq : ‖q‖ < 1) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦
      ‖q ^ n.choose 2 / (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n)‖ * R ^ n := by
  set C₁ := (1 + ‖-q‖) * Real.exp (‖q‖ * ‖-q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf (-q) q‖
  set C₂ := (1 + ‖q‖) * Real.exp (‖q‖ * ‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hC₁ : 0 ≤ C₁ := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_norm_pow_choose_two_mul hq hR).mul_left (C₁ * C₂))
  have hb₁ := norm_inv_qPochhammer_le (a := -q) (by simpa using hq) hq n
  have hb₂ := norm_inv_qPochhammer_le (a := q) hq hq n
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_pow]
  calc ‖q‖ ^ n.choose 2 * (‖(TauCeti.qPochhammer (-q) q n)⁻¹‖ *
        ‖(TauCeti.qPochhammer q q n)⁻¹‖) * R ^ n
      ≤ ‖q‖ ^ n.choose 2 * (C₁ * C₂) * R ^ n := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hb₁ hb₂ (norm_nonneg _) hC₁) (by positivity))
          (by positivity)
    _ = C₁ * C₂ * (‖q‖ ^ n.choose 2 * R ^ n) := by ring

/-- Summability of the defining series of $\mathrm{Ai}_q(x)$ for every $x \in \mathbb{k}$ when
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem summable_qAiry_term {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) :
    Summable fun n : ℕ ↦ q ^ n.choose 2 * x ^ n /
      (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n) := by
  refine Summable.of_norm ?_
  refine (summable_norm_qAiry_coeff_mul hq (norm_nonneg x)).congr fun n ↦ ?_
  rw [mul_div_right_comm, norm_mul, norm_pow]

/-- The $q$-Airy function $x \mapsto \mathrm{Ai}_q(x)$ is continuous on all of `𝕜` for
$\lVert q \rVert < 1$. -/
theorem continuous_qAiry {q : 𝕜} (hq : ‖q‖ < 1) : Continuous (qAiry q) := by
  have heq : qAiry q = fun x ↦ ∑' n : ℕ,
      (q ^ n.choose 2 / (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n)) * x ^ n := by
    ext x; rw [qAiry_eq_tsum]; exact tsum_congr fun n ↦ by ring
  rw [heq]
  exact continuous_tsum_pow fun R hR ↦ summable_norm_qAiry_coeff_mul hq hR

/-- Continuity of $x \mapsto \mathrm{Ai}_q(x)$ at $0$ for $\lVert q \rVert < 1$. -/
theorem continuousAt_qAiry_zero {q : 𝕜} (hq : ‖q‖ < 1) : ContinuousAt (qAiry q) 0 :=
  (continuous_qAiry hq).continuousAt

/-- Limit $\mathrm{Ai}_q(x) \to 1$ as $x \to 0$ for $\lVert q \rVert < 1$. -/
theorem tendsto_qAiry_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (qAiry q) (nhds 0) (nhds 1) := by
  simpa only [qAiry_zero] using (continuousAt_qAiry_zero hq).tendsto

/-- Three-term $q$-shift relation for the $q$-Airy function:
$\mathrm{Ai}_q(q^2 x) + x \mathrm{Ai}_q(q x) - \mathrm{Ai}_q(x) = 0$ for $\lVert q \rVert < 1$
and all $x \in \mathbb{k}$. -/
theorem qAiry_shift_relation {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) :
    qAiry q (q ^ 2 * x) + x * qAiry q (q * x) - qAiry q x = 0 := by
  have hsub : qAiry q x - qAiry q (q ^ 2 * x) = x * qAiry q (q * x) := by
    rw [qAiry_eq_tsum q x, qAiry_eq_tsum q (q ^ 2 * x), qAiry_eq_tsum q (q * x),
      tsum_sub_eq_tsum_succ (summable_qAiry_term hq x) (summable_qAiry_term hq (q ^ 2 * x))
        (by simp), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hm1 := one_sub_pow_ne_zero_of_norm_lt_one hq m
    have hp1 := one_add_pow_ne_zero_of_norm_lt_one hq m
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [TauCeti.qPochhammer_succ (-q) q m, TauCeti.qPochhammer_succ q q m, hch, pow_add,
      show 1 - -q * q ^ m = 1 + q ^ (m + 1) by rw [pow_succ']; ring,
      show 1 - q * q ^ m = 1 - q ^ (m + 1) by rw [pow_succ'],
      mul_pow, mul_pow, ← pow_mul, pow_succ (a := x) m]
    have hden : TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammer q q m ≠ 0 :=
      mul_ne_zero (qPochhammer_neg_self_ne_zero_of_norm_lt_one hq m)
        (qPochhammer_self_ne_zero_of_norm_lt_one hq m)
    have h2 : q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 := by rw [mul_comm, pow_mul]
    rw [h2]
    field_simp [hm1, hp1, hden]; ring
  linear_combination -hsub

/-- Shifted three-term $q$-Airy recurrence:
$q \mathrm{Ai}_q(q x) + x \mathrm{Ai}_q(x) - q \mathrm{Ai}_q(x / q) = 0$ for
$\lVert q \rVert < 1$, $q \ne 0$, and all $x \in \mathbb{k}$. -/
theorem qAiry_shift_div {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (x : 𝕜) :
    q * qAiry q (q * x) + x * qAiry q x - q * qAiry q (x / q) = 0 := by
  have h := qAiry_shift_relation hq (x / q)
  rw [show q ^ 2 * (x / q) = q * x by field_simp, mul_div_cancel₀ x hq₀] at h
  linear_combination (norm := (field_simp [hq₀]; ring)) q * h

end Complete

section NontriviallyComplete

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Classical differentiability and derivative at $0$ of the $q$-Airy function:
$\mathrm{Ai}_q'(0) = \frac{1}{1 - q^2}$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_qAiry_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    HasDerivAt (qAiry q) (1 / (1 - q ^ 2)) 0 := by
  have heq : qAiry q = fun x ↦ ∑' n : ℕ,
      (q ^ n.choose 2 / (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n)) * x ^ n := by
    ext x; rw [qAiry_eq_tsum]; exact tsum_congr fun n ↦ by ring
  rw [heq]
  have hc : Summable fun n : ℕ ↦
      ‖q ^ n.choose 2 / (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n)‖ := by
    simpa only [one_pow, mul_one] using summable_norm_qAiry_coeff_mul hq zero_le_one
  have hd := hasDerivAt_tsum_pow_zero hc
  convert hd using 1
  simp only [show Nat.choose 1 2 = 0 by decide, pow_zero, TauCeti.qPochhammer_one]
  ring

/-- Forward Jackson $q$-derivative of the $q$-Airy function:
$D_q \mathrm{Ai}_q(x) = \frac{1}{1 - q^2} {}_1\phi_1(0; -q^2; q, -q x)$ for $\lVert q \rVert < 1$
and all $x \in \mathbb{k}$. -/
theorem qDeriv_qAiry {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) :
    qDeriv q (qAiry q) x = (1 / (1 - q ^ 2)) * phi11 0 (-(q ^ 2)) q (-(q * x)) := by
  by_cases hx : x = 0
  · subst hx
    rw [qDeriv_zero, (hasDerivAt_qAiry_zero hq).deriv, mul_zero, neg_zero, phi11_eq_tsum,
      tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  · have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    have hqp1 : 1 + q ≠ 0 := by simpa using one_add_pow_ne_zero_of_norm_lt_one hq 0
    have hdiff_val : qAiry q x - qAiry q (q * x) =
        (x / (1 + q)) * phi11 0 (-(q ^ 2)) q (-(q * x)) := by
      rw [qAiry_eq_tsum q x, qAiry_eq_tsum q (q * x), phi11_eq_tsum,
        tsum_sub_eq_tsum_succ (summable_qAiry_term hq x) (summable_qAiry_term hq (q * x))
          (by simp), ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hm1 := one_sub_pow_ne_zero_of_norm_lt_one hq m
      have hch : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hneg : (-1 : 𝕜) ^ m * (-(q * x)) ^ m = (q * x) ^ m := by rw [← mul_pow]; simp
      have hnq2 : ‖-(q ^ 2)‖ < 1 := by
        rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
      have hden1 : TauCeti.qPochhammer (-(q ^ 2)) q m ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_of_norm_lt_one hnq2 hq.le m
      have hden2 : TauCeti.qPochhammer q q m ≠ 0 :=
        qPochhammer_self_ne_zero_of_norm_lt_one hq m
      rw [TauCeti.qPochhammer_succ' (-q) q m, TauCeti.qPochhammer_succ q q m,
        TauCeti.qPochhammer_zero_left, hch, pow_add,
        show 1 - (-q) = 1 + q by ring, show -q * q = -(q ^ 2) by ring,
        show 1 - q * q ^ m = 1 - q ^ (m + 1) by rw [pow_succ'],
        mul_pow q x (m + 1), pow_succ (a := x) m]
      calc q ^ m.choose 2 * q ^ m * (x ^ m * x) /
            ((1 + q) * TauCeti.qPochhammer (-(q ^ 2)) q m *
              (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)))) -
            q ^ m.choose 2 * q ^ m * (q ^ (m + 1) * (x ^ m * x)) /
            ((1 + q) * TauCeti.qPochhammer (-(q ^ 2)) q m *
              (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))))
          = x / (1 + q) *
              (1 / (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (-(q ^ 2)) q m) *
                q ^ m.choose 2 * (q * x) ^ m) := by
            rw [mul_pow q x m]; field_simp [hqp1, hm1, hden1, hden2]
        _ = x / (1 + q) *
              (1 / (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (-(q ^ 2)) q m) *
                ((-1 : 𝕜) ^ m * q ^ m.choose 2) * (-(q * x)) ^ m) := by
            rw [← hneg]; ring
    rw [qDeriv_of_ne_zero hx, hdiff_val]
    have h1q2 : 1 - q ^ 2 ≠ 0 := by
      rw [show (1 : 𝕜) - q ^ 2 = (1 - q) * (1 + q) by ring]; exact mul_ne_zero hq1 hqp1
    field_simp [hx, hq1, hqp1, h1q2]; ring

/-- Backward Jackson $q$-derivative of the $q$-Airy function:
$D_{q^{-1}} \mathrm{Ai}_q(x) = \frac{1}{1 - q^2} {}_1\phi_1(0; -q^2; q, -x)$ for
$\lVert q \rVert < 1$, $q \ne 0$, and all $x \in \mathbb{k}$. -/
theorem qDerivInv_qAiry {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (x : 𝕜) :
    qDerivInv q (qAiry q) x = (1 / (1 - q ^ 2)) * phi11 0 (-(q ^ 2)) q (-x) := by
  by_cases hx : x = 0
  · subst hx
    rw [qDerivInv_zero, (hasDerivAt_qAiry_zero hq).deriv, neg_zero, phi11_eq_tsum,
      tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  · rw [qDerivInv_eq_qDeriv_div q (qAiry q) hx hq₀, qDeriv_qAiry hq (x / q),
      mul_div_cancel₀ x hq₀]

/-- Pointwise Type I second-order $q$-difference equation for the $q$-Airy function:
$q^{-1} D_{q^{-1}} D_q \mathrm{Ai}_q(x) - \frac{1 + q}{q x (1 - q)} D_{q^{-1}} \mathrm{Ai}_q(x) +
  \frac{1}{q x (1 - q)^2} \mathrm{Ai}_q(x) = 0$
for $\lVert q \rVert < 1$, $q \ne 0$, and $x \ne 0$. -/
theorem qAiry_qDiffEq {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {x : 𝕜} (hx : x ≠ 0) :
    q⁻¹ * qDerivInv q (qDeriv q (qAiry q)) x -
      ((1 + q) / (q * x * (1 - q))) * qDerivInv q (qAiry q) x +
      (1 / (q * x * (1 - q) ^ 2)) * qAiry q x = 0 := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have hqx : q⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hq₀) hx
  rw [qDerivInv_of_ne_zero (f := qDeriv q (qAiry q)) hx,
    qDeriv_of_ne_zero (f := qAiry q) hx,
    qDeriv_of_ne_zero (f := qAiry q) hqx,
    qDerivInv_of_ne_zero (f := qAiry q) hx,
    mul_inv_cancel_left₀ hq₀ x, inv_mul_eq_div q x,
    show (1 : 𝕜) - q⁻¹ = -(1 - q) / q by field_simp [hq₀]; ring]
  have hrec := qAiry_shift_div hq hq₀ x
  linear_combination (norm := (field_simp [hq₀, hx, hq1]; ring))
    (1 / (q * x ^ 2 * (1 - q) ^ 2)) * hrec

/-- The $q$-Airy function satisfies `IsQDiffSolutionI` on any set `I` avoiding `0` when
$\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem isQDiffSolutionI_qAiry {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {I : Set 𝕜}
    (h0 : (0 : 𝕜) ∉ I) :
    IsQDiffSolutionI q (fun x ↦ -((1 + q) / (q * x * (1 - q))))
      (fun x ↦ 1 / (q * x * (1 - q) ^ 2)) (qAiry q) I := by
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  simpa only [neg_mul, ← sub_eq_add_neg] using qAiry_qDiffEq hq hq₀ hx0

end NontriviallyComplete

/-- Strict positivity $\mathrm{Ai}_q(x) > 0$ over `ℝ` for $0 \le q < 1$ and $0 \le x$. -/
theorem qAiry_pos {q x : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hx : 0 ≤ x) : 0 < qAiry q x := by
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq₀]; exact hq₁
  rw [qAiry_eq_tsum, (summable_qAiry_term hqn x).tsum_eq_zero_add]
  have hnonneg : 0 ≤ ∑' m : ℕ, q ^ (m + 1).choose 2 * x ^ (m + 1) /
      (TauCeti.qPochhammer (-q) q (m + 1) * TauCeti.qPochhammer q q (m + 1)) := by
    refine tsum_nonneg fun m ↦ div_nonneg (mul_nonneg (pow_nonneg hq₀ _) (pow_nonneg hx _)) ?_
    exact (mul_pos (TauCeti.qPochhammer_pos (by linarith) hq₀ hq₁.le _)
      (TauCeti.qPochhammer_pos hq₁ hq₀ hq₁.le _)).le
  simpa using add_pos_of_pos_of_nonneg zero_lt_one hnonneg

end QAiry

/-! ### The Ramanujan entire function $A_q(x)$ -/

section RamanujanAq

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The Ramanujan entire function $A_q(x) = {}_0\phi_1(-; 0; q, -q x)$ over a normed field `𝕜`. -/
@[expose] noncomputable def ramanujanAq (q x : 𝕜) : 𝕜 := phi01 0 q (-(q * x))

/-- Definitional unfolding of `ramanujanAq q x` as `phi01 0 q (-(q * x))`. -/
theorem ramanujanAq_def (q x : 𝕜) : ramanujanAq q x = phi01 0 q (-(q * x)) := rfl

/-- Explicit power-series expansion of the Ramanujan entire function:
$A_q(x) = \sum_{n=0}^\infty \frac{(-1)^n q^{n^2} x^n}{(q; q)_n}$. -/
theorem ramanujanAq_eq_tsum (q x : 𝕜) :
    ramanujanAq q x =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2) * x ^ n / TauCeti.qPochhammer q q n := by
  rw [ramanujanAq_def, phi01_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, mul_one]
  have hneg : (-(q * x)) ^ n = (-1 : 𝕜) ^ n * q ^ n * x ^ n := by
    rw [show -(q * x) = (-1 : 𝕜) * q * x by ring, mul_pow, mul_pow]
  have hexp : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => simp
    | succ m => simp [sq]; ring
  rw [hneg]
  calc q ^ (n * (n - 1)) / TauCeti.qPochhammer q q n * ((-1 : 𝕜) ^ n * q ^ n * x ^ n)
      = (-1 : 𝕜) ^ n * (q ^ (n * (n - 1)) * q ^ n) * x ^ n / TauCeti.qPochhammer q q n := by ring
    _ = (-1 : 𝕜) ^ n * q ^ (n ^ 2) * x ^ n / TauCeti.qPochhammer q q n := by rw [← pow_add, hexp]

/-- Evaluation of the Ramanujan entire function at $x = 0$: $A_q(0) = 1$. -/
@[simp, grind =] theorem ramanujanAq_zero (q : 𝕜) : ramanujanAq q 0 = 1 := by
  rw [ramanujanAq_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Specialization of the Ramanujan entire function at $q = 0$: $A_0(x) = 1$. -/
@[simp, grind =] theorem ramanujanAq_zero_left (x : 𝕜) : ramanujanAq 0 x = 1 := by
  rw [ramanujanAq_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow (pow_ne_zero 2 hn)]

end NormedField

section Complete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private theorem summable_norm_ramanujanAq_coeff_mul {q : 𝕜} (hq : ‖q‖ < 1) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦
      ‖(-1 : 𝕜) ^ n * q ^ (n ^ 2) / TauCeti.qPochhammer q q n‖ * R ^ n := by
  set C := (1 + ‖q‖) * Real.exp (‖q‖ * ‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_norm_pow_choose_two_mul hq hR).mul_left C)
  have hb := norm_inv_qPochhammer_le (a := q) hq hq n
  have hle : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖q‖ ^ (n ^ 2) * ‖(TauCeti.qPochhammer q q n)⁻¹‖ * R ^ n
      ≤ ‖q‖ ^ n.choose 2 * C * R ^ n := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle) hb (norm_nonneg _)
            (by positivity))
          (by positivity)
    _ = C * (‖q‖ ^ n.choose 2 * R ^ n) := by ring

/-- Summability of the defining series of $A_q(x)$ for every $x \in \mathbb{k}$ when
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem summable_ramanujanAq_term {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2) * x ^ n / TauCeti.qPochhammer q q n := by
  refine Summable.of_norm ?_
  refine (summable_norm_ramanujanAq_coeff_mul hq (norm_nonneg x)).congr fun n ↦ ?_
  rw [← norm_pow, ← norm_mul, div_mul_eq_mul_div]

/-- The Ramanujan entire function $x \mapsto A_q(x)$ is continuous on all of `𝕜` for
$\lVert q \rVert < 1$. -/
theorem continuous_ramanujanAq {q : 𝕜} (hq : ‖q‖ < 1) : Continuous (ramanujanAq q) := by
  have heq : ramanujanAq q = fun x ↦ ∑' n : ℕ,
      ((-1 : 𝕜) ^ n * q ^ (n ^ 2) / TauCeti.qPochhammer q q n) * x ^ n := by
    ext x; rw [ramanujanAq_eq_tsum]; exact tsum_congr fun n ↦ by ring
  rw [heq]
  exact continuous_tsum_pow fun R hR ↦ summable_norm_ramanujanAq_coeff_mul hq hR

/-- Continuity of $x \mapsto A_q(x)$ at $0$ for $\lVert q \rVert < 1$. -/
theorem continuousAt_ramanujanAq_zero {q : 𝕜} (hq : ‖q‖ < 1) : ContinuousAt (ramanujanAq q) 0 :=
  (continuous_ramanujanAq hq).continuousAt

/-- Limit $A_q(x) \to 1$ as $x \to 0$ for $\lVert q \rVert < 1$. -/
theorem tendsto_ramanujanAq_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (ramanujanAq q) (nhds 0) (nhds 1) := by
  simpa only [ramanujanAq_zero] using (continuousAt_ramanujanAq_zero hq).tendsto

/-- Fundamental $q$-shift relation for the Ramanujan entire function:
$A_q(x) - A_q(q x) = -q x A_q(q^2 x)$ for $\lVert q \rVert < 1$ and all $x \in \mathbb{k}$. -/
theorem ramanujanAq_shift_relation {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) :
    ramanujanAq q x - ramanujanAq q (q * x) = -q * x * ramanujanAq q (q ^ 2 * x) := by
  rw [ramanujanAq_eq_tsum q x, ramanujanAq_eq_tsum q (q * x), ramanujanAq_eq_tsum q (q ^ 2 * x),
    tsum_sub_eq_tsum_succ (summable_ramanujanAq_term hq x) (summable_ramanujanAq_term hq (q * x))
      (by simp), ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hm1 := one_sub_pow_ne_zero_of_norm_lt_one hq m
  have hden : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hexp : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  rw [TauCeti.qPochhammer_succ q q m,
    show 1 - q * q ^ m = 1 - q ^ (m + 1) by rw [pow_succ'],
    hexp, pow_add q (m ^ 2 + 2 * m) 1, pow_add q (m ^ 2) (2 * m), pow_one q,
    pow_succ (-1 : 𝕜) m, mul_pow q x (m + 1), mul_pow (q ^ 2) x m, ← pow_mul q 2 m,
    pow_succ x m]
  field_simp [hm1, hden]; ring

end Complete

section NontriviallyComplete

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Classical differentiability and derivative at $0$ of the Ramanujan entire function:
$A_q'(0) = -\frac{q}{1 - q}$ for $\lVert q \rVert < 1$. -/
theorem hasDerivAt_ramanujanAq_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    HasDerivAt (ramanujanAq q) (-(q / (1 - q))) 0 := by
  have heq : ramanujanAq q = fun x ↦ ∑' n : ℕ,
      ((-1 : 𝕜) ^ n * q ^ (n ^ 2) / TauCeti.qPochhammer q q n) * x ^ n := by
    ext x; rw [ramanujanAq_eq_tsum]; exact tsum_congr fun n ↦ by ring
  rw [heq]
  have hc : Summable fun n : ℕ ↦
      ‖(-1 : 𝕜) ^ n * q ^ (n ^ 2) / TauCeti.qPochhammer q q n‖ := by
    simpa only [one_pow, mul_one] using summable_norm_ramanujanAq_coeff_mul hq zero_le_one
  have hd := hasDerivAt_tsum_pow_zero hc
  convert hd using 1
  simp only [pow_one, one_pow, TauCeti.qPochhammer_one]
  ring

/-- Forward Jackson $q$-derivative of the Ramanujan entire function:
$D_q A_q(x) = -\frac{q}{1 - q} A_q(q^2 x)$ for $\lVert q \rVert < 1$ and all $x \in \mathbb{k}$. -/
theorem qDeriv_ramanujanAq {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) :
    qDeriv q (ramanujanAq q) x = -(q / (1 - q)) * ramanujanAq q (q ^ 2 * x) := by
  by_cases hx : x = 0
  · subst hx
    rw [qDeriv_zero, (hasDerivAt_ramanujanAq_zero hq).deriv, mul_zero, ramanujanAq_zero, mul_one]
  · have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    rw [qDeriv_of_ne_zero hx, ramanujanAq_shift_relation hq x]
    field_simp [hx, hq1]

/-- Backward Jackson $q$-derivative of the Ramanujan entire function:
$D_{q^{-1}} A_q(x) = -\frac{q}{1 - q} A_q(q x)$ for $\lVert q \rVert < 1$ and all
$x \in \mathbb{k}$. -/
theorem qDerivInv_ramanujanAq {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) :
    qDerivInv q (ramanujanAq q) x = -(q / (1 - q)) * ramanujanAq q (q * x) := by
  by_cases hq₀ : q = 0
  · subst hq₀
    have hconst : ramanujanAq (0 : 𝕜) = fun _ ↦ 1 := funext ramanujanAq_zero_left
    rw [hconst, qDerivInv_const]; simp
  · by_cases hx : x = 0
    · subst hx
      rw [qDerivInv_zero, (hasDerivAt_ramanujanAq_zero hq).deriv, mul_zero, ramanujanAq_zero,
        mul_one]
    · rw [qDerivInv_eq_qDeriv_div q (ramanujanAq q) hx hq₀, qDeriv_ramanujanAq hq (x / q),
        show q ^ 2 * (x / q) = q * x by field_simp]

/-- Pointwise Type I second-order $q$-difference equation for the Ramanujan entire function:
$q^{-1} D_{q^{-1}} D_q A_q(x) + \frac{1 - q x}{q x^2 (1 - q)} D_{q^{-1}} A_q(x) +
  \frac{1}{x^2 (1 - q)^2} A_q(x) = 0$
for $\lVert q \rVert < 1$, $q \ne 0$, and $x \ne 0$. -/
theorem ramanujanAq_qDiffEq {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {x : 𝕜} (hx : x ≠ 0) :
    q⁻¹ * qDerivInv q (qDeriv q (ramanujanAq q)) x +
      ((1 - q * x) / (q * x ^ 2 * (1 - q))) * qDerivInv q (ramanujanAq q) x +
      (1 / (x ^ 2 * (1 - q) ^ 2)) * ramanujanAq q x = 0 := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have hfn : qDeriv q (ramanujanAq q) = fun t ↦ -(q / (1 - q)) * ramanujanAq q (q ^ 2 * t) :=
    funext (qDeriv_ramanujanAq hq)
  rw [hfn, qDerivInv_const_mul q _ _ hx, qDerivInv_comp_mul_left q (q ^ 2) (ramanujanAq q) hx,
    qDerivInv_ramanujanAq hq (q ^ 2 * x), qDerivInv_ramanujanAq hq x]
  have hs₁ := ramanujanAq_shift_relation hq x
  have hs₂ := ramanujanAq_shift_relation hq (q * x)
  rw [show q * (q * x) = q ^ 2 * x by ring, show q ^ 2 * (q * x) = q * (q ^ 2 * x) by ring] at hs₂
  linear_combination (norm := (field_simp [hq₀, hx, hq1]; ring))
    (1 / (x ^ 2 * (1 - q) ^ 2)) * hs₁ + (q / (x * (1 - q) ^ 2)) * hs₂

/-- The Ramanujan entire function satisfies `IsQDiffSolutionI` on any set `I` avoiding `0` when
$\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem isQDiffSolutionI_ramanujanAq {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {I : Set 𝕜}
    (h0 : (0 : 𝕜) ∉ I) :
    IsQDiffSolutionI q (fun x ↦ (1 - q * x) / (q * x ^ 2 * (1 - q)))
      (fun x ↦ 1 / (x ^ 2 * (1 - q) ^ 2)) (ramanujanAq q) I := by
  intro x hx
  exact ramanujanAq_qDiffEq hq hq₀ (fun h ↦ h0 (h ▸ hx))

end NontriviallyComplete

/-- Strict positivity $A_q(-x) > 0$ over `ℝ` for $0 \le q < 1$ and $0 \le x$. -/
theorem ramanujanAq_neg_pos {q x : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hx : 0 ≤ x) :
    0 < ramanujanAq q (-x) := by
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq₀]; exact hq₁
  rw [ramanujanAq_eq_tsum, (summable_ramanujanAq_term hqn (-x)).tsum_eq_zero_add]
  have hnonneg : 0 ≤ ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * q ^ ((m + 1) ^ 2) * (-x) ^ (m + 1) /
      TauCeti.qPochhammer q q (m + 1) := by
    refine tsum_nonneg fun m ↦ ?_
    have hsign : (-1 : ℝ) ^ (m + 1) * q ^ ((m + 1) ^ 2) * (-x) ^ (m + 1) =
        q ^ ((m + 1) ^ 2) * x ^ (m + 1) := by
      rw [mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, mul_comm]
    rw [hsign]
    exact div_nonneg (mul_nonneg (pow_nonneg hq₀ _) (pow_nonneg hx _))
      (TauCeti.qPochhammer_pos hq₁ hq₀ hq₁.le _).le
  simpa using add_pos_of_pos_of_nonneg zero_lt_one hnonneg

end RamanujanAq

end PaperLib.QCalculus
