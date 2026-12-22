module

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries

/-!
# Ingham's Infinite Sinc Product and the Ingham–Beurling–Björck Theorem

This module constructs Ingham's infinite sinc product
$$\Phi_{B,q}(z) = \prod_{n=0}^{\infty} \mathrm{sinc}\!\left(\frac{z}{a_n(B, q)}\right)$$
with power-law nodes $a_n(B, q) = (S(q) / B)\,(n + 1)^{1/q}$ ($B > 0$, $0 < q < 1$,
$S(q) = \sum_{n=0}^\infty (n + 1)^{-1/q}$) and proves the Ingham–Beurling–Björck existence
theorem for nonzero band-limited functions with subexponential decay $e^{-|x|^\sigma}$
($0 < \sigma < 1$), together with sharpness at $\sigma = 1$:

1. **Ingham node normalization** (`Complex.inghamSeriesSum`, `Complex.inghamNode`):
   for $0 < q < 1$ and $B > 0$, $1 \le S(q) < \infty$, $a_n(B, q) > 0$,
   $\sum_{n=0}^\infty a_n(B, q)^{-1} = B$, and $\sum_{n=0}^\infty a_n(B, q)^{-2} < \infty$.
2. **Ingham infinite sinc product** (`Complex.inghamSincProduct`):
   normalization $\Phi_{B,q}(0) = 1$, evenness, real-axis reality, compact uniform convergence,
   local uniform convergence, pointwise multipliability, entireness on $\mathbb{C}$, and the sharp
   strip-plus-subexponential bound
   $|\Phi_{B,q}(z)| \le \exp(B|\mathrm{Im}\,z| - c|\mathrm{Re}\,z|^q + 1)$.
3. **Ingham–Beurling–Björck existence theorem**
   (`MeasureTheory.exists_entire_isBandLimited_norm_le_exp_sub_rpow`,
   `MeasureTheory.exists_real_isBandLimited_norm_le_exp_sub_rpow`):
   for any $B > 0$, $0 < \sigma < 1$, and $x_0 \in \mathbb{R}$, shifting and rescaling
   $\Phi_{B, (1+\sigma)/2}$ yields an entire $B$-band-limited function $\psi$ with real
   restriction in $L^2(\mathbb{R})$, $\psi(x_0) > 0$, and
   $|\psi(z)| \le \exp(B|\mathrm{Im}\,z| - |\mathrm{Re}\,z|^\sigma)$ everywhere on $\mathbb{C}$.
4. **Positive and $\sigma = 1$ sharpness witnesses**
   (`MeasureTheory.exists_nonzero_subexp_isRealBandLimited`,
   `MeasureTheory.not_exists_nonzero_bandLimited_exp_one`).

## Main declarations

* `Complex.inghamSeriesSum`, `Complex.inghamSeriesSum_def`, `Complex.summable_inghamSeriesSum`,
  `Complex.one_le_inghamSeriesSum`
* `Complex.inghamNode`, `Complex.inghamNode_def`, `Complex.inghamNode_pos`,
  `Complex.hasSum_inv_inghamNode`, `Complex.sum_inv_inghamNode_le`,
  `Complex.summable_inv_inghamNode_sq`
* `Complex.inghamSincProduct`, `Complex.inghamSincProduct_def`, `Complex.inghamSincProduct_zero`,
  `Complex.inghamSincProduct_neg`, `Complex.inghamSincProduct_ofReal_im`,
  `Complex.hasProdUniformlyOn_inghamSincFactor_compact`,
  `Complex.hasProdLocallyUniformlyOn_inghamSincFactor`, `Complex.multipliable_inghamSincFactor`,
  `Complex.hasProd_inghamSincProduct`, `Complex.differentiable_inghamSincProduct`,
  `Complex.norm_inghamSincProduct_le`
* `MeasureTheory.exists_entire_isBandLimited_norm_le_exp_sub_rpow`,
  `MeasureTheory.exists_real_isBandLimited_norm_le_exp_sub_rpow`
* `MeasureTheory.exists_nonzero_subexp_isRealBandLimited`,
  `MeasureTheory.not_exists_nonzero_bandLimited_exp_one`

## References

* Lloyd N. Trefethen, *Unbounded growth of band-limited functions*, arXiv:2501.00901 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology

namespace Complex

/-! ### 1. Ingham Node Normalization -/

section InghamNodes

/-- Convergent $p$-series sum $\sum_{n=0}^{\infty} (n + 1)^{-1/q}$ for $0 < q < 1$, used to
normalize the nodes of Ingham's infinite sinc product. -/
def inghamSeriesSum (q : ℝ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ) ^ (-q⁻¹)

/-- Definitional unfolding of `Complex.inghamSeriesSum`. -/
theorem inghamSeriesSum_def (q : ℝ) :
    inghamSeriesSum q = ∑' n : ℕ, (n + 1 : ℝ) ^ (-q⁻¹) := rfl

/-- For `0 < q < 1`, the normalizing series `fun n : ℕ ↦ (n + 1 : ℝ) ^ (-q⁻¹)` is summable. -/
theorem summable_inghamSeriesSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-q⁻¹)) := by
  have hexp : -q⁻¹ < -1 := by
    rw [neg_lt_neg_iff]
    exact one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-q⁻¹)) :=
    Real.summable_nat_rpow.mpr hexp
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum

/-- For `0 < q < 1`, the normalizing series satisfies `1 ≤ inghamSeriesSum q`. -/
theorem one_le_inghamSeriesSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 ≤ inghamSeriesSum q := by
  calc (1 : ℝ) = ((0 : ℕ) + 1 : ℝ) ^ (-q⁻¹) := by simp
    _ ≤ ∑' n : ℕ, (n + 1 : ℝ) ^ (-q⁻¹) :=
        (summable_inghamSeriesSum hq0 hq1).le_tsum 0 fun _ _ ↦ by positivity

/-- Nodes $a_n(B, q) = (S(q) / B)\,(n + 1)^{1/q}$ of Ingham's infinite sinc product, normalized so
that $\sum_{n=0}^\infty a_n(B, q)^{-1} = B$ for $B > 0$ and $0 < q < 1$. -/
def inghamNode (B q : ℝ) (n : ℕ) : ℝ :=
  (inghamSeriesSum q / B) * (n + 1 : ℝ) ^ (q⁻¹)

/-- Definitional unfolding of `Complex.inghamNode`. -/
theorem inghamNode_def (B q : ℝ) (n : ℕ) :
    inghamNode B q n = (inghamSeriesSum q / B) * (n + 1 : ℝ) ^ (q⁻¹) := rfl

/-- For `0 < B` and `0 < q < 1`, every node `inghamNode B q n` is strictly positive. -/
theorem inghamNode_pos {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < inghamNode B q n := by
  rw [inghamNode_def]
  have hS : 0 < inghamSeriesSum q := lt_of_lt_of_le zero_lt_one (one_le_inghamSeriesSum hq0 hq1)
  positivity

private lemma inv_inghamNode_eq (B q : ℝ) (n : ℕ) :
    (inghamNode B q n)⁻¹ = (B / inghamSeriesSum q) * (n + 1 : ℝ) ^ (-q⁻¹) := by
  rw [inghamNode_def, mul_inv, inv_div, Real.rpow_neg (by positivity)]

/-- For `0 < q < 1` and any `B : ℝ`, the reciprocal nodes `(inghamNode B q n)⁻¹` have sum `B`. -/
theorem hasSum_inv_inghamNode (B : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (inghamNode B q n)⁻¹) B := by
  have hS : 0 < inghamSeriesSum q := lt_of_lt_of_le zero_lt_one (one_le_inghamSeriesSum hq0 hq1)
  have hsum : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-q⁻¹)) (inghamSeriesSum q) :=
    (summable_inghamSeriesSum hq0 hq1).hasSum
  have hmul := hsum.mul_left (B / inghamSeriesSum q)
  rw [div_mul_cancel₀ _ hS.ne'] at hmul
  exact hmul.congr_fun fun n ↦ inv_inghamNode_eq B q n

/-- For `0 < B` and `0 < q < 1`, every finite sum of reciprocal nodes `(inghamNode B q n)⁻¹` is at
most `B`. -/
theorem sum_inv_inghamNode_le {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q) (hq1 : q < 1)
    (s : Finset ℕ) :
    ∑ n ∈ s, (inghamNode B q n)⁻¹ ≤ B :=
  sum_le_hasSum s (fun n _ ↦ inv_nonneg.mpr (inghamNode_pos hB hq0 hq1 n).le)
    (hasSum_inv_inghamNode B hq0 hq1)

/-- For `0 < B` and `0 < q < 1`, the squared reciprocal nodes `(inghamNode B q n)⁻¹ ^ 2` are
summable. -/
theorem summable_inv_inghamNode_sq {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ (inghamNode B q n)⁻¹ ^ 2) := by
  have hsum : Summable (fun n : ℕ ↦ (inghamNode B q n)⁻¹) :=
    (hasSum_inv_inghamNode B hq0 hq1).summable
  refine (hsum.mul_left B).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have hpos : 0 ≤ (inghamNode B q n)⁻¹ := inv_nonneg.mpr (inghamNode_pos hB hq0 hq1 n).le
  have hle : (inghamNode B q n)⁻¹ ≤ B := by
    simpa using sum_inv_inghamNode_le hB hq0 hq1 {n}
  rw [sq, mul_comm B]
  exact mul_le_mul_of_nonneg_left hle hpos

end InghamNodes

/-! ### 2. Ingham Infinite Sinc Product, Convergence, and Entireness -/

section InghamSincProduct

/-- Ingham's infinite sinc product
$\Phi_{B,q}(z) = \prod_{n=0}^{\infty} \mathrm{sinc}(z / a_n(B, q))$. -/
def inghamSincProduct (B q : ℝ) (z : ℂ) : ℂ :=
  ∏' n : ℕ, PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))

/-- Definitional unfolding of `Complex.inghamSincProduct`. -/
theorem inghamSincProduct_def (B q : ℝ) (z : ℂ) :
    inghamSincProduct B q z = ∏' n : ℕ, PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ)) := rfl

/-- At `z = 0`, Ingham's infinite sinc product evaluates to `1`. -/
@[simp, grind =]
theorem inghamSincProduct_zero (B q : ℝ) : inghamSincProduct B q 0 = 1 := by
  rw [inghamSincProduct_def]
  simp

/-- Ingham's infinite sinc product is even on `ℂ`. -/
@[simp]
theorem inghamSincProduct_neg (B q : ℝ) (z : ℂ) :
    inghamSincProduct B q (-z) = inghamSincProduct B q z := by
  rw [inghamSincProduct_def, inghamSincProduct_def]
  simp_rw [neg_div, PaperLib.Complex.sinc_neg]

/-- On the real axis, Ingham's infinite sinc product is real-valued. -/
theorem inghamSincProduct_ofReal_im (B q x : ℝ) :
    (inghamSincProduct B q (x : ℂ)).im = 0 := by
  rw [inghamSincProduct_def]
  let r : ℕ → ℝ := fun n ↦ Real.sinc (x / inghamNode B q n)
  have hfun : (fun n : ℕ ↦ PaperLib.Complex.sinc ((x : ℂ) / (inghamNode B q n : ℂ))) =
      fun n : ℕ ↦ (r n : ℂ) := by
    ext n
    rw [← Complex.ofReal_div, PaperLib.Complex.sinc_ofReal]
  rw [hfun]
  by_cases hmul : Multipliable (fun n : ℕ ↦ (r n : ℂ))
  · have him : Tendsto (fun m : ℕ ↦ (∏ n ∈ Finset.range m, (r n : ℂ)).im) atTop
        (𝓝 (∏' n : ℕ, (r n : ℂ)).im) :=
      (Complex.continuous_im.tendsto _).comp hmul.hasProd.tendsto_prod_nat
    have hzero : (fun m : ℕ ↦ (∏ n ∈ Finset.range m, (r n : ℂ)).im) = fun _ ↦ 0 := by
      ext m
      rw [← Complex.ofReal_prod, Complex.ofReal_im]
    rw [hzero] at him
    exact tendsto_nhds_unique him tendsto_const_nhds
  · rw [tprod_eq_one_of_not_multipliable hmul, Complex.one_im]

/-- For `0 < B` and `0 < q < 1`, the infinite sinc product converges uniformly on every compact
subset `K ⊆ ℂ`. -/
theorem hasProdUniformlyOn_inghamSincFactor_compact {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q)
    (hq1 : q < 1) {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun n z ↦ PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ)))
      (inghamSincProduct B q) K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ by
    have hz0 : dist z 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hz)
    rw [dist_zero_right] at hz0
    exact hz0.trans (le_max_left R₀ 0)
  have hu : Summable (fun n : ℕ ↦ R ^ 2 * (inghamNode B q n)⁻¹ ^ 2) :=
    (summable_inv_inghamNode_sq hB hq0 hq1).mul_left (R ^ 2)
  let f : ℕ → ℂ → ℂ := fun n z ↦ PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ)) - 1
  have htend : Tendsto (fun n : ℕ ↦ R * (inghamNode B q n)⁻¹) atTop (𝓝 0) := by
    have h0 := (hasSum_inv_inghamNode B hq0 hq1).summable.tendsto_atTop_zero
    simpa using h0.const_mul R
  have hbound : ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ ≤ R ^ 2 * (inghamNode B q n)⁻¹ ^ 2 := by
    filter_upwards [htend.eventually_le_const zero_lt_one] with n hn z hz
    have ha : 0 < inghamNode B q n := inghamNode_pos hB hq0 hq1 n
    have hw_norm : ‖z / (inghamNode B q n : ℂ)‖ = ‖z‖ * (inghamNode B q n)⁻¹ := by
      rw [norm_div, Complex.norm_of_nonneg ha.le, div_eq_mul_inv]
    have hw_le : ‖z / (inghamNode B q n : ℂ)‖ ≤ R * (inghamNode B q n)⁻¹ := by
      rw [hw_norm]
      exact mul_le_mul_of_nonneg_right (hKR z hz) (inv_nonneg.mpr ha.le)
    have hle1 : ‖z / (inghamNode B q n : ℂ)‖ ≤ 1 := hw_le.trans hn
    calc ‖f n z‖
        ≤ ‖z / (inghamNode B q n : ℂ)‖ ^ 2 := Complex.norm_sinc_sub_one_le hle1
      _ ≤ (R * (inghamNode B q n)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      _ = R ^ 2 * (inghamNode B q n)⁻¹ ^ 2 := by ring
  have hcts : ∀ n : ℕ, ContinuousOn (f n) K := fun n ↦
    ((PaperLib.Complex.continuous_sinc.comp
      (continuous_id.div_const _)).sub continuous_const).continuousOn
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts
  have h1 : (fun n z ↦ 1 + f n z) =
      fun n z ↦ PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ)) := by
    ext n z; simp [f]
  have h2 : (fun z ↦ ∏' n : ℕ, (1 + f n z)) = inghamSincProduct B q := by
    ext z; simp [f, inghamSincProduct_def]
  rwa [h1, h2] at hprod

/-- For `0 < B` and `0 < q < 1`, the infinite sinc product converges locally uniformly on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_inghamSincFactor {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q)
    (hq1 : q < 1) :
    HasProdLocallyUniformlyOn (fun n z ↦ PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ)))
      (inghamSincProduct B q) Set.univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK ↦
    hasProdUniformlyOn_inghamSincFactor_compact hB hq0 hq1 hK

/-- For `0 < B`, `0 < q < 1`, and every `z : ℂ`, the sinc factors
`PaperLib.Complex.sinc (z / inghamNode B q n)` are multipliable. -/
theorem multipliable_inghamSincFactor {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q) (hq1 : q < 1)
    (z : ℂ) :
    Multipliable (fun n : ℕ ↦ PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))) :=
  ⟨inghamSincProduct B q z,
    (hasProdUniformlyOn_inghamSincFactor_compact hB hq0 hq1 isCompact_singleton).hasProd
      (Set.mem_singleton z)⟩

/-- For `0 < B`, `0 < q < 1`, and every `z : ℂ`, the infinite sinc product converges to
`inghamSincProduct B q z`. -/
theorem hasProd_inghamSincProduct {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q) (hq1 : q < 1)
    (z : ℂ) :
    HasProd (fun n : ℕ ↦ PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ)))
      (inghamSincProduct B q z) :=
  (multipliable_inghamSincFactor hB hq0 hq1 z).hasProd

/-- For `0 < B` and `0 < q < 1`, Ingham's infinite sinc product `inghamSincProduct B q` is
entire on `ℂ`. -/
theorem differentiable_inghamSincProduct {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q) (hq1 : q < 1) :
    Differentiable ℂ (inghamSincProduct B q) := by
  rw [← differentiableOn_univ]
  have hloc :=
    (hasProdLocallyUniformlyOn_inghamSincFactor hB hq0 hq1).tendstoLocallyUniformlyOn_finsetRange
  refine hloc.differentiableOn (Eventually.of_forall fun n ↦ ?_) isOpen_univ
  exact (Differentiable.fun_finsetProd fun j _ ↦
    PaperLib.Complex.differentiable_sinc.comp (differentiable_id.div_const _)).differentiableOn

/-! ### 3. Sharp Strip Growth and Subexponential Decay Estimate -/

/-- Sharp strip-plus-subexponential decay bound for Ingham's infinite sinc product: for `0 < B`
and `0 < q < 1`, setting `c = (Real.exp 1 * (inghamSeriesSum q / B)) ^ (-q) > 0`,
`‖inghamSincProduct B q z‖ ≤ Real.exp (B * |z.im| - c * |z.re| ^ q + 1)` for all `z : ℂ`. -/
theorem norm_inghamSincProduct_le {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    ‖inghamSincProduct B q z‖ ≤
      Real.exp (B * |z.im| -
        (Real.exp 1 * (inghamSeriesSum q / B)) ^ (-q) * |z.re| ^ q + 1) := by
  have hS : 1 ≤ inghamSeriesSum q := one_le_inghamSeriesSum hq0 hq1
  let A : ℝ := inghamSeriesSum q / B
  let M : ℝ := Real.exp 1 * A
  have hM : 0 < M := by positivity
  let c : ℝ := M ^ (-q)
  let N : ℕ := Nat.floor ((|z.re| / M) ^ q)
  have hpow_eq : (|z.re| / M) ^ q = c * |z.re| ^ q := by
    rw [Real.div_rpow (abs_nonneg z.re) hM.le, div_eq_mul_inv, ← Real.rpow_neg hM.le, mul_comm]
  have hfactor_all (n : ℕ) :
      ‖PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))‖ ≤
        Real.exp (|z.im| * (inghamNode B q n)⁻¹) := by
    have ha : 0 < inghamNode B q n := inghamNode_pos hB hq0 hq1 n
    have him : |(z / (inghamNode B q n : ℂ)).im| = |z.im| * (inghamNode B q n)⁻¹ := by
      rw [Complex.div_ofReal_im, abs_div, abs_of_pos ha, div_eq_mul_inv]
    simpa only [him] using Complex.norm_sinc_le_exp_im (z / (inghamNode B q n : ℂ))
  have hfactor_small {n : ℕ} (hn : n < N) :
      ‖PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))‖ ≤
        Real.exp (-1) * Real.exp (|z.im| * (inghamNode B q n)⁻¹) := by
    have ha : 0 < inghamNode B q n := inghamNode_pos hB hq0 hq1 n
    have hn1 : (n + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    have hN_le : (N : ℝ) ≤ (|z.re| / M) ^ q :=
      Nat.floor_le (Real.rpow_nonneg (div_nonneg (abs_nonneg z.re) hM.le) q)
    have hrpow_le : (n + 1 : ℝ) ^ (q⁻¹) ≤ |z.re| / M := by
      calc (n + 1 : ℝ) ^ (q⁻¹)
          ≤ ((|z.re| / M) ^ q) ^ (q⁻¹) :=
            Real.rpow_le_rpow (by positivity) (hn1.trans hN_le) (by positivity)
        _ = |z.re| / M := by
            rw [← Real.rpow_mul (div_nonneg (abs_nonneg z.re) hM.le), mul_inv_cancel₀ hq0.ne',
              Real.rpow_one]
    have hnode_le : Real.exp 1 * inghamNode B q n ≤ |z.re| := by
      calc Real.exp 1 * inghamNode B q n
          = M * (n + 1 : ℝ) ^ (q⁻¹) := by rw [inghamNode_def]; dsimp only [M, A]; ring
        _ ≤ M * (|z.re| / M) := mul_le_mul_of_nonneg_left hrpow_le hM.le
        _ = |z.re| := mul_div_cancel₀ _ hM.ne'
    have hnorm_ge : Real.exp 1 * inghamNode B q n ≤ ‖z‖ :=
      hnode_le.trans (Complex.abs_re_le_norm z)
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hnorm_ge)
    have hw_ne : z / (inghamNode B q n : ℂ) ≠ 0 :=
      div_ne_zero hz_ne (Complex.ofReal_ne_zero.mpr ha.ne')
    have hinv_le : ‖z / (inghamNode B q n : ℂ)‖⁻¹ ≤ Real.exp (-1) := by
      rw [norm_div, Complex.norm_of_nonneg ha.le, inv_div, Real.exp_neg,
        div_le_iff₀ (norm_pos_iff.mpr hz_ne), le_inv_mul_iff₀ (Real.exp_pos 1)]
      exact hnorm_ge
    have him : |(z / (inghamNode B q n : ℂ)).im| = |z.im| * (inghamNode B q n)⁻¹ := by
      rw [Complex.div_ofReal_im, abs_div, abs_of_pos ha, div_eq_mul_inv]
    calc ‖PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))‖
        ≤ ‖z / (inghamNode B q n : ℂ)‖⁻¹ * Real.exp |(z / (inghamNode B q n : ℂ)).im| :=
          Complex.norm_sinc_le_inv_mul_exp_im hw_ne
      _ ≤ Real.exp (-1) * Real.exp (|z.im| * (inghamNode B q n)⁻¹) := by
          rw [him]
          exact mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)
  have hpartial : ∀ m ≥ N,
      ‖∏ n ∈ Finset.range m, PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))‖ ≤
        Real.exp (B * |z.im| - c * |z.re| ^ q + 1) := by
    intro m hm
    rw [norm_prod]
    let g : ℕ → ℝ := fun n ↦ if n < N then Real.exp (-1) else 1
    have hterm_le : ∀ n ∈ Finset.range m,
        ‖PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))‖ ≤
          g n * Real.exp (|z.im| * (inghamNode B q n)⁻¹) := by
      intro n _
      dsimp only [g]
      split_ifs with hn
      · exact hfactor_small hn
      · simpa only [one_mul] using hfactor_all n
    have hprod_le : ∏ n ∈ Finset.range m, ‖PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))‖ ≤
        (∏ n ∈ Finset.range m, g n) *
          ∏ n ∈ Finset.range m, Real.exp (|z.im| * (inghamNode B q n)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm_le
    have hg_prod : ∏ n ∈ Finset.range m, g n = Real.exp (-(N : ℝ)) := by
      rw [← Finset.prod_range_mul_prod_Ico _ hm]
      have h1 : ∏ n ∈ Finset.range N, g n = Real.exp (-(N : ℝ)) := by
        have heq : ∀ n ∈ Finset.range N, g n = Real.exp (-1) := fun n hn ↦ by
          simp [g, Finset.mem_range.mp hn]
        rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_range, ← Real.exp_natCast_mul]
        congr 1
        ring
      have h2 : ∏ n ∈ Finset.Ico N m, g n = 1 := by
        refine Finset.prod_eq_one fun n hn ↦ ?_
        have hge : ¬ n < N := not_lt.mpr (Finset.mem_Ico.mp hn).1
        simp [g, hge]
      rw [h1, h2, mul_one]
    have hexp_prod : ∏ n ∈ Finset.range m, Real.exp (|z.im| * (inghamNode B q n)⁻¹) ≤
        Real.exp (B * |z.im|) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_comm B |z.im|]
      exact mul_le_mul_of_nonneg_left (sum_inv_inghamNode_le hB hq0 hq1 (Finset.range m))
        (abs_nonneg z.im)
    have hfloor : c * |z.re| ^ q < (N : ℝ) + 1 := by
      rw [← hpow_eq]
      exact Nat.lt_floor_add_one _
    calc ∏ n ∈ Finset.range m, ‖PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))‖
        ≤ (∏ n ∈ Finset.range m, g n) *
            ∏ n ∈ Finset.range m, Real.exp (|z.im| * (inghamNode B q n)⁻¹) := hprod_le
      _ ≤ Real.exp (-(N : ℝ)) * Real.exp (B * |z.im|) := by
          rw [hg_prod]
          exact mul_le_mul_of_nonneg_left hexp_prod (Real.exp_pos _).le
      _ = Real.exp (B * |z.im| - (N : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (B * |z.im| - c * |z.re| ^ q + 1) := by
          refine Real.exp_le_exp.mpr ?_
          linarith
  have htend :
      Tendsto
        (fun m : ℕ ↦ ‖∏ n ∈ Finset.range m, PaperLib.Complex.sinc (z / (inghamNode B q n : ℂ))‖)
        atTop (𝓝 ‖inghamSincProduct B q z‖) :=
    (continuous_norm.tendsto _).comp (hasProd_inghamSincProduct hB hq0 hq1 z).tendsto_prod_nat
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨N, hpartial⟩)

end InghamSincProduct

end Complex

namespace MeasureTheory

/-! ### 4. Ingham–Beurling–Björck Existence Theorem and Sharpness -/

section InghamBeurlingBjorck

private lemma memLp_two_of_norm_le_exp_neg_rpow {σ : ℝ} (hσ0 : 0 < σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hbd : ∀ x : ℝ, ‖f x‖ ≤ Real.exp (-|x| ^ σ)) :
    MemLp f 2 volume := by
  let k : ℕ := Nat.ceil (2 / σ)
  have hk_ge : 2 / σ ≤ (k : ℝ) := Nat.le_ceil (2 / σ)
  have hk_mul : 2 ≤ σ * (k : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hσ0).mp hk_ge
  let C : ℝ := 4 * (Nat.factorial k : ℝ)
  have hfac_ge : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hdom_bd : ∀ x : ℝ, ‖f x‖ ≤ 1 ∧ ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-2 : ℝ) := by
    intro x
    have hf1 : ‖f x‖ ≤ 1 :=
      (hbd x).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg x) σ)))
    refine ⟨hf1, ?_⟩
    by_cases hx : |x| ≤ 1
    · have hx1 : 1 + ‖x‖ ≤ 2 := by
        rw [Real.norm_eq_abs]
        linarith
      have hpos : 0 < 1 + ‖x‖ := by positivity
      have hsq : (1 + ‖x‖) ^ 2 ≤ 4 := by nlinarith
      have hinv : (1 : ℝ) ≤ 4 * (1 + ‖x‖) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← div_eq_mul_inv, one_le_div (by positivity)]
        exact hsq
      have h4C : (4 : ℝ) ≤ C := by
        dsimp only [C]
        nlinarith
      calc ‖f x‖ ≤ 1 := hf1
        _ ≤ 4 * (1 + ‖x‖) ^ (-2 : ℝ) := hinv
        _ ≤ C * (1 + ‖x‖) ^ (-2 : ℝ) := by gcongr
    · have hx_gt : 1 < |x| := lt_of_not_ge hx
      let u : ℝ := |x| ^ σ
      have hu_gt : 1 < u := Real.one_lt_rpow hx_gt hσ0
      have hu_pos : 0 < u := zero_lt_one.trans hu_gt
      have hexp_ge : u ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u :=
        Real.pow_div_factorial_le_exp u hu_pos.le k
      have hexp_le : Real.exp (-u) ≤ (Nat.factorial k : ℝ) / u ^ k := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos k)]
        rw [div_le_iff₀ (by positivity)] at hexp_ge
        simpa [one_mul, mul_comm] using hexp_ge
      have huk_ge : |x| ^ 2 ≤ u ^ k := by
        have h1 : u ^ k = |x| ^ (σ * (k : ℝ)) := by
          dsimp only [u]
          rw [← Real.rpow_natCast (|x| ^ σ), ← Real.rpow_mul (abs_nonneg x)]
        rw [h1, ← Real.rpow_natCast |x| 2]
        exact Real.rpow_le_rpow_of_exponent_le hx_gt.le (by simpa using hk_mul)
      have h1x : 1 + ‖x‖ ≤ 2 * |x| := by
        rw [Real.norm_eq_abs]
        linarith
      have hpos : 0 < 1 + ‖x‖ := by positivity
      have hsq : (1 + ‖x‖) ^ 2 ≤ 4 * |x| ^ 2 := by nlinarith
      have hinv_le : (|x| ^ 2)⁻¹ ≤ 4 * (1 + ‖x‖) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc ‖f x‖
          ≤ Real.exp (-u) := hbd x
        _ ≤ (Nat.factorial k : ℝ) / u ^ k := hexp_le
        _ ≤ (Nat.factorial k : ℝ) / |x| ^ 2 := by gcongr
        _ = (Nat.factorial k : ℝ) * (|x| ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (Nat.factorial k : ℝ) * (4 * (1 + ‖x‖) ^ (-2 : ℝ)) := by gcongr
        _ = C * (1 + ‖x‖) ^ (-2 : ℝ) := by dsimp only [C]; ring
  have hdom_int : Integrable (fun x : ℝ ↦ C * (1 + ‖x‖) ^ (-2 : ℝ)) volume :=
    (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul C
  have hsq_int : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume := by
    refine hdom_int.mono' (hf_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖f x‖ ^ 2 = ‖f x‖ * ‖f x‖ := sq _
      _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right (hdom_bd x).1 (norm_nonneg _)
      _ = ‖f x‖ := one_mul _
      _ ≤ C * (1 + ‖x‖) ^ (-2 : ℝ) := (hdom_bd x).2
  exact (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr hsq_int

/-- **Ingham–Beurling–Björck existence theorem**: for any bandwidth `0 < B`, subexponential order
`0 < σ < 1`, and base point `x₀ : ℝ`, there exists an entire function `ψ : ℂ → ℂ` that is
real-valued on `ℝ`, strictly positive at `x₀`, satisfies
`‖ψ z‖ ≤ Real.exp (B * |z.im| - |z.re| ^ σ)` for all `z : ℂ`, belongs to `L²(ℝ)`, and whose
restriction to `ℝ` is `B`-band-limited. -/
theorem exists_entire_isBandLimited_norm_le_exp_sub_rpow {B σ : ℝ} (hB : 0 < B) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (x₀ : ℝ) :
    ∃ ψ : ℂ → ℂ,
      Differentiable ℂ ψ ∧
      (∀ x : ℝ, (ψ (x : ℂ)).im = 0) ∧
      0 < (ψ (x₀ : ℂ)).re ∧
      (∀ z : ℂ, ‖ψ z‖ ≤ Real.exp (B * |z.im| - |z.re| ^ σ)) ∧
      MemLp (fun x : ℝ ↦ ψ (x : ℂ)) 2 volume ∧
      IsBandLimited B (fun x : ℝ ↦ ψ (x : ℂ)) ∧
      IsRealBandLimited B (fun x : ℝ ↦ (ψ (x : ℂ)).re) := by
  let q : ℝ := (1 + σ) / 2
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hσq : σ < q := by dsimp only [q]; linarith
  let c : ℝ := (Real.exp 1 * (Complex.inghamSeriesSum q / B)) ^ (-q)
  have hc_pos : 0 < c := by
    have hS := Complex.one_le_inghamSeriesSum hq0 hq1
    positivity
  let R : ℝ := max (2 * |x₀|) (((2 : ℝ) ^ q / c) ^ ((q - σ)⁻¹))
  have hR_nonneg : 0 ≤ R := le_trans (by positivity) (le_max_left _ _)
  let ε : ℝ := Real.exp (-(R ^ σ + 1))
  have hε_pos : 0 < ε := Real.exp_pos _
  let ψ : ℂ → ℂ := fun z ↦ (ε : ℂ) * Complex.inghamSincProduct B q (z - (x₀ : ℂ))
  have hψ_diff : Differentiable ℂ ψ :=
    ((Complex.differentiable_inghamSincProduct hB hq0 hq1).comp
      (differentiable_id.sub_const _)).const_mul _
  have hψ_im : ∀ x : ℝ, (ψ (x : ℂ)).im = 0 := fun x ↦ by
    dsimp only [ψ]
    rw [← Complex.ofReal_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.inghamSincProduct_ofReal_im, mul_zero]
  have hψ_pos : 0 < (ψ (x₀ : ℂ)).re := by
    dsimp only [ψ]
    rw [sub_self, Complex.inghamSincProduct_zero, mul_one, Complex.ofReal_re]
    exact hε_pos
  have hψ_bd : ∀ z : ℂ, ‖ψ z‖ ≤ Real.exp (B * |z.im| - |z.re| ^ σ) := fun z ↦ by
    have hprod := Complex.norm_inghamSincProduct_le hB hq0 hq1 (z - (x₀ : ℂ))
    have hzim : (z - (x₀ : ℂ)).im = z.im := by simp
    have hzre : (z - (x₀ : ℂ)).re = z.re - x₀ := by simp
    rw [hzim, hzre] at hprod
    have hnorm : ‖ψ z‖ = ε * ‖Complex.inghamSincProduct B q (z - (x₀ : ℂ))‖ := by
      dsimp only [ψ]
      rw [norm_mul, Complex.norm_of_nonneg hε_pos.le]
    have hcore : |z.re| ^ σ - c * |z.re - x₀| ^ q ≤ R ^ σ := by
      by_cases hle : |z.re| ≤ R
      · have hr1 : |z.re| ^ σ ≤ R ^ σ := Real.rpow_le_rpow (abs_nonneg _) hle hσ0.le
        have hr2 : 0 ≤ c * |z.re - x₀| ^ q := by positivity
        linarith
      · have hlt : R < |z.re| := lt_of_not_ge hle
        have h2x : 2 * |x₀| ≤ R := le_max_left _ _
        have hR2 : ((2 : ℝ) ^ q / c) ^ ((q - σ)⁻¹) ≤ R := le_max_right _ _
        have hqσ : 0 < q - σ := sub_pos.mpr hσq
        have hrev : |z.re| / 2 ≤ |z.re - x₀| := by
          have htri : |z.re| - |x₀| ≤ |z.re - x₀| := abs_sub_abs_le_abs_sub z.re x₀
          linarith
        have hpos_zre : 0 < |z.re| := lt_of_le_of_lt (by positivity) hlt
        have hpow_ge : (2 : ℝ) ^ q / c ≤ |z.re| ^ (q - σ) := by
          calc (2 : ℝ) ^ q / c
              = (((2 : ℝ) ^ q / c) ^ ((q - σ)⁻¹)) ^ (q - σ) := by
                rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hqσ.ne', Real.rpow_one]
            _ ≤ R ^ (q - σ) := Real.rpow_le_rpow (by positivity) hR2 hqσ.le
            _ ≤ |z.re| ^ (q - σ) := Real.rpow_le_rpow hR_nonneg hlt.le hqσ.le
        have hsplit : |z.re| ^ q = |z.re| ^ (q - σ) * |z.re| ^ σ := by
          rw [← Real.rpow_add hpos_zre, sub_add_cancel]
        have hmain : |z.re| ^ σ ≤ c * |z.re - x₀| ^ q := by
          calc |z.re| ^ σ
              = (c / (2 : ℝ) ^ q) * ((2 : ℝ) ^ q / c) * |z.re| ^ σ := by
                field_simp [hc_pos.ne', (by positivity : (2 : ℝ) ^ q ≠ 0)]
            _ ≤ (c / (2 : ℝ) ^ q) * |z.re| ^ (q - σ) * |z.re| ^ σ := by gcongr
            _ = c * (|z.re| / 2) ^ q := by
                rw [mul_assoc (c / (2 : ℝ) ^ q), ← hsplit,
                  Real.div_rpow hpos_zre.le (by positivity)]
                ring
            _ ≤ c * |z.re - x₀| ^ q :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrev hq0.le)
                  hc_pos.le
        have hRσ : 0 ≤ R ^ σ := Real.rpow_nonneg hR_nonneg σ
        linarith
    calc ‖ψ z‖
        ≤ ε * Real.exp (B * |z.im| - c * |z.re - x₀| ^ q + 1) := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_left hprod hε_pos.le
      _ = Real.exp (B * |z.im| - c * |z.re - x₀| ^ q + 1 - (R ^ σ + 1)) := by
          dsimp only [ε]
          rw [mul_comm, ← Real.exp_add]
          rfl
      _ ≤ Real.exp (B * |z.im| - |z.re| ^ σ) := by
          refine Real.exp_le_exp.mpr ?_
          linarith
  have hψ_mem : MemLp (fun x : ℝ ↦ ψ (x : ℂ)) 2 volume := by
    refine memLp_two_of_norm_le_exp_neg_rpow hσ0
      (hψ_diff.continuous.comp Complex.continuous_ofReal) fun x ↦ ?_
    simpa only [Complex.ofReal_im, abs_zero, mul_zero, zero_sub, Complex.ofReal_re] using
      hψ_bd (x : ℂ)
  have hψ_exp : ∀ z : ℂ, ‖ψ z‖ ≤ 1 * Real.exp (B * |z.im|) := fun z ↦ by
    rw [one_mul]
    refine (hψ_bd z).trans (Real.exp_le_exp.mpr ?_)
    have hr : 0 ≤ |z.re| ^ σ := Real.rpow_nonneg (abs_nonneg z.re) σ
    linarith
  have hψ_bl : IsBandLimited B (fun x : ℝ ↦ ψ (x : ℂ)) :=
    isBandLimited_of_differentiable_exp_bound hB.le hψ_diff hψ_mem hψ_exp
  have hψ_rbl : IsRealBandLimited B (fun x : ℝ ↦ (ψ (x : ℂ)).re) := by
    rw [isRealBandLimited_iff]
    have hreal : (fun x : ℝ ↦ ((ψ (x : ℂ)).re : ℂ)) = fun x : ℝ ↦ ψ (x : ℂ) := by
      ext x
      exact Complex.ext rfl (hψ_im x).symm
    rwa [hreal]
  exact ⟨ψ, hψ_diff, hψ_im, hψ_pos, hψ_bd, hψ_mem, hψ_bl, hψ_rbl⟩

/-- Real-valued form of the Ingham–Beurling–Björck existence theorem: for any bandwidth `0 < B`,
subexponential order `0 < σ < 1`, and base point `x₀ : ℝ`, there exists a $C^\infty$-smooth real
`B`-band-limited function `f : ℝ → ℝ` satisfying `0 < f x₀` and `|f x| ≤ Real.exp (-|x| ^ σ)`
for all `x : ℝ`. -/
theorem exists_real_isBandLimited_norm_le_exp_sub_rpow {B σ : ℝ} (hB : 0 < B) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (x₀ : ℝ) :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ⊤ f ∧
      0 < f x₀ ∧
      (∀ x : ℝ, |f x| ≤ Real.exp (-|x| ^ σ)) ∧
      IsRealBandLimited B f := by
  obtain ⟨ψ, hψ_diff, hψ_im, hψ_pos, hψ_bd, -, -, hψ_rbl⟩ :=
    exists_entire_isBandLimited_norm_le_exp_sub_rpow hB hσ0 hσ1 x₀
  refine ⟨fun x : ℝ ↦ (ψ (x : ℂ)).re, hψ_diff.contDiff.real_of_complex, hψ_pos, fun x ↦ ?_,
    hψ_rbl⟩
  have hbx := hψ_bd (x : ℂ)
  have hre : ‖ψ (x : ℂ)‖ = |(ψ (x : ℂ)).re| := by
    rw [Complex.norm_def, Complex.normSq_apply, hψ_im x, mul_zero, add_zero, ← sq,
      Real.sqrt_sq_eq_abs]
  simpa only [Complex.ofReal_im, abs_zero, mul_zero, zero_sub, Complex.ofReal_re, hre] using hbx

/-- Concrete positive witness for the Ingham–Beurling–Björck theorem at bandwidth `B = 1 / 2`,
subexponential order `σ = 2 / 3`, and base point `x₀ = 1`. -/
theorem exists_nonzero_subexp_isRealBandLimited :
    ∃ f : ℝ → ℝ,
      Continuous f ∧
      f ≠ 0 ∧
      0 < f 1 ∧
      (∀ x : ℝ, |f x| ≤ Real.exp (-|x| ^ ((2 : ℝ) / 3))) ∧
      IsRealBandLimited (1 / 2) f := by
  obtain ⟨f, hf_smooth, hf1, hdec, hf_rbl⟩ :=
    exists_real_isBandLimited_norm_le_exp_sub_rpow (B := 1 / 2) (σ := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num) 1
  refine ⟨f, hf_smooth.continuous, fun h0 ↦ ?_, hf1, hdec, hf_rbl⟩
  have h1 : f 1 = 0 := congrFun h0 1
  linarith

/-- Sharpness witness at the critical exponent `σ = 1`: for every bandwidth `B : ℝ`, no nonzero
continuous `B`-band-limited function `f : ℝ → ℂ` satisfies `‖f x‖ ≤ Real.exp (-|x|)` for all
`x : ℝ`. -/
theorem not_exists_nonzero_bandLimited_exp_one (B : ℝ) :
    ¬ ∃ f : ℝ → ℂ,
      Continuous f ∧
      f ≠ 0 ∧
      (∀ x : ℝ, ‖f x‖ ≤ Real.exp (-|x|)) ∧
      IsBandLimited B f := by
  rintro ⟨f, hf_cont, hf_ne, hdec, hf_bl⟩
  refine hf_ne (eq_zero_of_isBandLimited_of_continuous_of_exp_decay (M := 1) zero_lt_one
    hf_cont hf_bl ?_)
  intro x
  simpa using hdec x

end InghamBeurlingBjorck

end MeasureTheory
