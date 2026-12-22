module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Logarithmic Capacity Scaling Laws for Array Channels

In Gaussian array communications, the real additive white Gaussian noise (AWGN) channel capacity
per real degree of freedom at signal-to-noise ratio $\mathrm{snr} \ge 0$ is given in bits by
$$C_{\mathbb{R}}(\mathrm{snr}) = \frac{1}{2} \log_2(1 + \mathrm{snr}).$$
When an array of size parameter $M \to \infty$ operates in different beamforming or aperture
regimes, normalizing $C_{\mathbb{R}}(\mathrm{snr}(M))$ by the reference logarithmic scale $\log_2 M$
separates the asymptotic scaling slopes:

- **Constant or convergent SNR ($\mathrm{snr}(M) \to \mathrm{snr}_\infty \ge 0$)**: the normalized
  rate $C_{\mathbb{R}}(\mathrm{snr}(M)) / \log_2 M$ converges to $0$
  (`PaperLib.InformationTheory.tendsto_halfLog2Rate_const_div_log2`).
- **Linear amplitude scaling ($\mathrm{snr}(M) = \gamma (a + b M)^2$ with $\gamma, b > 0$)**: the
  normalized rate converges to $1$
  (`PaperLib.InformationTheory.tendsto_halfLog2Rate_linear_div_log2`).
- **Quadratic amplitude sandwich ($h(M) \asymp b M_1(M) M_2(M)$ with $M_1(M)/M \to \rho > 0$ and
  $M_2(M)/M \to \eta > 0$)**: the normalized rate $C_{\mathbb{R}}(\gamma h(M)^2) / \log_2 M$
  converges to $2$ (`PaperLib.InformationTheory.tendsto_halfLog2Rate_quadratic_sandwich`).
- **Optimal quadratic array partition**: for a three-way partition with two equal fractional
  allocations $\rho$ and residual allocation $1 - 2\rho$, the product $\rho(1 - 2\rho)$ satisfies
  $\rho(1 - 2\rho) \le \frac{1}{8}$ with equality if and only if $\rho = \frac{1}{4}$
  (`PaperLib.InformationTheory.quadPartition_le_one_eighth`,
  `PaperLib.InformationTheory.quadPartition_eq_one_eighth_iff`).

## Main declarations

* `PaperLib.InformationTheory.halfLog2Rate`, `PaperLib.InformationTheory.halfLog2Rate_def`,
  `PaperLib.InformationTheory.halfLog2Rate_zero`, `PaperLib.InformationTheory.halfLog2Rate_one`,
  `PaperLib.InformationTheory.halfLog2Rate_nonneg`,
  `PaperLib.InformationTheory.halfLog2Rate_pos_iff`,
  `PaperLib.InformationTheory.halfLog2Rate_pos`, `PaperLib.InformationTheory.halfLog2Rate_mono`,
  `PaperLib.InformationTheory.halfLog2Rate_strictMono`,
  `PaperLib.InformationTheory.halfLog2Rate_le_iff`,
  `PaperLib.InformationTheory.halfLog2Rate_lt_iff`: real AWGN half-logarithmic rate and order API.
* `PaperLib.InformationTheory.half_logb_lt_halfLog2Rate`,
  `PaperLib.InformationTheory.halfLog2Rate_le_half_logb_add_half`: non-asymptotic high-SNR
  logarithmic sandwich bounds.
* `PaperLib.InformationTheory.tendsto_halfLog2Rate_div_log2_of_tendsto`,
  `PaperLib.InformationTheory.tendsto_halfLog2Rate_const_div_log2`,
  `PaperLib.InformationTheory.tendsto_halfLog2Rate_div_log2_of_tendsto_div_pow`,
  `PaperLib.InformationTheory.tendsto_halfLog2Rate_sq_div_log2_of_tendsto_div_pow`: general
  logarithmic scaling principles relative to $\log_2 M$.
* `PaperLib.InformationTheory.tendsto_halfLog2Rate_linear_div_log2`,
  `PaperLib.InformationTheory.tendsto_halfLog2Rate_sq_div_log2`,
  `PaperLib.InformationTheory.tendsto_quadratic_sandwich_div_sq`,
  `PaperLib.InformationTheory.tendsto_halfLog2Rate_quadratic_sandwich`,
  `PaperLib.InformationTheory.tendsto_halfLog2Rate_prod_sq_div_log2`: linear ($1\times$) and
  quadratic ($2\times$) array-channel scaling laws.
* `PaperLib.InformationTheory.quadPartition_sub_one_eighth`,
  `PaperLib.InformationTheory.quadPartition_le_one_eighth`,
  `PaperLib.InformationTheory.quadPartition_eq_one_eighth_iff`,
  `PaperLib.InformationTheory.quadPartition_at_quarter`,
  `PaperLib.InformationTheory.quadPartition_nonneg`,
  `PaperLib.InformationTheory.quadPartition_pos`,
  `PaperLib.InformationTheory.tendsto_nat_div_const_div`,
  `PaperLib.InformationTheory.tendsto_halfLog2Rate_quarter_partition`: quadratic partition bound,
  unique maximizer $\rho = 1/4$, and constructive quarter-partition benchmark.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x.
* B. Zheng, C. You, and R. Zhang, *Double-IRS Assisted Multi-User MIMO: Cooperative Passive
  Beamforming Design*, IEEE Trans. Wireless Commun., 2021, doi:10.1109/twc.2021.3059945.
* Zhenyu Kang, Changsheng You, Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and
  Capacity Scaling*, arXiv:2105.08495 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Real
open scoped Topology

namespace PaperLib.InformationTheory

/-! ### Half-Logarithmic AWGN Capacity Rate -/

section HalfLog2Rate

/-- Real AWGN channel capacity per real degree of freedom at signal-to-noise ratio `snr`,
defined in bits by $\frac{1}{2} \log_2(1 + \mathrm{snr})$. -/
noncomputable def halfLog2Rate (snr : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + snr)

/-- Definitional unfolding of `halfLog2Rate`. -/
theorem halfLog2Rate_def (snr : ℝ) :
    halfLog2Rate snr = (1 / 2 : ℝ) * Real.logb 2 (1 + snr) := by rfl

/-- At zero signal-to-noise ratio, `halfLog2Rate 0 = 0`. -/
@[simp, grind =]
theorem halfLog2Rate_zero : halfLog2Rate 0 = 0 := by
  simp [halfLog2Rate_def]

/-- At unit signal-to-noise ratio, `halfLog2Rate 1 = 1 / 2`. -/
@[simp, grind =]
theorem halfLog2Rate_one : halfLog2Rate 1 = 1 / 2 := by
  rw [halfLog2Rate_def]
  norm_num

/-- `halfLog2Rate snr` is nonnegative whenever `0 ≤ snr`. -/
theorem halfLog2Rate_nonneg {snr : ℝ} (h : 0 ≤ snr) : 0 ≤ halfLog2Rate snr := by
  rw [halfLog2Rate_def]
  refine mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two ?_)
  linarith

/-- For `snr > -1`, `halfLog2Rate snr` is strictly positive if and only if `0 < snr`. -/
theorem halfLog2Rate_pos_iff {snr : ℝ} (h : -1 < snr) : 0 < halfLog2Rate snr ↔ 0 < snr := by
  rw [halfLog2Rate_def, mul_pos_iff_of_pos_left (by positivity),
    Real.logb_pos_iff one_lt_two (by linarith)]
  constructor <;> intro hs <;> linarith

/-- `halfLog2Rate snr` is strictly positive whenever `0 < snr`. -/
theorem halfLog2Rate_pos {snr : ℝ} (h : 0 < snr) : 0 < halfLog2Rate snr :=
  (halfLog2Rate_pos_iff (by linarith)).mpr h

/-- Monotonicity of `halfLog2Rate` on `(-1, ∞)`: if `-1 < x` and `x ≤ y`, then
`halfLog2Rate x ≤ halfLog2Rate y`. -/
@[gcongr]
theorem halfLog2Rate_mono {x y : ℝ} (h₁ : -1 < x) (h₂ : x ≤ y) :
    halfLog2Rate x ≤ halfLog2Rate y := by
  rw [halfLog2Rate_def, halfLog2Rate_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

/-- Strict monotonicity of `halfLog2Rate` on `(-1, ∞)`: if `-1 < x` and `x < y`, then
`halfLog2Rate x < halfLog2Rate y`. -/
@[gcongr]
theorem halfLog2Rate_strictMono {x y : ℝ} (h₁ : -1 < x) (h₂ : x < y) :
    halfLog2Rate x < halfLog2Rate y := by
  rw [halfLog2Rate_def, halfLog2Rate_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)

/-- Order equivalence for `halfLog2Rate` on `(-1, ∞)`. -/
theorem halfLog2Rate_le_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    halfLog2Rate x ≤ halfLog2Rate y ↔ x ≤ y := by
  rw [halfLog2Rate_def, halfLog2Rate_def, mul_le_mul_iff_right₀ (by positivity),
    Real.logb_le_logb one_lt_two (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Strict order equivalence for `halfLog2Rate` on `(-1, ∞)`. -/
theorem halfLog2Rate_lt_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    halfLog2Rate x < halfLog2Rate y ↔ x < y := by
  rw [halfLog2Rate_def, halfLog2Rate_def, mul_lt_mul_iff_right₀ (by positivity),
    Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- High-SNR decomposition of `halfLog2Rate snr` for `0 < snr`. -/
theorem halfLog2Rate_eq_add_of_pos {snr : ℝ} (h : 0 < snr) :
    halfLog2Rate snr =
      (1 / 2 : ℝ) * Real.logb 2 snr + (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / snr) := by
  have h1 : 1 + snr = snr * (1 + 1 / snr) := by
    field_simp
    ring
  have h2 : (1 + 1 / snr) ≠ 0 := by positivity
  rw [halfLog2Rate_def, h1, Real.logb_mul h.ne' h2, mul_add]

/-- Strict high-SNR lower bound `(1 / 2) * logb 2 snr < halfLog2Rate snr` for `0 < snr`. -/
theorem half_logb_lt_halfLog2Rate {snr : ℝ} (h : 0 < snr) :
    (1 / 2 : ℝ) * Real.logb 2 snr < halfLog2Rate snr := by
  rw [halfLog2Rate_eq_add_of_pos h]
  have hlog : 0 < Real.logb 2 (1 + 1 / snr) := by
    refine Real.logb_pos one_lt_two ?_
    have hinv : 0 < 1 / snr := one_div_pos.mpr h
    linarith
  linarith

/-- Non-asymptotic high-SNR upper bound `halfLog2Rate snr ≤ (1 / 2) * logb 2 snr + 1 / 2`
for `1 ≤ snr`. -/
theorem halfLog2Rate_le_half_logb_add_half {snr : ℝ} (h : 1 ≤ snr) :
    halfLog2Rate snr ≤ (1 / 2 : ℝ) * Real.logb 2 snr + 1 / 2 := by
  have hpos : 0 < snr := zero_lt_one.trans_le h
  rw [halfLog2Rate_eq_add_of_pos hpos]
  have hle : Real.logb 2 (1 + 1 / snr) ≤ 1 := by
    have harg : 1 + 1 / snr ≤ 2 := by
      have hinv : 1 / snr ≤ 1 := div_le_one_of_le₀ h hpos.le
      linarith
    calc
      Real.logb 2 (1 + 1 / snr) ≤ Real.logb 2 2 :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) harg
      _ = 1 := Real.logb_self_eq_one one_lt_two
  linarith

end HalfLog2Rate

/-! ### General Logarithmic Scaling Principles -/

section GeneralScaling

/-- If a real sequence `g` converges to a nonnegative limit `snr ≥ 0`, then its normalized rate
`halfLog2Rate (g M) / Real.logb 2 M` converges to `0`. -/
theorem tendsto_halfLog2Rate_div_log2_of_tendsto {g : ℕ → ℝ} {snr : ℝ}
    (hsnr : 0 ≤ snr) (hg : Filter.Tendsto g Filter.atTop (nhds snr)) :
    Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate (g M) / Real.logb 2 M)
      Filter.atTop (nhds 0) := by
  have hne : 1 + snr ≠ 0 := by linarith
  have hrate : Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate (g M))
      Filter.atTop (nhds (halfLog2Rate snr)) := by
    simpa [halfLog2Rate_def] using ((hg.const_add 1).logb (b := 2) hne).const_mul (1 / 2 : ℝ)
  have hlog : Filter.Tendsto (fun M : ℕ ↦ Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  exact hrate.div_atTop hlog

/-- For any constant `snr ≥ 0`, the normalized rate `halfLog2Rate snr / Real.logb 2 M`
converges to `0` as `M → ∞`. -/
theorem tendsto_halfLog2Rate_const_div_log2 {snr : ℝ} (hsnr : 0 ≤ snr) :
    Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate snr / Real.logb 2 M)
      Filter.atTop (nhds 0) :=
  tendsto_halfLog2Rate_div_log2_of_tendsto hsnr tendsto_const_nhds

/-- General polynomial-SNR logarithmic scaling law: if `0 < p` and `g M / (M : ℝ) ^ p` converges
to a strictly positive limit `L > 0`, then `halfLog2Rate (g M) / Real.logb 2 M` converges to
`(p : ℝ) / 2`. -/
theorem tendsto_halfLog2Rate_div_log2_of_tendsto_div_pow
    {g : ℕ → ℝ} {p : ℕ} (hp : 0 < p) {L : ℝ} (hL : 0 < L)
    (hg : Filter.Tendsto (fun M : ℕ ↦ g M / (M : ℝ) ^ p) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate (g M) / Real.logb 2 M)
      Filter.atTop (nhds ((p : ℝ) / 2)) := by
  let u : ℕ → ℝ := fun M ↦ (1 : ℝ) / (M : ℝ) ^ p + g M / (M : ℝ) ^ p
  have hpow : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ p) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop hp.ne').comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ) ^ p) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hu : Filter.Tendsto u Filter.atTop (nhds L) := by
    simpa [u, zero_add] using hinv.add hg
  have hlogu : Filter.Tendsto (fun M : ℕ ↦ Real.logb 2 (u M))
      Filter.atTop (nhds (Real.logb 2 L)) :=
    hu.logb hL.ne'
  have hlogM : Filter.Tendsto (fun M : ℕ ↦ 2 * Real.logb 2 (M : ℝ))
      Filter.atTop Filter.atTop :=
    ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  have hrem : Filter.Tendsto (fun M : ℕ ↦ Real.logb 2 (u M) / (2 * Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds 0) :=
    hlogu.div_atTop hlogM
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ (p : ℝ) / 2 + Real.logb 2 (u M) / (2 * Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds ((p : ℝ) / 2)) := by
    simpa [add_zero] using (tendsto_const_nhds (x := (p : ℝ) / 2)).add hrem
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hu.eventually (Ioi_mem_nhds hL)] with M hM huM
  have hMgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 1 < M)
  have hMpos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans hMgt1
  have hMpne : (M : ℝ) ^ p ≠ 0 := pow_ne_zero p hMpos.ne'
  have hlogpos : 0 < Real.logb 2 (M : ℝ) := Real.logb_pos one_lt_two hMgt1
  have hprod : 1 + g M = (M : ℝ) ^ p * u M := by
    simp only [u]
    field_simp
  rw [halfLog2Rate_def, hprod, Real.logb_mul hMpne huM.ne', Real.logb_pow]
  field_simp

/-- Squared-amplitude specialization of `tendsto_halfLog2Rate_div_log2_of_tendsto_div_pow`:
if `0 < k`, `0 < γ`, and `h M / (M : ℝ) ^ k` converges to `L ≠ 0`, then
`halfLog2Rate (γ * (h M) ^ 2) / Real.logb 2 M` converges to `(k : ℝ)`. -/
theorem tendsto_halfLog2Rate_sq_div_log2_of_tendsto_div_pow
    {h : ℕ → ℝ} {k : ℕ} (hk : 0 < k) {γ L : ℝ} (hγ : 0 < γ) (hL : L ≠ 0)
    (hh : Filter.Tendsto (fun M : ℕ ↦ h M / (M : ℝ) ^ k) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate (γ * (h M) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds (k : ℝ)) := by
  have hg : Filter.Tendsto (fun M : ℕ ↦ (γ * (h M) ^ 2) / (M : ℝ) ^ (2 * k))
      Filter.atTop (nhds (γ * L ^ 2)) := by
    have hsq : Filter.Tendsto (fun M : ℕ ↦ γ * (h M / (M : ℝ) ^ k) ^ 2)
        Filter.atTop (nhds (γ * L ^ 2)) :=
      (hh.pow 2).const_mul γ
    refine hsq.congr (fun M ↦ ?_)
    ring
  have h2k : 0 < 2 * k := by lia
  have hγL : 0 < γ * L ^ 2 := mul_pos hγ (sq_pos_of_ne_zero hL)
  have hmain := tendsto_halfLog2Rate_div_log2_of_tendsto_div_pow h2k hγL hg
  have hcast : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by
    push_cast
    ring
  rwa [hcast] at hmain

end GeneralScaling

/-! ### Linear and Quadratic Array-Channel Scaling Laws -/

section ArrayScaling

/-- Linear array-gain scaling law: for `γ > 0` and `b > 0`, the normalized rate
`halfLog2Rate (γ * (a + b * (M : ℝ)) ^ 2) / Real.logb 2 M` converges to `1` as `M → ∞`. -/
theorem tendsto_halfLog2Rate_linear_div_log2 {γ a b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate (γ * (a + b * (M : ℝ)) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun M : ℕ ↦ (a + b * (M : ℝ)) / (M : ℝ) ^ 1)
      Filter.atTop (nhds b) := by
    have hlim : Filter.Tendsto (fun M : ℕ ↦ a / (M : ℝ) + b) Filter.atTop (nhds b) := by
      have ha : Filter.Tendsto (fun M : ℕ ↦ a / (M : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [zero_add] using ha.add_const b
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have _hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    field_simp
  simpa using tendsto_halfLog2Rate_sq_div_log2_of_tendsto_div_pow
    one_pos hγ hb.ne' hdiv

/-- Pure quadratic-SNR scaling benchmark (`a = 0`, `b = 1`): for `γ > 0`,
`halfLog2Rate (γ * (M : ℝ) ^ 2) / Real.logb 2 M` converges to `1`. -/
theorem tendsto_halfLog2Rate_sq_div_log2 {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate (γ * (M : ℝ) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds 1) := by
  simpa using tendsto_halfLog2Rate_linear_div_log2 (a := 0) hγ one_pos

/-- Normalized amplitude convergence for a sandwiched quadratic subarray product:
if `M₁ M / M → ρ > 0`, `M₂ M / M → η > 0`, and `h M` is eventually sandwiched between
`max (b * (M₁ M * M₂ M) - a) 0` and `a + b * (M₁ M * M₂ M) + c₁ * M₁ M + c₂ * M₂ M`
with `b > 0`, then `h M / (M : ℝ) ^ 2 → b * ρ * η`. -/
theorem tendsto_quadratic_sandwich_div_sq
    {a b c₁ c₂ ρ η : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hη : 0 < η)
    {M₁ M₂ : ℕ → ℕ}
    (hM₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (hM₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds η))
    {h : ℕ → ℝ}
    (hlow : ∀ᶠ M in Filter.atTop, max (b * ((M₁ M : ℝ) * M₂ M) - a) 0 ≤ h M)
    (hupp : ∀ᶠ M in Filter.atTop,
      h M ≤ a + b * ((M₁ M : ℝ) * M₂ M) + c₁ * M₁ M + c₂ * M₂ M) :
    Filter.Tendsto (fun M : ℕ ↦ h M / (M : ℝ) ^ 2) Filter.atTop (nhds (b * ρ * η)) := by
  have hsq : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have ha : Filter.Tendsto (fun M : ℕ ↦ a / (M : ℝ) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hprod : Filter.Tendsto (fun M : ℕ ↦ b * (((M₁ M : ℝ) / M) * ((M₂ M : ℝ) / M)))
      Filter.atTop (nhds (b * ρ * η)) := by
    simpa [mul_assoc] using (hM₁.mul hM₂).const_mul b
  have hlowLim : Filter.Tendsto
      (fun M : ℕ ↦ max (b * (((M₁ M : ℝ) / M) * ((M₂ M : ℝ) / M)) - a / (M : ℝ) ^ 2) 0)
      Filter.atTop (nhds (b * ρ * η)) := by
    have hsub : Filter.Tendsto
        (fun M : ℕ ↦ b * (((M₁ M : ℝ) / M) * ((M₂ M : ℝ) / M)) - a / (M : ℝ) ^ 2)
        Filter.atTop (nhds (b * ρ * η)) := by
      simpa [sub_zero] using hprod.sub ha
    have hmax : Filter.Tendsto
        (fun M : ℕ ↦ max (b * (((M₁ M : ℝ) / M) * ((M₂ M : ℝ) / M)) - a / (M : ℝ) ^ 2) 0)
        Filter.atTop (nhds (max (b * ρ * η) 0)) :=
      (continuous_id.max continuous_const).tendsto _ |>.comp hsub
    have hnonneg : 0 ≤ b * ρ * η := by positivity
    rwa [max_eq_left hnonneg] at hmax
  have hc₁ : Filter.Tendsto (fun M : ℕ ↦ c₁ * ((M₁ M : ℝ) / M) / M) Filter.atTop (nhds 0) :=
    (hM₁.const_mul c₁).div_atTop tendsto_natCast_atTop_atTop
  have hc₂ : Filter.Tendsto (fun M : ℕ ↦ c₂ * ((M₂ M : ℝ) / M) / M) Filter.atTop (nhds 0) :=
    (hM₂.const_mul c₂).div_atTop tendsto_natCast_atTop_atTop
  have huppLim : Filter.Tendsto
      (fun M : ℕ ↦ a / (M : ℝ) ^ 2 + b * (((M₁ M : ℝ) / M) * ((M₂ M : ℝ) / M)) +
        c₁ * ((M₁ M : ℝ) / M) / M + c₂ * ((M₂ M : ℝ) / M) / M)
      Filter.atTop (nhds (b * ρ * η)) := by
    simpa [zero_add, add_zero] using ((ha.add hprod).add hc₁).add hc₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowLim huppLim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hlow] with M hM hMlow
    have _hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    refine max_le ?_ ?_
    · have h1 : b * (((M₁ M : ℝ) / M) * ((M₂ M : ℝ) / M)) - a / (M : ℝ) ^ 2 =
          (b * ((M₁ M : ℝ) * M₂ M) - a) / (M : ℝ) ^ 2 := by
        field_simp
      rw [h1]
      exact div_le_div_of_nonneg_right ((le_max_left _ _).trans hMlow) (by positivity)
    · exact div_nonneg ((le_max_right _ _).trans hMlow) (by positivity)
  · filter_upwards [eventually_ge_atTop 1, hupp] with M hM hMupp
    have _hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    have h1 : (a + b * ((M₁ M : ℝ) * M₂ M) + c₁ * M₁ M + c₂ * M₂ M) / (M : ℝ) ^ 2 =
        a / (M : ℝ) ^ 2 + b * (((M₁ M : ℝ) / M) * ((M₂ M : ℝ) / M)) +
          c₁ * ((M₁ M : ℝ) / M) / M + c₂ * ((M₂ M : ℝ) / M) / M := by
      field_simp
    rw [← h1]
    exact div_le_div_of_nonneg_right hMupp (by positivity)

/-- Quadratic array-channel scaling law: under linear subarray growth `M₁ M / M → ρ > 0`
and `M₂ M / M → η > 0` and a two-sided quadratic sandwich on the channel amplitude `h M`,
the normalized rate `halfLog2Rate (γ * (h M) ^ 2) / Real.logb 2 M` converges to `2`. -/
theorem tendsto_halfLog2Rate_quadratic_sandwich
    {γ a b c₁ c₂ ρ η : ℝ} (hγ : 0 < γ) (hb : 0 < b) (hρ : 0 < ρ) (hη : 0 < η)
    {M₁ M₂ : ℕ → ℕ}
    (hM₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (hM₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds η))
    {h : ℕ → ℝ}
    (hlow : ∀ᶠ M in Filter.atTop, max (b * ((M₁ M : ℝ) * M₂ M) - a) 0 ≤ h M)
    (hupp : ∀ᶠ M in Filter.atTop,
      h M ≤ a + b * ((M₁ M : ℝ) * M₂ M) + c₁ * M₁ M + c₂ * M₂ M) :
    Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate (γ * (h M) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds 2) := by
  have hh := tendsto_quadratic_sandwich_div_sq hb hρ hη hM₁ hM₂ hlow hupp
  have hprodNe : b * ρ * η ≠ 0 := by positivity
  simpa using tendsto_halfLog2Rate_sq_div_log2_of_tendsto_div_pow
    (k := 2) (by decide) hγ hprodNe hh

/-- Exact subarray-product benchmark (`a = 0`, `b = 1`, `c₁ = 0`, `c₂ = 0`): if
`M₁ M / M → ρ > 0` and `M₂ M / M → η > 0`, then
`halfLog2Rate (γ * ((M₁ M : ℝ) * M₂ M) ^ 2) / Real.logb 2 M` converges to `2`. -/
theorem tendsto_halfLog2Rate_prod_sq_div_log2
    {γ ρ η : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hη : 0 < η)
    {M₁ M₂ : ℕ → ℕ}
    (hM₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (hM₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds η)) :
    Filter.Tendsto (fun M : ℕ ↦ halfLog2Rate (γ * ((M₁ M : ℝ) * M₂ M) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds 2) := by
  refine tendsto_halfLog2Rate_quadratic_sandwich (a := 0) (b := 1) (c₁ := 0) (c₂ := 0)
    hγ one_pos hρ hη hM₁ hM₂ ?_ ?_
  · filter_upwards with M
    simp only [one_mul, sub_zero]
    exact max_le le_rfl (by positivity)
  · filter_upwards with M
    simp

end ArrayScaling

/-! ### Optimal Quadratic Partition and Constructive Witness -/

section QuadPartition

/-- Exact sum-of-squares identity `1 / 8 - ρ * (1 - 2 * ρ) = 2 * (ρ - 1 / 4) ^ 2`. -/
theorem quadPartition_sub_one_eighth (ρ : ℝ) :
    1 / 8 - ρ * (1 - 2 * ρ) = 2 * (ρ - 1 / 4) ^ 2 := by
  ring

/-- Upper bound `ρ * (1 - 2 * ρ) ≤ 1 / 8` for all `ρ : ℝ`. -/
theorem quadPartition_le_one_eighth (ρ : ℝ) : ρ * (1 - 2 * ρ) ≤ 1 / 8 := by
  have hsq : 0 ≤ 2 * (ρ - 1 / 4) ^ 2 := by positivity
  rw [← quadPartition_sub_one_eighth] at hsq
  linarith

/-- Characterization of equality: `ρ * (1 - 2 * ρ) = 1 / 8` if and only if `ρ = 1 / 4`. -/
theorem quadPartition_eq_one_eighth_iff (ρ : ℝ) :
    ρ * (1 - 2 * ρ) = 1 / 8 ↔ ρ = 1 / 4 := by
  have hsub : ρ * (1 - 2 * ρ) = 1 / 8 ↔ 1 / 8 - ρ * (1 - 2 * ρ) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsub, quadPartition_sub_one_eighth, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  norm_num

/-- Evaluation of the quadratic partition product at the unique maximizer `ρ = 1 / 4`. -/
theorem quadPartition_at_quarter : (1 / 4 : ℝ) * (1 - 2 * (1 / 4)) = 1 / 8 := by
  norm_num

/-- Nonnegativity of `ρ * (1 - 2 * ρ)` on the feasible partition interval `[0, 1 / 2]`. -/
theorem quadPartition_nonneg {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1 / 2) :
    0 ≤ ρ * (1 - 2 * ρ) :=
  mul_nonneg h₀ (by linarith)

/-- Strict positivity of `ρ * (1 - 2 * ρ)` on the open partition interval `(0, 1 / 2)`. -/
theorem quadPartition_pos {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1 / 2) :
    0 < ρ * (1 - 2 * ρ) :=
  mul_pos h₀ (by linarith)

/-- Asymptotic fraction `((M / d : ℕ) : ℝ) / M → 1 / d` for any positive integer divisor
`d > 0`. -/
theorem tendsto_nat_div_const_div {d : ℕ} (hd : 0 < d) :
    Filter.Tendsto (fun M : ℕ ↦ ((M / d : ℕ) : ℝ) / M) Filter.atTop (nhds (1 / (d : ℝ))) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlow : Filter.Tendsto (fun M : ℕ ↦ 1 / (d : ℝ) - ((d : ℝ) - 1) / ((d : ℝ) * M))
      Filter.atTop (nhds (1 / (d : ℝ))) := by
    have hdM : Filter.Tendsto (fun M : ℕ ↦ (d : ℝ) * (M : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hdpos
    simpa [sub_zero] using (tendsto_const_nhds (x := 1 / (d : ℝ))).sub
      (tendsto_const_nhds.div_atTop hdM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    have hlt : M < M / d * d + d := Nat.lt_div_mul_add hd
    have hnat : M ≤ d * (M / d) + (d - 1) := by lia
    have hreal : (M : ℝ) ≤ (d : ℝ) * ((M / d : ℕ) : ℝ) + ((d : ℝ) - 1) := by
      have h1 : (M : ℝ) ≤ (d : ℝ) * ((M / d : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub hd, Nat.cast_one] at h1
    have hmul : (1 / (d : ℝ) - ((d : ℝ) - 1) / ((d : ℝ) * M)) * M =
        ((M : ℝ) - ((d : ℝ) - 1)) / d := by
      field_simp
    rw [le_div_iff₀ hMpos, hmul, div_le_iff₀ hdpos]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    have hnat : d * (M / d) ≤ M := Nat.mul_div_le M d
    have hreal : (d : ℝ) * ((M / d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
    rw [div_le_div_iff₀ hMpos hdpos]
    linarith

/-- Asymptotic benchmark for `tendsto_halfLog2Rate_quadratic_sandwich` at the optimal partition
fractions `ρ = 1 / 4` and `η = 1 - 2 * (1 / 4) = 1 / 2`, realized by the integer subarray sizes
`M₁ M = M / 4` and `M₂ M = M - 2 * (M / 4)`. -/
theorem tendsto_halfLog2Rate_quarter_partition {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        halfLog2Rate (γ * (((M / 4 : ℕ) : ℝ) * ((M - 2 * (M / 4) : ℕ) : ℝ)) ^ 2) /
          Real.logb 2 M)
      Filter.atTop (nhds 2) := by
  have hM₁ : Filter.Tendsto (fun M : ℕ ↦ ((M / 4 : ℕ) : ℝ) / M) Filter.atTop (nhds (1 / 4)) := by
    simpa using tendsto_nat_div_const_div (by decide : 0 < 4)
  have hM₂ : Filter.Tendsto (fun M : ℕ ↦ ((M - 2 * (M / 4) : ℕ) : ℝ) / M)
      Filter.atTop (nhds (1 / 2)) := by
    have hlim : Filter.Tendsto (fun M : ℕ ↦ 1 - 2 * (((M / 4 : ℕ) : ℝ) / M))
        Filter.atTop (nhds (1 / 2)) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hM₁.const_mul 2)
      norm_num at hsub
      exact hsub
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have _hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    have hle : 2 * (M / 4) ≤ M := by
      have h4 : 4 * (M / 4) ≤ M := Nat.mul_div_le M 4
      lia
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  exact tendsto_halfLog2Rate_prod_sq_div_log2 hγ (by positivity) (by positivity) hM₁ hM₂

end QuadPartition

end PaperLib.InformationTheory
