module

public import PaperLib.Analysis.SpecialFunctions.FoxH.WrightSeries
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Euler Shift and Riemann–Liouville Fractional Derivatives of Fox–Wright Series

Establishes smoothness and differential/fractional operator identities on $(0, \infty)$ for
power-weighted generalized Wright (Fox–Wright) compositions $t \mapsto t^w {}_p\Psi_q[c t^\sigma]$
in the entire regime `(a i).2 > 0`, `(b j).2 > 0`, `foxWrightIndex a b > -1`:

- $C^\infty$ smoothness on $(0, \infty)$ of $t \mapsto t^w {}_p\Psi_q[c t^\sigma]$ and complex and
  real differentiation of `Complex.foxWright` and `Real.foxWright` shifting parameters
  $(a_i, \alpha_i) \mapsto (a_i + \alpha_i, \alpha_i)$ and
  $(b_j, \beta_j) \mapsto (b_j + \beta_j, \beta_j)$;
- the Euler differential operator shift raising an upper Gamma parameter $a_{\mathrm{idx}}$ by $1$
  for both `Complex.foxWright` and `Real.foxWright`;
- local Riemann–Liouville integrability and $C^\infty$ smoothness on $(0, \infty)$ of the
  fractional integral
  $I_{0^+}^{N - \alpha}(t \mapsto t^{b_0 - 1} {}_{p+1}\Psi_{q+1}[c t^{\beta_0}])$;
- the left-sided Riemann–Liouville fractional derivative identity of arbitrary ceiling $N > \alpha$
  (and in particular $N = \lfloor \alpha \rfloor_+ + 1$) with arbitrary leading pole-annihilation
  shift $m$ as well as the canonical minimal shift via `Nat.find`, for both complex and real
  Fox–Wright functions.

## Main declarations

- `Complex.contDiffOn_cpow_mul_foxWright`, `Complex.hasDerivAt_foxWright`,
  `Real.hasDerivAt_foxWright`: smoothness on $(0, \infty)$ and parameter-shifted complex and real
  derivatives of `Complex.foxWright` and `Real.foxWright`.
- `Complex.eulerShift_cpow_mul_foxWright`, `Real.eulerShift_rpow_mul_foxWright`: Euler
  differential operator shift raising an upper parameter by $1$.
- `Complex.riemannLiouvilleIntegrable_rpow_smul_foxWright`,
  `Complex.contDiffOn_riemannLiouvilleIntegral_rpow_smul_foxWright`: local integrability and
  smoothness of the Riemann–Liouville fractional integral on $(0, \infty)$.
- `Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright`,
  `Complex.riemannLiouvilleDerivOrder_floor_rpow_mul_foxWright`,
  `Complex.exists_not_neg_succ_foxWright_shift`,
  `Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright_min`,
  `Real.riemannLiouvilleDerivOrder_rpow_mul_foxWright`,
  `Real.riemannLiouvilleDerivOrder_floor_rpow_mul_foxWright`,
  `Real.riemannLiouvilleDerivOrder_rpow_mul_foxWright_min`: Riemann–Liouville fractional
  differentiation formulas for power-weighted Fox–Wright functions.

## References

* Ganbileg Bat-Ochir, Khongorzul Dorjgotov, Uuganbayar Zunderiya, *Solutions of time fractional
  anomalous diffusion equations with coefficients depending on both time and space variables*,
  arXiv:2405.07285 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Real Topology

namespace Complex

/-! ### Smoothness on $(0, \infty)$ and Termwise Differentiation -/

private lemma foxWrightIndex_eq_of_snd_eq {p q : ℕ}
    {a₁ a₂ : Fin p → ℂ × ℝ} {b₁ b₂ : Fin q → ℂ × ℝ}
    (ha : ∀ i, (a₁ i).2 = (a₂ i).2) (hb : ∀ j, (b₁ j).2 = (b₂ j).2) :
    foxWrightIndex a₁ b₁ = foxWrightIndex a₂ b₂ := by
  simp only [foxWrightIndex_def, ha, hb]

private lemma contDiffOn_ofReal_cpow {w : ℂ} :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ w) (Set.Ioi 0) := by
  have hfun : EqOn (fun t : ℝ ↦ (t : ℂ) ^ w)
      (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * w)) (Set.Ioi 0) := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := ht
    change (t : ℂ) ^ w = Complex.exp ((Real.log t : ℂ) * w)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
      ← Complex.ofReal_log ht_pos.le]
  refine ContDiffOn.congr ?_ hfun
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_id.log fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')).mul contDiffOn_const).cexp

private lemma contDiffOn_ofReal_rpow {σ : ℝ} :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((t ^ σ : ℝ) : ℂ)) (Set.Ioi 0) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_id.rpow_const_of_ne fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')

/-- Smoothness on $(0, \infty)$ of power-weighted Fox–Wright compositions
$t \mapsto t^w {}_p\Psi_q[c t^\sigma]$ when `(a i).2 > 0`, `(b j).2 > 0`, and
`foxWrightIndex a b > -1`. -/
theorem contDiffOn_cpow_mul_foxWright {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (w c : ℂ) (σ : ℝ) :
    ContDiffOn ℝ ∞
      (fun t : ℝ ↦ (t : ℂ) ^ w * foxWright a b (c * ((t ^ σ : ℝ) : ℂ)))
      (Set.Ioi 0) :=
  contDiffOn_ofReal_cpow.mul
    (((analyticOnNhd_foxWright a b ha hb hΔ).contDiff.restrict_scalars ℝ).comp_contDiffOn
      (contDiffOn_const.mul contDiffOn_ofReal_rpow))

private lemma summable_natCast_mul_foxWrightCoeff_mul_pow {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (u : ℂ) :
    Summable fun k : ℕ ↦ (k : ℂ) * foxWrightCoeff a b k * u ^ k := by
  refine Summable.of_norm ?_
  have h2 := summable_norm_foxWrightCoeff_mul_pow a b ha hb hΔ (R := 2 * (‖u‖ + 1)) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h2
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_pow_self (a := 2) (by omega) (n := k)).le
  have hu_le : ‖u‖ ^ k ≤ (‖u‖ + 1) ^ k := pow_le_pow_left₀ (norm_nonneg u) (by linarith) k
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  calc (k : ℝ) * ‖foxWrightCoeff a b k‖ * ‖u‖ ^ k
      = ‖foxWrightCoeff a b k‖ * ((k : ℝ) * ‖u‖ ^ k) := by ring
    _ ≤ ‖foxWrightCoeff a b k‖ * ((2 : ℝ) ^ k * (‖u‖ + 1) ^ k) := by gcongr

private lemma foxWrightCoeff_succ_mul_eq {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * foxWrightCoeff a b (k + 1) =
      foxWrightCoeff (fun i ↦ ((a i).1 + (a i).2, (a i).2))
        (fun j ↦ ((b j).1 + (b j).2, (b j).2)) k := by
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [foxWrightCoeff_def, foxWrightCoeff_def, Nat.factorial_succ, Nat.cast_mul]
  have hP : (∏ i : Fin p, Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * ((k + 1 : ℕ) : ℂ))) =
      ∏ i : Fin p, Complex.Gamma (((a i).1 + ((a i).2 : ℂ)) + ((a i).2 : ℂ) * (k : ℂ)) :=
    Finset.prod_congr rfl fun i _ ↦ by congr 1; push_cast; ring
  have hQ : (∏ j : Fin q, Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * ((k + 1 : ℕ) : ℂ))) =
      ∏ j : Fin q, Complex.Gamma (((b j).1 + ((b j).2 : ℂ)) + ((b j).2 : ℂ) * (k : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
  rw [hP, hQ]
  set P := ∏ i : Fin p, Complex.Gamma (((a i).1 + ((a i).2 : ℂ)) + ((a i).2 : ℂ) * (k : ℂ))
  set Q := ∏ j : Fin q, Complex.Gamma (((b j).1 + ((b j).2 : ℂ)) + ((b j).2 : ℂ) * (k : ℂ))
  set C := ((k + 1 : ℕ) : ℂ)
  set F := (k.factorial : ℂ)
  calc C * (P / (Q * (C * F)))
      = (C * C⁻¹) * (P * (Q⁻¹ * F⁻¹)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
    _ = P / (Q * F) := by
          rw [mul_inv_cancel₀ hk1, one_mul, div_eq_mul_inv, mul_inv]

private lemma hasDerivAt_foxWright_tsum {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (z : ℂ) :
    HasDerivAt (foxWright a b)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * foxWrightCoeff a b (k + 1) * z ^ k) z := by
  let R : ℝ := ‖z‖ + 1
  have hd := hasSum_deriv_of_summable_norm
    (summable_norm_foxWrightCoeff_mul_pow a b ha hb hΔ (R := R) (by positivity))
    (F := fun k w ↦ foxWrightCoeff a b k * w ^ k) (U := Metric.ball 0 R)
    (fun k ↦ ((differentiable_pow k).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun k w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le k) (norm_nonneg _))
    (z := z) (by simp [R])
  have hfun : foxWright a b = fun w ↦ ∑' k : ℕ, foxWrightCoeff a b k * w ^ k :=
    funext (foxWright_def a b)
  have hs_shift : Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℂ) * foxWrightCoeff a b (k + 1) * z ^ k := by
    refine Summable.of_norm ?_
    have h2 := summable_norm_foxWrightCoeff_mul_pow a b ha hb hΔ (R := 2 * (‖z‖ + 1))
      (by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr h2)
    have hk2 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast (Nat.lt_pow_self (a := 2) (by omega) (n := k + 1)).le
    have hz_le : ‖z‖ ^ k ≤ (‖z‖ + 1) ^ (k + 1) :=
      (pow_le_pow_left₀ (norm_nonneg z) (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.le_succ k))
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
    calc ((k + 1 : ℕ) : ℝ) * ‖foxWrightCoeff a b (k + 1)‖ * ‖z‖ ^ k
        = ‖foxWrightCoeff a b (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k) := by ring
      _ ≤ ‖foxWrightCoeff a b (k + 1)‖ *
            ((2 : ℝ) ^ (k + 1) * (‖z‖ + 1) ^ (k + 1)) := by gcongr
  have hsum : HasSum
      (fun k : ℕ ↦ deriv (fun w ↦ foxWrightCoeff a b k * w ^ k) z)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * foxWrightCoeff a b (k + 1) * z ^ k) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one, deriv_const, sub_zero]
    refine hs_shift.hasSum.congr_fun fun k ↦ ?_
    have hd_k : deriv (fun w : ℂ ↦ foxWrightCoeff a b (k + 1) * w ^ (k + 1)) z =
        foxWrightCoeff a b (k + 1) * (((k + 1 : ℕ) : ℂ) * z ^ k) := by simp
    rw [hd_k]
    ring
  rw [← hfun] at hd
  rw [← hd.unique hsum]
  exact (differentiable_foxWright a b ha hb hΔ z).hasDerivAt

/-- Complex derivative of $z \mapsto {}_p\Psi_q[z]$ when `(a i).2 > 0`, `(b j).2 > 0`, and
`foxWrightIndex a b > -1`, shifting $(a_i, \alpha_i) \mapsto (a_i + \alpha_i, \alpha_i)$ and
$(b_j, \beta_j) \mapsto (b_j + \beta_j, \beta_j)$. -/
theorem hasDerivAt_foxWright {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (z : ℂ) :
    HasDerivAt (foxWright a b)
      (foxWright (fun i ↦ ((a i).1 + (a i).2, (a i).2))
        (fun j ↦ ((b j).1 + (b j).2, (b j).2)) z) z := by
  refine (hasDerivAt_foxWright_tsum a b ha hb hΔ z).congr_deriv ?_
  rw [foxWright_def]
  exact tsum_congr fun k ↦ by rw [foxWrightCoeff_succ_mul_eq]

private lemma hasDerivAt_ofReal_cpow {w : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t :=
  (HasDerivAt.cpow_const (hasDerivAt_id (t : ℂ))
    (Complex.ofReal_mem_slitPlane.mpr ht) |>.comp_ofReal).congr_deriv (by simp)

/-! ### Euler Differential Operator Shift -/

/-- **(i) Euler differential operator shift** for the complex generalized Wright function:
for `(a i).2 > 0`, `(b j).2 > 0`, `foxWrightIndex a b > -1`, $\sigma \in \mathbb{R}$,
$\alpha_0 \ne 0$, `(a idx).1 + (a idx).2 * k ≠ 0` for all $k \in \mathbb{N}$, and $z > 0$,
applying $\frac{1}{\alpha_0} z \frac{\mathrm{d}}{\mathrm{d}z} + R$ to
$z^{a_{\mathrm{idx}} \sigma / \alpha_{\mathrm{idx}} - \alpha_0 R} {}_p\Psi_q[c z^\sigma]$
shifts $(a_{\mathrm{idx}}, \alpha_{\mathrm{idx}}) \mapsto
(a_{\mathrm{idx}} + 1, \alpha_{\mathrm{idx}})$ with prefactor
$\frac{\sigma}{\alpha_{\mathrm{idx}} \alpha_0}$. -/
theorem eulerShift_cpow_mul_foxWright {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b)
    (idx : Fin p) (σ : ℝ) (R c : ℂ) {α₀ : ℂ} (hα₀ : α₀ ≠ 0)
    (ha_ne : ∀ k : ℕ, (a idx).1 + ((a idx).2 : ℂ) * (k : ℂ) ≠ 0) {z : ℝ} (hz : 0 < z) :
    (1 / α₀) * (z : ℂ) * deriv (fun t : ℝ ↦
        (t : ℂ) ^ ((a idx).1 * (σ : ℂ) / ((a idx).2 : ℂ) - α₀ * R) *
          foxWright a b (c * ((t ^ σ : ℝ) : ℂ))) z +
      R * ((z : ℂ) ^ ((a idx).1 * (σ : ℂ) / ((a idx).2 : ℂ) - α₀ * R) *
        foxWright a b (c * ((z ^ σ : ℝ) : ℂ))) =
      ((σ : ℂ) / (((a idx).2 : ℂ) * α₀)) *
        (z : ℂ) ^ ((a idx).1 * (σ : ℂ) / ((a idx).2 : ℂ) - α₀ * R) *
        foxWright (Function.update a idx ((a idx).1 + 1, (a idx).2)) b
          (c * ((z ^ σ : ℝ) : ℂ)) := by
  let w : ℂ := (a idx).1 * (σ : ℂ) / ((a idx).2 : ℂ) - α₀ * R
  let u : ℂ := c * ((z ^ σ : ℝ) : ℂ)
  let S_d : ℂ := ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * foxWrightCoeff a b (k + 1) * u ^ k
  have hzw : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w) (w * (z : ℂ) ^ (w - 1)) z :=
    hasDerivAt_ofReal_cpow hz
  have hzr : HasDerivAt (fun t : ℝ ↦ c * ((t ^ σ : ℝ) : ℂ))
      (c * ((σ * z ^ (σ - 1) : ℝ) : ℂ)) z :=
    ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).ofReal_comp).const_mul c
  have hzfw : HasDerivAt (fun t : ℝ ↦ foxWright a b (c * ((t ^ σ : ℝ) : ℂ)))
      ((c * ((σ * z ^ (σ - 1) : ℝ) : ℂ)) * S_d) z := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_foxWright_tsum a b ha hb hΔ u).scomp z hzr
  have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w * foxWright a b (c * ((t ^ σ : ℝ) : ℂ)))
      (w * (z : ℂ) ^ (w - 1) * foxWright a b u +
        (z : ℂ) ^ w * ((c * ((σ * z ^ (σ - 1) : ℝ) : ℂ)) * S_d)) z :=
    hzw.mul hzfw
  rw [hmul.deriv]
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hpow1 : (z : ℂ) * (z : ℂ) ^ (w - 1) = (z : ℂ) ^ w := by
    have := Complex.cpow_add (x := (z : ℂ)) 1 (w - 1) hz_ne
    rw [Complex.cpow_one, show (1 : ℂ) + (w - 1) = w by ring] at this
    exact this.symm
  have hpow2 : (z : ℂ) * ((z ^ (σ - 1) : ℝ) : ℂ) = ((z ^ σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    calc z * z ^ (σ - 1) = z ^ (1 : ℝ) * z ^ (σ - 1) := by rw [Real.rpow_one]
      _ = z ^ σ := by rw [← Real.rpow_add hz]; congr 1; ring
  have hs2 := summable_natCast_mul_foxWrightCoeff_mul_pow a b ha hb hΔ u
  have hsum_deriv : u * S_d = ∑' k : ℕ, (k : ℂ) * foxWrightCoeff a b k * u ^ k := by
    dsimp [S_d]
    rw [hs2.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_succ']; ring
  have hs1 : Summable fun k : ℕ ↦ foxWrightCoeff a b k * u ^ k :=
    summable_foxWrightTerm a b ha hb hΔ u
  have huc : (z : ℂ) * (c * ((σ * z ^ (σ - 1) : ℝ) : ℂ)) = (σ : ℂ) * u := by
    dsimp [u]
    calc (z : ℂ) * (c * ((σ * z ^ (σ - 1) : ℝ) : ℂ))
        = c * (σ : ℂ) * ((z : ℂ) * ((z ^ (σ - 1) : ℝ) : ℂ)) := by push_cast; ring
      _ = (σ : ℂ) * (c * ((z ^ σ : ℝ) : ℂ)) := by rw [hpow2]; ring
  have hα_ne : ((a idx).2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha idx).ne'
  have h1 : (1 / α₀) * (z : ℂ) * (w * (z : ℂ) ^ (w - 1) * foxWright a b u) +
      R * ((z : ℂ) ^ w * foxWright a b u) =
      ((σ : ℂ) / (((a idx).2 : ℂ) * α₀)) * (z : ℂ) ^ w * ((a idx).1 * foxWright a b u) := by
    have hzw' : (z : ℂ) * (w * (z : ℂ) ^ (w - 1) * foxWright a b u) =
        w * (z : ℂ) ^ w * foxWright a b u := by
      calc (z : ℂ) * (w * (z : ℂ) ^ (w - 1) * foxWright a b u)
          = w * ((z : ℂ) * (z : ℂ) ^ (w - 1)) * foxWright a b u := by ring
        _ = w * (z : ℂ) ^ w * foxWright a b u := by rw [hpow1]
    calc (1 / α₀) * (z : ℂ) * (w * (z : ℂ) ^ (w - 1) * foxWright a b u) +
          R * ((z : ℂ) ^ w * foxWright a b u)
        = ((1 / α₀) * w + R) * (z : ℂ) ^ w * foxWright a b u := by
          rw [mul_assoc (1 / α₀) (z : ℂ), hzw']; ring
      _ = ((σ : ℂ) / (((a idx).2 : ℂ) * α₀)) * (z : ℂ) ^ w * ((a idx).1 * foxWright a b u) := by
          dsimp [w]; field_simp [hα₀, hα_ne]; ring
  have h2 : (1 / α₀) * (z : ℂ) * ((z : ℂ) ^ w * ((c * ((σ * z ^ (σ - 1) : ℝ) : ℂ)) * S_d)) =
      ((σ : ℂ) / (((a idx).2 : ℂ) * α₀)) * (z : ℂ) ^ w *
        (((a idx).2 : ℂ) * ∑' k : ℕ, (k : ℂ) * foxWrightCoeff a b k * u ^ k) := by
    calc (1 / α₀) * (z : ℂ) * ((z : ℂ) ^ w * ((c * ((σ * z ^ (σ - 1) : ℝ) : ℂ)) * S_d))
        = (1 / α₀) * (z : ℂ) ^ w * (((z : ℂ) * (c * ((σ * z ^ (σ - 1) : ℝ) : ℂ))) * S_d) := by
          ring
      _ = (1 / α₀) * (z : ℂ) ^ w * ((σ : ℂ) * (u * S_d)) := by rw [huc]; ring
      _ = ((σ : ℂ) / (((a idx).2 : ℂ) * α₀)) * (z : ℂ) ^ w *
            (((a idx).2 : ℂ) * ∑' k : ℕ, (k : ℂ) * foxWrightCoeff a b k * u ^ k) := by
          rw [hsum_deriv]; field_simp [hα₀, hα_ne]
  have hcomb : (a idx).1 * foxWright a b u +
      ((a idx).2 : ℂ) * ∑' k : ℕ, (k : ℂ) * foxWrightCoeff a b k * u ^ k =
      ∑' k : ℕ, ((a idx).1 + ((a idx).2 : ℂ) * (k : ℂ)) * foxWrightCoeff a b k * u ^ k := by
    rw [foxWright_def, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs1.mul_left (a idx).1).tsum_add (hs2.mul_left ((a idx).2 : ℂ))]
    exact tsum_congr fun k ↦ by ring
  calc (1 / α₀) * (z : ℂ) *
          (w * (z : ℂ) ^ (w - 1) * foxWright a b u +
            (z : ℂ) ^ w * ((c * ((σ * z ^ (σ - 1) : ℝ) : ℂ)) * S_d)) +
        R * ((z : ℂ) ^ w * foxWright a b u)
      = ((1 / α₀) * (z : ℂ) * (w * (z : ℂ) ^ (w - 1) * foxWright a b u) +
          R * ((z : ℂ) ^ w * foxWright a b u)) +
        (1 / α₀) * (z : ℂ) * ((z : ℂ) ^ w * ((c * ((σ * z ^ (σ - 1) : ℝ) : ℂ)) * S_d)) := by ring
    _ = ((σ : ℂ) / (((a idx).2 : ℂ) * α₀)) * (z : ℂ) ^ w *
          ∑' k : ℕ, ((a idx).1 + ((a idx).2 : ℂ) * (k : ℂ)) * foxWrightCoeff a b k * u ^ k := by
        rw [h1, h2, ← mul_add, hcomb]
    _ = ((σ : ℂ) / (((a idx).2 : ℂ) * α₀)) * (z : ℂ) ^ w *
          foxWright (Function.update a idx ((a idx).1 + 1, (a idx).2)) b u := by
        congr 1
        rw [foxWright_def]
        refine tsum_congr fun k ↦ ?_
        congr 1
        rw [foxWrightCoeff_def, foxWrightCoeff_def]
        have hfun_eq : (fun i : Fin p ↦
              Complex.Gamma ((Function.update a idx ((a idx).1 + 1, (a idx).2) i).1 +
                ((Function.update a idx ((a idx).1 + 1, (a idx).2) i).2 : ℂ) * (k : ℂ))) =
            Function.update
              (fun i : Fin p ↦ Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * (k : ℂ))) idx
              (Complex.Gamma ((a idx).1 + 1 + ((a idx).2 : ℂ) * (k : ℂ))) := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp
          · simp [hi]
        rw [hfun_eq, Finset.prod_update_of_mem (Finset.mem_univ idx),
          show (a idx).1 + 1 + ((a idx).2 : ℂ) * (k : ℂ) =
            ((a idx).1 + ((a idx).2 : ℂ) * (k : ℂ)) + 1 by ring,
          Complex.Gamma_add_one _ (ha_ne k), mul_assoc,
          Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ idx)
            (fun i ↦ Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * (k : ℂ)))]
        ring

end Complex

namespace Real

/-- Real derivative of $x \mapsto {}_p\Psi_q[x]$ when `(a i).2 > 0`, `(b j).2 > 0`, and
`foxWrightIndex a b > -1`, shifting $(a_i, \alpha_i) \mapsto (a_i + \alpha_i, \alpha_i)$ and
$(b_j, \beta_j) \mapsto (b_j + \beta_j, \beta_j)$. -/
theorem hasDerivAt_foxWright {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (x : ℝ) :
    HasDerivAt (foxWright a b)
      (foxWright (fun i ↦ ((a i).1 + (a i).2, (a i).2))
        (fun j ↦ ((b j).1 + (b j).2, (b j).2)) x) x := by
  have hΔC : -1 < Complex.foxWrightIndex
      (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2)) := by
    rwa [Complex.foxWrightIndex_ofReal]
  have hc := (Complex.hasDerivAt_foxWright
    (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2))
    ha hb hΔC (x : ℂ)).comp_ofReal
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  have hfun : Complex.reCLM ∘ (fun y : ℝ ↦ Complex.foxWright
      (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2)) (y : ℂ)) =
      foxWright a b := by
    ext y
    simp
  rw [hfun] at hre
  refine hre.congr_deriv ?_
  change (Complex.foxWright (fun i ↦ (((a i).1 : ℂ) + ((a i).2 : ℂ), (a i).2))
    (fun j ↦ (((b j).1 : ℂ) + ((b j).2 : ℂ), (b j).2)) (x : ℂ)).re = _
  have ha_eq : (fun i : Fin p ↦ (((a i).1 : ℂ) + ((a i).2 : ℂ), (a i).2)) =
      fun i ↦ ((((a i).1 + (a i).2 : ℝ) : ℂ), (a i).2) :=
    funext fun i ↦ by simp
  have hb_eq : (fun j : Fin q ↦ (((b j).1 : ℂ) + ((b j).2 : ℂ), (b j).2)) =
      fun j ↦ ((((b j).1 + (b j).2 : ℝ) : ℂ), (b j).2) :=
    funext fun j ↦ by simp
  rw [ha_eq, hb_eq]
  exact Complex.re_foxWright_ofReal
    (fun i ↦ ((a i).1 + (a i).2, (a i).2))
    (fun j ↦ ((b j).1 + (b j).2, (b j).2)) x

/-- Real specialization of the Euler differential operator shift for `Real.foxWright`. -/
theorem eulerShift_rpow_mul_foxWright {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b)
    (idx : Fin p) (σ : ℝ) (R c : ℝ) {α₀ : ℝ} (hα₀ : α₀ ≠ 0)
    (ha_ne : ∀ k : ℕ, (a idx).1 + (a idx).2 * (k : ℝ) ≠ 0) {z : ℝ} (hz : 0 < z) :
    (1 / α₀) * z * deriv (fun t : ℝ ↦
        t ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) * foxWright a b (c * t ^ σ)) z +
      R * (z ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) * foxWright a b (c * z ^ σ)) =
      (σ / ((a idx).2 * α₀)) * z ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) *
        foxWright (Function.update a idx ((a idx).1 + 1, (a idx).2)) b (c * z ^ σ) := by
  let aC : Fin p → ℂ × ℝ := fun i ↦ (((a i).1 : ℂ), (a i).2)
  let bC : Fin q → ℂ × ℝ := fun j ↦ (((b j).1 : ℂ), (b j).2)
  let fR : ℝ → ℝ := fun t ↦ t ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) * foxWright a b (c * t ^ σ)
  have hΔC : -1 < Complex.foxWrightIndex aC bC := by
    dsimp [aC, bC]
    rwa [Complex.foxWrightIndex_ofReal]
  have hc := Complex.eulerShift_cpow_mul_foxWright aC bC ha hb hΔC idx σ (R : ℂ) (c : ℂ)
    (Complex.ofReal_ne_zero.mpr hα₀)
    (fun k ↦ by dsimp [aC]; exact_mod_cast ha_ne k) hz
  have hfun_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t : ℂ) ^ ((aC idx).1 * (σ : ℂ) / ((aC idx).2 : ℂ) - (α₀ : ℂ) * (R : ℂ)) *
        Complex.foxWright aC bC ((c : ℂ) * ((t ^ σ : ℝ) : ℂ)) = (fR t : ℂ) := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := ht
    have hcp : (t : ℂ) ^ ((aC idx).1 * (σ : ℂ) / ((aC idx).2 : ℂ) - (α₀ : ℂ) * (R : ℂ)) =
        ((t ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) : ℝ) : ℂ) := by
      dsimp [aC]
      rw [Complex.ofReal_cpow ht_pos.le]
      congr 1
      push_cast
      rfl
    dsimp [fR, aC, bC] at hcp ⊢
    rw [hcp, Complex.ofReal_mul, Complex.ofReal_foxWright, Complex.ofReal_mul]
  have hdiff : DifferentiableAt ℝ fR z :=
    ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).differentiableAt).mul
      (((analyticOnNhd_foxWright a b ha hb hΔ _ (Set.mem_univ _)).differentiableAt).comp z
        (((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).differentiableAt).const_mul c))
  have hderiv_eq : deriv (fun t : ℝ ↦
        (t : ℂ) ^ ((aC idx).1 * (σ : ℂ) / ((aC idx).2 : ℂ) - (α₀ : ℂ) * (R : ℂ)) *
          Complex.foxWright aC bC ((c : ℂ) * ((t ^ σ : ℝ) : ℂ))) z = ((deriv fR z : ℝ) : ℂ) := by
    have hcongr : (fun t : ℝ ↦
        (t : ℂ) ^ ((aC idx).1 * (σ : ℂ) / ((aC idx).2 : ℂ) - (α₀ : ℂ) * (R : ℂ)) *
          Complex.foxWright aC bC ((c : ℂ) * ((t ^ σ : ℝ) : ℂ))) =ᶠ[𝓝 z]
        fun t : ℝ ↦ (fR t : ℂ) := by
      filter_upwards [Ioi_mem_nhds hz] with t ht using hfun_eq t ht
    rw [hcongr.deriv_eq, (hdiff.hasDerivAt.ofReal_comp).deriv]
  rw [hderiv_eq] at hc
  apply Complex.ofReal_injective
  have hupd : Function.update aC idx ((aC idx).1 + 1, (aC idx).2) =
      fun i ↦ (((Function.update a idx ((a idx).1 + 1, (a idx).2) i).1 : ℂ),
        (Function.update a idx ((a idx).1 + 1, (a idx).2) i).2) :=
    funext fun i ↦ by by_cases hi : i = idx <;> simp [aC, hi]
  have hz_cpow : (z : ℂ) ^ ((aC idx).1 * (σ : ℂ) / ((aC idx).2 : ℂ) - (α₀ : ℂ) * (R : ℂ)) =
      ((z ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) : ℝ) : ℂ) := by
    dsimp [aC]
    rw [Complex.ofReal_cpow hz.le]
    congr 1
    push_cast
    rfl
  rw [hupd, hz_cpow, ← Complex.ofReal_mul c (z ^ σ)] at hc
  dsimp [aC, bC] at hc
  rw [← Complex.ofReal_foxWright, ← Complex.ofReal_foxWright] at hc
  simpa only [fR, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one] using hc

end Real

/-! ### Riemann–Liouville Fractional Integral and Derivative of Fox–Wright Series -/

namespace Complex

private lemma foxWright_coeff_split_one {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (ha0 : a 0 = (1, 1)) (k : ℕ) :
    foxWrightCoeff a b k =
      (∏ i : Fin p, Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * (k : ℂ))) /
        (Complex.Gamma ((b 0).1 + ((b 0).2 : ℂ) * (k : ℂ)) *
          ∏ j : Fin q, Complex.Gamma ((b j.succ).1 + ((b j.succ).2 : ℂ) * (k : ℂ))) := by
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [foxWrightCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_succ, ha0]
  simp only [Complex.ofReal_one, one_mul]
  rw [add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial]
  set P := ∏ i : Fin p, Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * (k : ℂ))
  set Q := Complex.Gamma ((b 0).1 + ((b 0).2 : ℂ) * (k : ℂ)) *
    ∏ j : Fin q, Complex.Gamma ((b j.succ).1 + ((b j.succ).2 : ℂ) * (k : ℂ))
  rw [mul_comm (k.factorial : ℂ) P, mul_div_mul_right P Q hfac]

private lemma riemannLiouvilleIntegrable_rpow_smul_foxWright_term {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (b₀ : ℝ) (hb₀ : 0 < b₀) (hβ0 : 0 < (b 0).2) {ν y : ℝ} (hν : 0 < ν) (c : ℂ) (k : ℕ) :
    MeasureTheory.RiemannLiouvilleIntegrable ν 0
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • (foxWrightCoeff a b k *
        (c * ((t ^ (b 0).2 : ℝ) : ℂ)) ^ k)) y := by
  rcases le_or_gt y 0 with hy_le | hy
  · exact MeasureTheory.riemannLiouvilleIntegrable_of_le hy_le _
  have hpow : -1 < b₀ + (k : ℝ) * (b 0).2 - 1 := by
    have : 0 ≤ (k : ℝ) * (b 0).2 := mul_nonneg k.cast_nonneg hβ0.le
    linarith
  have hint := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow hν hpow 0 y
  let Ck : ℂ := foxWrightCoeff a b k * c ^ k
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint ⊢
  refine (hint.smul_const Ck).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht_pos : (0 : ℝ) < t := ht.1
  change (((y - t) ^ (ν - 1) / Real.Gamma ν) • (t - 0) ^ (b₀ + (k : ℝ) * (b 0).2 - 1)) • Ck =
    ((y - t) ^ (ν - 1) / Real.Gamma ν) • ((t ^ (b₀ - 1)) •
      (foxWrightCoeff a b k * (c * ((t ^ (b 0).2 : ℝ) : ℂ)) ^ k))
  have hrp : t ^ (b₀ + (k : ℝ) * (b 0).2 - 1) = t ^ (b₀ - 1) * (t ^ (b 0).2) ^ k := by
    rw [← Real.rpow_natCast (t ^ (b 0).2) k, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
    congr 1
    ring
  rw [sub_zero, hrp, smul_eq_mul, mul_pow, ← Complex.ofReal_pow, Complex.real_smul,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul]
  dsimp [Ck]
  ring

private lemma riemannLiouvilleIntegral_rpow_smul_foxWright_term {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (b₀ : ℝ) (hb₀ : 0 < b₀) (hβ0 : 0 < (b 0).2) {ν y : ℝ} (hν : 0 < ν) (hy : 0 < y) (c : ℂ)
    (k : ℕ) :
    MeasureTheory.riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • (foxWrightCoeff a b k *
        (c * ((t ^ (b 0).2 : ℝ) : ℂ)) ^ k)) y =
      (Real.Gamma (b₀ + (k : ℝ) * (b 0).2) / Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2)) •
        (y ^ (ν + b₀ + (k : ℝ) * (b 0).2 - 1) • (foxWrightCoeff a b k * c ^ k)) := by
  let Ck : ℂ := foxWrightCoeff a b k * c ^ k
  have hcongr : EqOn
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • (foxWrightCoeff a b k *
        (c * ((t ^ (b 0).2 : ℝ) : ℂ)) ^ k))
      (fun t : ℝ ↦ ((t - 0) ^ (b₀ + (k : ℝ) * (b 0).2 - 1)) • Ck) (Set.Ioo 0 y) := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := ht.1
    change (t ^ (b₀ - 1)) • (foxWrightCoeff a b k *
      (c * ((t ^ (b 0).2 : ℝ) : ℂ)) ^ k) = ((t - 0) ^ (b₀ + (k : ℝ) * (b 0).2 - 1)) • Ck
    have hrp : t ^ (b₀ + (k : ℝ) * (b 0).2 - 1) = t ^ (b₀ - 1) * (t ^ (b 0).2) ^ k := by
      rw [← Real.rpow_natCast (t ^ (b 0).2) k, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1
      ring
    rw [sub_zero, hrp, mul_pow, ← Complex.ofReal_pow, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_mul]
    dsimp [Ck]
    ring
  rw [MeasureTheory.riemannLiouvilleIntegral_congr hcongr]
  have hpull : MeasureTheory.riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ ((t - 0) ^ (b₀ + (k : ℝ) * (b 0).2 - 1)) • Ck) y =
      (MeasureTheory.riemannLiouvilleIntegral ν 0
        (fun t : ℝ ↦ (t - 0) ^ (b₀ + (k : ℝ) * (b 0).2 - 1)) y) • Ck := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    simp_rw [smul_smul]
    rw [integral_smul_const]
    congr 1
  rw [hpull, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hν (by
    have : 0 ≤ (k : ℝ) * (b 0).2 := mul_nonneg k.cast_nonneg hβ0.le; linarith) hy, sub_zero,
    show (b₀ + (k : ℝ) * (b 0).2 - 1) + 1 = b₀ + (k : ℝ) * (b 0).2 by ring,
    show ν + (b₀ + (k : ℝ) * (b 0).2 - 1) + 1 = ν + b₀ + (k : ℝ) * (b 0).2 by ring,
    show ν + (b₀ + (k : ℝ) * (b 0).2 - 1) = ν + b₀ + (k : ℝ) * (b 0).2 - 1 by ring,
    smul_smul]

/-- Local Riemann–Liouville integrability on $(0, \infty)$ of
$t \mapsto t^{b_0 - 1} {}_{p+1}\Psi_{q+1}[c t^{\beta_0}]$ for every $\nu > 0$ and $b_0 > 0$
when `(a i).2 > 0`, `(b j).2 > 0`, and `foxWrightIndex a b > -1`. -/
theorem riemannLiouvilleIntegrable_rpow_smul_foxWright {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b)
    {b₀ : ℝ} (hb₀ : 0 < b₀) {ν : ℝ} (hν : 0 < ν) (c : ℂ) (y : ℝ) :
    MeasureTheory.RiemannLiouvilleIntegrable ν 0
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ)))
      y := by
  rcases le_or_gt y 0 with hy_le | hy
  · exact MeasureTheory.riemannLiouvilleIntegrable_of_le hy_le _
  have hβ0 : 0 < (b 0).2 := hb 0
  have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hcont_fw : ContinuousOn
      (fun t : ℝ ↦ foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ)))
      (Set.Icc 0 y) :=
    (differentiable_foxWright a b ha hb hΔ).continuous.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_fw
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((y - t) ^ (ν - 1) / Real.Gamma ν) •
        ((t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ))))
      (volume.restrict (Set.Ioo 0 y)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hker : ContinuousOn (fun t : ℝ ↦ (y - t) ^ (ν - 1) / Real.Gamma ν) (Set.Ioo 0 y) :=
      (ContinuousOn.rpow_const ((continuousOn_const (s := Set.Ioo 0 y)).sub continuousOn_id)
        fun t ht ↦ Or.inl (sub_ne_zero.mpr ht.2.ne')).div_const _
    have htpow : ContinuousOn (fun t : ℝ ↦ t ^ (b₀ - 1)) (Set.Ioo 0 y) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne'
    exact hker.smul (htpow.smul (hcont_fw.mono Ioo_subset_Icc_self))
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  have hdom : IntegrableOn
      (fun t : ℝ ↦ ((y - t) ^ (ν - 1) / Real.Gamma ν) * (max M 0 * t ^ (b₀ - 1)))
      (Set.Ioo 0 y) := by
    have hr := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow hν (by linarith : -1 < b₀ - 1) 0 y
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hr
    exact (hr.const_mul (max M 0)).congr
      (Eventually.of_forall fun t ↦ by dsimp only; rw [smul_eq_mul, sub_zero]; ring)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have hyt : 0 < y - t := sub_pos.mpr ht.2
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.rpow_pos_of_pos hyt _) hG),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  have hbound : ‖foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ))‖ ≤ max M 0 :=
    (hM t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  calc ((y - t) ^ (ν - 1) / Real.Gamma ν) *
        (t ^ (b₀ - 1) * ‖foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ))‖)
      ≤ ((y - t) ^ (ν - 1) / Real.Gamma ν) * (t ^ (b₀ - 1) * max M 0) := by gcongr
    _ = ((y - t) ^ (ν - 1) / Real.Gamma ν) * (max M 0 * t ^ (b₀ - 1)) := by ring

private lemma riemannLiouvilleIntegral_rpow_smul_foxWright_eq_tsum {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b)
    {b₀ : ℝ} (hb₀ : 0 < b₀) {ν y : ℝ} (hν : 0 < ν) (hy : 0 < y) (c : ℂ) :
    MeasureTheory.riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ)))
      y =
      (y ^ (ν + b₀ - 1) : ℝ) • ∑' k : ℕ,
        ((Real.Gamma (b₀ + (k : ℝ) * (b 0).2) /
            Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2) : ℝ) : ℂ) *
          (foxWrightCoeff a b k * c ^ k) * ((y ^ (b 0).2 : ℝ) : ℂ) ^ k := by
  have hβ0 : 0 < (b 0).2 := hb 0
  have hGν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  let F : ℕ → ℝ → ℂ := fun k t ↦
    ((y - t) ^ (ν - 1) / Real.Gamma ν) •
      ((t ^ (b₀ - 1)) • (foxWrightCoeff a b k * (c * ((t ^ (b 0).2 : ℝ) : ℂ)) ^ k))
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 y)
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    riemannLiouvilleIntegrable_rpow_smul_foxWright_term a b b₀ hb₀ hβ0 hν c k
  have hbound_int : ∀ k : ℕ,
      ∫ t in Set.Ioo 0 y, ‖F k t‖ ≤
        (y ^ (ν + b₀ - 1) * (Real.Gamma b₀ / Real.Gamma (ν + b₀))) *
          (‖foxWrightCoeff a b k‖ * (‖c‖ * y ^ (b 0).2) ^ k) := fun k ↦ by
    have hnorm_le : ∀ t ∈ Set.Ioo 0 y,
        ‖F k t‖ ≤
          (‖foxWrightCoeff a b k‖ * (‖c‖ * y ^ (b 0).2) ^ k) *
            (((y - t) ^ (ν - 1) / Real.Gamma ν) * t ^ (b₀ - 1)) := fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have hyt : 0 < y - t := sub_pos.mpr ht.2
      have hty_pow : t ^ (b 0).2 ≤ y ^ (b 0).2 := Real.rpow_le_rpow ht0.le ht.2.le hβ0.le
      have hFn : ‖F k t‖ = ((y - t) ^ (ν - 1) / Real.Gamma ν) *
          (t ^ (b₀ - 1) * (‖foxWrightCoeff a b k‖ * (‖c‖ * t ^ (b 0).2) ^ k)) := by
        change ‖((y - t) ^ (ν - 1) / Real.Gamma ν) •
          ((t ^ (b₀ - 1)) • (foxWrightCoeff a b k * (c * ((t ^ (b 0).2 : ℝ) : ℂ)) ^ k))‖ = _
        rw [norm_smul, norm_smul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos hyt _) hGν),
          abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      rw [hFn]
      have hpow_le : (‖c‖ * t ^ (b 0).2) ^ k ≤ (‖c‖ * y ^ (b 0).2) ^ k :=
        pow_le_pow_left₀ (by positivity) (by gcongr) k
      calc ((y - t) ^ (ν - 1) / Real.Gamma ν) *
            (t ^ (b₀ - 1) * (‖foxWrightCoeff a b k‖ * (‖c‖ * t ^ (b 0).2) ^ k))
          ≤ ((y - t) ^ (ν - 1) / Real.Gamma ν) *
              (t ^ (b₀ - 1) * (‖foxWrightCoeff a b k‖ * (‖c‖ * y ^ (b 0).2) ^ k)) := by gcongr
        _ = (‖foxWrightCoeff a b k‖ * (‖c‖ * y ^ (b 0).2) ^ k) *
              (((y - t) ^ (ν - 1) / Real.Gamma ν) * t ^ (b₀ - 1)) := by ring
    have hr := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow hν (by linarith : -1 < b₀ - 1) 0 y
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hr
    have hker_int : IntegrableOn
        (fun t : ℝ ↦ ((y - t) ^ (ν - 1) / Real.Gamma ν) * t ^ (b₀ - 1)) (Set.Ioo 0 y) :=
      hr.congr (Eventually.of_forall fun t ↦ by dsimp only; rw [smul_eq_mul, sub_zero])
    have hker_val : (∫ t in Set.Ioo 0 y, ((y - t) ^ (ν - 1) / Real.Gamma ν) * t ^ (b₀ - 1)) =
        y ^ (ν + b₀ - 1) * (Real.Gamma b₀ / Real.Gamma (ν + b₀)) := by
      have hsub := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hν
        (by linarith : -1 < b₀ - 1) hy
      rw [MeasureTheory.riemannLiouvilleIntegral_def] at hsub
      have heq : (∫ t in Set.Ioo 0 y, ((y - t) ^ (ν - 1) / Real.Gamma ν) * t ^ (b₀ - 1)) =
          ∫ t in Set.Ioo 0 y, ((y - t) ^ (ν - 1) / Real.Gamma ν) • (t - 0) ^ (b₀ - 1) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul, sub_zero]
      rw [heq, hsub, sub_zero, show b₀ - 1 + 1 = b₀ by ring,
        show ν + (b₀ - 1) + 1 = ν + b₀ by ring, show ν + (b₀ - 1) = ν + b₀ - 1 by ring,
        mul_comm (y ^ _)]
    have hle := setIntegral_mono_on (hF_int k).norm (hker_int.const_mul _) measurableSet_Ioo
      fun t ht ↦ hnorm_le t ht
    rw [integral_const_mul, hker_val] at hle
    exact hle.trans_eq (by ring)
  have hF_sum : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound_int
      ((summable_norm_foxWrightCoeff_mul_pow a b ha hb hΔ (R := ‖c‖ * y ^ (b 0).2)
        (by positivity)).mul_left (y ^ (ν + b₀ - 1) * (Real.Gamma b₀ / Real.Gamma (ν + b₀))))
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hfun_eq : (fun t : ℝ ↦ ∑' k : ℕ, F k t) =ᶠ[ae μ]
      fun t : ℝ ↦ ((y - t) ^ (ν - 1) / Real.Gamma ν) •
        ((t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ))) := by
    filter_upwards with t
    have hs_fw := summable_foxWrightTerm a b ha hb hΔ (c * ((t ^ (b 0).2 : ℝ) : ℂ))
    have h1 := ((hs_fw.hasSum.const_smul (t ^ (b₀ - 1))).const_smul
      ((y - t) ^ (ν - 1) / Real.Gamma ν)).tsum_eq
    rw [h1, foxWright_def]
  rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_congr_ae hfun_eq, ← htsum]
  have hterm_eq : ∀ k : ℕ, (∫ t in Set.Ioo 0 y, F k t) =
      (y ^ (ν + b₀ - 1) : ℝ) •
        (((Real.Gamma (b₀ + (k : ℝ) * (b 0).2) /
            Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2) : ℝ) : ℂ) *
          (foxWrightCoeff a b k * c ^ k) *
          ((y ^ (b 0).2 : ℝ) : ℂ) ^ k) := fun k ↦ by
    have h1 := riemannLiouvilleIntegral_rpow_smul_foxWright_term a b b₀ hb₀ hβ0 hν hy c k
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at h1
    change ∫ t in Set.Ioo 0 y, F k t = _
    rw [h1]
    have hpow : y ^ (ν + b₀ + (k : ℝ) * (b 0).2 - 1) = y ^ (ν + b₀ - 1) * (y ^ (b 0).2) ^ k := by
      rw [← Real.rpow_natCast (y ^ (b 0).2) k, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
      congr 1
      ring
    rw [hpow, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_pow]
    ring
  have htsum_eq : (∑' k : ℕ, ∫ t in Set.Ioo 0 y, F k t) =
      ∑' k : ℕ, (y ^ (ν + b₀ - 1) : ℝ) •
        (((Real.Gamma (b₀ + (k : ℝ) * (b 0).2) /
            Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2) : ℝ) : ℂ) *
          (foxWrightCoeff a b k * c ^ k) *
          ((y ^ (b 0).2 : ℝ) : ℂ) ^ k) := tsum_congr hterm_eq
  change (∑' k : ℕ, ∫ t in Set.Ioo 0 y, F k t) = _
  rw [htsum_eq]
  have hs_out : Summable fun k : ℕ ↦
      ((Real.Gamma (b₀ + (k : ℝ) * (b 0).2) /
          Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2) : ℝ) : ℂ) *
        (foxWrightCoeff a b k * c ^ k) * ((y ^ (b 0).2 : ℝ) : ℂ) ^ k := by
    have hsum_F := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).summable
    have hsum_y := hsum_F.congr fun k ↦ hterm_eq k
    have hy_ne : (y ^ (ν + b₀ - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hmul_inv := hsum_y.const_smul (y ^ (ν + b₀ - 1))⁻¹
    exact hmul_inv.congr fun k ↦ by rw [smul_smul, inv_mul_cancel₀ hy_ne, one_smul]
  exact (hs_out.hasSum.const_smul (y ^ (ν + b₀ - 1))).tsum_eq

private lemma riemannLiouvilleIntegral_rpow_smul_foxWright_split {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (ha0 : a 0 = (1, 1))
    {b₀ : ℝ} (hb0 : (b 0).1 = (b₀ : ℂ)) (hb₀ : 0 < b₀)
    (hΔ : -1 < foxWrightIndex a b)
    {ν : ℝ} (hν : 0 < ν) (c : ℂ) :
    EqOn
      (MeasureTheory.riemannLiouvilleIntegral ν 0
        (fun t : ℝ ↦ (t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ))))
      (fun y : ℝ ↦ (y ^ (ν + b₀ - 1) : ℝ) •
        foxWright a (Fin.cons (((ν + b₀ : ℝ) : ℂ), (b 0).2) (fun j : Fin q ↦ b j.succ))
          (c * ((y ^ (b 0).2 : ℝ) : ℂ)))
      (Set.Ioi 0) := fun y hy ↦ by
  have hy_pos : (0 : ℝ) < y := hy
  rw [riemannLiouvilleIntegral_rpow_smul_foxWright_eq_tsum a b ha hb hΔ hb₀ hν hy_pos c]
  congr 1
  rw [foxWright_def]
  refine tsum_congr fun k ↦ ?_
  rw [mul_pow]
  have h1 := foxWright_coeff_split_one a b ha0 k
  have h2 := foxWright_coeff_split_one a
    (Fin.cons (((ν + b₀ : ℝ) : ℂ), (b 0).2) (fun j : Fin q ↦ b j.succ)) ha0 k
  rw [h1, h2]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hGb0_pos : 0 < Real.Gamma (b₀ + (k : ℝ) * (b 0).2) :=
    Real.Gamma_pos_of_pos (by
      have : 0 ≤ (k : ℝ) * (b 0).2 := mul_nonneg k.cast_nonneg (hb 0).le; linarith)
  have hGb0_eq : Complex.Gamma ((b 0).1 + ((b 0).2 : ℂ) * (k : ℂ)) =
      ((Real.Gamma (b₀ + (k : ℝ) * (b 0).2) : ℝ) : ℂ) := by
    rw [hb0, show (b₀ : ℂ) + ((b 0).2 : ℂ) * (k : ℂ) =
      ((b₀ + (k : ℝ) * (b 0).2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  have hGνb0_eq : Complex.Gamma (((ν + b₀ : ℝ) : ℂ) + ((b 0).2 : ℂ) * (k : ℂ)) =
      ((Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2) : ℝ) : ℂ) := by
    rw [show ((ν + b₀ : ℝ) : ℂ) + ((b 0).2 : ℂ) * (k : ℂ) =
      ((ν + b₀ + (k : ℝ) * (b 0).2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  rw [hGb0_eq, hGνb0_eq, Complex.ofReal_div]
  set P := ∏ i : Fin p, Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * (k : ℂ))
  set Q := ∏ j : Fin q, Complex.Gamma ((b j.succ).1 + ((b j.succ).2 : ℂ) * (k : ℂ))
  have hGb0_ne' : (Real.Gamma (b₀ + (k : ℝ) * (b 0).2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hGb0_pos.ne'
  calc ((Real.Gamma (b₀ + (k : ℝ) * (b 0).2) : ℂ) /
          (Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2) : ℂ)) *
        (P / ((Real.Gamma (b₀ + (k : ℝ) * (b 0).2) : ℂ) * Q) * c ^ k) *
        ((y ^ (b 0).2 : ℝ) : ℂ) ^ k
      = (((Real.Gamma (b₀ + (k : ℝ) * (b 0).2) : ℂ) /
            (Real.Gamma (b₀ + (k : ℝ) * (b 0).2) : ℂ)) *
          (P / ((Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2) : ℂ) * Q))) *
        (c ^ k * ((y ^ (b 0).2 : ℝ) : ℂ) ^ k) := by ring
    _ = (P / ((Real.Gamma (ν + b₀ + (k : ℝ) * (b 0).2) : ℂ) * Q)) *
        (c ^ k * ((y ^ (b 0).2 : ℝ) : ℂ) ^ k) := by rw [div_self hGb0_ne', one_mul]

/-- Smoothness on $(0, \infty)$ of the Riemann–Liouville fractional integral
$I_{0^+}^{(N : \mathbb{R}) - \alpha_{\mathrm{ord}}}(t \mapsto t^{b_0 - 1}
{}_{p+1}\Psi_{q+1}[c t^{\beta_0}])$ for every $N > \alpha_{\mathrm{ord}}$ when `a 0 = (1, 1)`,
$b_0 > 0$, `(a i).2 > 0`, `(b j).2 > 0`, and `foxWrightIndex a b > -1`. -/
theorem contDiffOn_riemannLiouvilleIntegral_rpow_smul_foxWright {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (ha0 : a 0 = (1, 1))
    {b₀ : ℝ} (hb0 : (b 0).1 = (b₀ : ℂ)) (hb₀ : 0 < b₀)
    (hΔ : -1 < foxWrightIndex a b)
    {N : ℕ} {α_ord : ℝ} (hN : α_ord < (N : ℝ)) (c : ℂ) :
    ContDiffOn ℝ ∞
      (MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0
        (fun t : ℝ ↦ (t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ))))
      (Set.Ioi 0) := by
  have hν : 0 < (N : ℝ) - α_ord := sub_pos.mpr hN
  let b_shift : Fin (q + 1) → ℂ × ℝ :=
    Fin.cons ((((N : ℝ) - α_ord + b₀ : ℝ) : ℂ), (b 0).2) (fun j : Fin q ↦ b j.succ)
  have hb_shift : ∀ j, 0 < (b_shift j).2 := fun j ↦
    Fin.cases (hb 0) (fun l ↦ hb l.succ) j
  have hb_snd : ∀ j, (b_shift j).2 = (b j).2 := fun j ↦ by
    refine Fin.cases ?_ ?_ j <;> simp [b_shift]
  have hΔ_shift : -1 < foxWrightIndex a b_shift := by
    rwa [foxWrightIndex_eq_of_snd_eq (fun _ ↦ rfl) hb_snd]
  have heq := riemannLiouvilleIntegral_rpow_smul_foxWright_split a b ha hb ha0 hb0 hb₀ hΔ hν c
  have hcd := contDiffOn_cpow_mul_foxWright a b_shift ha hb_shift hΔ_shift
    ((((N : ℝ) - α_ord + b₀ - 1 : ℝ) : ℂ)) c (b 0).2
  refine hcd.congr fun t ht ↦ ?_
  have ht_pos : (0 : ℝ) < t := ht
  rw [heq ht]
  dsimp only [b_shift]
  rw [Complex.real_smul, Complex.ofReal_cpow ht_pos.le]

private lemma deriv_tsum_rpow_mul {γ₀ β₀ : ℝ} (hβ₀ : 0 < β₀)
    {d : ℕ → ℂ} (hd : ∀ R : ℝ, 0 ≤ R → Summable fun k : ℕ ↦ ‖d k‖ * R ^ k)
    {z : ℝ} (hz : 0 < z) :
    deriv (fun y : ℝ ↦ ∑' k : ℕ, d k * ((y ^ (γ₀ + (k : ℝ) * β₀) : ℝ) : ℂ)) z =
      ∑' k : ℕ, (d k * ((γ₀ + (k : ℝ) * β₀ : ℝ) : ℂ)) *
        ((z ^ (γ₀ - 1 + (k : ℝ) * β₀) : ℝ) : ℂ) := by
  let a_lo : ℝ := z / 2
  let b_hi : ℝ := 2 * z
  have ha_pos : 0 < a_lo := half_pos hz
  have hz_mem : z ∈ Set.Ioo a_lo b_hi := ⟨by dsimp [a_lo]; linarith, by dsimp [b_hi]; linarith⟩
  let M : ℝ := max (a_lo ^ (γ₀ - 1)) (b_hi ^ (γ₀ - 1))
  let B : ℝ := |γ₀| + β₀ + 1
  let R : ℝ := 2 * (b_hi ^ β₀ + 1)
  have hR_nn : 0 ≤ R := by positivity
  let u : ℕ → ℝ := fun k ↦ (2 * M * B) * (‖d k‖ * R ^ k)
  have hu : Summable u := (hd R hR_nn).mul_left (2 * M * B)
  have hdiff : ∀ k : ℕ, ∀ y ∈ Set.Ioo a_lo b_hi,
      HasDerivAt (fun x : ℝ ↦ d k * ((x ^ (γ₀ + (k : ℝ) * β₀) : ℝ) : ℂ))
        ((d k * ((γ₀ + (k : ℝ) * β₀ : ℝ) : ℂ)) *
          ((y ^ (γ₀ - 1 + (k : ℝ) * β₀) : ℝ) : ℂ)) y := fun k y hy ↦ by
    have hy_pos : 0 < y := ha_pos.trans hy.1
    have h1 := ((Real.hasDerivAt_rpow_const (p := γ₀ + (k : ℝ) * β₀)
      (Or.inl hy_pos.ne')).ofReal_comp).const_mul (d k)
    refine h1.congr_deriv ?_
    rw [Complex.ofReal_mul, show γ₀ + (k : ℝ) * β₀ - 1 = γ₀ - 1 + (k : ℝ) * β₀ by ring]
    ring
  have hbound : ∀ k : ℕ, ∀ y ∈ Set.Ioo a_lo b_hi,
      ‖(d k * ((γ₀ + (k : ℝ) * β₀ : ℝ) : ℂ)) * ((y ^ (γ₀ - 1 + (k : ℝ) * β₀) : ℝ) : ℂ)‖ ≤
        u k := fun k y hy ↦ by
    have hy_pos : 0 < y := ha_pos.trans hy.1
    have hy_pow_base : y ^ (γ₀ - 1) ≤ M := by
      rcases le_total 0 (γ₀ - 1) with h0 | h0
      · exact (Real.rpow_le_rpow hy_pos.le hy.2.le h0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha_pos hy.1.le h0).trans (le_max_left _ _)
    have hy_pow_k : y ^ ((k : ℝ) * β₀) ≤ (b_hi ^ β₀) ^ k := by
      rw [← Real.rpow_natCast (b_hi ^ β₀) k, ← Real.rpow_mul (by positivity), mul_comm β₀ (k : ℝ)]
      exact Real.rpow_le_rpow hy_pos.le hy.2.le (mul_nonneg k.cast_nonneg hβ₀.le)
    have hlin : |γ₀ + (k : ℝ) * β₀| ≤ 2 * B * (2 : ℝ) ^ k := by
      have hk2 : ((k : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ k := by
        have : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_pow_self (a := 2) (by omega) (n := k + 1)).le
        rw [pow_succ'] at this
        exact_mod_cast this
      have htri := abs_add_le γ₀ ((k : ℝ) * β₀)
      rw [abs_of_nonneg (mul_nonneg k.cast_nonneg hβ₀.le)] at htri
      have h1 : |γ₀| + (k : ℝ) * β₀ ≤ B * ((k : ℝ) + 1) := by
        dsimp [B]
        nlinarith [abs_nonneg γ₀, k.cast_nonneg (α := ℝ)]
      calc |γ₀ + (k : ℝ) * β₀| ≤ B * ((k : ℝ) + 1) := htri.trans h1
        _ ≤ B * (2 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hk2 (by dsimp [B]; positivity)
        _ = 2 * B * (2 : ℝ) ^ k := by ring
    have hpow_R : (2 : ℝ) ^ k * (b_hi ^ β₀) ^ k ≤ R ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by dsimp [R]; linarith) k
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _), Real.rpow_add hy_pos]
    dsimp [u]
    calc ‖d k‖ * |γ₀ + (k : ℝ) * β₀| * (y ^ (γ₀ - 1) * y ^ ((k : ℝ) * β₀))
        ≤ ‖d k‖ * (2 * B * (2 : ℝ) ^ k) * (M * (b_hi ^ β₀) ^ k) := by gcongr
      _ = (2 * M * B) * (‖d k‖ * ((2 : ℝ) ^ k * (b_hi ^ β₀) ^ k)) := by ring
      _ ≤ (2 * M * B) * (‖d k‖ * R ^ k) := by gcongr
  have h0_sum : Summable fun k : ℕ ↦ d k * ((z ^ (γ₀ + (k : ℝ) * β₀) : ℝ) : ℂ) := by
    refine Summable.of_norm ?_
    have hz_pow : ∀ k : ℕ, ‖d k * ((z ^ (γ₀ + (k : ℝ) * β₀) : ℝ) : ℂ)‖ =
        z ^ γ₀ * (‖d k‖ * (z ^ β₀) ^ k) := fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz.le _),
        Real.rpow_add hz, ← Real.rpow_natCast (z ^ β₀) k, ← Real.rpow_mul hz.le,
        mul_comm β₀ (k : ℝ)]
      ring
    simp_rw [hz_pow]
    exact (hd (z ^ β₀) (Real.rpow_nonneg hz.le _)).mul_left (z ^ γ₀)
  exact (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hdiff hbound hz_mem
    h0_sum hz_mem).deriv

private lemma iteratedDeriv_tsum_rpow_mul {N : ℕ} {γ₀ β₀ : ℝ} (hβ₀ : 0 < β₀)
    {d : ℕ → ℂ} (hd : ∀ R : ℝ, 0 ≤ R → Summable fun k : ℕ ↦ ‖d k‖ * R ^ k)
    {z : ℝ} (hz : 0 < z) :
    iteratedDeriv N (fun y : ℝ ↦ ∑' k : ℕ, d k * ((y ^ (γ₀ + (k : ℝ) * β₀) : ℝ) : ℂ)) z =
      ∑' k : ℕ, d k * (((∏ j ∈ Finset.range N, (γ₀ + (k : ℝ) * β₀ - (j : ℝ))) *
        z ^ (γ₀ + (k : ℝ) * β₀ - (N : ℝ)) : ℝ) : ℂ) := by
  induction N generalizing γ₀ d z with
  | zero =>
    simp only [iteratedDeriv_zero, Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero,
      sub_zero]
  | succ N ih =>
    rw [iteratedDeriv_succ]
    have hev : (fun x : ℝ ↦ iteratedDeriv N
        (fun y : ℝ ↦ ∑' k : ℕ, d k * ((y ^ (γ₀ + (k : ℝ) * β₀) : ℝ) : ℂ)) x) =ᶠ[𝓝 z]
        fun x : ℝ ↦ ∑' k : ℕ,
          (d k * ((∏ j ∈ Finset.range N, (γ₀ + (k : ℝ) * β₀ - (j : ℝ)) : ℝ) : ℂ)) *
            ((x ^ (γ₀ - (N : ℝ) + (k : ℝ) * β₀) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      rw [ih hd hx]
      exact tsum_congr fun k ↦ by
        rw [show γ₀ + (k : ℝ) * β₀ - (N : ℝ) = γ₀ - (N : ℝ) + (k : ℝ) * β₀ by ring,
          Complex.ofReal_mul, ← mul_assoc]
    rw [hev.deriv_eq]
    let d' : ℕ → ℂ := fun k ↦
      d k * ((∏ j ∈ Finset.range N, (γ₀ + (k : ℝ) * β₀ - (j : ℝ)) : ℝ) : ℂ)
    have hd' : ∀ R : ℝ, 0 ≤ R → Summable fun k : ℕ ↦ ‖d' k‖ * R ^ k := fun R hR ↦ by
      let B : ℝ := |γ₀| + (N : ℝ) + β₀ + 1
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have hsB := hd ((2 : ℝ) ^ N * (R + 1)) (by positivity)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hsB.mul_left ((2 * B) ^ N))
      have hprod_le : ‖((∏ j ∈ Finset.range N, (γ₀ + (k : ℝ) * β₀ - (j : ℝ)) : ℝ) : ℂ)‖ ≤
          (2 * B) ^ N * ((2 : ℝ) ^ N) ^ k := by
        rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
        have hk2 : ((k : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ k := by
          have : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_pow_self (a := 2) (by omega) (n := k + 1)).le
          rw [pow_succ'] at this
          exact_mod_cast this
        have h_each : ∀ j ∈ Finset.range N, |γ₀ + (k : ℝ) * β₀ - (j : ℝ)| ≤
            2 * B * (2 : ℝ) ^ k := fun j hj ↦ by
          have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          have h1 := abs_sub (γ₀ + (k : ℝ) * β₀) (j : ℝ)
          have h2 := abs_add_le γ₀ ((k : ℝ) * β₀)
          have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg j.cast_nonneg
          rw [abs_of_nonneg (mul_nonneg k.cast_nonneg hβ₀.le)] at h2
          have hlin : |γ₀| + (k : ℝ) * β₀ + (j : ℝ) ≤ B * ((k : ℝ) + 1) := by
            dsimp [B]
            nlinarith [abs_nonneg γ₀, k.cast_nonneg (α := ℝ)]
          calc |γ₀ + (k : ℝ) * β₀ - (j : ℝ)| ≤ B * ((k : ℝ) + 1) := by linarith
            _ ≤ B * (2 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hk2 hB_nn
            _ = 2 * B * (2 : ℝ) ^ k := by ring
        calc ∏ j ∈ Finset.range N, |γ₀ + (k : ℝ) * β₀ - (j : ℝ)|
            ≤ ∏ _j ∈ Finset.range N, (2 * B * (2 : ℝ) ^ k) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) h_each
          _ = (2 * B * (2 : ℝ) ^ k) ^ N := by simp [Finset.prod_const]
          _ = (2 * B) ^ N * ((2 : ℝ) ^ N) ^ k := by
              rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul]
      have hR_le : R ^ k ≤ (R + 1) ^ k := pow_le_pow_left₀ hR (by linarith) k
      dsimp [d']
      rw [norm_mul]
      calc ‖d k‖ * ‖((∏ j ∈ Finset.range N, (γ₀ + (k : ℝ) * β₀ - (j : ℝ)) : ℝ) : ℂ)‖ * R ^ k
          ≤ ‖d k‖ * ((2 * B) ^ N * ((2 : ℝ) ^ N) ^ k) * (R + 1) ^ k := by gcongr
        _ = (2 * B) ^ N * (‖d k‖ * ((2 : ℝ) ^ N * (R + 1)) ^ k) := by
            rw [mul_pow ((2 : ℝ) ^ N) (R + 1) k]; ring
    rw [deriv_tsum_rpow_mul hβ₀ hd' hz]
    refine tsum_congr fun k ↦ ?_
    dsimp [d']
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    simp only [Complex.ofReal_mul]
    rw [show γ₀ - (N : ℝ) + (k : ℝ) * β₀ = γ₀ + (k : ℝ) * β₀ - (N : ℝ) by ring,
      show γ₀ - (N : ℝ) - 1 + (k : ℝ) * β₀ = γ₀ + (k : ℝ) * β₀ - ((N : ℝ) + 1) by ring]
    ring

private lemma prod_range_sub_div_Gamma_add_eq (N : ℕ) {w : ℝ} (hw : ∀ r : ℕ, w ≠ -(r : ℝ)) :
    (∏ j ∈ Finset.range N, (w + (N : ℝ) - 1 - (j : ℝ))) / Real.Gamma (w + (N : ℝ)) =
      (Real.Gamma w)⁻¹ := by
  have hGam : Real.Gamma (w + (N : ℝ)) = (∏ j ∈ Finset.range N, (w + (j : ℝ))) * Real.Gamma w := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        Real.Gamma_add_one (fun h ↦ hw N (by linarith)), ih, Finset.prod_range_succ]
      ring
  have hprod_eq : (∏ j ∈ Finset.range N, (w + (N : ℝ) - 1 - (j : ℝ))) =
      ∏ j ∈ Finset.range N, (w + (j : ℝ)) := by
    rw [← Finset.prod_range_reflect (fun j ↦ w + (j : ℝ)) N]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have h1 : 1 ≤ N := Nat.one_le_of_lt (Finset.mem_range.mp hj)
    have h2 : j ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
    ring
  have hprod_ne : (∏ j ∈ Finset.range N, (w + (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h ↦ hw j (by linarith)
  rw [hprod_eq, hGam, div_mul_eq_div_div, div_self hprod_ne, one_div]

private lemma prod_range_sub_div_Gamma_eq_inv_Gamma {N : ℕ} {w : ℝ} (hw_gt : -(N : ℝ) < w) :
    (∏ j ∈ Finset.range N, (w + (N : ℝ) - 1 - (j : ℝ))) / Real.Gamma (w + (N : ℝ)) =
      (Real.Gamma w)⁻¹ := by
  by_cases hpole : ∃ r : ℕ, w = -(r : ℝ)
  · obtain ⟨r, rfl⟩ := hpole
    have hr_lt : r < N := by
      have : (r : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast this
    have hzero : (∏ j ∈ Finset.range N, (-(r : ℝ) + (N : ℝ) - 1 - (j : ℝ))) = 0 := by
      refine Finset.prod_eq_zero (i := N - 1 - r) (Finset.mem_range.mpr (by omega)) ?_
      rw [Nat.cast_sub (by omega : r ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      ring
    rw [hzero, zero_div, Real.Gamma_neg_nat_eq_zero r, inv_zero]
  · push Not at hpole
    exact prod_range_sub_div_Gamma_add_eq N hpole

/-- **(ii) Riemann–Liouville fractional derivative** of a power-weighted generalized Wright
function on $(0, \infty)$: for `a 0 = (1, 1)`, $b_0 > 0$, `(a i).2 > 0`, `(b j).2 > 0`,
`foxWrightIndex a b > -1`, $\alpha_{\mathrm{ord}} < N$, and $m \in \mathbb{N}$ such that
$b_0 + k \beta_0 - \alpha_{\mathrm{ord}} \in -\mathbb{N}$ for every $k < m$,
$D_{0^+}^{N, \alpha_{\mathrm{ord}}}(t \mapsto t^{b_0 - 1} {}_{p+1}\Psi_{q+1}[c t^{\beta_0}])(z)$
equals $c^m z^{b_0 + m \beta_0 - 1 - \alpha_{\mathrm{ord}}}$ times the shifted ${}_{p+1}\Psi_{q+1}$
series. Covers both $m = 0$ and any pole-annihilated leading shift $m$. -/
theorem riemannLiouvilleDerivOrder_rpow_mul_foxWright {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (ha0 : a 0 = (1, 1))
    {b₀ : ℝ} (hb0 : (b 0).1 = (b₀ : ℂ)) (hb₀ : 0 < b₀)
    (hΔ : -1 < foxWrightIndex a b)
    {N : ℕ} {α_ord : ℝ} (hN : α_ord < (N : ℝ)) (c : ℂ) {m : ℕ}
    (hm_vanish : ∀ k < m, ∃ r : ℕ, b₀ + (k : ℝ) * (b 0).2 - α_ord = -(r : ℝ))
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder N α_ord 0
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ)))
      z =
      c ^ m * ((z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) *
        foxWright
          (Fin.cons (1, 1)
            (fun i : Fin p ↦ ((a i.succ).1 + (m : ℂ) * ((a i.succ).2 : ℂ), (a i.succ).2)))
          (Fin.cons (((b₀ + (m : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ), (b 0).2)
            (fun j : Fin q ↦ ((b j.succ).1 + (m : ℂ) * ((b j.succ).2 : ℂ), (b j.succ).2)))
          (c * ((z ^ (b 0).2 : ℝ) : ℂ)) := by
  have hβ0 : 0 < (b 0).2 := hb 0
  have hν : 0 < (N : ℝ) - α_ord := sub_pos.mpr hN
  let ν : ℝ := (N : ℝ) - α_ord
  let b_shift : Fin (q + 1) → ℂ × ℝ :=
    Fin.cons (((ν + b₀ : ℝ) : ℂ), (b 0).2) (fun j : Fin q ↦ b j.succ)
  have hb_shift : ∀ j, 0 < (b_shift j).2 := fun j ↦
    Fin.cases (hb 0) (fun l ↦ hb l.succ) j
  have hb_snd : ∀ j, (b_shift j).2 = (b j).2 := fun j ↦ by
    refine Fin.cases ?_ ?_ j <;> simp [b_shift]
  have hΔ_shift : -1 < foxWrightIndex a b_shift := by
    rwa [foxWrightIndex_eq_of_snd_eq (fun _ ↦ rfl) hb_snd]
  let d : ℕ → ℂ := fun k ↦ foxWrightCoeff a b_shift k * c ^ k
  have hd : ∀ R : ℝ, 0 ≤ R → Summable fun k : ℕ ↦ ‖d k‖ * R ^ k := fun R hR ↦ by
    refine (summable_norm_foxWrightCoeff_mul_pow a b_shift ha hb_shift hΔ_shift
      (R := ‖c‖ * R) (by positivity)).congr fun k ↦ ?_
    dsimp [d]
    rw [norm_mul, norm_pow, mul_pow, mul_assoc]
  have hsplit :=
    riemannLiouvilleIntegral_rpow_smul_foxWright_split a b ha hb ha0 hb0 hb₀ hΔ hν c
  have hev_ser : MeasureTheory.riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ))) =ᶠ[𝓝 z]
      fun y : ℝ ↦ ∑' k : ℕ, d k * ((y ^ ((ν + b₀ - 1) + (k : ℝ) * (b 0).2) : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    have hy_pos : (0 : ℝ) < y := hy
    rw [hsplit hy]
    dsimp only
    rw [foxWright_def]
    have hs_y : Summable fun k : ℕ ↦
        foxWrightCoeff a b_shift k * (c * ((y ^ (b 0).2 : ℝ) : ℂ)) ^ k :=
      summable_foxWrightTerm a b_shift ha hb_shift hΔ_shift _
    rw [← (hs_y.hasSum.const_smul (y ^ (ν + b₀ - 1))).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hpow : y ^ (ν + b₀ - 1) * (y ^ (b 0).2) ^ k = y ^ ((ν + b₀ - 1) + (k : ℝ) * (b 0).2) := by
      rw [← Real.rpow_natCast (y ^ (b 0).2) k, ← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
      congr 1
      ring
    rw [mul_pow, Complex.real_smul, ← Complex.ofReal_pow]
    dsimp [d]
    rw [← hpow, Complex.ofReal_mul]
    ring
  rw [MeasureTheory.riemannLiouvilleDerivOrder_def, hev_ser.iteratedDeriv_eq N,
    iteratedDeriv_tsum_rpow_mul hβ0 hd hz]
  let a' : Fin (p + 1) → ℂ × ℝ := Fin.cons (1, 1)
    (fun i : Fin p ↦ ((a i.succ).1 + (m : ℂ) * ((a i.succ).2 : ℂ), (a i.succ).2))
  let b' : Fin (q + 1) → ℂ × ℝ := Fin.cons (((b₀ + (m : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ), (b 0).2)
    (fun j : Fin q ↦ ((b j.succ).1 + (m : ℂ) * ((b j.succ).2 : ℂ), (b j.succ).2))
  have ha'_snd : ∀ i, (a' i).2 = (a i).2 := fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · simp [a', ha0]
    · intro l; simp [a']
  have hb'_snd : ∀ j, (b' j).2 = (b j).2 := fun j ↦ by
    refine Fin.cases ?_ ?_ j <;> simp [b']
  have ha' : ∀ i, 0 < (a' i).2 := fun i ↦ (ha'_snd i).symm ▸ ha i
  have hb' : ∀ j, 0 < (b' j).2 := fun j ↦ (hb'_snd j).symm ▸ hb j
  have hΔ' : -1 < foxWrightIndex a' b' := by
    rwa [foxWrightIndex_eq_of_snd_eq ha'_snd hb'_snd]
  have hterm_simp : ∀ k : ℕ,
      d k * (((∏ j ∈ Finset.range N, (ν + b₀ - 1 + (k : ℝ) * (b 0).2 - (j : ℝ))) *
          z ^ (ν + b₀ - 1 + (k : ℝ) * (b 0).2 - (N : ℝ)) : ℝ) : ℂ) =
      ((∏ i : Fin p, Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * (k : ℂ))) /
        (Complex.Gamma ((b₀ + (k : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ) *
          ∏ j : Fin q, Complex.Gamma ((b j.succ).1 + ((b j.succ).2 : ℂ) * (k : ℂ)))) *
        c ^ k * ((z ^ (b₀ + (k : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) := fun k ↦ by
    dsimp [d]
    have hsplit_k := foxWright_coeff_split_one a b_shift ha0 k
    rw [hsplit_k]
    dsimp [b_shift]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hw_gt : -(N : ℝ) < b₀ + (k : ℝ) * (b 0).2 - α_ord := by
      have : 0 ≤ (k : ℝ) * (b 0).2 := mul_nonneg k.cast_nonneg hβ0.le
      linarith
    have hprod_gamma := prod_range_sub_div_Gamma_eq_inv_Gamma (N := N) hw_gt
    have hGν : Complex.Gamma (((ν + b₀ : ℝ) : ℂ) + ((b 0).2 : ℂ) * (k : ℂ)) =
        ((Real.Gamma (b₀ + (k : ℝ) * (b 0).2 - α_ord + (N : ℝ)) : ℝ) : ℂ) := by
      rw [show ((ν + b₀ : ℝ) : ℂ) + ((b 0).2 : ℂ) * (k : ℂ) =
        ((b₀ + (k : ℝ) * (b 0).2 - α_ord + (N : ℝ) : ℝ) : ℂ) by dsimp [ν]; push_cast; ring,
        Complex.Gamma_ofReal]
    have hprod_eq : (∏ j ∈ Finset.range N, (ν + b₀ - 1 + (k : ℝ) * (b 0).2 - (j : ℝ))) =
        ∏ j ∈ Finset.range N, (b₀ + (k : ℝ) * (b 0).2 - α_ord + (N : ℝ) - 1 - (j : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by dsimp [ν]; ring
    have hexp_eq : ν + b₀ - 1 + (k : ℝ) * (b 0).2 - (N : ℝ) =
        b₀ + (k : ℝ) * (b 0).2 - 1 - α_ord := by
      dsimp [ν]
      ring
    rw [hGν, hprod_eq, hexp_eq, Complex.ofReal_mul]
    set P := ∏ i : Fin p, Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * (k : ℂ))
    set Q := ∏ j : Fin q, Complex.Gamma ((b j.succ).1 + ((b j.succ).2 : ℂ) * (k : ℂ))
    set Fp : ℝ :=
      ∏ j ∈ Finset.range N, (b₀ + (k : ℝ) * (b 0).2 - α_ord + (N : ℝ) - 1 - (j : ℝ))
    set G1 : ℝ := Real.Gamma (b₀ + (k : ℝ) * (b 0).2 - α_ord + (N : ℝ))
    have hratio : ((Fp : ℂ) / (G1 : ℂ)) =
        (Complex.Gamma ((b₀ + (k : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ))⁻¹ := by
      rw [← Complex.ofReal_div, hprod_gamma, Complex.ofReal_inv, Complex.Gamma_ofReal]
    calc P / ((G1 : ℂ) * Q) * c ^ k *
          ((Fp : ℂ) * ((z ^ (b₀ + (k : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ))
        = (P / Q) * ((Fp : ℂ) / (G1 : ℂ)) * c ^ k *
            ((z ^ (b₀ + (k : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) := by ring
      _ = (P / Q) * (Complex.Gamma ((b₀ + (k : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ))⁻¹ * c ^ k *
            ((z ^ (b₀ + (k : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) := by rw [hratio]
      _ = P / (Complex.Gamma ((b₀ + (k : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ) * Q) * c ^ k *
            ((z ^ (b₀ + (k : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
          ring
  simp_rw [hterm_simp]
  have hshift_term : ∀ j : ℕ,
      ((∏ i : Fin p, Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * ((j + m : ℕ) : ℂ))) /
        (Complex.Gamma ((b₀ + ((j + m : ℕ) : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ) *
          ∏ l : Fin q, Complex.Gamma ((b l.succ).1 + ((b l.succ).2 : ℂ) * ((j + m : ℕ) : ℂ)))) *
        c ^ (j + m) * ((z ^ (b₀ + ((j + m : ℕ) : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) =
      (c ^ m * ((z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ)) *
        (foxWrightCoeff a' b' j * (c * ((z ^ (b 0).2 : ℝ) : ℂ)) ^ j) := fun j ↦ by
    rw [foxWright_coeff_split_one a' b' rfl j]
    dsimp [a', b']
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hpow_z : z ^ (b₀ + ((j + m : ℕ) : ℝ) * (b 0).2 - 1 - α_ord) =
        z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) * (z ^ (b 0).2) ^ j := by
      rw [← Real.rpow_natCast (z ^ (b 0).2) j, ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
      congr 1
      push_cast
      ring
    have hP : (∏ i : Fin p,
          Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * ((j + m : ℕ) : ℂ))) =
        ∏ i : Fin p, Complex.Gamma ((a i.succ).1 + (m : ℂ) * ((a i.succ).2 : ℂ) +
          ((a i.succ).2 : ℂ) * (j : ℂ)) :=
      Finset.prod_congr rfl fun i _ ↦ by congr 1; push_cast; ring
    have hQ : (∏ l : Fin q,
          Complex.Gamma ((b l.succ).1 + ((b l.succ).2 : ℂ) * ((j + m : ℕ) : ℂ))) =
        ∏ l : Fin q, Complex.Gamma ((b l.succ).1 + (m : ℂ) * ((b l.succ).2 : ℂ) +
          ((b l.succ).2 : ℂ) * (j : ℂ)) :=
      Finset.prod_congr rfl fun l _ ↦ by congr 1; push_cast; ring
    have hG0 : ((b₀ + ((j + m : ℕ) : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ) =
        ((b₀ + (m : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ) + ((b 0).2 : ℂ) * (j : ℂ) := by
      push_cast
      ring
    rw [hP, hQ, hG0, pow_add, hpow_z, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hs_rhs : Summable fun j : ℕ ↦
      (c ^ m * ((z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ)) *
        (foxWrightCoeff a' b' j * (c * ((z ^ (b 0).2 : ℝ) : ℂ)) ^ j) :=
    (summable_foxWrightTerm a' b' ha' hb' hΔ' _).mul_left _
  have hs_all : Summable fun k : ℕ ↦
      ((∏ i : Fin p, Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * (k : ℂ))) /
        (Complex.Gamma ((b₀ + (k : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ) *
          ∏ l : Fin q, Complex.Gamma ((b l.succ).1 + ((b l.succ).2 : ℂ) * (k : ℂ)))) *
        c ^ k * ((z ^ (b₀ + (k : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) := by
    rw [← summable_nat_add_iff m]
    exact hs_rhs.congr fun j ↦ (hshift_term j).symm
  rw [← hs_all.sum_add_tsum_nat_add m]
  have hhead : (∑ k ∈ Finset.range m,
      ((∏ i : Fin p, Complex.Gamma ((a i.succ).1 + ((a i.succ).2 : ℂ) * (k : ℂ))) /
        (Complex.Gamma ((b₀ + (k : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ) *
          ∏ l : Fin q, Complex.Gamma ((b l.succ).1 + ((b l.succ).2 : ℂ) * (k : ℂ)))) *
        c ^ k * ((z ^ (b₀ + (k : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨r, hr⟩ := hm_vanish k (Finset.mem_range.mp hk)
    rw [hr, Complex.Gamma_ofReal, Real.Gamma_neg_nat_eq_zero r, Complex.ofReal_zero,
      zero_mul, div_zero, zero_mul, zero_mul]
  rw [hhead, zero_add, foxWright_def, ← tsum_mul_left]
  exact tsum_congr hshift_term

/-- Ceiling specialization $N = \lfloor \alpha_{\mathrm{ord}} \rfloor_+ + 1$ of
`Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright` for $\alpha_{\mathrm{ord}} \in \mathbb{R}$.
-/
theorem riemannLiouvilleDerivOrder_floor_rpow_mul_foxWright {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (ha0 : a 0 = (1, 1))
    {b₀ : ℝ} (hb0 : (b 0).1 = (b₀ : ℂ)) (hb₀ : 0 < b₀)
    (hΔ : -1 < foxWrightIndex a b)
    (α_ord : ℝ) (c : ℂ) {m : ℕ}
    (hm_vanish : ∀ k < m, ∃ r : ℕ, b₀ + (k : ℝ) * (b 0).2 - α_ord = -(r : ℝ))
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (Nat.floor α_ord + 1) α_ord 0
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ)))
      z =
      c ^ m * ((z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) *
        foxWright
          (Fin.cons (1, 1)
            (fun i : Fin p ↦ ((a i.succ).1 + (m : ℂ) * ((a i.succ).2 : ℂ), (a i.succ).2)))
          (Fin.cons (((b₀ + (m : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ), (b 0).2)
            (fun j : Fin q ↦ ((b j.succ).1 + (m : ℂ) * ((b j.succ).2 : ℂ), (b j.succ).2)))
          (c * ((z ^ (b 0).2 : ℝ) : ℂ)) :=
  riemannLiouvilleDerivOrder_rpow_mul_foxWright a b ha hb ha0 hb0 hb₀ hΔ
    (by have := Nat.lt_floor_add_one α_ord; push_cast; linarith) c hm_vanish hz

/-- Existence of a nonnegative integer $m$ such that
$b_0 + m \beta_0 - \alpha_{\mathrm{ord}} - 1 \notin \{-1, -2, \dots\}$ when $\beta_0 > 0$. -/
theorem exists_not_neg_succ_foxWright_shift {b₀ β₀ α_ord : ℝ} (hβ₀ : 0 < β₀) :
    ∃ m : ℕ, ∀ r : ℕ, b₀ + (m : ℝ) * β₀ - α_ord - 1 ≠ -((r + 1 : ℕ) : ℝ) := by
  refine ⟨⌈max 0 ((α_ord - b₀ + 1) / β₀)⌉₊, fun r hr ↦ ?_⟩
  have h1 : (α_ord - b₀ + 1) / β₀ ≤ (⌈max 0 ((α_ord - b₀ + 1) / β₀)⌉₊ : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have h2 : α_ord - b₀ + 1 ≤ (⌈max 0 ((α_ord - b₀ + 1) / β₀)⌉₊ : ℝ) * β₀ :=
    (div_le_iff₀ hβ₀).mp h1
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- Canonical minimal-shift corollary using `Nat.find` for the least $m \in \mathbb{N}$ such that
$b_0 + m \beta_0 - \alpha_{\mathrm{ord}} - 1 \notin \{-1, -2, \dots\}$. -/
theorem riemannLiouvilleDerivOrder_rpow_mul_foxWright_min {p q : ℕ}
    (a : Fin (p + 1) → ℂ × ℝ) (b : Fin (q + 1) → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (ha0 : a 0 = (1, 1))
    {b₀ : ℝ} (hb0 : (b 0).1 = (b₀ : ℂ)) (hb₀ : 0 < b₀)
    (hΔ : -1 < foxWrightIndex a b)
    {N : ℕ} {α_ord : ℝ} (hN : α_ord < (N : ℝ)) (c : ℂ) {z : ℝ} (hz : 0 < z) :
    let m : ℕ := @Nat.find
      (fun k : ℕ ↦ ∀ r : ℕ, b₀ + (k : ℝ) * (b 0).2 - α_ord - 1 ≠ -((r + 1 : ℕ) : ℝ))
      (Classical.decPred _)
      (exists_not_neg_succ_foxWright_shift (b₀ := b₀) (α_ord := α_ord) (hb 0))
    MeasureTheory.riemannLiouvilleDerivOrder N α_ord 0
      (fun t : ℝ ↦ (t ^ (b₀ - 1)) • foxWright a b (c * ((t ^ (b 0).2 : ℝ) : ℂ)))
      z =
      c ^ m * ((z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) : ℝ) : ℂ) *
        foxWright
          (Fin.cons (1, 1)
            (fun i : Fin p ↦ ((a i.succ).1 + (m : ℂ) * ((a i.succ).2 : ℂ), (a i.succ).2)))
          (Fin.cons (((b₀ + (m : ℝ) * (b 0).2 - α_ord : ℝ) : ℂ), (b 0).2)
            (fun j : Fin q ↦ ((b j.succ).1 + (m : ℂ) * ((b j.succ).2 : ℂ), (b j.succ).2)))
          (c * ((z ^ (b 0).2 : ℝ) : ℂ)) := by
  dsimp only
  refine riemannLiouvilleDerivOrder_rpow_mul_foxWright a b ha hb ha0 hb0 hb₀ hΔ hN c ?_ hz
  intro k hk
  have hnot := @Nat.find_min
    (fun k : ℕ ↦ ∀ r : ℕ, b₀ + (k : ℝ) * (b 0).2 - α_ord - 1 ≠ -((r + 1 : ℕ) : ℝ))
    (Classical.decPred _)
    (exists_not_neg_succ_foxWright_shift (b₀ := b₀) (α_ord := α_ord) (hb 0)) k hk
  push Not at hnot
  obtain ⟨r, hr⟩ := hnot
  exact ⟨r, by push_cast at hr; linarith⟩

end Complex

namespace Real

private lemma iteratedDeriv_ofReal_comp_on {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) {z : ℝ} (hz : z ∈ s) :
    iteratedDeriv n (fun t : ℝ ↦ (f t : ℂ)) z = ((iteratedDeriv n f z : ℝ) : ℂ) := by
  induction n generalizing z with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun t : ℝ ↦ (f t : ℂ)) =ᶠ[𝓝 z]
        fun t : ℝ ↦ ((iteratedDeriv n f t : ℝ) : ℂ) := by
      filter_upwards [hs.mem_nhds hz] with t ht using ih ht
    rw [hev.deriv_eq]
    have hcd_n : ContDiffOn ℝ ∞ (iteratedDeriv n f) s := by
      clear ih hev hz
      induction n with
      | zero => simpa [iteratedDeriv_zero] using hf
      | succ k ihk =>
        rw [iteratedDeriv_succ]
        exact ((contDiffOn_infty_iff_deriv_of_isOpen hs).mp ihk).2
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) z :=
      (hcd_n.differentiableOn (by simp) z hz).differentiableAt (hs.mem_nhds hz)
    exact (hdiff.hasDerivAt.ofReal_comp).deriv

/-- Real specialization of the Riemann–Liouville fractional derivative identity for
`Real.foxWright` on $(0, \infty)$. -/
theorem riemannLiouvilleDerivOrder_rpow_mul_foxWright {p q : ℕ}
    (a : Fin (p + 1) → ℝ × ℝ) (b : Fin (q + 1) → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (ha0 : a 0 = (1, 1))
    {b₀ : ℝ} (hb0 : (b 0).1 = b₀) (hb₀ : 0 < b₀)
    (hΔ : -1 < foxWrightIndex a b)
    {N : ℕ} {α_ord : ℝ} (hN : α_ord < (N : ℝ)) (c : ℝ) {m : ℕ}
    (hm_vanish : ∀ k < m, ∃ r : ℕ, b₀ + (k : ℝ) * (b 0).2 - α_ord = -(r : ℝ))
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder N α_ord 0
      (fun t : ℝ ↦ t ^ (b₀ - 1) * foxWright a b (c * t ^ (b 0).2)) z =
      c ^ m * z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) *
        foxWright
          (Fin.cons (1, 1)
            (fun i : Fin p ↦ ((a i.succ).1 + (m : ℝ) * (a i.succ).2, (a i.succ).2)))
          (Fin.cons (b₀ + (m : ℝ) * (b 0).2 - α_ord, (b 0).2)
            (fun j : Fin q ↦ ((b j.succ).1 + (m : ℝ) * (b j.succ).2, (b j.succ).2)))
          (c * z ^ (b 0).2) := by
  let aC : Fin (p + 1) → ℂ × ℝ := fun i ↦ (((a i).1 : ℂ), (a i).2)
  let bC : Fin (q + 1) → ℂ × ℝ := fun j ↦ (((b j).1 : ℂ), (b j).2)
  have hΔC : -1 < Complex.foxWrightIndex aC bC := by
    dsimp [aC, bC]
    rwa [Complex.foxWrightIndex_ofReal]
  have ha0C : aC 0 = (1, 1) := by simp [aC, ha0]
  have hb0C : (bC 0).1 = (b₀ : ℂ) := by simp [bC, hb0]
  let fR : ℝ → ℝ := fun t ↦ t ^ (b₀ - 1) * foxWright a b (c * t ^ (b 0).2)
  let fC : ℝ → ℂ := fun t ↦ (t ^ (b₀ - 1)) •
    Complex.foxWright aC bC ((c : ℂ) * ((t ^ (b 0).2 : ℝ) : ℂ))
  have hfc : ∀ t : ℝ, fC t = (fR t : ℂ) := fun t ↦ by
    change (t ^ (b₀ - 1)) • Complex.foxWright aC bC ((c : ℂ) * ((t ^ (b 0).2 : ℝ) : ℂ)) =
      (fR t : ℂ)
    rw [Complex.real_smul]
    dsimp [aC, bC, fR]
    rw [← Complex.ofReal_mul c (t ^ (b 0).2), ← Complex.ofReal_foxWright, ← Complex.ofReal_mul]
  have hint_eq : ∀ y : ℝ,
      MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0 fC y =
        ((MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0 fR y : ℝ) : ℂ) := fun y ↦ by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    have h1 : (fun t : ℝ ↦ (((y - t) ^ ((N : ℝ) - α_ord - 1) /
          Real.Gamma ((N : ℝ) - α_ord)) • fC t)) =
        fun t : ℝ ↦ Complex.ofRealCLM
          (((y - t) ^ ((N : ℝ) - α_ord - 1) / Real.Gamma ((N : ℝ) - α_ord)) • fR t) := by
      ext t
      rw [hfc t, Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul]
    rw [h1]
    have hint_R : IntegrableOn
        (fun t : ℝ ↦ ((y - t) ^ ((N : ℝ) - α_ord - 1) / Real.Gamma ((N : ℝ) - α_ord)) • fR t)
        (Set.Ioo 0 y) := by
      have hint_C := Complex.riemannLiouvilleIntegrable_rpow_smul_foxWright aC bC ha hb hΔC hb₀
        (sub_pos.mpr hN) (c : ℂ) y
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint_C
      have hre := Complex.reCLM.integrable_comp hint_C
      refine hre.congr (Eventually.of_forall fun t ↦ ?_)
      change ((((y - t) ^ ((N : ℝ) - α_ord - 1) / Real.Gamma ((N : ℝ) - α_ord)) • fC t)).re =
        ((y - t) ^ ((N : ℝ) - α_ord - 1) / Real.Gamma ((N : ℝ) - α_ord)) • fR t
      rw [hfc t, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, smul_eq_mul]
    exact Complex.ofRealCLM.integral_comp_comm hint_R
  have hcd_C := Complex.contDiffOn_riemannLiouvilleIntegral_rpow_smul_foxWright aC bC ha hb
    ha0C hb0C hb₀ hΔC hN (c : ℂ)
  have hcd_R : ContDiffOn ℝ ∞
      (MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0 fR) (Set.Ioi 0) := by
    have hre_eq : EqOn (MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0 fR)
        (fun y ↦ Complex.reCLM (MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0 fC y))
        (Set.Ioi 0) := fun y _ ↦ by
      dsimp only
      rw [hint_eq y, Complex.reCLM_apply, Complex.ofReal_re]
    exact (Complex.reCLM.contDiff.comp_contDiffOn hcd_C).congr hre_eq
  have hC := Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright aC bC ha hb ha0C hb0C
    hb₀ hΔC hN (c : ℂ) hm_vanish hz
  have hlhs : MeasureTheory.riemannLiouvilleDerivOrder N α_ord 0 fC z =
      ((MeasureTheory.riemannLiouvilleDerivOrder N α_ord 0 fR z : ℝ) : ℂ) := by
    rw [MeasureTheory.riemannLiouvilleDerivOrder_def, MeasureTheory.riemannLiouvilleDerivOrder_def]
    have hfun : MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0 fC =
        fun y : ℝ ↦ ((MeasureTheory.riemannLiouvilleIntegral ((N : ℝ) - α_ord) 0 fR y : ℝ) : ℂ) :=
      funext hint_eq
    rw [hfun]
    exact iteratedDeriv_ofReal_comp_on isOpen_Ioi hcd_R N hz
  apply Complex.ofReal_injective
  rw [← hlhs, hC]
  let aR : Fin (p + 1) → ℝ × ℝ := Fin.cons (1, 1)
    (fun i : Fin p ↦ ((a i.succ).1 + (m : ℝ) * (a i.succ).2, (a i.succ).2))
  let bR : Fin (q + 1) → ℝ × ℝ := Fin.cons (b₀ + (m : ℝ) * (b 0).2 - α_ord, (b 0).2)
    (fun j : Fin q ↦ ((b j.succ).1 + (m : ℝ) * (b j.succ).2, (b j.succ).2))
  have ha_cast : (Fin.cons ((1 : ℂ), (1 : ℝ))
        (fun i : Fin p ↦ ((aC i.succ).1 + (m : ℂ) * ((aC i.succ).2 : ℂ), (aC i.succ).2))) =
      fun i : Fin (p + 1) ↦ (((aR i).1 : ℂ), (aR i).2) :=
    funext fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp [aC, aR]
  have hb_cast : (Fin.cons (((b₀ + (m : ℝ) * (bC 0).2 - α_ord : ℝ) : ℂ), (bC 0).2)
        (fun j : Fin q ↦ ((bC j.succ).1 + (m : ℂ) * ((bC j.succ).2 : ℂ), (bC j.succ).2))) =
      fun j : Fin (q + 1) ↦ (((bR j).1 : ℂ), (bR j).2) :=
    funext fun j ↦ by refine Fin.cases ?_ ?_ j <;> simp [bC, bR]
  change _ = ((c ^ m * z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) *
    foxWright aR bR (c * z ^ (b 0).2) : ℝ) : ℂ)
  rw [ha_cast, hb_cast, show (bC 0).2 = (b 0).2 from rfl, ← Complex.ofReal_mul c (z ^ (b 0).2),
    ← Complex.ofReal_foxWright]
  push_cast
  rfl

/-- Real ceiling specialization $N = \lfloor \alpha_{\mathrm{ord}} \rfloor_+ + 1$ of
`Real.riemannLiouvilleDerivOrder_rpow_mul_foxWright` for $\alpha_{\mathrm{ord}} \in \mathbb{R}$. -/
theorem riemannLiouvilleDerivOrder_floor_rpow_mul_foxWright {p q : ℕ}
    (a : Fin (p + 1) → ℝ × ℝ) (b : Fin (q + 1) → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (ha0 : a 0 = (1, 1))
    {b₀ : ℝ} (hb0 : (b 0).1 = b₀) (hb₀ : 0 < b₀)
    (hΔ : -1 < foxWrightIndex a b)
    (α_ord : ℝ) (c : ℝ) {m : ℕ}
    (hm_vanish : ∀ k < m, ∃ r : ℕ, b₀ + (k : ℝ) * (b 0).2 - α_ord = -(r : ℝ))
    {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (Nat.floor α_ord + 1) α_ord 0
      (fun t : ℝ ↦ t ^ (b₀ - 1) * foxWright a b (c * t ^ (b 0).2)) z =
      c ^ m * z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) *
        foxWright
          (Fin.cons (1, 1)
            (fun i : Fin p ↦ ((a i.succ).1 + (m : ℝ) * (a i.succ).2, (a i.succ).2)))
          (Fin.cons (b₀ + (m : ℝ) * (b 0).2 - α_ord, (b 0).2)
            (fun j : Fin q ↦ ((b j.succ).1 + (m : ℝ) * (b j.succ).2, (b j.succ).2)))
          (c * z ^ (b 0).2) :=
  riemannLiouvilleDerivOrder_rpow_mul_foxWright a b ha hb ha0 hb0 hb₀ hΔ
    (by have := Nat.lt_floor_add_one α_ord; push_cast; linarith) c hm_vanish hz

/-- Real minimal-shift corollary using `Nat.find` for the least $m \in \mathbb{N}$ such that
$b_0 + m \beta_0 - \alpha_{\mathrm{ord}} - 1 \notin \{-1, -2, \dots\}$. -/
theorem riemannLiouvilleDerivOrder_rpow_mul_foxWright_min {p q : ℕ}
    (a : Fin (p + 1) → ℝ × ℝ) (b : Fin (q + 1) → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (ha0 : a 0 = (1, 1))
    {b₀ : ℝ} (hb0 : (b 0).1 = b₀) (hb₀ : 0 < b₀)
    (hΔ : -1 < foxWrightIndex a b)
    {N : ℕ} {α_ord : ℝ} (hN : α_ord < (N : ℝ)) (c : ℝ) {z : ℝ} (hz : 0 < z) :
    let m : ℕ := @Nat.find
      (fun k : ℕ ↦ ∀ r : ℕ, b₀ + (k : ℝ) * (b 0).2 - α_ord - 1 ≠ -((r + 1 : ℕ) : ℝ))
      (Classical.decPred _)
      (Complex.exists_not_neg_succ_foxWright_shift (b₀ := b₀) (α_ord := α_ord) (hb 0))
    MeasureTheory.riemannLiouvilleDerivOrder N α_ord 0
      (fun t : ℝ ↦ t ^ (b₀ - 1) * foxWright a b (c * t ^ (b 0).2)) z =
      c ^ m * z ^ (b₀ + (m : ℝ) * (b 0).2 - 1 - α_ord) *
        foxWright
          (Fin.cons (1, 1)
            (fun i : Fin p ↦ ((a i.succ).1 + (m : ℝ) * (a i.succ).2, (a i.succ).2)))
          (Fin.cons (b₀ + (m : ℝ) * (b 0).2 - α_ord, (b 0).2)
            (fun j : Fin q ↦ ((b j.succ).1 + (m : ℝ) * (b j.succ).2, (b j.succ).2)))
          (c * z ^ (b 0).2) := by
  dsimp only
  refine riemannLiouvilleDerivOrder_rpow_mul_foxWright a b ha hb ha0 hb0 hb₀ hΔ hN c ?_ hz
  intro k hk
  have hnot := @Nat.find_min
    (fun k : ℕ ↦ ∀ r : ℕ, b₀ + (k : ℝ) * (b 0).2 - α_ord - 1 ≠ -((r + 1 : ℕ) : ℝ))
    (Classical.decPred _)
    (Complex.exists_not_neg_succ_foxWright_shift (b₀ := b₀) (α_ord := α_ord) (hb 0)) k hk
  push Not at hnot
  obtain ⟨r, hr⟩ := hnot
  exact ⟨r, by push_cast at hr; linarith⟩

end Real
