module

public import PaperLib.Analysis.FoxWright.Wright
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Generalized Wright Hypergeometric Function ${}_p\Psi_q$

Develops the generalized Wright hypergeometric function
$${}_p\Psi_q\!\left[z \,\middle|\, \begin{array}{c}(a_i, \alpha_i)_{1,p}\\
  (b_j, \beta_j)_{1,q}\end{array}\right]
  = \sum_{k=0}^{\infty} \frac{\prod_{i=1}^{p} \Gamma(a_i + \alpha_i k)}
    {\prod_{j=1}^{q} \Gamma(b_j + \beta_j k)} \frac{z^k}{k!}$$
on $\mathbb{C}$ and $\mathbb{R}$: origin evaluation, real-to-complex coercion compatibility,
reductions to the two-parameter Wright function $W_{\lambda, \mu}$, the three-parameter Prabhakar
function $E_{\alpha, \beta}^\gamma$, and the two-parameter Mittag-Leffler function
$E_{\alpha, \beta}$, as well as absolute convergence and entire holomorphy on $\mathbb{C}$ (and
$C^\infty$ real analyticity on $\mathbb{R}$) under the Wright--Kilbas--Saigo--Trujillo balance
condition $\sum_{j=1}^{q} \beta_j - \sum_{i=1}^{p} \alpha_i > -1$ for $\alpha_i \ge 0$.

## Main declarations

* `Complex.genWright`, `Real.genWright`, `Complex.genWright_def`, `Real.genWright_def`,
  `Complex.ofReal_genWright`, `Complex.genWright_zero`, `Real.genWright_zero`: complex and real
  generalized Wright functions, coercion bridge, and origin evaluations.
* `Complex.genWright_zero_one_eq_wright`, `Real.genWright_zero_one_eq_wright`,
  `Complex.genWright_one_one_eq_mul_prabhakar`, `Real.genWright_one_one_eq_mul_prabhakar`,
  `Complex.genWright_one_one_one_eq_mittagLeffler`,
  `Real.genWright_one_one_one_eq_mittagLeffler`: reductions to `Wright`, `Prabhakar`, and
  `MittagLeffler`.
* `Complex.summable_norm_genWright_term`, `Complex.hasSum_genWright`,
  `Complex.analyticOnNhd_genWright`, `Complex.differentiable_genWright`,
  `Real.summable_norm_genWright_term`, `Real.hasSum_genWright`, `Real.analyticOnNhd_genWright`,
  `Real.contDiff_genWright`: global absolute convergence, entire holomorphy on $\mathbb{C}$, and
  real analyticity and $C^\infty$-smoothness on $\mathbb{R}$ when
  $\sum_{j=1}^{q} \beta_j - \sum_{i=1}^{p} \alpha_i > -1$ and $\alpha_i \ge 0$.

## References

* Dharmendra Kumar Singh, *On Poisson Distribution*, arXiv:2410.15914 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff ENNReal Nat Real Topology

namespace Complex

/-! ### 1. Complex Definitions, Origin Evaluations, and Classical Reductions -/

/-- Generalized Wright hypergeometric function
$${}_p\Psi_q\!\left[z \,\middle|\, \begin{array}{c}(a_i, \alpha_i)_{1,p}\\
  (b_j, \beta_j)_{1,q}\end{array}\right]
  = \sum_{k=0}^{\infty} \frac{\prod_{i=1}^{p} \Gamma(a_i + \alpha_i k)}
    {\prod_{j=1}^{q} \Gamma(b_j + \beta_j k)} \frac{z^k}{k!}.$$ -/
def genWright (p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
    (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) * (z ^ k / (k.factorial : ℂ))

/-- Definitional unfolding of `Complex.genWright`. -/
lemma genWright_def (p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) :
    genWright p q a α b β z =
      ∑' k : ℕ, ((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
        (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) * (z ^ k / (k.factorial : ℂ)) := rfl

/-- Origin evaluation of `Complex.genWright` at $z = 0$. -/
@[simp, grind =]
theorem genWright_zero (p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) :
    genWright p q a α b β 0 =
      (∏ i : Fin p, Complex.Gamma (a i)) / (∏ j : Fin q, Complex.Gamma (b j)) := by
  rw [genWright_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Reduction of ${}_0\Psi_1$ to the two-parameter Wright function:
${}_0\Psi_1[z \mid -; (\mu, \lambda)] = W_{\lambda, \mu}(z)$. -/
theorem genWright_zero_one_eq_wright (lam : ℝ) (μ z : ℂ) :
    genWright 0 1 ![] ![] ![μ] ![lam] z = wright lam μ z := by
  rw [genWright_def, wright_def]
  congr 1; ext k
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [show μ + (lam : ℂ) * k = (lam : ℂ) * k + μ by ring, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma gamma_add_nat_eq_gamma_mul_ascPochhammer {γ : ℂ}
    (hγ : ∀ k : ℕ, γ + (k : ℂ) ≠ 0) (k : ℕ) :
    Complex.Gamma (γ + k) = Complex.Gamma γ * (ascPochhammer ℂ k).eval γ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one, ih, ascPochhammer_succ_eval]
    · ring
    · exact hγ k

/-- Reduction of ${}_1\Psi_1$ to the Prabhakar function when $\gamma \notin -\mathbb{N}$:
${}_1\Psi_1[z \mid (\gamma, 1); (\beta, \alpha)] = \Gamma(\gamma) E_{\alpha, \beta}^\gamma(z)$. -/
theorem genWright_one_one_eq_mul_prabhakar (α : ℝ) (β : ℂ) {γ : ℂ}
    (hγ : ∀ k : ℕ, γ + (k : ℂ) ≠ 0) (z : ℂ) :
    genWright 1 1 ![γ] ![1] ![β] ![α] z = Complex.Gamma γ * prabhakar (α : ℂ) β γ z := by
  rw [genWright_def, prabhakar_def, ← tsum_mul_left]
  congr 1; ext k
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ofReal_one, one_mul]
  rw [gamma_add_nat_eq_gamma_mul_ascPochhammer hγ k]
  ring_nf

/-- Reduction of ${}_1\Psi_1[z \mid (1, 1); (\beta, \alpha)]$ to the two-parameter Mittag-Leffler
function $E_{\alpha, \beta}(z)$. -/
theorem genWright_one_one_one_eq_mittagLeffler (α : ℝ) (β z : ℂ) :
    genWright 1 1 ![1] ![1] ![β] ![α] z = mittagLeffler (α : ℂ) β z := by
  have h1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k ↦ by
    rw [add_comm]; exact Nat.cast_add_one_ne_zero k
  rw [genWright_one_one_eq_mul_prabhakar α β h1 z, Complex.Gamma_one, one_mul, prabhakar_one_gamma]

end Complex

namespace Real

/-! ### 2. Real Definitions, Origin Evaluations, and Classical Reductions -/

/-- Real generalized Wright hypergeometric function
$${}_p\Psi_q\!\left[x \,\middle|\, \begin{array}{c}(a_i, \alpha_i)_{1,p}\\
  (b_j, \beta_j)_{1,q}\end{array}\right]
  = \sum_{k=0}^{\infty} \frac{\prod_{i=1}^{p} \Gamma(a_i + \alpha_i k)}
    {\prod_{j=1}^{q} \Gamma(b_j + \beta_j k)} \frac{x^k}{k!}.$$ -/
def genWright (p q : ℕ) (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((∏ i : Fin p, Real.Gamma (a i + α i * k)) /
    (∏ j : Fin q, Real.Gamma (b j + β j * k))) * (x ^ k / (k.factorial : ℝ))

/-- Definitional unfolding of `Real.genWright`. -/
lemma genWright_def (p q : ℕ) (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) :
    genWright p q a α b β x =
      ∑' k : ℕ, ((∏ i : Fin p, Real.Gamma (a i + α i * k)) /
        (∏ j : Fin q, Real.Gamma (b j + β j * k))) * (x ^ k / (k.factorial : ℝ)) := rfl

/-- Origin evaluation of `Real.genWright` at $x = 0$. -/
@[simp, grind =]
theorem genWright_zero (p q : ℕ) (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) :
    genWright p q a α b β 0 =
      (∏ i : Fin p, Real.Gamma (a i)) / (∏ j : Fin q, Real.Gamma (b j)) := by
  rw [genWright_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Reduction of real ${}_0\Psi_1$ to `Real.wright`:
${}_0\Psi_1[x \mid -; (\mu, \lambda)] = W_{\lambda, \mu}(x)$. -/
theorem genWright_zero_one_eq_wright (lam μ x : ℝ) :
    genWright 0 1 ![] ![] ![μ] ![lam] x = wright lam μ x := by
  rw [genWright_def, wright_def]
  congr 1; ext k
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [show μ + lam * k = lam * k + μ by ring, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Reduction of real ${}_1\Psi_1$ to `Real.prabhakar` when $\gamma \notin -\mathbb{N}$:
${}_1\Psi_1[x \mid (\gamma, 1); (\beta, \alpha)] = \Gamma(\gamma) E_{\alpha, \beta}^\gamma(x)$. -/
theorem genWright_one_one_eq_mul_prabhakar (α β : ℝ) {γ : ℝ}
    (hγ : ∀ k : ℕ, γ + (k : ℝ) ≠ 0) (x : ℝ) :
    genWright 1 1 ![γ] ![1] ![β] ![α] x = Real.Gamma γ * prabhakar α β γ x := by
  apply Complex.ofReal_injective
  have hterm (k : ℕ) : (((∏ i : Fin 1, Real.Gamma (![γ] i + ![1] i * k)) /
      (∏ j : Fin 1, Real.Gamma (![β] j + ![α] j * k)) * (x ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) =
      ((∏ i : Fin 1, Complex.Gamma ((![γ] i : ℂ) + (![1] i : ℂ) * k)) /
      (∏ j : Fin 1, Complex.Gamma ((![β] j : ℂ) + (![α] j : ℂ) * k))) *
      ((x : ℂ) ^ k / (k.factorial : ℂ)) := by
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, one_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast; rfl
  rw [genWright_def, Complex.ofReal_tsum]
  have hlhs : (∑' k : ℕ, (((∏ i : Fin 1, Real.Gamma (![γ] i + ![1] i * k)) /
      (∏ j : Fin 1, Real.Gamma (![β] j + ![α] j * k)) * (x ^ k / (k.factorial : ℝ)) : ℝ) : ℂ)) =
      Complex.genWright 1 1 ![(γ : ℂ)] ![1] ![(β : ℂ)] ![α] (x : ℂ) := by
    rw [Complex.genWright_def]
    congr 1; ext k
    simpa using hterm k
  have hγC : ∀ k : ℕ, (γ : ℂ) + (k : ℂ) ≠ 0 := fun k hk ↦
    hγ k (Complex.ofReal_injective (by simpa using hk))
  rw [hlhs, Complex.genWright_one_one_eq_mul_prabhakar α (β : ℂ) hγC (x : ℂ)]
  simp [Complex.Gamma_ofReal]

/-- Reduction of real ${}_1\Psi_1[x \mid (1, 1); (\beta, \alpha)]$ to `Real.mittagLeffler`:
${}_1\Psi_1[x \mid (1, 1); (\beta, \alpha)] = E_{\alpha, \beta}(x)$. -/
theorem genWright_one_one_one_eq_mittagLeffler (α β x : ℝ) :
    genWright 1 1 ![1] ![1] ![β] ![α] x = mittagLeffler α β x := by
  have h1 : ∀ k : ℕ, (1 : ℝ) + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  rw [genWright_one_one_eq_mul_prabhakar α β h1 x, Real.Gamma_one, one_mul, prabhakar_one_gamma]

end Real

namespace Complex

/-! ### 3. Coercion Bridge, Stirling Growth Bounds, and Entire Convergence -/

private lemma ofReal_genWright_term (p q : ℕ) (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) (k : ℕ) :
    ((((∏ i : Fin p, Real.Gamma (a i + α i * k)) /
      (∏ j : Fin q, Real.Gamma (b j + β j * k))) * (x ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) =
      ((∏ i : Fin p, Complex.Gamma ((a i : ℂ) + (α i : ℂ) * k)) /
      (∏ j : Fin q, Complex.Gamma ((b j : ℂ) + (β j : ℂ) * k))) *
      ((x : ℂ) ^ k / (k.factorial : ℂ)) := by
  rw [ofReal_mul, ofReal_div, ofReal_div, ofReal_pow, ofReal_natCast, ofReal_prod, ofReal_prod]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Gamma_ofReal]; push_cast; rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Gamma_ofReal]; push_cast; rfl

/-- Real coercion identity for `genWright`:
`(Real.genWright p q a α b β x : ℂ) = Complex.genWright p q (fun i ↦ a i) α (fun j ↦ b j) β x`. -/
@[simp, norm_cast]
theorem ofReal_genWright (p q : ℕ) (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) :
    ((Real.genWright p q a α b β x : ℝ) : ℂ) =
      genWright p q (fun i ↦ (a i : ℂ)) α (fun j ↦ (b j : ℂ)) β (x : ℂ) := by
  rw [Real.genWright_def, genWright_def, Complex.ofReal_tsum]
  exact congrArg tsum (funext (ofReal_genWright_term p q a α b β x))

private lemma inv_Gamma_eq_sin_div_pi_mul_Gamma_one_sub {w : ℂ} (hw : 0 < (1 - w).re) :
    (Complex.Gamma w)⁻¹ = Complex.sin (Real.pi * w) / Real.pi * Complex.Gamma (1 - w) := by
  by_cases hGw : Complex.Gamma w = 0
  · obtain ⟨m, rfl⟩ := (Complex.Gamma_eq_zero_iff w).mp hGw
    have hsin : Complex.sin ((Real.pi : ℂ) * -(m : ℂ)) = 0 := by
      rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
    rw [hGw, inv_zero, hsin, zero_div, zero_mul]
  · have hG1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
    have hrefl := Complex.Gamma_mul_Gamma_one_sub w
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero] at hrefl
      exact mul_ne_zero hGw hG1 hrefl
    rw [eq_div_iff hsin] at hrefl
    field_simp [hGw, hpi]
    linear_combination -hrefl

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [le_abs_self])
  have h2 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [neg_le_abs])
  linarith [norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I))]

/-- Upper Stirling growth bound for `‖Complex.Gamma (c + lam * k)‖` when `0 ≤ lam`. -/
private lemma exists_upper_stirling_const (c : ℂ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      ‖Complex.Gamma (c + (lam : ℂ) * k)‖ ≤
        Real.exp (lam * (k : ℝ) * Real.log (k : ℝ) + C * (k : ℝ)) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · refine ⟨|Real.log (‖Complex.Gamma c‖ + 1)| + 1, by positivity, fun k hk ↦ ?_⟩
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : ‖Complex.Gamma c‖ ≤ ‖Complex.Gamma c‖ + 1 := by linarith
    have h2 : ‖Complex.Gamma c‖ + 1 = Real.exp (Real.log (‖Complex.Gamma c‖ + 1)) :=
      (Real.exp_log (by positivity)).symm
    have h3 : Real.log (‖Complex.Gamma c‖ + 1) ≤
        (|Real.log (‖Complex.Gamma c‖ + 1)| + 1) * (k : ℝ) := by
      nlinarith [le_abs_self (Real.log (‖Complex.Gamma c‖ + 1)),
        abs_nonneg (Real.log (‖Complex.Gamma c‖ + 1))]
    simp only [ofReal_zero, zero_mul, add_zero, zero_add]
    calc ‖Complex.Gamma c‖ ≤ ‖Complex.Gamma c‖ + 1 := h1
      _ = Real.exp (Real.log (‖Complex.Gamma c‖ + 1)) := h2
      _ ≤ Real.exp ((|Real.log (‖Complex.Gamma c‖ + 1)| + 1) * (k : ℝ)) :=
          Real.exp_le_exp.mpr h3
  · let s : ℕ → ℂ := fun k ↦ c + (lam : ℂ) * k
    have hs_re : Tendsto (fun k : ℕ ↦ (s k).re) atTop atTop := by
      rw [show (fun k : ℕ ↦ (s k).re) = fun k : ℕ ↦ lam * (k : ℝ) + c.re from
        funext fun k ↦ by simp [s]; ring]
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop' hpos).atTop_add tendsto_const_nhds
    have hs_norm : Tendsto (fun k : ℕ ↦ ‖s k‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Complex.re_le_norm (s k)) hs_re
    have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ (s k).re ∧ 1 ≤ ‖s k‖ ∧
        ‖s k‖ ≤ (lam + ‖c‖ + 1) * (k : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hs_re.eventually_ge_atTop 1,
        hs_norm.eventually_ge_atTop 1] with k hk1 hre hnorm1
      refine ⟨hre, hnorm1, ?_⟩
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      calc ‖s k‖ ≤ ‖c‖ + ‖(lam : ℂ) * (k : ℂ)‖ := norm_add_le _ _
        _ = ‖c‖ + lam * (k : ℝ) := by simp [abs_of_pos hpos]
        _ ≤ (lam + ‖c‖ + 1) * (k : ℝ) := by nlinarith [norm_nonneg c]
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let C₀ : ℝ := lam * |Real.log (lam + ‖c‖ + 1)| +
      2 * ((|c.re| + 1) * Real.log (lam + ‖c‖ + 1)) +
      2 * (|c.re| + 1) + Real.log (2 * π) / 2 + π * |c.im| + 3
    have hlog_pos : 0 < Real.log (lam + ‖c‖ + 1) :=
      Real.log_pos (by linarith [norm_nonneg c])
    have hC₀_nonneg : 0 ≤ C₀ := by
      have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
        div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
      dsimp only [C₀]; positivity
    have h_large : ∀ k : ℕ, max 1 N ≤ k →
        ‖Complex.Gamma (s k)‖ ≤ Real.exp (lam * (k : ℝ) * Real.log (k : ℝ) + C₀ * (k : ℝ)) := by
      intro k hk
      obtain ⟨hre1, hnorm1, hsn_le⟩ := hN k (le_trans (le_max_right 1 N) hk)
      have hre : 0 < (s k).re := by linarith
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left 1 N) hk
      have hs_ne : s k ≠ 0 := fun h ↦ by simp [h] at hre
      have hst : |Real.log ‖Complex.Gamma (s k)‖ -
          (((s k).re - 1 / 2) * Real.log ‖s k‖ - (s k).im * (s k).arg - (s k).re +
            Real.log (2 * π) / 2)| ≤ 2 := by
        rw [← TauCeti.stirlingRemainder_re (Complex.mem_slitPlane_iff.mpr (Or.inl hre))]
        refine ((Complex.abs_re_le_norm _).trans
          (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hre.le hs_ne).le).trans ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hlog_sn : Real.log ‖s k‖ ≤ Real.log (k : ℝ) + Real.log (lam + ‖c‖ + 1) := by
        have hpos_rhs : 0 < (lam + ‖c‖ + 1) * (k : ℝ) := by positivity
        calc Real.log ‖s k‖ ≤ Real.log ((lam + ‖c‖ + 1) * (k : ℝ)) :=
              Real.log_le_log (by linarith) hsn_le
          _ = Real.log (lam + ‖c‖ + 1) + Real.log (k : ℝ) :=
              Real.log_mul (by positivity) (by positivity)
          _ = Real.log (k : ℝ) + Real.log (lam + ‖c‖ + 1) := add_comm _ _
      have hsre_eq : (s k).re = c.re + lam * (k : ℝ) := by simp [s]
      have hsim_eq : (s k).im = c.im := by simp [s]
      have hterm1 : ((s k).re - 1 / 2) * Real.log ‖s k‖ ≤
          lam * (k : ℝ) * Real.log (k : ℝ) +
          (lam * |Real.log (lam + ‖c‖ + 1)| +
            2 * ((|c.re| + 1) * Real.log (lam + ‖c‖ + 1)) + 2 * (|c.re| + 1)) * (k : ℝ) := by
        have hre_le : (s k).re - 1 / 2 ≤ lam * (k : ℝ) + (|c.re| + 1) := by
          linarith [le_abs_self c.re]
        have hre_nonneg : 0 ≤ (s k).re - 1 / 2 := by linarith
        have hlog_k_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        calc ((s k).re - 1 / 2) * Real.log ‖s k‖
            ≤ (lam * (k : ℝ) + (|c.re| + 1)) * (Real.log (k : ℝ) + Real.log (lam + ‖c‖ + 1)) :=
              mul_le_mul hre_le hlog_sn (Real.log_nonneg hnorm1) (by positivity)
          _ = lam * (k : ℝ) * Real.log (k : ℝ) +
              lam * Real.log (lam + ‖c‖ + 1) * (k : ℝ) +
              (|c.re| + 1) * Real.log (k : ℝ) +
              (|c.re| + 1) * Real.log (lam + ‖c‖ + 1) := by ring
          _ ≤ lam * (k : ℝ) * Real.log (k : ℝ) +
              (lam * |Real.log (lam + ‖c‖ + 1)| +
                2 * ((|c.re| + 1) * Real.log (lam + ‖c‖ + 1)) + 2 * (|c.re| + 1)) * (k : ℝ) := by
            have ha : lam * Real.log (lam + ‖c‖ + 1) * (k : ℝ) ≤
                lam * |Real.log (lam + ‖c‖ + 1)| * (k : ℝ) := by
              gcongr; exact le_abs_self _
            have hb : (|c.re| + 1) * Real.log (k : ℝ) ≤ (|c.re| + 1) * (k : ℝ) := by gcongr
            have hc : (|c.re| + 1) * Real.log (lam + ‖c‖ + 1) ≤
                (|c.re| + 1) * Real.log (lam + ‖c‖ + 1) * (k : ℝ) := by
              calc (|c.re| + 1) * Real.log (lam + ‖c‖ + 1)
                  = (|c.re| + 1) * Real.log (lam + ‖c‖ + 1) * 1 := (mul_one _).symm
                _ ≤ (|c.re| + 1) * Real.log (lam + ‖c‖ + 1) * (k : ℝ) :=
                  mul_le_mul_of_nonneg_left hk1 (by positivity)
            nlinarith [abs_nonneg c.re, hlog_pos]
      have harg_le : |(s k).arg| ≤ π := Complex.abs_arg_le_pi _
      have him_arg : -(s k).im * (s k).arg ≤ π * |c.im| * (k : ℝ) := by
        have h1 : -(s k).im * (s k).arg ≤ |(s k).im * (s k).arg| := by
          rw [neg_mul]; exact neg_le_abs _
        have h2 : |(s k).im * (s k).arg| ≤ |c.im| * π := by
          rw [abs_mul, hsim_eq]; exact mul_le_mul_of_nonneg_left harg_le (abs_nonneg _)
        have h3 : |c.im| * π ≤ π * |c.im| * (k : ℝ) := by
          calc |c.im| * π = π * |c.im| * 1 := by ring
            _ ≤ π * |c.im| * (k : ℝ) := mul_le_mul_of_nonneg_left hk1 (by positivity)
        linarith
      have hneg_re : -(s k).re ≤ |c.re| * (k : ℝ) := by
        have : -(s k).re ≤ |c.re| := by
          linarith [neg_le_abs c.re, show 0 ≤ lam * (k : ℝ) by positivity]
        nlinarith [abs_nonneg c.re]
      have hlog2pi_k : Real.log (2 * π) / 2 ≤ (Real.log (2 * π) / 2) * (k : ℝ) := by
        have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
          div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
        nlinarith
      have hup := (abs_le.mp hst).2
      have hG_pos : 0 < ‖Complex.Gamma (s k)‖ :=
        norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre)
      have hlog_bound : Real.log ‖Complex.Gamma (s k)‖ ≤
          lam * (k : ℝ) * Real.log (k : ℝ) + C₀ * (k : ℝ) := by
        dsimp only [C₀]; linarith
      rw [← Real.exp_log hG_pos]
      exact Real.exp_le_exp.mpr hlog_bound
    let M : ℕ := max 1 N
    have h0M : 0 ∈ Finset.range M :=
      Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
    let C_fin : ℝ := (Finset.range M).sup' ⟨0, h0M⟩
      fun k ↦ |Real.log (‖Complex.Gamma (s k)‖ + 1)|
    have hC_fin : 0 ≤ C_fin :=
      (abs_nonneg _).trans
        (Finset.le_sup' (f := fun k ↦ |Real.log (‖Complex.Gamma (s k)‖ + 1)|) h0M)
    refine ⟨C₀ + C_fin, by positivity, fun k hk ↦ ?_⟩
    by_cases hkm : M ≤ k
    · refine (h_large k hkm).trans (Real.exp_le_exp.mpr ?_)
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    · have hk_lt : k < M := not_le.mp hkm
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : ‖Complex.Gamma (s k)‖ ≤ ‖Complex.Gamma (s k)‖ + 1 := by linarith
      have h2 : ‖Complex.Gamma (s k)‖ + 1 = Real.exp (Real.log (‖Complex.Gamma (s k)‖ + 1)) :=
        (Real.exp_log (by positivity)).symm
      have hle_sup : |Real.log (‖Complex.Gamma (s k)‖ + 1)| ≤ C_fin :=
        Finset.le_sup' (f := fun j ↦ |Real.log (‖Complex.Gamma (s j)‖ + 1)|)
          (Finset.mem_range.mpr hk_lt)
      have hlog_k_nonneg : 0 ≤ lam * (k : ℝ) * Real.log (k : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg hk1)
      have h3 : Real.log (‖Complex.Gamma (s k)‖ + 1) ≤
          lam * (k : ℝ) * Real.log (k : ℝ) + (C₀ + C_fin) * (k : ℝ) := by
        nlinarith [le_abs_self (Real.log (‖Complex.Gamma (s k)‖ + 1))]
      calc ‖Complex.Gamma (s k)‖ ≤ ‖Complex.Gamma (s k)‖ + 1 := h1
        _ = Real.exp (Real.log (‖Complex.Gamma (s k)‖ + 1)) := h2
        _ ≤ Real.exp (lam * (k : ℝ) * Real.log (k : ℝ) + (C₀ + C_fin) * (k : ℝ)) :=
            Real.exp_le_exp.mpr h3

/-- Lower Stirling / reflection bound for `‖Complex.Gamma (b + β * k)‖⁻¹` for arbitrary `β : ℝ`:
for sufficiently large `k`, `‖Complex.Gamma (b + β * k)‖⁻¹ ≤ exp (-β * k * log k + C * k)`. -/
private lemma exists_inv_stirling_bound (b : ℂ) (β : ℝ) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 ≤ C ∧ ∀ k : ℕ, N ≤ k →
      ‖Complex.Gamma (b + (β : ℂ) * k)‖⁻¹ ≤
        Real.exp (-β * (k : ℝ) * Real.log (k : ℝ) + C * (k : ℝ)) := by
  rcases lt_trichotomy 0 β with hpos | rfl | hneg
  · let s : ℕ → ℂ := fun k ↦ b + (β : ℂ) * k
    have hs_re : Tendsto (fun k : ℕ ↦ (s k).re) atTop atTop := by
      rw [show (fun k : ℕ ↦ (s k).re) = fun k : ℕ ↦ β * (k : ℝ) + b.re from
        funext fun k ↦ by simp [s]; ring]
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop' hpos).atTop_add tendsto_const_nhds
    have hs_norm : Tendsto (fun k : ℕ ↦ ‖s k‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Complex.re_le_norm (s k)) hs_re
    have hlin_beta : Tendsto (fun k : ℕ ↦ β * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop' hpos
    have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ (s k).re ∧ 1 ≤ ‖s k‖ ∧
        (β / 2) * (k : ℝ) ≤ ‖s k‖ ∧ 2 * (|b.re| + 1) ≤ β * (k : ℝ) := by
      filter_upwards [hs_re.eventually_ge_atTop 1, hs_norm.eventually_ge_atTop 1,
        hlin_beta.eventually_ge_atTop (2 * (|b.re| + 1))] with k hre1 hnorm1 hbk
      have hre_eq : (s k).re = β * (k : ℝ) + b.re := by simp [s]; ring
      have hre_ge : (β / 2) * (k : ℝ) ≤ (s k).re := by
        linarith [neg_le_abs b.re, hre_eq, hbk]
      exact ⟨hre1, hnorm1, hre_ge.trans (Complex.re_le_norm (s k)), hbk⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let N : ℕ := max 1 N₀
    let C : ℝ := β * |Real.log (β / 2)| +
      2 * ((|b.re| + 1) * |Real.log (β / 2)|) +
      3 * (|b.re| + 1) + β + π * |b.im| + 3
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    refine ⟨N, C, le_max_left 1 N₀, hC, fun k hk ↦ ?_⟩
    obtain ⟨hre1, hnorm1, hnorm_ge, hbk⟩ := hN₀ k (le_trans (le_max_right 1 N₀) hk)
    have hre : 0 < (s k).re := by linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left 1 N₀) hk
    have hs_ne : s k ≠ 0 := fun h ↦ by simp [h] at hre
    have hst : |Real.log ‖Complex.Gamma (s k)‖ -
        (((s k).re - 1 / 2) * Real.log ‖s k‖ - (s k).im * (s k).arg - (s k).re +
          Real.log (2 * π) / 2)| ≤ 2 := by
      rw [← TauCeti.stirlingRemainder_re (Complex.mem_slitPlane_iff.mpr (Or.inl hre))]
      refine ((Complex.abs_re_le_norm _).trans
        (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hre.le hs_ne).le).trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hlog_sn : Real.log (k : ℝ) - |Real.log (β / 2)| ≤ Real.log ‖s k‖ := by
      have h1 : Real.log ((β / 2) * (k : ℝ)) ≤ Real.log ‖s k‖ :=
        Real.log_le_log (by positivity) hnorm_ge
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      linarith [neg_le_abs (Real.log (β / 2))]
    have hsre_eq : (s k).re = β * (k : ℝ) + b.re := by simp [s]; ring
    have hsim_eq : (s k).im = b.im := by simp [s]
    have hre_ge_lb : β * (k : ℝ) - (|b.re| + 1) ≤ (s k).re - 1 / 2 := by
      linarith [neg_le_abs b.re]
    have hre_nonneg : 0 ≤ (s k).re - 1 / 2 := by linarith
    have hlog_k_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hterm1 : β * (k : ℝ) * Real.log (k : ℝ) -
        (β * |Real.log (β / 2)| + 2 * ((|b.re| + 1) * |Real.log (β / 2)|) +
          2 * (|b.re| + 1)) * (k : ℝ) ≤
        ((s k).re - 1 / 2) * Real.log ‖s k‖ := by
      have hmul : (β * (k : ℝ) - (|b.re| + 1)) * (Real.log (k : ℝ) - |Real.log (β / 2)|) ≤
          ((s k).re - 1 / 2) * Real.log ‖s k‖ := by
        rcases le_or_gt 0 (Real.log (k : ℝ) - |Real.log (β / 2)|) with hpos_l | hneg_l
        · exact mul_le_mul hre_ge_lb hlog_sn hpos_l hre_nonneg
        · calc (β * (k : ℝ) - (|b.re| + 1)) * (Real.log (k : ℝ) - |Real.log (β / 2)|)
              ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [abs_nonneg b.re]) hneg_l.le
            _ ≤ ((s k).re - 1 / 2) * Real.log ‖s k‖ :=
              mul_nonneg hre_nonneg (Real.log_nonneg hnorm1)
      have hexp : (β * (k : ℝ) - (|b.re| + 1)) * (Real.log (k : ℝ) - |Real.log (β / 2)|) =
          β * (k : ℝ) * Real.log (k : ℝ) - β * |Real.log (β / 2)| * (k : ℝ) -
          (|b.re| + 1) * Real.log (k : ℝ) + (|b.re| + 1) * |Real.log (β / 2)| := by ring
      have ha : (|b.re| + 1) * Real.log (k : ℝ) ≤ (|b.re| + 1) * (k : ℝ) := by gcongr
      have hb : 0 ≤ (|b.re| + 1) * |Real.log (β / 2)| := by positivity
      have hc : 0 ≤ (|b.re| + 1) * |Real.log (β / 2)| * (k : ℝ) := by positivity
      have hd : 0 ≤ (|b.re| + 1) * (k : ℝ) := by positivity
      linarith
    have harg_le : |(s k).arg| ≤ π := Complex.abs_arg_le_pi _
    have him_arg : -(s k).im * (s k).arg ≥ -(π * |b.im| * (k : ℝ)) := by
      have h1 : -|(s k).im * (s k).arg| ≤ -(s k).im * (s k).arg := by
        rw [neg_mul]; exact neg_le_neg (le_abs_self _)
      have h2 : |(s k).im * (s k).arg| ≤ |b.im| * π := by
        rw [abs_mul, hsim_eq]; exact mul_le_mul_of_nonneg_left harg_le (abs_nonneg _)
      have h3 : |b.im| * π ≤ π * |b.im| * (k : ℝ) := by
        calc |b.im| * π = π * |b.im| * 1 := by ring
          _ ≤ π * |b.im| * (k : ℝ) := mul_le_mul_of_nonneg_left hk1 (by positivity)
      linarith
    have hpos_re : -(s k).re ≥ -((β + |b.re|) * (k : ℝ)) := by
      have : (s k).re ≤ β * (k : ℝ) + |b.re| := by linarith [le_abs_self b.re]
      nlinarith [abs_nonneg b.re]
    have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
      div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
    have hlow := (abs_le.mp hst).1
    have hG_pos : 0 < ‖Complex.Gamma (s k)‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre)
    have hlog_ge : β * (k : ℝ) * Real.log (k : ℝ) - C * (k : ℝ) ≤
        Real.log ‖Complex.Gamma (s k)‖ := by
      have h1 : (β + |b.re|) * (k : ℝ) ≤ (β + (|b.re| + 1)) * (k : ℝ) := by nlinarith
      have h3k : (2 : ℝ) ≤ 3 * (k : ℝ) := by linarith
      have hexpC : C * (k : ℝ) =
          (β * |Real.log (β / 2)| + 2 * ((|b.re| + 1) * |Real.log (β / 2)|) +
            2 * (|b.re| + 1)) * (k : ℝ) +
          (β + (|b.re| + 1)) * (k : ℝ) + π * |b.im| * (k : ℝ) + 3 * (k : ℝ) := by
        dsimp only [C]; ring
      linarith
    change ‖Complex.Gamma (s k)‖⁻¹ ≤ Real.exp (-β * (k : ℝ) * Real.log (k : ℝ) + C * (k : ℝ))
    rw [← Real.exp_log hG_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · refine ⟨1, |Real.log (‖Complex.Gamma b‖⁻¹ + 1)| + 1, le_rfl, by positivity, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : ‖Complex.Gamma b‖⁻¹ ≤ ‖Complex.Gamma b‖⁻¹ + 1 := by linarith
    have h2 : ‖Complex.Gamma b‖⁻¹ + 1 = Real.exp (Real.log (‖Complex.Gamma b‖⁻¹ + 1)) :=
      (Real.exp_log (by positivity)).symm
    have h3 : Real.log (‖Complex.Gamma b‖⁻¹ + 1) ≤
        (|Real.log (‖Complex.Gamma b‖⁻¹ + 1)| + 1) * (k : ℝ) := by
      nlinarith [le_abs_self (Real.log (‖Complex.Gamma b‖⁻¹ + 1)),
        abs_nonneg (Real.log (‖Complex.Gamma b‖⁻¹ + 1))]
    simp only [ofReal_zero, zero_mul, add_zero, neg_zero, zero_add]
    calc ‖Complex.Gamma b‖⁻¹ ≤ ‖Complex.Gamma b‖⁻¹ + 1 := h1
      _ = Real.exp (Real.log (‖Complex.Gamma b‖⁻¹ + 1)) := h2
      _ ≤ Real.exp ((|Real.log (‖Complex.Gamma b‖⁻¹ + 1)| + 1) * (k : ℝ)) :=
          Real.exp_le_exp.mpr h3
  · let α : ℝ := -β
    have hα : 0 < α := neg_pos.mpr hneg
    obtain ⟨C₂, hC₂, hup⟩ := exists_upper_stirling_const (1 - b) hα.le
    let C₁ : ℝ := |Real.log (Real.exp (π * |b.im|) / π + 1)| + 1
    have hC₁ : 0 ≤ C₁ := by positivity
    have hre_pos : ∀ᶠ k : ℕ in atTop, 0 < α * (k : ℝ) + (1 - b.re) :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop' hα).atTop_add
        tendsto_const_nhds).eventually_gt_atTop 0
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hre_pos
    refine ⟨max 1 N₀, C₁ + C₂, le_max_left 1 N₀, by positivity, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left 1 N₀) hk
    have hm_pos : 0 < α * (k : ℝ) + (1 - b.re) := hN₀ k (le_trans (le_max_right 1 N₀) hk)
    let w : ℂ := b + (β : ℂ) * k
    have hw_one_sub : 1 - w = (1 - b) + (α : ℂ) * k := by dsimp [w, α]; push_cast; ring
    have hw_re : (1 - w).re = α * (k : ℝ) + (1 - b.re) := by rw [hw_one_sub]; simp; ring
    have hrefl := inv_Gamma_eq_sin_div_pi_mul_Gamma_one_sub (hw_re ▸ hm_pos)
    have hsin_im : ((Real.pi : ℂ) * w).im = Real.pi * b.im := by dsimp [w]; simp
    have hsin_bound : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ≤ Real.exp (π * |b.im|) := by
      simpa [hsin_im] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) * w)
    have hsin_le : ‖Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)‖ ≤
        Real.exp (π * |b.im|) / π := by
      rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
      exact div_le_div_of_nonneg_right hsin_bound Real.pi_pos.le
    have hsin_exp : Real.exp (π * |b.im|) / π ≤ Real.exp (C₁ * (k : ℝ)) := by
      have h1 : Real.exp (π * |b.im|) / π ≤ Real.exp (π * |b.im|) / π + 1 := by linarith
      have h2 : Real.exp (π * |b.im|) / π + 1 =
          Real.exp (Real.log (Real.exp (π * |b.im|) / π + 1)) :=
        (Real.exp_log (by positivity)).symm
      have h3 : Real.log (Real.exp (π * |b.im|) / π + 1) ≤ C₁ * (k : ℝ) := by
        dsimp only [C₁]
        nlinarith [le_abs_self (Real.log (Real.exp (π * |b.im|) / π + 1)),
          abs_nonneg (Real.log (Real.exp (π * |b.im|) / π + 1))]
      exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)
    have hG_bound := hup k (le_trans (le_max_left 1 N₀) hk)
    rw [← hw_one_sub] at hG_bound
    change ‖Complex.Gamma w‖⁻¹ ≤ Real.exp (-β * (k : ℝ) * Real.log (k : ℝ) + (C₁ + C₂) * (k : ℝ))
    rw [← norm_inv, hrefl, norm_mul]
    calc ‖Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)‖ * ‖Complex.Gamma (1 - w)‖
        ≤ Real.exp (C₁ * (k : ℝ)) * Real.exp (α * (k : ℝ) * Real.log (k : ℝ) + C₂ * (k : ℝ)) :=
          mul_le_mul (hsin_le.trans hsin_exp) hG_bound (norm_nonneg _) (by positivity)
      _ = Real.exp (-β * (k : ℝ) * Real.log (k : ℝ) + (C₁ + C₂) * (k : ℝ)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [α]; ring

private lemma real_finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Under the balance condition $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with
$\alpha_i \ge 0$, the general term of `Complex.genWright` is norm-summable for all
$a \in \mathbb{C}^p$, $b \in \mathbb{C}^q$, and $z \in \mathbb{C}$. -/
theorem summable_norm_genWright_term {p q : ℕ} (a : Fin p → ℂ) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hbal : -1 < (∑ j : Fin q, β j) - (∑ i : Fin p, α i)) (z : ℂ) :
    Summable fun k : ℕ ↦
      ‖((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
        (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) * (z ^ k / (k.factorial : ℂ))‖ := by
  choose C_num hC_num_nonneg hC_num using fun i : Fin p ↦ exists_upper_stirling_const (a i) (hα i)
  choose N_den C_den hN_den_ge hC_den_nonneg hC_den using fun j : Fin q ↦
    exists_inv_stirling_bound (b j) (β j)
  obtain ⟨N_fac, C_fac, hN_fac_ge, hC_fac_nonneg, hC_fac⟩ := exists_inv_stirling_bound 1 1
  let δ : ℝ := (∑ j : Fin q, β j) - (∑ i : Fin p, α i) + 1
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let C_tot : ℝ := (∑ i : Fin p, C_num i) + (∑ j : Fin q, C_den j) + C_fac + Real.log (‖z‖ + 1)
  have hlog_tendsto : Tendsto (fun k : ℕ ↦ δ * Real.log (k : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlog_tendsto.eventually_ge_atTop (C_tot + Real.log 2))
  let N : ℕ := max (max 1 (max N_fac K)) (Finset.univ.sup N_den)
  have hev : ∀ k : ℕ, N ≤ k →
      ‖((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
        (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) * (z ^ k / (k.factorial : ℂ))‖ ≤
        (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (le_trans (le_max_left 1 _) (le_max_left _ _)) hk
    have hk_fac : N_fac ≤ k :=
      le_trans (le_trans (le_trans (le_max_left N_fac K) (le_max_right 1 _)) (le_max_left _ _)) hk
    have hk_K : K ≤ k :=
      le_trans (le_trans (le_trans (le_max_right N_fac K) (le_max_right 1 _)) (le_max_left _ _)) hk
    have hk_den : ∀ j : Fin q, N_den j ≤ k := fun j ↦
      le_trans (Finset.le_sup (Finset.mem_univ j)) (le_trans (le_max_right _ _) hk)
    rw [norm_mul, norm_div, norm_div, norm_prod, norm_prod, norm_pow, Complex.norm_natCast,
      div_eq_mul_inv, div_eq_mul_inv]
    have hprod_num : (∏ i : Fin p, ‖Complex.Gamma (a i + (α i : ℂ) * k)‖) ≤
        Real.exp ((∑ i : Fin p, α i) * (k : ℝ) * Real.log (k : ℝ) +
          (∑ i : Fin p, C_num i) * (k : ℝ)) := by
      calc (∏ i : Fin p, ‖Complex.Gamma (a i + (α i : ℂ) * k)‖)
          ≤ ∏ i : Fin p, Real.exp (α i * (k : ℝ) * Real.log (k : ℝ) + C_num i * (k : ℝ)) :=
            real_finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ norm_nonneg _)
              fun i _ ↦ hC_num i k hk1
        _ = Real.exp (∑ i : Fin p, (α i * (k : ℝ) * Real.log (k : ℝ) + C_num i * (k : ℝ))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp ((∑ i : Fin p, α i) * (k : ℝ) * Real.log (k : ℝ) +
              (∑ i : Fin p, C_num i) * (k : ℝ)) := by
            congr 1; simp [Finset.sum_add_distrib, Finset.sum_mul]
    have hprod_den : (∏ j : Fin q, ‖Complex.Gamma (b j + (β j : ℂ) * k)‖)⁻¹ ≤
        Real.exp (-(∑ j : Fin q, β j) * (k : ℝ) * Real.log (k : ℝ) +
          (∑ j : Fin q, C_den j) * (k : ℝ)) := by
      rw [← Finset.prod_inv_distrib]
      calc (∏ j : Fin q, ‖Complex.Gamma (b j + (β j : ℂ) * k)‖⁻¹)
          ≤ ∏ j : Fin q, Real.exp (-β j * (k : ℝ) * Real.log (k : ℝ) + C_den j * (k : ℝ)) :=
            real_finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
              fun j _ ↦ hC_den j k (hk_den j)
        _ = Real.exp (∑ j : Fin q, (-β j * (k : ℝ) * Real.log (k : ℝ) + C_den j * (k : ℝ))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-(∑ j : Fin q, β j) * (k : ℝ) * Real.log (k : ℝ) +
              (∑ j : Fin q, C_den j) * (k : ℝ)) := by
            congr 1; simp [Finset.sum_add_distrib, Finset.sum_mul]
    have hfac_bound : (k.factorial : ℝ)⁻¹ ≤
        Real.exp (-1 * (k : ℝ) * Real.log (k : ℝ) + C_fac * (k : ℝ)) := by
      have h := hC_fac k hk_fac
      have hG : Complex.Gamma (1 + ((1 : ℝ) : ℂ) * (k : ℂ)) = (k.factorial : ℂ) := by
        rw [ofReal_one, one_mul, add_comm, Complex.Gamma_nat_eq_factorial]
      rwa [hG, Complex.norm_natCast] at h
    have hz_bound : ‖z‖ ^ k ≤ Real.exp (Real.log (‖z‖ + 1) * (k : ℝ)) := by
      calc ‖z‖ ^ k ≤ (‖z‖ + 1) ^ k := pow_le_pow_left₀ (norm_nonneg z) (by linarith) k
        _ = Real.exp (Real.log (‖z‖ + 1) * (k : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    have h4 : ((∏ i : Fin p, ‖Complex.Gamma (a i + (α i : ℂ) * k)‖) *
        (∏ j : Fin q, ‖Complex.Gamma (b j + (β j : ℂ) * k)‖)⁻¹) *
        (‖z‖ ^ k * (k.factorial : ℝ)⁻¹) ≤
        Real.exp (((∑ i : Fin p, α i) - (∑ j : Fin q, β j) - 1) * (k : ℝ) * Real.log (k : ℝ) +
          C_tot * (k : ℝ)) := by
      calc ((∏ i : Fin p, ‖Complex.Gamma (a i + (α i : ℂ) * k)‖) *
              (∏ j : Fin q, ‖Complex.Gamma (b j + (β j : ℂ) * k)‖)⁻¹) *
              (‖z‖ ^ k * (k.factorial : ℝ)⁻¹)
          ≤ (Real.exp ((∑ i : Fin p, α i) * (k : ℝ) * Real.log (k : ℝ) +
                (∑ i : Fin p, C_num i) * (k : ℝ)) *
              Real.exp (-(∑ j : Fin q, β j) * (k : ℝ) * Real.log (k : ℝ) +
                (∑ j : Fin q, C_den j) * (k : ℝ))) *
              (Real.exp (Real.log (‖z‖ + 1) * (k : ℝ)) *
                Real.exp (-1 * (k : ℝ) * Real.log (k : ℝ) + C_fac * (k : ℝ))) :=
            mul_le_mul (mul_le_mul hprod_num hprod_den (by positivity) (by positivity))
              (mul_le_mul hz_bound hfac_bound (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = Real.exp (((∑ i : Fin p, α i) - (∑ j : Fin q, β j) - 1) * (k : ℝ) * Real.log (k : ℝ) +
              C_tot * (k : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; dsimp only [C_tot]; ring
    have hexp_le : ((∑ i : Fin p, α i) - (∑ j : Fin q, β j) - 1) * (k : ℝ) * Real.log (k : ℝ) +
        C_tot * (k : ℝ) ≤ (-Real.log 2) * (k : ℝ) := by
      have hK_le := hK k hk_K
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (C_tot + Real.log 2) * (k : ℝ) ≤ δ * Real.log (k : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hK_le hk_nonneg
      dsimp only [δ] at h1
      linarith [show ((∑ i : Fin p, α i) - (∑ j : Fin q, β j) - 1) * (k : ℝ) * Real.log (k : ℝ) =
        -((∑ j : Fin q, β j) - (∑ i : Fin p, α i) + 1) * Real.log (k : ℝ) * (k : ℝ) by ring]
    have hhalf : Real.exp ((-Real.log 2) * (k : ℝ)) = (1 / 2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      congr 1; rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]; ring
    exact h4.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq hhalf)
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ hev (m + N) (Nat.le_add_left N m))
    (summable_geometric_two.comp_injective (add_left_injective N))

/-- Under $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with $\alpha_i \ge 0$, the generalized
Wright series sums to `Complex.genWright`. -/
theorem hasSum_genWright {p q : ℕ} (a : Fin p → ℂ) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hbal : -1 < (∑ j : Fin q, β j) - (∑ i : Fin p, α i)) (z : ℂ) :
    HasSum (fun k : ℕ ↦
      ((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
        (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) * (z ^ k / (k.factorial : ℂ)))
      (genWright p q a α b β z) :=
  (summable_norm_genWright_term a hα b hbal z).of_norm.hasSum

/-- Under $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with $\alpha_i \ge 0$,
`Complex.genWright p q a α b β` is complex-analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_genWright {p q : ℕ} (a : Fin p → ℂ) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hbal : -1 < (∑ j : Fin q, β j) - (∑ i : Fin p, α i)) :
    AnalyticOnNhd ℂ (genWright p q a α b β) Set.univ := by
  let c : ℕ → ℂ := fun k ↦
    ((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
      (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) / (k.factorial : ℂ)
  let s : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : s.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ s.le_radius_of_summable_norm ?_
    refine (summable_norm_genWright_term a hα b hbal ((r : ℝ) : ℂ)).congr fun k ↦ ?_
    dsimp only [s, c]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_div, norm_div, norm_pow,
      Complex.norm_real, NNReal.norm_eq]
    ring
  have hp : HasFPowerSeriesOnBall (genWright p q a α b β) s 0 ⊤ := by
    have h0 := s.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h0; refine h0.congr fun z _ ↦ ?_
    rw [FormalMultilinearSeries.sum, genWright_def]; congr 1; ext k; dsimp only [s, c]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    ring
  exact fun _ _ ↦ hp.analyticAt_of_mem (by simp)

/-- Under $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with $\alpha_i \ge 0$,
`Complex.genWright p q a α b β` is entire on $\mathbb{C}$. -/
theorem differentiable_genWright {p q : ℕ} (a : Fin p → ℂ) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (b : Fin q → ℂ) {β : Fin q → ℝ}
    (hbal : -1 < (∑ j : Fin q, β j) - (∑ i : Fin p, α i)) :
    Differentiable ℂ (genWright p q a α b β) :=
  fun z ↦ (analyticOnNhd_genWright a hα b hbal z (mem_univ z)).differentiableAt

end Complex

namespace Real

/-! ### 4. Real Absolute Convergence and Smoothness -/

/-- Under $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with $\alpha_i \ge 0$, the general
term of `Real.genWright` is norm-summable on $\mathbb{R}$. -/
theorem summable_norm_genWright_term {p q : ℕ} (a : Fin p → ℝ) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (b : Fin q → ℝ) {β : Fin q → ℝ}
    (hbal : -1 < (∑ j : Fin q, β j) - (∑ i : Fin p, α i)) (x : ℝ) :
    Summable fun k : ℕ ↦
      ‖((∏ i : Fin p, Real.Gamma (a i + α i * k)) /
        (∏ j : Fin q, Real.Gamma (b j + β j * k))) * (x ^ k / (k.factorial : ℝ))‖ := by
  refine (Complex.summable_norm_genWright_term (fun i ↦ (a i : ℂ)) hα
    (fun j ↦ (b j : ℂ)) hbal (x : ℂ)).congr fun k ↦ ?_
  rw [← Complex.ofReal_genWright_term, Complex.norm_real]

/-- Under $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with $\alpha_i \ge 0$, the real
generalized Wright series sums to `Real.genWright`. -/
theorem hasSum_genWright {p q : ℕ} (a : Fin p → ℝ) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (b : Fin q → ℝ) {β : Fin q → ℝ}
    (hbal : -1 < (∑ j : Fin q, β j) - (∑ i : Fin p, α i)) (x : ℝ) :
    HasSum (fun k : ℕ ↦
      ((∏ i : Fin p, Real.Gamma (a i + α i * k)) /
        (∏ j : Fin q, Real.Gamma (b j + β j * k))) * (x ^ k / (k.factorial : ℝ)))
      (genWright p q a α b β x) :=
  (summable_norm_genWright_term a hα b hbal x).of_norm.hasSum

/-- Under $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with $\alpha_i \ge 0$,
`Real.genWright p q a α b β` is real-analytic on $\mathbb{R}$. -/
theorem analyticOnNhd_genWright {p q : ℕ} (a : Fin p → ℝ) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (b : Fin q → ℝ) {β : Fin q → ℝ}
    (hbal : -1 < (∑ j : Fin q, β j) - (∑ i : Fin p, α i)) :
    AnalyticOnNhd ℝ (genWright p q a α b β) Set.univ := by
  have hfun : genWright p q a α b β =
      fun x : ℝ ↦ (Complex.genWright p q (fun i ↦ (a i : ℂ)) α
        (fun j ↦ (b j : ℂ)) β (x : ℂ)).re := by
    ext x; rw [← Complex.ofReal_genWright, Complex.ofReal_re]
  have hcomp : AnalyticOnNhd ℂ (Complex.genWright p q (fun i ↦ (a i : ℂ)) α
      (fun j ↦ (b j : ℂ)) β) Set.univ :=
    Complex.analyticOnNhd_genWright (fun i ↦ (a i : ℂ)) hα (fun j ↦ (b j : ℂ)) hbal
  rw [hfun]
  intro x _
  have h1 : AnalyticAt ℝ (fun y : ℝ ↦ Complex.genWright p q (fun i ↦ (a i : ℂ)) α
      (fun j ↦ (b j : ℂ)) β (y : ℂ)) x :=
    ((hcomp (x : ℂ) (mem_univ _)).restrictScalars).comp (Complex.ofRealCLM.analyticAt x)
  exact (Complex.reCLM.analyticAt _).comp h1

/-- Under $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with $\alpha_i \ge 0$,
`Real.genWright p q a α b β` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_genWright {p q : ℕ} (a : Fin p → ℝ) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (b : Fin q → ℝ) {β : Fin q → ℝ}
    (hbal : -1 < (∑ j : Fin q, β j) - (∑ i : Fin p, α i)) :
    ContDiff ℝ ∞ (genWright p q a α b β) :=
  (analyticOnNhd_genWright a hα b hbal).contDiff

end Real
