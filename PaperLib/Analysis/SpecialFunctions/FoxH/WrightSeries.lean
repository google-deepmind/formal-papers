module

public import PaperLib.Analysis.FoxWright.Wright
public import PaperLib.Analysis.SpecialFunctions.IncompleteWright

import TauCeti.Analysis.Analytic.OfScalars

/-!
# Generalized Wright (Fox–Wright) Series, Critical Disk Convergence, and Classical Reductions

Extends the canonical complex generalized Wright (Fox–Wright) series `Complex.foxWright` from
`PaperLib.Analysis.SpecialFunctions.IncompleteWright` with its paired-parameter real counterpart
`Real.foxWright`, critical convergence radius $\rho$, parameter symmetries, critical-disk
holomorphy at $\Delta = -1$, divergence sharpness below $\Delta = -1$, and classical reductions:

- paired-parameter real Fox–Wright coefficients `Real.foxWrightCoeff`, series `Real.foxWright`,
  convergence index `Real.foxWrightIndex`, critical radius `Real.foxWrightRadius` and
  `Complex.foxWrightRadius`, real-to-complex coercion bridges, upper and lower permutation
  invariance, cancellation of identical non-pole parameter pairs, complex conjugation symmetry,
  and diagonal exponential reduction;
- supercritical weighted norm-summability, formal power-series expansions, real analyticity,
  $C^\infty$ regularity, and termwise $n$-th derivatives when $\Delta > -1$;
- critical-disk absolute convergence and holomorphy on $|z| < \rho$ when $\Delta = -1$, together
  with divergence of ${}_2\Psi_0[(1, 1), (1, 1); - \mid z]$ for every $z \ne 0$;
- exact series reductions to `Complex.mittagLeffler`, `Real.mittagLeffler`, `Complex.wright`,
  `Real.wright`, and `Real.wrightSeed`.

## Main declarations

- `Real.foxWrightCoeff`, `Real.foxWright`, `Real.foxWrightIndex`, `Real.foxWrightRadius`,
  `Complex.foxWrightRadius`: paired-parameter real Fox–Wright series, convergence index, and
  real/complex critical convergence radii.
- `Complex.ofReal_foxWrightCoeff`, `Complex.ofReal_foxWright`, `Complex.re_foxWright_ofReal`,
  `Complex.foxWrightIndex_ofReal`, `Complex.foxWrightRadius_ofReal`: real-to-complex bridges.
- `Complex.foxWright_comp_equiv_left`, `Complex.foxWright_comp_equiv_right`,
  `Complex.foxWright_cons_cancel`, `Complex.star_foxWrightCoeff`, `Complex.star_foxWright`,
  `Complex.star_foxWright_ofReal`, `Complex.foxWright_self_eq_exp`,
  `Real.foxWright_comp_equiv_left`, `Real.foxWright_comp_equiv_right`,
  `Real.foxWright_cons_cancel`: permutation symmetries, identical non-pole pair cancellation,
  conjugation symmetry, and diagonal exponential reduction.
- `Complex.summable_norm_foxWrightCoeff_mul_pow`, `Complex.hasFPowerSeriesOnBall_foxWright`,
  `Complex.contDiff_foxWright_mul_ofReal`, `Real.summable_norm_foxWrightCoeff_mul_pow`,
  `Real.summable_norm_foxWrightTerm`, `Real.analyticOnNhd_foxWright`, `Real.contDiff_foxWright`,
  `Real.iteratedDeriv_foxWright`: supercritical summability, entireness, and real $C^\infty$
  regularity.
- `Complex.summable_norm_foxWrightTerm_of_norm_lt_radius`,
  `Complex.hasFPowerSeriesOnBall_foxWright_radius`, `Complex.analyticOnNhd_foxWright_ball`,
  `Complex.differentiableOn_foxWright_ball`,
  `Real.summable_norm_foxWrightTerm_of_abs_lt_radius`,
  `Complex.not_summable_foxWrightTerm_two_zero`: critical-disk holomorphy at $\Delta = -1$ and
  threshold sharpness at $\Delta = -2$.
- `Complex.foxWright_one_one_eq_mittagLeffler`, `Real.foxWright_one_one_eq_mittagLeffler`,
  `Complex.foxWright_zero_one_eq_wright`, `Real.foxWright_zero_one_eq_wright`,
  `Complex.foxWright_zero_one_eq_inv_Gamma_add_tsum`,
  `Real.foxWright_zero_one_eq_inv_Gamma_add_tsum`,
  `Real.foxWright_zero_one_zero_eq_wrightSeed`: classical reductions to Mittag-Leffler and Wright
  functions.

## References

* Ganbileg Bat-Ochir, Khongorzul Dorjgotov, Uuganbayar Zunderiya, *Solutions of time fractional
  anomalous diffusion equations with coefficients depending on both time and space variables*,
  arXiv:2405.07285 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff ENNReal Nat Real Topology

/-! ### Critical Radius, Symmetries, Real Fox–Wright Series, and Coercion Bridges -/

namespace Complex

@[simp, grind =]
theorem foxWrightCoeff_zero {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxWrightCoeff a b 0 =
      (∏ i : Fin p, Complex.Gamma (a i).1) / (∏ j : Fin q, Complex.Gamma (b j).1) := by
  simp [foxWrightCoeff_def]

/-- Critical convergence radius
$\rho = (\prod_{i=1}^p |\alpha_i|^{-\alpha_i})(\prod_{j=1}^q |\beta_j|^{\beta_j})$
of the complex Fox–Wright series at $\Delta = -1$. -/
noncomputable def foxWrightRadius {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) : ℝ :=
  (∏ i : Fin p, |(a i).2| ^ (-(a i).2)) * (∏ j : Fin q, |(b j).2| ^ (b j).2)

/-- Unfolding lemma for `Complex.foxWrightRadius`. -/
theorem foxWrightRadius_def {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxWrightRadius a b =
      (∏ i : Fin p, |(a i).2| ^ (-(a i).2)) * (∏ j : Fin q, |(b j).2| ^ (b j).2) := by
  rfl

/-- Strict positivity of `Complex.foxWrightRadius` when all scaling weights are nonzero. -/
theorem foxWrightRadius_pos {p q : ℕ} {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    (ha : ∀ i, (a i).2 ≠ 0) (hb : ∀ j, (b j).2 ≠ 0) :
    0 < foxWrightRadius a b := by
  rw [foxWrightRadius_def]
  exact mul_pos
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (ha i)) _)
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hb j)) _)

/-- Invariance of `Complex.foxWrightCoeff` under permutations of upper parameter pairs. -/
theorem foxWrightCoeff_comp_equiv_left {p q : ℕ} (σ : Equiv.Perm (Fin p))
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (n : ℕ) :
    foxWrightCoeff (a ∘ σ) b n = foxWrightCoeff a b n := by
  simp only [foxWrightCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp σ fun i ↦ Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * n)]

/-- Invariance of `Complex.foxWright` under permutations of upper parameter pairs. -/
theorem foxWright_comp_equiv_left {p q : ℕ} (σ : Equiv.Perm (Fin p))
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) :
    foxWright (a ∘ σ) b z = foxWright a b z := by
  simp only [foxWright_def, foxWrightCoeff_comp_equiv_left]

/-- Invariance of `Complex.foxWrightCoeff` under permutations of lower parameter pairs. -/
theorem foxWrightCoeff_comp_equiv_right {p q : ℕ} (τ : Equiv.Perm (Fin q))
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (n : ℕ) :
    foxWrightCoeff a (b ∘ τ) n = foxWrightCoeff a b n := by
  simp only [foxWrightCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp τ fun j ↦ Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * n)]

/-- Invariance of `Complex.foxWright` under permutations of lower parameter pairs. -/
theorem foxWright_comp_equiv_right {p q : ℕ} (τ : Equiv.Perm (Fin q))
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) :
    foxWright a (b ∘ τ) z = foxWright a b z := by
  simp only [foxWright_def, foxWrightCoeff_comp_equiv_right]

/-- Invariance of `Complex.foxWrightIndex` under upper and lower parameter permutations. -/
theorem foxWrightIndex_comp_equiv {p q : ℕ} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxWrightIndex (a ∘ σ) (b ∘ τ) = foxWrightIndex a b := by
  simp only [foxWrightIndex_def, Function.comp_apply]
  rw [Equiv.sum_comp τ fun j ↦ (b j).2, Equiv.sum_comp σ fun i ↦ (a i).2]

/-- Invariance of `Complex.foxWrightRadius` under upper and lower parameter permutations. -/
theorem foxWrightRadius_comp_equiv {p q : ℕ} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxWrightRadius (a ∘ σ) (b ∘ τ) = foxWrightRadius a b := by
  simp only [foxWrightRadius_def, Function.comp_apply]
  rw [Equiv.prod_comp σ fun i ↦ |(a i).2| ^ (-(a i).2),
    Equiv.prod_comp τ fun j ↦ |(b j).2| ^ (b j).2]

/-- Cancellation of an identical non-pole upper and lower parameter pair `(c, γ)` in
`Complex.foxWrightCoeff`. -/
theorem foxWrightCoeff_cons_cancel {p q : ℕ} {c : ℂ} {γ : ℝ}
    (hc : ∀ n : ℕ, Complex.Gamma (c + (γ : ℂ) * n) ≠ 0)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (n : ℕ) :
    foxWrightCoeff (Fin.cons (c, γ) a) (Fin.cons (c, γ) b) n = foxWrightCoeff a b n := by
  simp only [foxWrightCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  exact mul_div_mul_left _ _ (hc n)

/-- Cancellation of an identical non-pole upper and lower parameter pair `(c, γ)` in
`Complex.foxWright`. -/
theorem foxWright_cons_cancel {p q : ℕ} {c : ℂ} {γ : ℝ}
    (hc : ∀ n : ℕ, Complex.Gamma (c + (γ : ℂ) * n) ≠ 0)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) :
    foxWright (Fin.cons (c, γ) a) (Fin.cons (c, γ) b) z = foxWright a b z := by
  simp only [foxWright_def, foxWrightCoeff_cons_cancel hc]

@[simp, grind =]
theorem foxWrightIndex_cons_cancel {p q : ℕ} (c₁ c₂ : ℂ) (γ : ℝ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxWrightIndex (Fin.cons (c₁, γ) a) (Fin.cons (c₂, γ) b) = foxWrightIndex a b := by
  simp only [foxWrightIndex_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Cancellation of equal nonzero upper and lower scaling weights in `Complex.foxWrightRadius`. -/
theorem foxWrightRadius_cons_cancel {p q : ℕ} (c₁ c₂ : ℂ) {γ : ℝ} (hγ : γ ≠ 0)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxWrightRadius (Fin.cons (c₁, γ) a) (Fin.cons (c₂, γ) b) = foxWrightRadius a b := by
  have hpos : 0 < |γ| := abs_pos.mpr hγ
  simp only [foxWrightRadius_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hmul : |γ| ^ (-γ) * |γ| ^ γ = 1 := by
    rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
  calc (|γ| ^ (-γ) * ∏ i : Fin p, |(a i).2| ^ (-(a i).2)) *
        (|γ| ^ γ * ∏ j : Fin q, |(b j).2| ^ (b j).2)
      = (|γ| ^ (-γ) * |γ| ^ γ) *
          ((∏ i : Fin p, |(a i).2| ^ (-(a i).2)) * (∏ j : Fin q, |(b j).2| ^ (b j).2)) := by ring
    _ = foxWrightRadius a b := by rw [hmul, one_mul, foxWrightRadius_def]

/-- Complex conjugation identity for `Complex.foxWrightCoeff`. -/
theorem star_foxWrightCoeff {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (n : ℕ) :
    star (foxWrightCoeff a b n) =
      foxWrightCoeff (fun i ↦ (star (a i).1, (a i).2))
        (fun j ↦ (star (b j).1, (b j).2)) n := by
  simp only [foxWrightCoeff_def, Complex.star_def, map_div₀, map_mul, map_natCast,
    map_prod, ← Complex.Gamma_conj, map_add, Complex.conj_ofReal]

/-- Complex conjugation identity for `Complex.foxWright`. -/
theorem star_foxWright {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) :
    star (foxWright a b z) =
      foxWright (fun i ↦ (star (a i).1, (a i).2))
        (fun j ↦ (star (b j).1, (b j).2)) (star z) := by
  rw [foxWright_def, foxWright_def, Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_pow, ← Complex.star_def, star_foxWrightCoeff]

/-- Schwarz reflection symmetry for `Complex.foxWright` with real parameters. -/
theorem star_foxWright_ofReal {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (z : ℂ) :
    star (foxWright (fun i ↦ (((a i).1 : ℂ), (a i).2))
        (fun j ↦ (((b j).1 : ℂ), (b j).2)) z) =
      foxWright (fun i ↦ (((a i).1 : ℂ), (a i).2))
        (fun j ↦ (((b j).1 : ℂ), (b j).2)) (star z) := by
  rw [star_foxWright]
  simp

/-- Diagonal exponential reduction ${}_p\Psi_p[(a_i, \alpha_i); (a_i, \alpha_i) \mid z] = e^z$
whenever $a_i + \alpha_i k$ avoids all nonpositive integers. -/
theorem foxWright_self_eq_exp {p : ℕ} {a : Fin p → ℂ × ℝ}
    (ha : ∀ i (k m : ℕ), (a i).1 + ((a i).2 : ℂ) * k ≠ -(m : ℂ)) (z : ℂ) :
    foxWright a a z = Complex.exp z := by
  rw [foxWright_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun k ↦ ?_
  have hprod : (∏ i : Fin p, Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero (ha i k)
  rw [foxWrightCoeff_def, div_mul_eq_div_div, div_self hprod, one_div, div_eq_mul_inv,
    mul_comm]

end Complex

namespace Real

/-- The `n`-th power-series coefficient
$\frac{\prod_{i=1}^p \Gamma(a_i + \alpha_i n)}{(\prod_{j=1}^q \Gamma(b_j + \beta_j n))\, n!}$
of the real generalized Wright (Fox–Wright) function. -/
noncomputable def foxWrightCoeff {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∏ i : Fin p, Real.Gamma ((a i).1 + (a i).2 * n)) /
    ((∏ j : Fin q, Real.Gamma ((b j).1 + (b j).2 * n)) * (n.factorial : ℝ))

/-- Unfolding lemma for `Real.foxWrightCoeff`. -/
theorem foxWrightCoeff_def {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (n : ℕ) :
    foxWrightCoeff a b n =
      (∏ i : Fin p, Real.Gamma ((a i).1 + (a i).2 * n)) /
        ((∏ j : Fin q, Real.Gamma ((b j).1 + (b j).2 * n)) * (n.factorial : ℝ)) := by
  rfl

@[simp, grind =]
theorem foxWrightCoeff_zero {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightCoeff a b 0 =
      (∏ i : Fin p, Real.Gamma (a i).1) / (∏ j : Fin q, Real.Gamma (b j).1) := by
  simp [foxWrightCoeff_def]

/-- The real generalized Wright (Fox–Wright) series
${}_p\Psi_q[(a_i, \alpha_i)_{1,p}; (b_j, \beta_j)_{1,q} \mid x]$. -/
noncomputable def foxWright {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, foxWrightCoeff a b n * x ^ n

/-- Unfolding lemma for `Real.foxWright`. -/
theorem foxWright_def {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (x : ℝ) :
    foxWright a b x = ∑' n : ℕ, foxWrightCoeff a b n * x ^ n := by
  rfl

/-- Series expansion of `Real.foxWright` in ratio-of-products form. -/
theorem foxWright_eq_tsum_div {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (x : ℝ) :
    foxWright a b x = ∑' n : ℕ,
      ((∏ i : Fin p, Real.Gamma ((a i).1 + (a i).2 * n)) /
        (∏ j : Fin q, Real.Gamma ((b j).1 + (b j).2 * n))) *
        (x ^ n / (n.factorial : ℝ)) := by
  rw [foxWright_def]
  refine tsum_congr fun n ↦ ?_
  rw [foxWrightCoeff_def]
  ring

/-- Real origin value ${}_p\Psi_q[0] = (\prod_i \Gamma(a_i)) / (\prod_j \Gamma(b_j))$. -/
@[simp, grind =]
theorem foxWright_zero {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWright a b 0 =
      (∏ i : Fin p, Real.Gamma (a i).1) / (∏ j : Fin q, Real.Gamma (b j).1) := by
  rw [foxWright_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Convergence index $\Delta = \sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i$ of the real
Fox–Wright series. -/
def foxWrightIndex {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) : ℝ :=
  (∑ j : Fin q, (b j).2) - ∑ i : Fin p, (a i).2

/-- Unfolding lemma for `Real.foxWrightIndex`. -/
theorem foxWrightIndex_def {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightIndex a b = (∑ j : Fin q, (b j).2) - ∑ i : Fin p, (a i).2 := by
  rfl

/-- Critical convergence radius
$\rho = (\prod_{i=1}^p |\alpha_i|^{-\alpha_i})(\prod_{j=1}^q |\beta_j|^{\beta_j})$
of the real Fox–Wright series at $\Delta = -1$. -/
noncomputable def foxWrightRadius {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) : ℝ :=
  (∏ i : Fin p, |(a i).2| ^ (-(a i).2)) * (∏ j : Fin q, |(b j).2| ^ (b j).2)

/-- Unfolding lemma for `Real.foxWrightRadius`. -/
theorem foxWrightRadius_def {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightRadius a b =
      (∏ i : Fin p, |(a i).2| ^ (-(a i).2)) * (∏ j : Fin q, |(b j).2| ^ (b j).2) := by
  rfl

/-- Strict positivity of `Real.foxWrightRadius` when all scaling weights are nonzero. -/
theorem foxWrightRadius_pos {p q : ℕ} {a : Fin p → ℝ × ℝ} {b : Fin q → ℝ × ℝ}
    (ha : ∀ i, (a i).2 ≠ 0) (hb : ∀ j, (b j).2 ≠ 0) :
    0 < foxWrightRadius a b := by
  rw [foxWrightRadius_def]
  exact mul_pos
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (ha i)) _)
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hb j)) _)

/-- Invariance of `Real.foxWrightCoeff` under permutations of upper parameter pairs. -/
theorem foxWrightCoeff_comp_equiv_left {p q : ℕ} (σ : Equiv.Perm (Fin p))
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (n : ℕ) :
    foxWrightCoeff (a ∘ σ) b n = foxWrightCoeff a b n := by
  simp only [foxWrightCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp σ fun i ↦ Real.Gamma ((a i).1 + (a i).2 * n)]

/-- Invariance of `Real.foxWright` under permutations of upper parameter pairs. -/
theorem foxWright_comp_equiv_left {p q : ℕ} (σ : Equiv.Perm (Fin p))
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (x : ℝ) :
    foxWright (a ∘ σ) b x = foxWright a b x := by
  simp only [foxWright_def, foxWrightCoeff_comp_equiv_left]

/-- Invariance of `Real.foxWrightCoeff` under permutations of lower parameter pairs. -/
theorem foxWrightCoeff_comp_equiv_right {p q : ℕ} (τ : Equiv.Perm (Fin q))
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (n : ℕ) :
    foxWrightCoeff a (b ∘ τ) n = foxWrightCoeff a b n := by
  simp only [foxWrightCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp τ fun j ↦ Real.Gamma ((b j).1 + (b j).2 * n)]

/-- Invariance of `Real.foxWright` under permutations of lower parameter pairs. -/
theorem foxWright_comp_equiv_right {p q : ℕ} (τ : Equiv.Perm (Fin q))
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (x : ℝ) :
    foxWright a (b ∘ τ) x = foxWright a b x := by
  simp only [foxWright_def, foxWrightCoeff_comp_equiv_right]

/-- Invariance of `Real.foxWrightIndex` under upper and lower parameter permutations. -/
theorem foxWrightIndex_comp_equiv {p q : ℕ} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightIndex (a ∘ σ) (b ∘ τ) = foxWrightIndex a b := by
  simp only [foxWrightIndex_def, Function.comp_apply]
  rw [Equiv.sum_comp τ fun j ↦ (b j).2, Equiv.sum_comp σ fun i ↦ (a i).2]

/-- Invariance of `Real.foxWrightRadius` under upper and lower parameter permutations. -/
theorem foxWrightRadius_comp_equiv {p q : ℕ} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightRadius (a ∘ σ) (b ∘ τ) = foxWrightRadius a b := by
  simp only [foxWrightRadius_def, Function.comp_apply]
  rw [Equiv.prod_comp σ fun i ↦ |(a i).2| ^ (-(a i).2),
    Equiv.prod_comp τ fun j ↦ |(b j).2| ^ (b j).2]

/-- Cancellation of an identical non-pole upper and lower parameter pair `(c, γ)` in
`Real.foxWrightCoeff`. -/
theorem foxWrightCoeff_cons_cancel {p q : ℕ} {c γ : ℝ}
    (hc : ∀ n : ℕ, Real.Gamma (c + γ * n) ≠ 0)
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (n : ℕ) :
    foxWrightCoeff (Fin.cons (c, γ) a) (Fin.cons (c, γ) b) n = foxWrightCoeff a b n := by
  simp only [foxWrightCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  exact mul_div_mul_left _ _ (hc n)

/-- Cancellation of an identical non-pole upper and lower parameter pair `(c, γ)` in
`Real.foxWright`. -/
theorem foxWright_cons_cancel {p q : ℕ} {c γ : ℝ}
    (hc : ∀ n : ℕ, Real.Gamma (c + γ * n) ≠ 0)
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (x : ℝ) :
    foxWright (Fin.cons (c, γ) a) (Fin.cons (c, γ) b) x = foxWright a b x := by
  simp only [foxWright_def, foxWrightCoeff_cons_cancel hc]

@[simp, grind =]
theorem foxWrightIndex_cons_cancel {p q : ℕ} (c₁ c₂ γ : ℝ)
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightIndex (Fin.cons (c₁, γ) a) (Fin.cons (c₂, γ) b) = foxWrightIndex a b := by
  simp only [foxWrightIndex_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Cancellation of equal nonzero upper and lower scaling weights in `Real.foxWrightRadius`. -/
theorem foxWrightRadius_cons_cancel {p q : ℕ} (c₁ c₂ : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightRadius (Fin.cons (c₁, γ) a) (Fin.cons (c₂, γ) b) = foxWrightRadius a b := by
  have hpos : 0 < |γ| := abs_pos.mpr hγ
  simp only [foxWrightRadius_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hmul : |γ| ^ (-γ) * |γ| ^ γ = 1 := by
    rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
  calc (|γ| ^ (-γ) * ∏ i : Fin p, |(a i).2| ^ (-(a i).2)) *
        (|γ| ^ γ * ∏ j : Fin q, |(b j).2| ^ (b j).2)
      = (|γ| ^ (-γ) * |γ| ^ γ) *
          ((∏ i : Fin p, |(a i).2| ^ (-(a i).2)) * (∏ j : Fin q, |(b j).2| ^ (b j).2)) := by ring
    _ = foxWrightRadius a b := by rw [hmul, one_mul, foxWrightRadius_def]

end Real

namespace Complex

/-- Real-to-complex coercion identity for `Real.foxWrightCoeff`. -/
@[simp, norm_cast]
theorem ofReal_foxWrightCoeff {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (n : ℕ) :
    ((Real.foxWrightCoeff a b n : ℝ) : ℂ) =
      foxWrightCoeff (fun i ↦ (((a i).1 : ℂ), (a i).2))
        (fun j ↦ (((b j).1 : ℂ), (b j).2)) n := by
  rw [Real.foxWrightCoeff_def, foxWrightCoeff_def]
  push_cast
  have h1 : (∏ i : Fin p, (Real.Gamma ((a i).1 + (a i).2 * n) : ℂ)) =
      ∏ i : Fin p, Complex.Gamma (((a i).1 : ℂ) + ((a i).2 : ℂ) * n) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have h2 : (∏ j : Fin q, (Real.Gamma ((b j).1 + (b j).2 * n) : ℂ)) =
      ∏ j : Fin q, Complex.Gamma (((b j).1 : ℂ) + ((b j).2 : ℂ) * n) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [h1, h2]

/-- Real-to-complex coercion identity for `Real.foxWright`. -/
@[simp, norm_cast]
theorem ofReal_foxWright {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (x : ℝ) :
    ((Real.foxWright a b x : ℝ) : ℂ) =
      foxWright (fun i ↦ (((a i).1 : ℂ), (a i).2))
        (fun j ↦ (((b j).1 : ℂ), (b j).2)) (x : ℂ) := by
  rw [Real.foxWright_def, foxWright_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.ofReal_mul, ofReal_foxWrightCoeff, Complex.ofReal_pow]

@[simp]
theorem re_foxWright_ofReal {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (x : ℝ) :
    (foxWright (fun i ↦ (((a i).1 : ℂ), (a i).2))
      (fun j ↦ (((b j).1 : ℂ), (b j).2)) (x : ℂ)).re = Real.foxWright a b x := by
  rw [← ofReal_foxWright, Complex.ofReal_re]

@[simp]
theorem foxWrightIndex_ofReal {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightIndex (fun i ↦ (((a i).1 : ℂ), (a i).2))
      (fun j ↦ (((b j).1 : ℂ), (b j).2)) = Real.foxWrightIndex a b := by
  rw [foxWrightIndex_def, Real.foxWrightIndex_def]

@[simp]
theorem foxWrightRadius_ofReal {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxWrightRadius (fun i ↦ (((a i).1 : ℂ), (a i).2))
      (fun j ↦ (((b j).1 : ℂ), (b j).2)) = Real.foxWrightRadius a b := by
  rw [foxWrightRadius_def, Real.foxWrightRadius_def]

/-! ### Stirling Asymptotics, Supercritical Smoothness, Critical Disk, and Sharpness -/

/-- Supercritical weighted norm-summability of `Complex.foxWrightCoeff`: when `(a i).2 > 0`,
`(b j).2 > 0`, and `foxWrightIndex a b > -1`, `∑' k, ‖foxWrightCoeff a b k‖ * R ^ k` converges for
all `R ≥ 0`. -/
theorem summable_norm_foxWrightCoeff_mul_pow {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ ‖foxWrightCoeff a b k‖ * R ^ k := by
  refine (summable_norm_foxWrightTerm a b ha hb hΔ (R : ℂ)).congr fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR]

/-- Summability of the classical complex Fox–Wright series on $\mathbb{C}$ when `(a i).2 > 0`,
`(b j).2 > 0`, and `foxWrightIndex a b > -1`. -/
theorem summable_foxWrightTerm {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (z : ℂ) :
    Summable fun k : ℕ ↦ foxWrightCoeff a b k * z ^ k :=
  (summable_norm_foxWrightTerm a b ha hb hΔ z).of_norm

/-- Global formal power-series expansion of `Complex.foxWright` on $\mathbb{C}$ when
`foxWrightIndex a b > -1`. -/
theorem hasFPowerSeriesOnBall_foxWright {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) :
    HasFPowerSeriesOnBall (foxWright a b)
      (FormalMultilinearSeries.ofScalars ℂ (foxWrightCoeff a b)) 0 ⊤ := by
  let S := FormalMultilinearSeries.ofScalars ℂ (foxWrightCoeff a b)
  have hrad : S.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ S.le_radius_of_summable_norm ?_
    refine (summable_norm_foxWrightCoeff_mul_pow a b ha hb hΔ r.val_nonneg).congr fun k ↦ ?_
    dsimp [S]
    rw [FormalMultilinearSeries.ofScalars_norm]
  have h0 := S.hasFPowerSeriesOnBall (by simp [hrad])
  rw [hrad] at h0
  refine h0.congr fun z _ ↦ ?_
  rw [FormalMultilinearSeries.sum, foxWright_def]
  congr 1
  ext k
  dsimp [S]
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- $C^\infty$ smoothness of `fun x : ℝ ↦ Complex.foxWright a b (c * (x : ℂ))` when
`foxWrightIndex a b > -1`. -/
theorem contDiff_foxWright_mul_ofReal {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (c : ℂ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ foxWright a b (c * (x : ℂ))) :=
  ((analyticOnNhd_foxWright a b ha hb hΔ).contDiff.restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)


private lemma exists_abs_log_norm_Gamma_add_mul_nat_sub_le (u : ℂ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ K₀,
      0 < ‖Complex.Gamma (u + (γ : ℂ) * (k : ℂ))‖ ∧
        |Real.log ‖Complex.Gamma (u + (γ : ℂ) * (k : ℂ))‖ -
          (γ * (k : ℝ) * Real.log (k : ℝ) + (γ * Real.log γ - γ) * (k : ℝ) +
            (u.re - 1 / 2) * Real.log (k : ℝ))| ≤ C := by
  obtain ⟨B, N, _, hN⟩ := exists_abs_log_norm_Gamma_shift_sub_le u hγ
  have hB : 0 ≤ B := (abs_nonneg _).trans (hN N le_rfl).2.2
  exact ⟨N, B, hB, fun k hk ↦ ⟨norm_pos_iff.mpr (hN k hk).2.1, (hN k hk).2.2⟩⟩

private lemma log_foxWrightRadius_of_pos {p q : ℕ} {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) :
    Real.log (foxWrightRadius a b) =
      (∑ j : Fin q, (b j).2 * Real.log (b j).2) -
        (∑ i : Fin p, (a i).2 * Real.log (a i).2) := by
  have hp1 : 0 < ∏ i : Fin p, |(a i).2| ^ (-(a i).2) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (ha i).ne') _
  have hp2 : 0 < ∏ j : Fin q, |(b j).2| ^ (b j).2 :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hb j).ne') _
  rw [foxWrightRadius_def, Real.log_mul hp1.ne' hp2.ne',
    Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (abs_pos.mpr (ha i).ne') _).ne',
    Real.log_prod fun j _ ↦ (Real.rpow_pos_of_pos (abs_pos.mpr (hb j).ne') _).ne']
  have hs1 : (∑ i : Fin p, Real.log (|(a i).2| ^ (-(a i).2))) =
      -∑ i : Fin p, (a i).2 * Real.log (a i).2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_of_pos (ha i), Real.log_rpow (ha i), neg_mul]
  have hs2 : (∑ j : Fin q, Real.log (|(b j).2| ^ (b j).2)) =
      ∑ j : Fin q, (b j).2 * Real.log (b j).2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_pos (hb j), Real.log_rpow (hb j)]
  rw [hs1, hs2]
  ring

private lemma exists_log_norm_foxWrightCoeff_le {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) :
    ∃ K₀ : ℕ, ∃ M C : ℝ, 0 ≤ C ∧ ∀ k ≥ K₀,
      0 < ‖foxWrightCoeff a b k‖ ∧
        Real.log ‖foxWrightCoeff a b k‖ ≤
          -(foxWrightIndex a b + 1) * (k : ℝ) * Real.log (k : ℝ) +
            (foxWrightIndex a b + 1 - Real.log (foxWrightRadius a b)) * (k : ℝ) +
            M * Real.log (k : ℝ) + C := by
  choose Ka Ca hCa_nn hKa using fun i : Fin p ↦
    exists_abs_log_norm_Gamma_add_mul_nat_sub_le (a i).1 (ha i)
  choose Kb Cb hCb_nn hKb using fun j : Fin q ↦
    exists_abs_log_norm_Gamma_add_mul_nat_sub_le (b j).1 (hb j)
  obtain ⟨Kf, Cf, hCf_nn, hKf⟩ := exists_abs_log_norm_Gamma_add_mul_nat_sub_le (1 : ℂ) one_pos
  let K₀ : ℕ := max (max (Finset.univ.sup Ka) (Finset.univ.sup Kb)) (max Kf 1)
  let M : ℝ := (∑ i : Fin p, ((a i).1.re - 1 / 2)) - (∑ j : Fin q, ((b j).1.re - 1 / 2)) - 1 / 2
  let C : ℝ := (∑ i : Fin p, Ca i) + (∑ j : Fin q, Cb j) + Cf
  refine ⟨K₀, M, C, add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ hCa_nn i)
    (Finset.sum_nonneg fun j _ ↦ hCb_nn j)) hCf_nn, fun k hk ↦ ?_⟩
  have hka : ∀ i : Fin p, Ka i ≤ k := fun i ↦
    (Finset.le_sup (f := Ka) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
  have hkb : ∀ j : Fin q, Kb j ≤ k := fun j ↦
    (Finset.le_sup (f := Kb) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
  have hkf : Kf ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hpa_pos : 0 < ∏ i : Fin p, ‖Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * (k : ℂ))‖ :=
    Finset.prod_pos fun i _ ↦ (hKa i k (hka i)).1
  have hpb_pos : 0 < ∏ j : Fin q, ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (k : ℂ))‖ :=
    Finset.prod_pos fun j _ ↦ (hKb j k (hkb j)).1
  have hfac_pos : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hnorm_eq : ‖foxWrightCoeff a b k‖ =
      ((∏ i : Fin p, ‖Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * (k : ℂ))‖) /
        (∏ j : Fin q, ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (k : ℂ))‖)) /
          (k.factorial : ℝ) := by
    rw [foxWrightCoeff_def, norm_div, norm_mul, Complex.norm_natCast, norm_prod, norm_prod,
      div_mul_eq_div_div]
  refine ⟨by rw [hnorm_eq]; positivity, ?_⟩
  have hlog_term : Real.log ‖foxWrightCoeff a b k‖ =
      (∑ i : Fin p, Real.log ‖Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * (k : ℂ))‖) -
        (∑ j : Fin q, Real.log ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (k : ℂ))‖) -
        Real.log (k.factorial : ℝ) := by
    rw [hnorm_eq, Real.log_div (div_pos hpa_pos hpb_pos).ne' hfac_pos.ne',
      Real.log_div hpa_pos.ne' hpb_pos.ne',
      Real.log_prod fun i _ ↦ (hKa i k (hka i)).1.ne',
      Real.log_prod fun j _ ↦ (hKb j k (hkb j)).1.ne']
  have hfac_gamma : ‖Complex.Gamma ((1 : ℂ) + ((1 : ℝ) : ℂ) * (k : ℂ))‖ = (k.factorial : ℝ) := by
    rw [Complex.ofReal_one, one_mul, add_comm, Complex.Gamma_nat_eq_factorial, Complex.norm_natCast]
  have hsum_a := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    show Real.log ‖Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * (k : ℂ))‖ ≤
        (a i).2 * (k : ℝ) * Real.log (k : ℝ) +
          ((a i).2 * Real.log (a i).2 - (a i).2) * (k : ℝ) +
          ((a i).1.re - 1 / 2) * Real.log (k : ℝ) + Ca i from by
      linarith [(abs_le.mp (hKa i k (hka i)).2).2]
  have hsum_b := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    show (b j).2 * (k : ℝ) * Real.log (k : ℝ) +
          ((b j).2 * Real.log (b j).2 - (b j).2) * (k : ℝ) +
          ((b j).1.re - 1 / 2) * Real.log (k : ℝ) - Cb j ≤
        Real.log ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (k : ℂ))‖ from by
      linarith [(abs_le.mp (hKb j k (hkb j)).2).1]
  have hlow_f : (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2 : ℝ) * Real.log (k : ℝ) - Cf ≤
      Real.log (k.factorial : ℝ) := by
    have hf := (abs_le.mp (hKf k hkf).2).1
    rw [hfac_gamma, Real.log_one, mul_zero, zero_sub, Complex.one_re] at hf
    linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_a hsum_b
  have hM_eq : M = (∑ i : Fin p, (a i).1.re - ∑ _i : Fin p, (1 / 2 : ℝ)) -
      (∑ j : Fin q, (b j).1.re - ∑ _j : Fin q, (1 / 2 : ℝ)) - 1 / 2 := by
    dsimp [M]; simp only [Finset.sum_sub_distrib]
  have hrad := log_foxWrightRadius_of_pos ha hb
  have hdel := foxWrightIndex_def a b
  have hcomb :
      ((∑ i : Fin p, (a i).2) * (k : ℝ) * Real.log (k : ℝ) +
          (∑ i : Fin p, (a i).2 * Real.log (a i).2 - ∑ i : Fin p, (a i).2) * (k : ℝ) +
          (∑ i : Fin p, (a i).1.re - ∑ _i : Fin p, (1 / 2 : ℝ)) * Real.log (k : ℝ) +
          ∑ i : Fin p, Ca i) -
        ((∑ j : Fin q, (b j).2) * (k : ℝ) * Real.log (k : ℝ) +
          (∑ j : Fin q, (b j).2 * Real.log (b j).2 - ∑ j : Fin q, (b j).2) * (k : ℝ) +
          (∑ j : Fin q, (b j).1.re - ∑ _j : Fin q, (1 / 2 : ℝ)) * Real.log (k : ℝ) -
          ∑ j : Fin q, Cb j) -
        ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2 : ℝ) * Real.log (k : ℝ) - Cf) =
      -(foxWrightIndex a b + 1) * (k : ℝ) * Real.log (k : ℝ) +
        (foxWrightIndex a b + 1 - Real.log (foxWrightRadius a b)) * (k : ℝ) +
        M * Real.log (k : ℝ) + C := by
    rw [hM_eq, hdel, hrad]; dsimp [C]; ring
  rw [hlog_term]
  linarith

/-- Critical-regime absolute convergence: when `(a i).2 > 0`, `(b j).2 > 0`,
`foxWrightIndex a b = -1`, and `‖z‖ < foxWrightRadius a b`, the Fox–Wright series converges
absolutely at `z`. -/
theorem summable_norm_foxWrightTerm_of_norm_lt_radius {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : foxWrightIndex a b = -1)
    {z : ℂ} (hz : ‖z‖ < foxWrightRadius a b) :
    Summable fun k : ℕ ↦ ‖foxWrightCoeff a b k * z ^ k‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    simp [zero_pow hk]
  obtain ⟨K₀, M, C, _, hbound⟩ := exists_log_norm_foxWrightCoeff_le a b ha hb
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let ε : ℝ := (Real.log (foxWrightRadius a b) - Real.log ‖z‖) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr (Real.log_lt_log hz_pos hz))
  have hlog_o : Tendsto (fun k : ℕ ↦ (|M| * Real.log (k : ℝ) + C) / (k : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    simpa [add_div, mul_div_assoc] using
      (h1.const_mul |M|).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ k : ℕ in atTop, ‖foxWrightCoeff a b k * z ^ k‖ ≤ (Real.exp (-ε)) ^ k := by
    filter_upwards [eventually_ge_atTop (max K₀ 1),
      hlog_o.eventually (gt_mem_nhds hε)] with k hk hsmall
    have hkK : K₀ ≤ k := (le_max_left _ _).trans hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right K₀ 1).trans hk
    obtain ⟨hterm1_pos, hlog_le⟩ := hbound k hkK
    rw [hΔ, neg_add_cancel, neg_zero, zero_mul, zero_mul, zero_add, zero_sub] at hlog_le
    have hsub_le : |M| * Real.log (k : ℝ) + C ≤ ε * (k : ℝ) :=
      ((div_lt_iff₀ (by positivity : 0 < (k : ℝ))).mp hsmall).le
    have hM_le : M * Real.log (k : ℝ) ≤ |M| * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (Real.log_nonneg hk1)
    have hnorm_z : ‖foxWrightCoeff a b k * z ^ k‖ = ‖foxWrightCoeff a b k‖ * ‖z‖ ^ k := by
      rw [norm_mul, norm_pow]
    have htermz_pos : 0 < ‖foxWrightCoeff a b k * z ^ k‖ := by rw [hnorm_z]; positivity
    have hlog_z : Real.log ‖foxWrightCoeff a b k * z ^ k‖ ≤ -ε * (k : ℝ) := by
      rw [hnorm_z, Real.log_mul hterm1_pos.ne' (by positivity), Real.log_pow]
      dsimp [ε] at hsub_le ⊢
      linarith
    rw [← Real.exp_log htermz_pos, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun k : ℕ ↦ (Real.exp (-ε)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) (hgeom.comp_injective (add_left_injective N))

/-- Convergence of the Fox–Wright series on `‖z‖ < foxWrightRadius a b` when
`foxWrightIndex a b = -1`. -/
theorem summable_foxWrightTerm_of_norm_lt_radius {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : foxWrightIndex a b = -1)
    {z : ℂ} (hz : ‖z‖ < foxWrightRadius a b) :
    Summable fun k : ℕ ↦ foxWrightCoeff a b k * z ^ k :=
  (summable_norm_foxWrightTerm_of_norm_lt_radius a b ha hb hΔ hz).of_norm

/-- Formal power-series expansion of `Complex.foxWright` on the critical open disk
$\mathrm{EMetric.ball}\, 0\, (\mathrm{ENNReal.ofReal}\, \rho)$ when `foxWrightIndex a b = -1`. -/
theorem hasFPowerSeriesOnBall_foxWright_radius {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : foxWrightIndex a b = -1) :
    HasFPowerSeriesOnBall (foxWright a b)
      (FormalMultilinearSeries.ofScalars ℂ (foxWrightCoeff a b))
      0 (ENNReal.ofReal (foxWrightRadius a b)) := by
  let S := FormalMultilinearSeries.ofScalars ℂ (foxWrightCoeff a b)
  let ρ := foxWrightRadius a b
  have hρ_pos : 0 < ρ := foxWrightRadius_pos (fun i ↦ (ha i).ne') (fun j ↦ (hb j).ne')
  have hrad : ENNReal.ofReal ρ ≤ S.radius := by
    refine le_of_forall_lt fun r hr ↦ ?_
    let r_nn : NNReal := r.toNNReal
    have hr_eq : (r_nn : ℝ≥0∞) = r := ENNReal.coe_toNNReal (ne_top_of_lt hr)
    have hr_lt : (r_nn : ℝ) < ρ :=
      (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp (hr_eq.symm ▸ hr)
    let r' : NNReal := ⟨((r_nn : ℝ) + ρ) / 2, by positivity⟩
    have hr'_lt : (r' : ℝ) < ρ := by change ((r_nn : ℝ) + ρ) / 2 < ρ; linarith
    have hr_lt_r' : r_nn < r' := by change (r_nn : ℝ) < ((r_nn : ℝ) + ρ) / 2; linarith
    have hsum := summable_norm_foxWrightTerm_of_norm_lt_radius a b ha hb hΔ
      (z := ((r' : ℝ) : ℂ)) (by simpa [Complex.norm_real] using hr'_lt)
    have hle : (r' : ℝ≥0∞) ≤ S.radius := S.le_radius_of_summable_norm (hsum.congr fun k ↦ by
      dsimp [S]
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow]
      congr 2
      rw [Complex.norm_real]
      exact Real.norm_of_nonneg r'.val_nonneg)
    rw [← hr_eq]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hr_lt_r') hle
  have h0 : HasFPowerSeriesOnBall S.sum S 0 (ENNReal.ofReal ρ) :=
    (S.hasFPowerSeriesOnBall ((ENNReal.ofReal_pos.mpr hρ_pos).trans_le hrad)).mono
      (ENNReal.ofReal_pos.mpr hρ_pos) hrad
  refine h0.congr fun z _ ↦ ?_
  rw [FormalMultilinearSeries.sum, foxWright_def]
  congr 1
  ext k
  dsimp [S]
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- Holomorphic analyticity of `Complex.foxWright` on `Metric.ball 0 (foxWrightRadius a b)` when
`foxWrightIndex a b = -1`. -/
theorem analyticOnNhd_foxWright_ball {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : foxWrightIndex a b = -1) :
    AnalyticOnNhd ℂ (foxWright a b) (Metric.ball 0 (foxWrightRadius a b)) := fun z hz ↦ by
  rw [← Metric.eball_ofReal] at hz
  exact (hasFPowerSeriesOnBall_foxWright_radius a b ha hb hΔ).analyticAt_of_mem hz

/-- Complex differentiability of `Complex.foxWright` on `Metric.ball 0 (foxWrightRadius a b)` when
`foxWrightIndex a b = -1`. -/
theorem differentiableOn_foxWright_ball {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : foxWrightIndex a b = -1) :
    DifferentiableOn ℂ (foxWright a b) (Metric.ball 0 (foxWrightRadius a b)) :=
  (analyticOnNhd_foxWright_ball a b ha hb hΔ).differentiableOn

@[simp]
theorem foxWrightIndex_two_zero : foxWrightIndex ![(1, 1), (1, 1)] ![] = -2 := by
  rw [foxWrightIndex_def, Fin.sum_univ_zero, Fin.sum_univ_two]
  norm_num

/-- Explicit evaluation of the ${}_2\Psi_0[(1, 1), (1, 1); -]$ `k`-th coefficient as $k!$. -/
theorem foxWrightCoeff_two_zero_one (k : ℕ) :
    foxWrightCoeff ![(1, 1), (1, 1)] ![] k = (k.factorial : ℂ) := by
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [foxWrightCoeff_def, Fin.prod_univ_two, Fin.prod_univ_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, one_mul, one_mul]
  rw [add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial]
  field_simp [hfac]

/-- Sharpness of the $\Delta \ge -1$ threshold: at `a = ![(1, 1), (1, 1)]` and `b = ![]`
($\Delta = -2 < -1$), the Fox–Wright series diverges for every $z \ne 0$. -/
theorem not_summable_foxWrightTerm_two_zero {z : ℂ} (hz : z ≠ 0) :
    ¬ Summable fun k : ℕ ↦ foxWrightCoeff ![(1, 1), (1, 1)] ![] k * z ^ k := by
  intro hs
  have ht1 : Tendsto (fun k : ℕ ↦ (k.factorial : ℝ) * ‖z‖ ^ k) atTop (𝓝 0) := by
    have h := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at h
    exact h.congr fun k ↦ by
      rw [foxWrightCoeff_two_zero_one, norm_mul, Complex.norm_natCast, norm_pow]
  have hmul := ht1.mul (Real.summable_pow_div_factorial ‖z‖⁻¹).tendsto_atTop_zero
  rw [mul_zero] at hmul
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hmul.congr fun k ↦ by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hzp : ‖z‖ ^ k ≠ 0 := pow_ne_zero k hz_pos.ne'
    rw [inv_pow]
    field_simp [hfac, hzp]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end Complex

namespace Real

@[simp]
theorem foxWrightIndex_two_zero : foxWrightIndex ![(1, 1), (1, 1)] ![] = -2 := by
  rw [foxWrightIndex_def, Fin.sum_univ_zero, Fin.sum_univ_two]
  norm_num

/-- Real weighted norm-summability of `Real.foxWrightCoeff` when `(a i).2 > 0`, `(b j).2 > 0`, and
`foxWrightIndex a b > -1`. -/
theorem summable_norm_foxWrightCoeff_mul_pow {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ |foxWrightCoeff a b k| * R ^ k := by
  have hΔC : -1 < Complex.foxWrightIndex
      (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2)) := by
    rwa [Complex.foxWrightIndex_ofReal]
  refine (Complex.summable_norm_foxWrightCoeff_mul_pow
    (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2))
    ha hb hΔC hR).congr fun k ↦ ?_
  rw [← Complex.ofReal_foxWrightCoeff, Complex.norm_real, Real.norm_eq_abs]

/-- Norm-summability of the real Fox–Wright series on $\mathbb{R}$ when
`foxWrightIndex a b > -1`. -/
theorem summable_norm_foxWrightTerm {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (x : ℝ) :
    Summable fun k : ℕ ↦ ‖foxWrightCoeff a b k * x ^ k‖ := by
  have hΔC : -1 < Complex.foxWrightIndex
      (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2)) := by
    rwa [Complex.foxWrightIndex_ofReal]
  refine (Complex.summable_norm_foxWrightTerm
    (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2))
    ha hb hΔC (x : ℂ)).congr fun k ↦ ?_
  rw [← Complex.ofReal_foxWrightCoeff, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.norm_real]

/-- Summability of the real Fox–Wright series on $\mathbb{R}$ when `foxWrightIndex a b > -1`. -/
theorem summable_foxWrightTerm {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (x : ℝ) :
    Summable fun k : ℕ ↦ foxWrightCoeff a b k * x ^ k :=
  (summable_norm_foxWrightTerm a b ha hb hΔ x).of_norm

/-- `HasSum` expansion of `Real.foxWright` on $\mathbb{R}$ when `foxWrightIndex a b > -1`. -/
theorem hasSum_foxWright {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (x : ℝ) :
    HasSum (fun k : ℕ ↦ foxWrightCoeff a b k * x ^ k) (foxWright a b x) :=
  (summable_foxWrightTerm a b ha hb hΔ x).hasSum

/-- Global real analyticity of `Real.foxWright` on $\mathbb{R}$ when `foxWrightIndex a b > -1`. -/
theorem analyticOnNhd_foxWright {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) :
    AnalyticOnNhd ℝ (foxWright a b) Set.univ :=
  analyticOnNhd_of_summable_norm_pow (foxWright_def a b)
    (fun _ hR ↦ summable_norm_foxWrightCoeff_mul_pow a b ha hb hΔ hR)

/-- $C^\infty$ smoothness of `Real.foxWright` on $\mathbb{R}$ when `foxWrightIndex a b > -1`. -/
theorem contDiff_foxWright {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) :
    ContDiff ℝ ∞ (foxWright a b) :=
  (analyticOnNhd_foxWright a b ha hb hΔ).contDiff

/-- Termwise $n$-th derivative of `Real.foxWright` on $\mathbb{R}$ when
`foxWrightIndex a b > -1`. -/
theorem iteratedDeriv_foxWright {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (foxWright a b) x =
      ∑' j : ℕ, ((j + n).descFactorial n : ℝ) * foxWrightCoeff a b (j + n) * x ^ j :=
  iteratedDeriv_of_summable_norm_pow (foxWright_def a b)
    (fun _ hR ↦ summable_norm_foxWrightCoeff_mul_pow a b ha hb hΔ hR) n x

/-- Critical-interval absolute convergence of the real Fox–Wright series when `(a i).2 > 0`,
`(b j).2 > 0`, `foxWrightIndex a b = -1`, and `|x| < foxWrightRadius a b`. -/
theorem summable_norm_foxWrightTerm_of_abs_lt_radius {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : foxWrightIndex a b = -1)
    {x : ℝ} (hx : |x| < foxWrightRadius a b) :
    Summable fun k : ℕ ↦ ‖foxWrightCoeff a b k * x ^ k‖ := by
  have hΔC : Complex.foxWrightIndex
      (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2)) = -1 := by
    rwa [Complex.foxWrightIndex_ofReal]
  have hx_norm : ‖(x : ℂ)‖ < Complex.foxWrightRadius
      (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2)) := by
    simpa [Complex.norm_real] using hx
  refine (Complex.summable_norm_foxWrightTerm_of_norm_lt_radius
    (fun i ↦ (((a i).1 : ℂ), (a i).2)) (fun j ↦ (((b j).1 : ℂ), (b j).2))
    ha hb hΔC hx_norm).congr fun k ↦ ?_
  rw [← Complex.ofReal_foxWrightCoeff, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.norm_real]

end Real

/-! ### Classical Reductions to Mittag-Leffler and Wright Functions -/

namespace Complex

/-- Reduction of ${}_1\Psi_1[(1, 1); (\beta, \alpha) \mid z]$ to `Complex.mittagLeffler`:
${}_1\Psi_1[(1, 1); (\beta, \alpha) \mid z] = E_{\alpha, \beta}(z)$. -/
theorem foxWright_one_one_eq_mittagLeffler (α : ℝ) (β z : ℂ) :
    foxWright ![(1, 1)] ![(β, α)] z = mittagLeffler (α : ℂ) β z := by
  rw [foxWright_def, mittagLeffler_def]
  refine tsum_congr fun k ↦ ?_
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [foxWrightCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_mul]
  rw [add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial, add_comm β]
  field_simp [hfac]

/-- Unconditional reduction of ${}_0\Psi_1[-; (\beta, \alpha) \mid z]$ to `Complex.wright`:
${}_0\Psi_1[-; (\beta, \alpha) \mid z] = W_{\alpha, \beta}(z)$ for all $\alpha \in \mathbb{R}$ and
$\beta, z \in \mathbb{C}$. -/
theorem foxWright_zero_one_eq_wright (α : ℝ) (β z : ℂ) :
    foxWright ![] ![(β, α)] z = wright α β z := by
  rw [foxWright_def, wright_def]
  refine tsum_congr fun k ↦ ?_
  rw [foxWrightCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]
  rw [add_comm β]
  ring

/-- Decomposition of ${}_0\Psi_1[-; (\beta, \alpha) \mid z]$ for $\alpha > 0$ into its origin term
$\Gamma(\beta)^{-1}$ plus the positive-degree series. -/
theorem foxWright_zero_one_eq_inv_Gamma_add_tsum {α : ℝ} (hα : 0 < α) (β z : ℂ) :
    foxWright ![] ![(β, α)] z =
      (Complex.Gamma β)⁻¹ +
        ∑' k : ℕ, z ^ (k + 1) /
          (((k + 1).factorial : ℂ) * Complex.Gamma ((α : ℂ) * (k + 1) + β)) := by
  have hs := (summable_norm_wright_term (by linarith : -1 < α) β z).of_norm
  rw [foxWright_zero_one_eq_wright, wright_def, hs.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
     zero_add, one_div, Nat.cast_add]

end Complex

namespace Real

/-- Real reduction ${}_1\Psi_1[(1, 1); (\beta, \alpha) \mid x] = E_{\alpha, \beta}(x)$. -/
theorem foxWright_one_one_eq_mittagLeffler (α β x : ℝ) :
    foxWright ![(1, 1)] ![(β, α)] x = mittagLeffler α β x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_foxWright, Complex.ofReal_mittagLeffler]
  have ha : (fun i : Fin 1 ↦ (((![((1 : ℝ), (1 : ℝ))] i).1 : ℂ),
      (![((1 : ℝ), (1 : ℝ))] i).2)) = ![(1, 1)] := by
    ext i <;> fin_cases i <;> simp
  have hb : (fun j : Fin 1 ↦ (((![(β, α)] j).1 : ℂ), (![(β, α)] j).2)) =
      ![((β : ℂ), α)] := by
    ext j <;> fin_cases j <;> simp
  rw [ha, hb]
  exact Complex.foxWright_one_one_eq_mittagLeffler α (β : ℂ) (x : ℂ)

/-- Unconditional real reduction ${}_0\Psi_1[-; (\beta, \alpha) \mid x] = W_{\alpha, \beta}(x)$. -/
theorem foxWright_zero_one_eq_wright (α β x : ℝ) :
    foxWright ![] ![(β, α)] x = wright α β x := by
  rw [foxWright_def, wright_def]
  refine tsum_congr fun k ↦ ?_
  rw [foxWrightCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]
  rw [add_comm β]
  ring

/-- Real decomposition of ${}_0\Psi_1[-; (\beta, \alpha) \mid x]$ for $\alpha > 0$ into
$\Gamma(\beta)^{-1}$ plus the positive-degree series. -/
theorem foxWright_zero_one_eq_inv_Gamma_add_tsum {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    foxWright ![] ![(β, α)] x =
      (Real.Gamma β)⁻¹ +
        ∑' k : ℕ, x ^ (k + 1) /
          (((k + 1).factorial : ℝ) * Real.Gamma (α * (k + 1) + β)) := by
  have hs := (summable_norm_wright_term (by linarith : -1 < α) β x).of_norm
  rw [foxWright_zero_one_eq_wright, wright_def, hs.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
    zero_add, one_div, Nat.cast_add]

/-- Reduction of ${}_0\Psi_1[-; (0, m) \mid z]$ to the zero-anchored Wright seed `Real.wrightSeed`
for every integer $m \ge 1$. -/
theorem foxWright_zero_one_zero_eq_wrightSeed {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    foxWright ![] ![(0, (m : ℝ))] z = wrightSeed m z := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [foxWright_zero_one_eq_inv_Gamma_add_tsum hm_pos 0 z, Real.Gamma_zero, inv_zero, zero_add,
    wrightSeed_def]
  refine tsum_congr fun k ↦ ?_
  congr 2
  congr 1
  push_cast
  ring

end Real
