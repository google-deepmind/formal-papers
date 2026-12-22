module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate

import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Lemniscatic Special Values and Second Gaussian Moment of $\vartheta_3(1)$ and $\psi(1)$

This module evaluates the real Jacobi theta function $\vartheta_3(1)$ and Riemann's theta tail
$\psi(1)$ in closed form via Gauss's arithmetic--geometric mean (AGM) identity, and derives the
exact second Gaussian lattice moment at $x = 1$ from the differentiated modular transformation of
$\psi$.

To connect $\vartheta_3$ with the arithmetic--geometric mean, we introduce the alternating real
Jacobi theta function $\vartheta_4(x) = \sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2 x}$ on
$(0, \infty)$, establish its positivity via `TauCeti.jacobiTheta_one_add_I_mul_pos`, prove Gauss's
Landen duplication identities
$(\vartheta_3(x)^2 + \vartheta_4(x)^2) / 2 = \vartheta_3(2x)^2$ and
$\vartheta_3(x)\,\vartheta_4(x) = \vartheta_4(2x)^2$, and deduce
$\mathrm{AGM}(\vartheta_3(x)^2, \vartheta_4(x)^2) = 1$ for all $x > 0$. Combining the
lemniscatic ratio $\vartheta_3(1)^2 = \sqrt{2}\,\vartheta_4(1)^2$ with Gauss's identity
$\varpi = \pi / \mathrm{AGM}(1, \sqrt{2})$ and $\varpi = \Gamma(1/4)^2 / (2\sqrt{2\pi})$ from
`TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate` yields the Gamma-function
evaluations of $\vartheta_3(1)$, $\psi(1)$, $\psi'(1)$, and the second Gaussian moments over
$\mathbb{N}$ and $\mathbb{Z}$.

## Main declarations

- `Real.jacobiTheta₄`, `Real.jacobiTheta₄_def`,
  `Real.summable_neg_one_zpow_mul_exp_neg_pi_mul_sq_int`, `Real.hasSum_jacobiTheta₄`,
  `Real.ofReal_jacobiTheta₄`, `Real.jacobiTheta₄_pos`: alternating real Jacobi theta function
  $\vartheta_4(x)$ on $(0, \infty)$, summability, complex bridge, and positivity.
- `Real.tendsto_riemannPsi_atTop`, `Real.tendsto_jacobiTheta₃_atTop`: asymptotic limits
  $\psi(x) \to 0$ and $\vartheta_3(x) \to 1$ as $x \to +\infty$.
- `Real.jacobiTheta₃_add_jacobiTheta₄`, `Real.jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two`,
  `Real.jacobiTheta₃_mul_jacobiTheta₄`, `Real.agm_jacobiTheta₃_sq_jacobiTheta₄_sq`: parity
  duplication, Landen--Gauss quadratic duplication laws, and the general AGM--theta identity
  $\mathrm{AGM}(\vartheta_3(x)^2, \vartheta_4(x)^2) = 1$ for all $x > 0$.
- `Real.jacobiTheta₃_one_sq_eq_sqrt_two_mul_jacobiTheta₄_one_sq`,
  `Real.jacobiTheta₃_one_sq_eq_sqrt_two_mul_lemniscateConstant_div_pi`,
  `Real.jacobiTheta₃_one_eq_Gamma_one_fourth`, `Real.jacobiTheta₃_one_eq_Gamma_three_fourths`,
  `Real.riemannPsi_one_eq`: lemniscatic special values of $\vartheta_3(1)$ and $\psi(1)$ in terms
  of Gauss's lemniscate constant $\varpi$, $\Gamma(1/4)$, and $\Gamma(3/4)$.
- `Real.deriv_riemannPsi_one`, `Real.deriv_riemannPsi_one_eq_Gamma_one_fourth`,
  `Real.deriv_riemannPsi_one_eq_Gamma_three_fourths`, `Real.summable_sq_mul_exp_neg_pi_mul_sq_int`,
  `Real.tsum_nat_sq_mul_exp_neg_pi_mul_sq`,
  `Real.tsum_nat_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_one_fourth`,
  `Real.tsum_nat_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_three_fourths`,
  `Real.tsum_int_sq_mul_exp_neg_pi_mul_sq`,
  `Real.tsum_int_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_one_fourth`,
  `Real.tsum_int_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_three_fourths`: exact derivative $\psi'(1)$ and
  second Gaussian moments at $x = 1$ in theta and Gamma forms.
-/

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Real NNReal

namespace Real

/-! ### Alternating Real Jacobi Theta Function $\vartheta_4(x)$ and Limits at $+\infty$ -/

/-- The alternating real Jacobi theta function
$\vartheta_4(x) = \sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2 x}$. -/
def jacobiTheta₄ (x : ℝ) : ℝ :=
  ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)

/-- Definitional unfolding of `Real.jacobiTheta₄`. -/
lemma jacobiTheta₄_def (x : ℝ) :
    jacobiTheta₄ x = ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := rfl

private lemma norm_neg_one_zpow_mul_exp (x : ℝ) (n : ℤ) :
    ‖(-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)‖ =
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := by
  rw [norm_mul, norm_zpow, Real.norm_eq_abs, abs_neg, abs_one, one_zpow, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma summable_norm_exp_int {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ ‖Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)‖ := by
  simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using summable_exp_neg_pi_mul_sq_int hx

private lemma summable_norm_alt_exp_int {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ ‖(-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)‖ := by
  simpa only [norm_neg_one_zpow_mul_exp] using summable_exp_neg_pi_mul_sq_int hx

/-- For every $x > 0$, the alternating Gaussian lattice series
$\sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2 x}$ is summable (in fact, absolutely summable). -/
theorem summable_neg_one_zpow_mul_exp_neg_pi_mul_sq_int {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) :=
  (summable_norm_alt_exp_int hx).of_norm

/-- `HasSum` witness for `Real.jacobiTheta₄` at $x > 0$. -/
theorem hasSum_jacobiTheta₄ {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x))
      (jacobiTheta₄ x) :=
  (summable_neg_one_zpow_mul_exp_neg_pi_mul_sq_int hx).hasSum

/-- Bridge from `Real.jacobiTheta₄` to Mathlib's `jacobiTheta` on the shifted vertical line
$\mathrm{Re}(\tau) = 1$: $(\vartheta_4(x) : \mathbb{C}) = \theta(1 + i x)$ for all
$x \in \mathbb{R}$. -/
theorem ofReal_jacobiTheta₄ (x : ℝ) :
    (jacobiTheta₄ x : ℂ) = jacobiTheta (1 + Complex.I * (x : ℂ)) := by
  rw [jacobiTheta₄_def, Complex.ofReal_tsum, jacobiTheta]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : (n : ℂ) * ((n : ℂ) - 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  have hexp :
      (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (1 + Complex.I * (x : ℂ)) =
        (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          ((-Real.pi * (n : ℝ) ^ 2 * x : ℝ) : ℂ) := by
    push_cast
    linear_combination ((Real.pi : ℂ) * Complex.I) * hm' +
      (Real.pi : ℂ) * (n : ℂ) ^ 2 * (x : ℂ) * Complex.I_sq
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_exp]
  push_cast
  rfl

/-- Strict positivity $\vartheta_4(x) > 0$ for every $x > 0$. -/
theorem jacobiTheta₄_pos {x : ℝ} (hx : 0 < x) : 0 < jacobiTheta₄ x := by
  have hpos := TauCeti.jacobiTheta_one_add_I_mul_pos hx
  rw [← ofReal_jacobiTheta₄ x, Complex.zero_lt_real] at hpos
  exact hpos

/-- Limit $\lim_{x \to +\infty} \psi(x) = 0$. -/
theorem tendsto_riemannPsi_atTop : Tendsto riemannPsi atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := exists_riemannPsi_le_mul_exp zero_lt_one
  refine squeeze_zero' (Eventually.of_forall riemannPsi_nonneg)
    (eventually_atTop.mpr ⟨1, fun x hx ↦ hbound x hx⟩) ?_
  have hmul : Tendsto (fun x : ℝ ↦ -Real.pi * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos)
  simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hmul).const_mul C

/-- Limit $\lim_{x \to +\infty} \vartheta_3(x) = 1$. -/
theorem tendsto_jacobiTheta₃_atTop : Tendsto jacobiTheta₃ atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 + 2 * riemannPsi x) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using (tendsto_riemannPsi_atTop.const_mul 2).const_add 1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx).symm

/-! ### Parity Splitting, Landen--Gauss Duplication Laws, and the AGM--Theta Identity -/

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [zpow_mul]
  norm_num

private lemma neg_one_zpow_two_mul_add_one (k : ℤ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), neg_one_zpow_two_mul]
  norm_num

private lemma neg_one_zpow_sub (a b : ℤ) : (-1 : ℝ) ^ (a - b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  have h : (-1 : ℝ) ^ (-b) = (-1 : ℝ) ^ b := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), h]

private lemma exp_add_sub_sq_eq (x : ℝ) (u v : ℤ) :
    Real.exp (-Real.pi * ((u + v : ℤ) : ℝ) ^ 2 * x) *
        Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * x) =
      Real.exp (-Real.pi * (u : ℝ) ^ 2 * (2 * x)) *
        Real.exp (-Real.pi * (v : ℝ) ^ 2 * (2 * x)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Parity duplication identity: for every $x > 0$,
$\vartheta_3(x) + \vartheta_4(x) = 2\vartheta_3(4x)$. -/
theorem jacobiTheta₃_add_jacobiTheta₄ {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x + jacobiTheta₄ x = 2 * jacobiTheta₃ (4 * x) := by
  have h3 := summable_exp_neg_pi_mul_sq_int hx
  have h4 := summable_neg_one_zpow_mul_exp_neg_pi_mul_sq_int hx
  rw [jacobiTheta₃_def, jacobiTheta₄_def, ← h3.tsum_add h4,
    (h3.add h4).tsum_int_eq_sum_fin_tsum 2, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  have heven :
      (∑' q : ℤ,
        (Real.exp (-Real.pi * ((q * 2 : ℤ) : ℝ) ^ 2 * x) +
          (-1 : ℝ) ^ (q * 2) * Real.exp (-Real.pi * ((q * 2 : ℤ) : ℝ) ^ 2 * x))) =
        2 * jacobiTheta₃ (4 * x) := by
    rw [jacobiTheta₃_def, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [mul_comm q 2, neg_one_zpow_two_mul, one_mul]
    have harg : -Real.pi * ((2 * q : ℤ) : ℝ) ^ 2 * x = -Real.pi * (q : ℝ) ^ 2 * (4 * x) := by
      push_cast
      ring
    rw [harg]
    ring
  have hodd :
      (∑' q : ℤ,
        (Real.exp (-Real.pi * ((q * 2 + 1 : ℤ) : ℝ) ^ 2 * x) +
          (-1 : ℝ) ^ (q * 2 + 1) * Real.exp (-Real.pi * ((q * 2 + 1 : ℤ) : ℝ) ^ 2 * x))) = 0 := by
    rw [← tsum_zero]
    refine tsum_congr fun q ↦ ?_
    rw [mul_comm q 2, neg_one_zpow_two_mul_add_one]
    ring
  rw [heven, hodd, add_zero]

/-- Parity decomposition of $\mathbb{Z} \times \mathbb{Z}$ into pairs $(m, n)$ with $m + n$ even
(`Sum.inl`, parametrized by $(u + v, u - v)$) and pairs with $m + n$ odd (`Sum.inr`, parametrized
by $(u + v + 1, u - v)$). -/
private def intProdParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl (u, v) => (u + v, u - v)
    | .inr (u, v) => (u + v + 1, u - v)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      .inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      .inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv
    | .inl (u, v) => by
      have hmod : (u + v + (u - v)) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
      omega
    | .inr (u, v) => by
      have hmod : (u + v + 1 + (u - v)) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      omega
  right_inv
    | (m, n) => by
      by_cases hmod : (m + n) % 2 = 0
      · simp only [hmod, ↓reduceIte, Prod.mk.injEq]
        omega
      · simp only [hmod, ↓reduceIte, Prod.mk.injEq]
        omega

private lemma tsum_int_prod_parity {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q))) +
        ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) := by
  have hcomp : Summable (F ∘ intProdParityEquiv) :=
    (Equiv.summable_iff intProdParityEquiv).mpr hF
  rw [← intProdParityEquiv.tsum_eq F]
  exact Summable.tsum_sum (hcomp.comp_injective Sum.inl_injective)
    (hcomp.comp_injective Sum.inr_injective)

/-- Landen--Gauss arithmetic-mean duplication identity: for every $x > 0$,
$(\vartheta_3(x)^2 + \vartheta_4(x)^2) / 2 = \vartheta_3(2x)^2$. -/
theorem jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two {x : ℝ} (hx : 0 < x) :
    (jacobiTheta₃ x ^ 2 + jacobiTheta₄ x ^ 2) / 2 = jacobiTheta₃ (2 * x) ^ 2 := by
  have h3 := summable_norm_exp_int hx
  have h4 := summable_norm_alt_exp_int hx
  have h2 := summable_norm_exp_int (mul_pos two_pos hx)
  have h3p := summable_mul_of_summable_norm h3 h3
  have h4p := summable_mul_of_summable_norm h4 h4
  let F : ℤ × ℤ → ℝ := fun p ↦
    (Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * x) * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * x) +
      ((-1 : ℝ) ^ p.1 * Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * x)) *
        ((-1 : ℝ) ^ p.2 * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * x))) / 2
  have hlhs : (jacobiTheta₃ x ^ 2 + jacobiTheta₄ x ^ 2) / 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, sq, jacobiTheta₃_def, jacobiTheta₄_def, tsum_mul_tsum_of_summable_norm h3 h3,
      tsum_mul_tsum_of_summable_norm h4 h4, ← h3p.tsum_add h4p, ← tsum_div_const]
  have heven : (∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q))) = jacobiTheta₃ (2 * x) ^ 2 := by
    rw [sq, jacobiTheta₃_def, tsum_mul_tsum_of_summable_norm h2 h2]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk]
    have hpow : (-1 : ℝ) ^ (u + v) * (-1 : ℝ) ^ (u - v) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        show u + v + (u - v) = 2 * u by ring, neg_one_zpow_two_mul]
    rw [← exp_add_sub_sq_eq x u v]
    linear_combination
      (Real.exp (-Real.pi * ((u + v : ℤ) : ℝ) ^ 2 * x) *
        Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * x) / 2) * hpow
  have hodd : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) = 0 := by
    rw [← tsum_zero]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk]
    have hpow : (-1 : ℝ) ^ (u + v + 1) * (-1 : ℝ) ^ (u - v) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        show u + v + 1 + (u - v) = 2 * u + 1 by ring, neg_one_zpow_two_mul_add_one]
    linear_combination
      (Real.exp (-Real.pi * ((u + v + 1 : ℤ) : ℝ) ^ 2 * x) *
        Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * x) / 2) * hpow
  rw [hlhs, tsum_int_prod_parity ((h3p.add h4p).div_const 2), heven, hodd, add_zero]

/-- Landen--Gauss geometric-mean duplication identity: for every $x > 0$,
$\vartheta_3(x)\,\vartheta_4(x) = \vartheta_4(2x)^2$. -/
theorem jacobiTheta₃_mul_jacobiTheta₄ {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x * jacobiTheta₄ x = jacobiTheta₄ (2 * x) ^ 2 := by
  have h3 := summable_norm_exp_int hx
  have h4 := summable_norm_alt_exp_int hx
  have h2 := summable_norm_alt_exp_int (mul_pos two_pos hx)
  let G : ℤ × ℤ → ℝ := fun p ↦
    Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * x) *
      ((-1 : ℝ) ^ p.2 * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * x))
  have hlhs : jacobiTheta₃ x * jacobiTheta₄ x = ∑' p : ℤ × ℤ, G p := by
    rw [jacobiTheta₃_def, jacobiTheta₄_def]
    exact tsum_mul_tsum_of_summable_norm h3 h4
  have heven : (∑' q : ℤ × ℤ, G (intProdParityEquiv (.inl q))) = jacobiTheta₄ (2 * x) ^ 2 := by
    rw [sq, jacobiTheta₄_def, tsum_mul_tsum_of_summable_norm h2 h2]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [G, intProdParityEquiv, Equiv.coe_fn_mk]
    have hmul :
        Real.exp (-Real.pi * ((u + v : ℤ) : ℝ) ^ 2 * x) *
            ((-1 : ℝ) ^ (u - v) * Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * x)) =
          (-1 : ℝ) ^ (u - v) *
            (Real.exp (-Real.pi * ((u + v : ℤ) : ℝ) ^ 2 * x) *
              Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * x)) := by ring
    rw [hmul, neg_one_zpow_sub, exp_add_sub_sq_eq]
    ring
  have hodd : ∑' q : ℤ × ℤ, G (intProdParityEquiv (.inr q)) = 0 := by
    let swap : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q ↦ (q.1, -q.2 - 1)
        invFun := fun q ↦ (q.1, -q.2 - 1)
        left_inv := fun ⟨_, _⟩ ↦ by simp only [Prod.mk.injEq, true_and]; omega
        right_inv := fun ⟨_, _⟩ ↦ by simp only [Prod.mk.injEq, true_and]; omega }
    have hneg :
        ∑' q : ℤ × ℤ, G (intProdParityEquiv (.inr q)) =
          -(∑' q : ℤ × ℤ, G (intProdParityEquiv (.inr q))) := by
      conv_lhs => rw [← swap.tsum_eq (fun q ↦ G (intProdParityEquiv (.inr q)))]
      rw [← tsum_neg]
      refine tsum_congr fun ⟨u, v⟩ ↦ ?_
      simp only [G, intProdParityEquiv, swap, Equiv.coe_fn_mk]
      have h1 : u + (-v - 1) + 1 = u - v := by ring
      have h2 : u - (-v - 1) = u + v + 1 := by ring
      have hsign : (-1 : ℝ) ^ (u + v + 1) = -((-1 : ℝ) ^ (u - v)) := by
        rw [show u + v + 1 = (u - v) + (2 * v + 1) by ring,
          zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), neg_one_zpow_two_mul_add_one]
        ring
      rw [h1, h2, hsign]
      ring
    linarith
  rw [hlhs, tsum_int_prod_parity (summable_mul_of_summable_norm h3 h4), heven, hodd, add_zero]

/-- **Gauss's AGM--theta identity**: for every $x > 0$,
$\mathrm{AGM}(\vartheta_3(x)^2, \vartheta_4(x)^2) = 1$. -/
theorem agm_jacobiTheta₃_sq_jacobiTheta₄_sq {x : ℝ} (hx : 0 < x) :
    NNReal.agm (jacobiTheta₃ x ^ 2).toNNReal (jacobiTheta₄ x ^ 2).toNNReal = 1 := by
  let a : ℝ → ℝ≥0 := fun y ↦ (jacobiTheta₃ y ^ 2).toNNReal
  let b : ℝ → ℝ≥0 := fun y ↦ (jacobiTheta₄ y ^ 2).toNNReal
  have ha_coe : ∀ y : ℝ, (a y : ℝ) = jacobiTheta₃ y ^ 2 := fun y ↦
    Real.coe_toNNReal _ (sq_nonneg _)
  have hb_coe : ∀ y : ℝ, (b y : ℝ) = jacobiTheta₄ y ^ 2 := fun y ↦
    Real.coe_toNNReal _ (sq_nonneg _)
  have hstep : ∀ {y : ℝ}, 0 < y →
      (NNReal.sqrt (a y * b y), (a y + b y) / 2) = (b (2 * y), a (2 * y)) := by
    intro y hy
    ext
    · simp only [Real.coe_sqrt, NNReal.coe_mul, ha_coe, hb_coe]
      rw [← mul_pow, Real.sqrt_sq (mul_pos (jacobiTheta₃_pos hy) (jacobiTheta₄_pos hy)).le,
        jacobiTheta₃_mul_jacobiTheta₄ hy]
    · simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, ha_coe, hb_coe]
      exact jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two hy
  have hseq : ∀ n : ℕ,
      NNReal.agmSequences (a x) (b x) n =
        (b ((2 : ℝ) ^ (n + 1) * x), a ((2 : ℝ) ^ (n + 1) * x)) := by
    intro n
    induction n with
    | zero =>
      simpa only [NNReal.agmSequences_zero, zero_add, pow_one] using hstep hx
    | succ n ih =>
      rw [NNReal.agmSequences_succ', ih]
      have hy : 0 < (2 : ℝ) ^ (n + 1) * x := by positivity
      have hmul : 2 * ((2 : ℝ) ^ (n + 1) * x) = (2 : ℝ) ^ (n + 2) * x := by
        rw [pow_succ']
        ring
      rw [mul_comm (b _), add_comm (b _), hstep hy, hmul]
  have hlim_arg : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * x) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    exact (hpow.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hx
  have hlim_real : Tendsto (fun n : ℕ ↦ jacobiTheta₃ ((2 : ℝ) ^ (n + 1) * x) ^ 2) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, one_pow] using (tendsto_jacobiTheta₃_atTop.comp hlim_arg).pow 2
  have hlim_nnreal : Tendsto (fun n : ℕ ↦ (NNReal.agmSequences (a x) (b x) n).2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ a ((2 : ℝ) ^ (n + 1) * x)) atTop (𝓝 1) := by
      simpa only [a, Real.toNNReal_one, Function.comp_def] using
        (continuous_real_toNNReal.tendsto 1).comp hlim_real
    refine h1.congr fun n ↦ ?_
    rw [hseq n]
  exact tendsto_nhds_unique NNReal.tendsto_agmSequences_snd_agm hlim_nnreal

/-! ### Lemniscatic Special Values of $\vartheta_3(1)$ and $\psi(1)$ -/

/-- Lemniscatic ratio at $x = 1$: $\vartheta_3(1)^2 = \sqrt{2}\,\vartheta_4(1)^2$. -/
theorem jacobiTheta₃_one_sq_eq_sqrt_two_mul_jacobiTheta₄_one_sq :
    jacobiTheta₃ 1 ^ 2 = Real.sqrt 2 * jacobiTheta₄ 1 ^ 2 := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h3_half : jacobiTheta₃ (1 / 2) = Real.sqrt 2 * jacobiTheta₃ 2 :=
    jacobiTheta₃_inv two_pos
  have hsum_half : jacobiTheta₃ (1 / 2) + jacobiTheta₄ (1 / 2) = 2 * jacobiTheta₃ 2 := by
    simpa only [show (4 : ℝ) * (1 / 2) = 2 by norm_num] using
      jacobiTheta₃_add_jacobiTheta₄ hhalf_pos
  have h4_half : jacobiTheta₄ (1 / 2) = (2 - Real.sqrt 2) * jacobiTheta₃ 2 := by
    linarith
  have h3_one : jacobiTheta₃ 1 ^ 2 = (jacobiTheta₃ (1 / 2) ^ 2 + jacobiTheta₄ (1 / 2) ^ 2) / 2 := by
    simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
      (jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two hhalf_pos).symm
  have h4_one : jacobiTheta₄ 1 ^ 2 = jacobiTheta₃ (1 / 2) * jacobiTheta₄ (1 / 2) := by
    simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
      (jacobiTheta₃_mul_jacobiTheta₄ hhalf_pos).symm
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [h3_one, h4_one, h3_half, h4_half]
  linear_combination (Real.sqrt 2 - 1) * jacobiTheta₃ 2 ^ 2 * hsq2

/-- Lemniscatic evaluation of $\vartheta_3(1)^2$ in terms of Gauss's lemniscate constant $\varpi$:
$\vartheta_3(1)^2 = \sqrt{2}\,\varpi / \pi$. -/
theorem jacobiTheta₃_one_sq_eq_sqrt_two_mul_lemniscateConstant_div_pi :
    jacobiTheta₃ 1 ^ 2 = Real.sqrt 2 * TauCeti.Real.lemniscateConstant / Real.pi := by
  have hratio_nn :
      (jacobiTheta₃ 1 ^ 2).toNNReal = NNReal.sqrt 2 * (jacobiTheta₄ 1 ^ 2).toNNReal := by
    ext
    simp only [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_mul, Real.coe_sqrt,
      NNReal.coe_ofNat]
    exact jacobiTheta₃_one_sq_eq_sqrt_two_mul_jacobiTheta₄_one_sq
  have hagm := agm_jacobiTheta₃_sq_jacobiTheta₄_sq zero_lt_one
  rw [hratio_nn, NNReal.agm_comm] at hagm
  have hmul_nn : (jacobiTheta₄ 1 ^ 2).toNNReal * NNReal.agm 1 (NNReal.sqrt 2) = 1 := by
    calc
      (jacobiTheta₄ 1 ^ 2).toNNReal * NNReal.agm 1 (NNReal.sqrt 2)
        = NNReal.agm ((jacobiTheta₄ 1 ^ 2).toNNReal * 1)
            ((jacobiTheta₄ 1 ^ 2).toNNReal * NNReal.sqrt 2) :=
          NNReal.agm_mul_distrib.symm
      _ = NNReal.agm (jacobiTheta₄ 1 ^ 2).toNNReal
            (NNReal.sqrt 2 * (jacobiTheta₄ 1 ^ 2).toNNReal) := by
          rw [mul_one, mul_comm]
      _ = 1 := hagm
  have hmul_real :
      jacobiTheta₄ 1 ^ 2 * (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) = 1 := by
    have h := congr_arg (fun z : ℝ≥0 ↦ (z : ℝ)) hmul_nn
    simpa only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_one] using h
  have hM_pos : (0 : ℝ) < NNReal.agm 1 (NNReal.sqrt 2) :=
    NNReal.coe_pos.mpr (NNReal.agm_pos one_pos (NNReal.sqrt_pos.mpr two_pos))
  rw [jacobiTheta₃_one_sq_eq_sqrt_two_mul_jacobiTheta₄_one_sq,
    TauCeti.Real.lemniscateConstant_eq_pi_div_agm]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM_ne : (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) ≠ 0 := hM_pos.ne'
  field_simp [hpi_ne, hM_ne]
  exact hmul_real

/-- Closed-form Gamma evaluation of $\vartheta_3(1)$:
$\vartheta_3(1) = \Gamma(1/4) / (\sqrt{2}\,\pi^{3/4})$. -/
theorem jacobiTheta₃_one_eq_Gamma_one_fourth :
    jacobiTheta₃ 1 = Real.Gamma (1 / 4) / (Real.sqrt 2 * Real.pi ^ ((3 : ℝ) / 4)) := by
  have hpos_lhs : 0 ≤ jacobiTheta₃ 1 := (jacobiTheta₃_pos zero_lt_one).le
  have hΓ_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpos_rhs : 0 ≤ Real.Gamma (1 / 4) / (Real.sqrt 2 * Real.pi ^ ((3 : ℝ) / 4)) := by positivity
  refine (sq_eq_sq₀ hpos_lhs hpos_rhs).mp ?_
  rw [jacobiTheta₃_one_sq_eq_sqrt_two_mul_lemniscateConstant_div_pi,
    TauCeti.Real.lemniscateConstant_eq_Gamma, Real.sqrt_mul zero_le_two]
  have hpi34_sq : (Real.pi ^ ((3 : ℝ) / 4)) ^ 2 = Real.pi * Real.sqrt Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpi_pos.le, Real.sqrt_eq_rpow]
    conv_rhs => lhs; rw [← Real.rpow_one Real.pi]
    rw [← Real.rpow_add hpi_pos]
    norm_num
  rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, hpi34_sq]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi_pos
  field_simp [hsqrt2_ne, hsqrtpi_ne, hpi_pos.ne']

/-- Equivalent Gamma evaluation of $\vartheta_3(1)$ via Euler's reflection formula:
$\vartheta_3(1) = \pi^{1/4} / \Gamma(3/4)$. -/
theorem jacobiTheta₃_one_eq_Gamma_three_fourths :
    jacobiTheta₃ 1 = Real.pi ^ ((1 : ℝ) / 4) / Real.Gamma (3 / 4) := by
  rw [jacobiTheta₃_one_eq_Gamma_one_fourth]
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
    rw [h]
    field_simp
    exact (Real.sq_sqrt zero_le_two).symm
  have hpi_mul : Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4) = Real.pi := by
    rw [← Real.rpow_add Real.pi_pos]
    norm_num
  have hΓ34_ne : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpi34_ne : Real.pi ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [div_eq_div_iff (mul_ne_zero hsqrt2_ne hpi34_ne) hΓ34_ne, hrefl]
  linear_combination Real.sqrt 2 * hpi_mul.symm

/-- Closed-form Gamma evaluation of Riemann's $\psi(1)$:
$\psi(1) = \bigl(\Gamma(1/4) / (\sqrt{2}\,\pi^{3/4}) - 1\bigr) / 2$. -/
theorem riemannPsi_one_eq :
    riemannPsi 1 = (Real.Gamma (1 / 4) / (Real.sqrt 2 * Real.pi ^ ((3 : ℝ) / 4)) - 1) / 2 := by
  rw [riemannPsi_eq_jacobiTheta₃_sub_one_div_two zero_lt_one, jacobiTheta₃_one_eq_Gamma_one_fourth]

/-! ### Exact Second Gaussian Moment at $x = 1$ -/

/-- Exact first derivative of Riemann's $\psi$ at the modular fixed point $x = 1$:
$\psi'(1) = -\frac{1}{8}\vartheta_3(1)$. -/
theorem deriv_riemannPsi_one : deriv riemannPsi 1 = -(1 / 8 : ℝ) * jacobiTheta₃ 1 := by
  have hinv := deriv_riemannPsi_inv zero_lt_one
  have htheta := jacobiTheta₃_eq_one_add_two_mul_riemannPsi zero_lt_one
  simp only [div_one, one_pow, Real.sqrt_one, mul_one, neg_mul, one_mul] at hinv
  linarith

/-- Gamma evaluation of $\psi'(1)$ in terms of $\Gamma(1/4)$:
$\psi'(1) = -\Gamma(1/4) / (8\sqrt{2}\,\pi^{3/4})$. -/
theorem deriv_riemannPsi_one_eq_Gamma_one_fourth :
    deriv riemannPsi 1 = -Real.Gamma (1 / 4) / (8 * Real.sqrt 2 * Real.pi ^ ((3 : ℝ) / 4)) := by
  rw [deriv_riemannPsi_one, jacobiTheta₃_one_eq_Gamma_one_fourth]
  ring

/-- Gamma evaluation of $\psi'(1)$ in terms of $\Gamma(3/4)$:
$\psi'(1) = -\pi^{1/4} / (8\,\Gamma(3/4))$. -/
theorem deriv_riemannPsi_one_eq_Gamma_three_fourths :
    deriv riemannPsi 1 = -Real.pi ^ ((1 : ℝ) / 4) / (8 * Real.Gamma (3 / 4)) := by
  rw [deriv_riemannPsi_one, jacobiTheta₃_one_eq_Gamma_three_fourths]
  ring

/-- Exact second Gaussian moment over positive integers at $x = 1$:
$\sum_{n = 0}^{\infty} (n + 1)^2 e^{-\pi (n + 1)^2} = \vartheta_3(1) / (8\pi)$. -/
theorem tsum_nat_sq_mul_exp_neg_pi_mul_sq :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) =
      jacobiTheta₃ 1 / (8 * Real.pi) := by
  have hderiv := deriv_riemannPsi_eq_tsum zero_lt_one
  simp only [mul_one] at hderiv
  rw [deriv_riemannPsi_one] at hderiv
  apply mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero)
  rw [← hderiv]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]

/-- Gamma evaluation of the positive-integer second Gaussian moment at $x = 1$ in terms of
$\Gamma(1/4)$:
$\sum_{n = 0}^{\infty} (n + 1)^2 e^{-\pi (n + 1)^2} = \Gamma(1/4) / (8\sqrt{2}\,\pi^{7/4})$. -/
theorem tsum_nat_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_one_fourth :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) =
      Real.Gamma (1 / 4) / (8 * Real.sqrt 2 * Real.pi ^ ((7 : ℝ) / 4)) := by
  rw [tsum_nat_sq_mul_exp_neg_pi_mul_sq, jacobiTheta₃_one_eq_Gamma_one_fourth]
  have hpi_pow : Real.pi ^ ((3 : ℝ) / 4) * Real.pi = Real.pi ^ ((7 : ℝ) / 4) := by
    conv_lhs => rhs; rw [← Real.rpow_one Real.pi]
    rw [← Real.rpow_add Real.pi_pos]
    norm_num
  rw [div_div]
  congr 1
  linear_combination 8 * Real.sqrt 2 * hpi_pow

/-- Gamma evaluation of the positive-integer second Gaussian moment at $x = 1$ in terms of
$\Gamma(3/4)$:
$\sum_{n = 0}^{\infty} (n + 1)^2 e^{-\pi (n + 1)^2} = 1 / (8\pi^{3/4}\Gamma(3/4))$. -/
theorem tsum_nat_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_three_fourths :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) =
      1 / (8 * Real.pi ^ ((3 : ℝ) / 4) * Real.Gamma (3 / 4)) := by
  rw [tsum_nat_sq_mul_exp_neg_pi_mul_sq, jacobiTheta₃_one_eq_Gamma_three_fourths]
  have hpi_pow : Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 4) = Real.pi := by
    rw [← Real.rpow_add Real.pi_pos]
    norm_num
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi34_ne : Real.pi ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hΓ34_ne : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [div_div, div_eq_div_iff (mul_ne_zero hΓ34_ne (mul_ne_zero (by norm_num) hpi_ne))
    (mul_ne_zero (mul_ne_zero (by norm_num) hpi34_ne) hΓ34_ne)]
  linear_combination 8 * Real.Gamma (3 / 4) * hpi_pow

/-- Summability of the bilateral second Gaussian moment series
$\sum_{n \in \mathbb{Z}} n^2 e^{-\pi n^2 x}$ for every $x > 0$. -/
theorem summable_sq_mul_exp_neg_pi_mul_sq_int {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := by
  have hnat :
      Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hx).congr fun n ↦ by
      simp only [Nat.cast_add, Nat.cast_one]
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
  exact hnat.congr fun n ↦ by simp only [Int.cast_neg, Int.cast_natCast, neg_sq]

/-- Exact bilateral second Gaussian moment over $\mathbb{Z}$ at $x = 1$:
$\sum_{n \in \mathbb{Z}} n^2 e^{-\pi n^2} = \vartheta_3(1) / (4\pi)$. -/
theorem tsum_int_sq_mul_exp_neg_pi_mul_sq :
    ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2) =
      jacobiTheta₃ 1 / (4 * Real.pi) := by
  let f : ℤ → ℝ := fun n ↦ (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2)
  have hf_even : f.Even := fun n ↦ by
    simp only [f, Int.cast_neg, neg_sq]
  have hf_sum : Summable f := by
    simpa only [f, mul_one] using summable_sq_mul_exp_neg_pi_mul_sq_int zero_lt_one
  have hpnat :
      (∑' n : ℕ+, f (n : ℤ)) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← (Equiv.pnatEquivNat.symm).tsum_eq (fun n : ℕ+ ↦ f (n : ℤ))]
    refine tsum_congr fun n ↦ ?_
    simp only [f, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Int.cast_natCast]
  have hsplit : ∑' n : ℤ, f n = f 0 + 2 * ∑' n : ℕ+, f (n : ℤ) := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
      tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hf_sum
  calc
    ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2)
      = f 0 + 2 * ∑' n : ℕ+, f (n : ℤ) := hsplit
    _ = 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [hpnat]
        simp only [f, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, zero_add]
    _ = 2 * (jacobiTheta₃ 1 / (8 * Real.pi)) := by rw [tsum_nat_sq_mul_exp_neg_pi_mul_sq]
    _ = jacobiTheta₃ 1 / (4 * Real.pi) := by ring

/-- Gamma evaluation of the bilateral second Gaussian moment at $x = 1$ in terms of $\Gamma(1/4)$:
$\sum_{n \in \mathbb{Z}} n^2 e^{-\pi n^2} = \Gamma(1/4) / (4\sqrt{2}\,\pi^{7/4})$. -/
theorem tsum_int_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_one_fourth :
    ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2) =
      Real.Gamma (1 / 4) / (4 * Real.sqrt 2 * Real.pi ^ ((7 : ℝ) / 4)) := by
  have h := tsum_nat_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_one_fourth
  rw [tsum_nat_sq_mul_exp_neg_pi_mul_sq] at h
  rw [tsum_int_sq_mul_exp_neg_pi_mul_sq]
  linear_combination 2 * h

/-- Gamma evaluation of the bilateral second Gaussian moment at $x = 1$ in terms of $\Gamma(3/4)$:
$\sum_{n \in \mathbb{Z}} n^2 e^{-\pi n^2} = 1 / (4\pi^{3/4}\Gamma(3/4))$. -/
theorem tsum_int_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_three_fourths :
    ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2) =
      1 / (4 * Real.pi ^ ((3 : ℝ) / 4) * Real.Gamma (3 / 4)) := by
  have h := tsum_nat_sq_mul_exp_neg_pi_mul_sq_eq_Gamma_three_fourths
  rw [tsum_nat_sq_mul_exp_neg_pi_mul_sq] at h
  rw [tsum_int_sq_mul_exp_neg_pi_mul_sq]
  linear_combination 2 * h

end Real

end
