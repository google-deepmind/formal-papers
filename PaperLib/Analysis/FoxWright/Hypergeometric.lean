module

public import PaperLib.Analysis.FoxWright.GeneralizedWright
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.IncompleteWright
public import PaperLib.Analysis.SpecialFunctions.Racah

/-!
# Fox--Wright, Wright--Maitland Bessel, and Hypergeometric Bridges

Establishes exact bridges linking `Complex.genWright` (`GeneralizedWright`), `Complex.foxWright`
(`IncompleteWright`), `Complex.wright` / `Real.wright` (`Wright`), the Wright--Maitland
generalized Bessel function $J_\nu^\mu(z)$, classical Bessel functions `Complex.besselJ` and
`Real.besselJ`, `Hypergeometric.generalized` (${}_p F_q$), and Gauss's ordinary hypergeometric
function `₂F₁` via rising-Pochhammer duplication.

## Main declarations

* `Complex.genWright_eq_foxWright`: equivalence between `GeneralizedWright.Complex.genWright` and
  `IncompleteWright.Complex.foxWright`.
* `Complex.wrightBessel`, `Real.wrightBessel`, `Complex.wrightBessel_def`, `Real.wrightBessel_def`,
  `Complex.ofReal_wrightBessel`, `Complex.wrightBessel_eq_wright`, `Real.wrightBessel_eq_wright`,
  `Complex.wrightBessel_eq_genWright`, `Real.wrightBessel_eq_genWright`,
  `Complex.wrightBessel_zero`,
  `Real.wrightBessel_zero`, `Complex.summable_norm_wrightBessel_term`,
  `Complex.hasSum_wrightBessel`, `Complex.analyticOnNhd_wrightBessel_univ`,
  `Complex.differentiable_wrightBessel`, `Complex.besselJ_eq_cpow_mul_wrightBessel`,
  `Real.besselJ_eq_rpow_mul_wrightBessel`: the complex and real Wright--Maitland generalized Bessel
  functions, entirety for $\mu > -1$, and Bessel $J_\nu$ specializations.
* `Complex.genWrightTerm_ones_eq_generalizedCoeff`, `Complex.genWright_ones_eq_generalized`,
  `Complex.ascPochhammer_eval_two_mul`, `Complex.genWright_two_one_eq_ordinaryHypergeometric`,
  `Complex.genWright_two_half_eq_ordinaryHypergeometric`,
  `Complex.genWright_two_three_halves_eq_ordinaryHypergeometric`: generalized hypergeometric
  ${}_p F_q$ reduction and Legendre-duplication ${}_1\Psi_1 \to {}_2 F_1$ bridges.

## References

* S A Dar, M Kamarujjama, R B Paris, *A note on a generalisation of a definite integral
  involving the Bessel function of the first kind*, arXiv:2205.03161 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Real

/-! ### Part 1: Generalized-to-Incomplete Fox--Wright Bridge and Wright--Maitland Bessel -/

namespace Complex

/-- Identification between `GeneralizedWright.Complex.genWright` and
`IncompleteWright.Complex.foxWright`. -/
theorem genWright_eq_foxWright (p q : ℕ) (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) :
    genWright p q a α b β z = foxWright (fun i ↦ (a i, α i)) (fun j ↦ (b j, β j)) z := by
  rw [genWright_def, foxWright_eq_tsum_div]

/-- Complex Wright--Maitland generalized Bessel function
$J_\nu^\mu(z) = \sum_{k=0}^\infty \frac{(-z)^k}{k!\,\Gamma(\nu + 1 + \mu k)}$. -/
@[pp_nodot]
def wrightBessel (ν : ℂ) (μ : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-z) ^ k / ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + (μ : ℂ) * k))

/-- Definitional unfolding of `Complex.wrightBessel`. -/
lemma wrightBessel_def (ν : ℂ) (μ : ℝ) (z : ℂ) :
    wrightBessel ν μ z =
      ∑' k : ℕ, (-z) ^ k / ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + (μ : ℂ) * k)) := by
  rfl

/-- Reduction of `Complex.wrightBessel` to `Complex.wright`:
$J_\nu^\mu(z) = W_{\mu, \nu + 1}(-z)$. -/
theorem wrightBessel_eq_wright (ν : ℂ) (μ : ℝ) (z : ℂ) :
    wrightBessel ν μ z = wright μ (ν + 1) (-z) := by
  rw [wrightBessel_def, wright_def]
  exact tsum_congr fun k ↦ by rw [add_comm ((μ : ℂ) * k) (ν + 1)]

/-- Reduction of `Complex.wrightBessel` to `Complex.genWright`. -/
theorem wrightBessel_eq_genWright (ν : ℂ) (μ : ℝ) (z : ℂ) :
    wrightBessel ν μ z = genWright 0 1 ![] ![] ![ν + 1] ![μ] (-z) := by
  rw [wrightBessel_eq_wright, genWright_zero_one_eq_wright]

/-- Origin evaluation `Complex.wrightBessel ν μ 0 = (Γ (ν + 1))⁻¹`. -/
@[simp, grind =]
theorem wrightBessel_zero (ν : ℂ) (μ : ℝ) :
    wrightBessel ν μ 0 = (Complex.Gamma (ν + 1))⁻¹ := by
  rw [wrightBessel_eq_wright, neg_zero, wright_zero]

/-- For `-1 < μ`, the general term of `Complex.wrightBessel ν μ z` is norm-summable. -/
theorem summable_norm_wrightBessel_term {μ : ℝ} (hμ : -1 < μ) (ν z : ℂ) :
    Summable fun k : ℕ ↦
      ‖(-z) ^ k / ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + (μ : ℂ) * k))‖ := by
  refine (summable_norm_wright_term hμ (ν + 1) (-z)).congr fun k ↦ ?_
  rw [add_comm ((μ : ℂ) * k) (ν + 1)]

/-- For `-1 < μ`, the Wright--Maitland series sums to `Complex.wrightBessel ν μ z`. -/
theorem hasSum_wrightBessel {μ : ℝ} (hμ : -1 < μ) (ν z : ℂ) :
    HasSum (fun k : ℕ ↦ (-z) ^ k / ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + (μ : ℂ) * k)))
      (wrightBessel ν μ z) :=
  (summable_norm_wrightBessel_term hμ ν z).of_norm.hasSum

/-- For `-1 < μ`, `Complex.wrightBessel ν μ` is entire analytic on `ℂ`. -/
theorem analyticOnNhd_wrightBessel_univ {μ : ℝ} (hμ : -1 < μ) (ν : ℂ) :
    AnalyticOnNhd ℂ (wrightBessel ν μ) Set.univ := fun z _ ↦ by
  have hfun : wrightBessel ν μ = fun w : ℂ ↦ wright μ (ν + 1) (-w) :=
    funext (wrightBessel_eq_wright ν μ)
  rw [hfun]
  exact (analyticOnNhd_wright hμ (ν + 1) (-z) (Set.mem_univ _)).comp analyticAt_id.neg

/-- For `-1 < μ`, `Complex.wrightBessel ν μ` is complex differentiable everywhere on `ℂ`. -/
theorem differentiable_wrightBessel {μ : ℝ} (hμ : -1 < μ) (ν : ℂ) :
    Differentiable ℂ (wrightBessel ν μ) :=
  fun z ↦ (analyticOnNhd_wrightBessel_univ hμ ν z (Set.mem_univ z)).differentiableAt

/-- Classical Bessel bridge $J_\nu(z) = (z / 2)^\nu J_\nu^1((z / 2)^2)$. -/
theorem besselJ_eq_cpow_mul_wrightBessel (ν z : ℂ) :
    besselJ ν z = (z / 2) ^ ν * wrightBessel ν 1 ((z / 2) ^ 2) := by
  rw [besselJ_def]; dsimp only; congr 1
  rw [← (hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) (-(z / 2) ^ 2)).tsum_eq,
    wrightBessel_def]
  exact tsum_congr fun k ↦ by
    rw [regularizedHGFunCoeff_zero_singleton, ofReal_one, one_mul, inv_mul_eq_div]

end Complex

namespace Real

/-- Real Wright--Maitland generalized Bessel function
$J_\nu^\mu(x) = \sum_{k=0}^\infty \frac{(-x)^k}{k!\,\Gamma(\nu + 1 + \mu k)}$. -/
@[pp_nodot]
def wrightBessel (ν μ x : ℝ) : ℝ :=
  ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * Real.Gamma (ν + 1 + μ * k))

/-- Definitional unfolding of `Real.wrightBessel`. -/
lemma wrightBessel_def (ν μ x : ℝ) :
    wrightBessel ν μ x =
      ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * Real.Gamma (ν + 1 + μ * k)) := by rfl

/-- Reduction of `Real.wrightBessel` to `Real.wright`:
$J_\nu^\mu(x) = W_{\mu, \nu + 1}(-x)$. -/
theorem wrightBessel_eq_wright (ν μ x : ℝ) :
    wrightBessel ν μ x = wright μ (ν + 1) (-x) := by
  rw [wrightBessel_def, wright_def]
  exact tsum_congr fun k ↦ by rw [add_comm (μ * k) (ν + 1)]

/-- Reduction of `Real.wrightBessel` to `Real.genWright`. -/
theorem wrightBessel_eq_genWright (ν μ x : ℝ) :
    wrightBessel ν μ x = genWright 0 1 ![] ![] ![ν + 1] ![μ] (-x) := by
  rw [wrightBessel_eq_wright, genWright_zero_one_eq_wright]

/-- Real origin evaluation `Real.wrightBessel ν μ 0 = (Real.Gamma (ν + 1))⁻¹`. -/
@[simp, grind =]
theorem wrightBessel_zero (ν μ : ℝ) :
    wrightBessel ν μ 0 = (Real.Gamma (ν + 1))⁻¹ := by
  rw [wrightBessel_eq_wright, neg_zero, wright_zero]

end Real

namespace Complex

/-- Real coercion identity `(Real.wrightBessel ν μ x : ℂ) = Complex.wrightBessel ν μ x`. -/
@[simp, norm_cast]
theorem ofReal_wrightBessel (ν μ x : ℝ) :
    (Real.wrightBessel ν μ x : ℂ) = wrightBessel (ν : ℂ) μ (x : ℂ) := by
  rw [Real.wrightBessel_eq_wright, wrightBessel_eq_wright, ofReal_wright, ofReal_add,
    ofReal_one, ofReal_neg]

end Complex

namespace Real

/-- Real Bessel bridge $J_\nu(x) = (x / 2)^\nu J_\nu^1((x / 2)^2)$ for $x \ge 0$. -/
theorem besselJ_eq_rpow_mul_wrightBessel (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselJ ν x = (x / 2) ^ ν * wrightBessel ν 1 ((x / 2) ^ 2) := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_besselJ_of_nonneg ν hx, Complex.besselJ_eq_cpow_mul_wrightBessel,
    Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_wrightBessel]
  push_cast; rfl

end Real

/-! ### Part 2: Generalized Hypergeometric and Legendre-Duplication Bridges -/

namespace Complex

private lemma gamma_add_nat_eq_mul_ascPochhammer {w : ℂ} (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) (k : ℕ) :
    Complex.Gamma (w + (k : ℂ)) = Complex.Gamma w * (ascPochhammer ℂ k).eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℂ) ≠ 0 := fun h ↦ hw k (eq_neg_of_add_eq_zero_left h)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one (w + k) hwk, ih,
      ascPochhammer_succ_eval]; ring

/-- Termwise generalized hypergeometric reduction for unit step vectors away from Gamma poles. -/
theorem genWrightTerm_ones_eq_generalizedCoeff {p q : ℕ} {a : Fin p → ℂ} {b : Fin q → ℂ}
    (ha : ∀ i (m : ℕ), a i ≠ -(m : ℂ)) (hb : ∀ j (m : ℕ), b j ≠ -(m : ℂ)) (z : ℂ) (k : ℕ) :
    ((∏ i : Fin p, Complex.Gamma (a i + (k : ℂ))) /
        (∏ j : Fin q, Complex.Gamma (b j + (k : ℂ)))) * (z ^ k / (k.factorial : ℂ)) =
      ((∏ i, Complex.Gamma (a i)) / (∏ j, Complex.Gamma (b j))) *
        Hypergeometric.generalizedCoeff a b z k := by
  have hnum : (∏ i : Fin p, Complex.Gamma (a i + (k : ℂ))) =
      (∏ i : Fin p, Complex.Gamma (a i)) * ∏ i : Fin p, (ascPochhammer ℂ k).eval (a i) :=
    (prod_congr rfl fun i _ ↦ gamma_add_nat_eq_mul_ascPochhammer (ha i) k).trans prod_mul_distrib
  have hden : (∏ j : Fin q, Complex.Gamma (b j + (k : ℂ))) =
      (∏ j : Fin q, Complex.Gamma (b j)) * ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j) :=
    (prod_congr rfl fun j _ ↦ gamma_add_nat_eq_mul_ascPochhammer (hb j) k).trans prod_mul_distrib
  rw [Hypergeometric.generalizedCoeff_def, hnum, hden]; ring

/-- Generalized hypergeometric bridge for unit step vectors away from nonpositive integer poles. -/
theorem genWright_ones_eq_generalized {p q : ℕ} {a : Fin p → ℂ} {b : Fin q → ℂ}
    (ha : ∀ i (m : ℕ), a i ≠ -(m : ℂ)) (hb : ∀ j (m : ℕ), b j ≠ -(m : ℂ)) (z : ℂ) :
    genWright p q a (fun _ ↦ 1) b (fun _ ↦ 1) z =
      ((∏ i, Complex.Gamma (a i)) / (∏ j, Complex.Gamma (b j))) *
        Hypergeometric.generalized a b z := by
  rw [genWright_def, Hypergeometric.generalized_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    simp only [ofReal_one, one_mul]
    exact genWrightTerm_ones_eq_generalizedCoeff ha hb z k

/-- Rising-Pochhammer duplication `(θ)_{2k} = 4^k * (θ / 2)_k * (θ / 2 + 1 / 2)_k` over `ℂ`. -/
theorem ascPochhammer_eval_two_mul (θ : ℂ) (k : ℕ) : (ascPochhammer ℂ (2 * k)).eval θ =
    (4 : ℂ) ^ k * (ascPochhammer ℂ k).eval (θ / 2) * (ascPochhammer ℂ k).eval (θ / 2 + 1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    push_cast; ring

private lemma gamma_one_half_eq_sqrt_pi : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
  have hdup := Complex.Gamma_mul_Gamma_add_half (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by ring,
    sub_self, cpow_zero, Complex.Gamma_one, mul_one, one_mul, one_mul] at hdup
  exact hdup

/-- Step-`(2, 1)` duplication bridge reducing `genWright 1 1 ![a₀] ![2] ![b₀] ![1] (z / 4)` to
`₂F₁`. -/
theorem genWright_two_one_eq_ordinaryHypergeometric {a₀ b₀ : ℂ}
    (ha : ∀ m : ℕ, a₀ ≠ -(m : ℂ)) (hb : ∀ m : ℕ, b₀ ≠ -(m : ℂ)) (z : ℂ) :
    genWright 1 1 ![a₀] ![2] ![b₀] ![1] (z / 4) =
      (Complex.Gamma a₀ / Complex.Gamma b₀) * ₂F₁ (a₀ / 2) (a₀ / 2 + 1 / 2) b₀ z := by
  rw [genWright_def, ← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    Hypergeometric.generalized_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have h4_ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hnum : Complex.Gamma (a₀ + ((2 : ℝ) : ℂ) * (k : ℂ)) =
      Complex.Gamma a₀ * ((4 : ℂ) ^ k * (ascPochhammer ℂ k).eval (a₀ / 2) *
        (ascPochhammer ℂ k).eval (a₀ / 2 + 1 / 2)) := by
    rw [ofReal_ofNat, show 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; ring,
      gamma_add_nat_eq_mul_ascPochhammer ha (2 * k), ascPochhammer_eval_two_mul]
  have hden : Complex.Gamma (b₀ + ((1 : ℝ) : ℂ) * (k : ℂ)) =
      Complex.Gamma b₀ * (ascPochhammer ℂ k).eval b₀ := by
    rw [ofReal_one, one_mul]; exact gamma_add_nat_eq_mul_ascPochhammer hb k
  rw [Fin.prod_univ_one, Fin.prod_univ_one, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hnum, hden, div_pow]; field_simp [h4_ne]

/-- Legendre-duplication `${}_1\Psi_1 \to {}_2 F_1$` bridge at lower parameter `1 / 2`. -/
theorem genWright_two_half_eq_ordinaryHypergeometric {η : ℂ}
    (hη : ∀ m : ℕ, η ≠ -(m : ℂ)) (w : ℂ) :
    genWright 1 1 ![η] ![2] ![1 / 2] ![1] (-w / 4) =
      (Complex.Gamma η / (Real.sqrt Real.pi : ℂ)) * ₂F₁ (η / 2) (η / 2 + 1 / 2) (1 / 2) (-w) := by
  have hhalf : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [m.cast_nonneg (α := ℝ)]
  rw [genWright_two_one_eq_ordinaryHypergeometric hη hhalf (-w), gamma_one_half_eq_sqrt_pi]

/-- Legendre-duplication `${}_1\Psi_1 \to {}_2 F_1$` bridge at lower parameter `3 / 2`. -/
theorem genWright_two_three_halves_eq_ordinaryHypergeometric {η : ℂ}
    (hη : ∀ m : ℕ, η + 1 ≠ -(m : ℂ)) (w : ℂ) :
    genWright 1 1 ![η + 1] ![2] ![3 / 2] ![1] (-w / 4) =
      (2 * Complex.Gamma (η + 1) / (Real.sqrt Real.pi : ℂ)) *
        ₂F₁ ((η + 1) / 2) (η / 2 + 1) (3 / 2) (-w) := by
  have h32 : ∀ m : ℕ, (3 / 2 : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [m.cast_nonneg (α := ℝ)]
  have hG32 : Complex.Gamma (3 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) / 2 := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by ring, Complex.Gamma_add_one (1 / 2) (by norm_num),
      gamma_one_half_eq_sqrt_pi]; ring
  rw [genWright_two_one_eq_ordinaryHypergeometric hη h32 (-w), hG32,
    show (η + 1) / 2 + 1 / 2 = η / 2 + 1 by ring]
  congr 1; rw [div_div_eq_mul_div, mul_comm]

end Complex
