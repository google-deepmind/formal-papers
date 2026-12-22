module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Analysis.SpecialFunctions.IncompleteWright

import Mathlib.Analysis.PSeries
import PaperLib.Analysis.SpecialFunctions.FoxH.WrightSeries

/-!
# The $(1, 1)$ Fox–Wright Hypergeometric Function

Specializes the canonical generalized Fox–Wright series `Complex.foxWright`
(`PaperLib.Analysis.SpecialFunctions.IncompleteWright`) and its general convergence theory
(`PaperLib.Analysis.SpecialFunctions.FoxH.WrightSeries`) to the $(1, 1)$ case
$${}_1\Psi_1\!\left[\begin{matrix} (a, \alpha) \\ (b, \beta) \end{matrix} \;\middle|\; z\right]
  = \sum_{k=0}^{\infty}
    \frac{\Gamma(a + \alpha k)}{\Gamma(b + \beta k)} \frac{z^k}{k!}$$
introduced by E. M. Wright (1935) and C. Fox (1961), together with Schwarz reflection symmetry,
exponential reduction ${}_1\Psi_1[(a, \alpha); (a, \alpha) \mid z] = e^z$, Stirling asymptotics
for linearly shifted Gamma factors, global entirety on $\mathbb{C}$ when $\alpha > 0$,
$\beta > 0$, and $\beta - \alpha > -1$ (following A. A. Kilbas, M. Saigo, and J. J. Trujillo,
*Fract. Calc. Appl. Anal.* 5(4), 437–460, 2002), and divergence on the critical boundary
$\beta - \alpha = -1$.

## Main declarations

* `Complex.foxWright11Coeff`, `Complex.foxWright11`, `Complex.foxWright11Coeff_eq_foxWrightCoeff`,
  `Complex.foxWright11_eq_foxWright`, `Complex.foxWright11Coeff_zero`, `Complex.foxWright11_zero`,
  `Complex.foxWright11Coeff_ofReal`, `Complex.star_foxWright11Coeff`, `Complex.star_foxWright11`,
  `Complex.star_foxWright11_ofReal`, `Complex.foxWright11_self_eq_exp`,
  `Complex.foxWright11_self_eq_exp_of_re_pos`: $(1, 1)$ Fox–Wright coefficient sequence, power
  series, canonical `foxWright` bridges, origin evaluation, conjugation symmetry, real-parameter
  reduction, and exponential reduction.
* `Complex.exists_abs_log_norm_Gamma_linear_sub_le`,
  `Complex.exists_norm_foxWright11Coeff_mul_pow_le_geometric`,
  `Complex.summable_norm_foxWright11`, `Complex.summable_foxWright11`,
  `Complex.hasSum_foxWright11`, `Complex.hasFPowerSeriesOnBall_foxWright11`,
  `Complex.analyticOnNhd_foxWright11`, `Complex.differentiable_foxWright11`:
  Stirling asymptotics, uniform geometric bounds on disks, absolute convergence, global power
  series of infinite radius, analyticity, and complex differentiability on $\mathbb{C}$.
* `Complex.foxWright11Coeff_one_two_one_one`,
  `Complex.not_summable_foxWright11Coeff_boundary_of_norm_ge`,
  `Complex.not_summable_foxWright11Coeff_boundary`: central-binomial specialization at
  $(a, \alpha) = (1, 2)$, $(b, \beta) = (1, 1)$ showing failure of unconditional (absolute)
  summability for $|z| \ge 1/4$ (and divergence at $z = 1/4$) on the critical boundary
  $\beta - \alpha = -1$.

## References

* Nelson Faustino, *On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations*,
  arXiv:2104.01500 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ComplexConjugate Topology

namespace Complex

/-! ### Specialized `(1, 1)` Fox–Wright Series -/

/-- Degree-`k` Taylor coefficient of the $(1, 1)$ Fox–Wright function:
$\frac{\Gamma(a + \alpha k)}{\Gamma(b + \beta k)\, k!}$, specialized from
`Complex.foxWrightCoeff`. -/
noncomputable def foxWright11Coeff (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (k : ℕ) : ℂ :=
  foxWrightCoeff ![(a, α)] ![(b, β)] k

/-- Canonical identification of `Complex.foxWright11Coeff` with `Complex.foxWrightCoeff`. -/
theorem foxWright11Coeff_eq_foxWrightCoeff (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (k : ℕ) :
    foxWright11Coeff a α b β k = foxWrightCoeff ![(a, α)] ![(b, β)] k := by
  rw [foxWright11Coeff]

/-- Unapplied unfolding of `Complex.foxWright11Coeff`. -/
theorem foxWright11Coeff_def (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) :
    foxWright11Coeff a α b β = fun k : ℕ ↦
      (Gamma (a + (α : ℂ) * (k : ℂ)) / Gamma (b + (β : ℂ) * (k : ℂ))) / (k.factorial : ℂ) := by
  funext k
  simp [foxWright11Coeff, foxWrightCoeff_def, div_mul_eq_div_div]

/-- Termwise formula for `Complex.foxWright11Coeff`. -/
theorem foxWright11Coeff_apply (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (k : ℕ) :
    foxWright11Coeff a α b β k =
      (Gamma (a + (α : ℂ) * (k : ℂ)) / Gamma (b + (β : ℂ) * (k : ℂ))) / (k.factorial : ℂ) :=
  congrFun (foxWright11Coeff_def a α b β) k

/-- Constant term of `Complex.foxWright11Coeff` at `k = 0`. -/
@[simp, grind =]
theorem foxWright11Coeff_zero (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) :
    foxWright11Coeff a α b β 0 = Gamma a / Gamma b := by
  simp [foxWright11Coeff]

/-- The $(1, 1)$ Fox–Wright function
${}_1\Psi_1[(a, \alpha); (b, \beta) \mid z] =
\sum_{k=0}^\infty \frac{\Gamma(a + \alpha k)}{\Gamma(b + \beta k)} \frac{z^k}{k!}$,
specialized from `Complex.foxWright`. -/
noncomputable def foxWright11 (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (z : ℂ) : ℂ :=
  foxWright ![(a, α)] ![(b, β)] z

/-- Canonical identification of `Complex.foxWright11` with `Complex.foxWright`. -/
theorem foxWright11_eq_foxWright (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (z : ℂ) :
    foxWright11 a α b β z = foxWright ![(a, α)] ![(b, β)] z := by
  rw [foxWright11]

/-- Unapplied unfolding of `Complex.foxWright11`. -/
theorem foxWright11_def (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) :
    foxWright11 a α b β = fun z : ℂ ↦ ∑' k : ℕ, foxWright11Coeff a α b β k * z ^ k := by
  funext z
  simp [foxWright11, foxWright_def, foxWright11Coeff]

/-- Series evaluation formula for `Complex.foxWright11`. -/
theorem foxWright11_apply (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (z : ℂ) :
    foxWright11 a α b β z = ∑' k : ℕ, foxWright11Coeff a α b β k * z ^ k :=
  congrFun (foxWright11_def a α b β) z

/-- Origin value ${}_1\Psi_1[(a, \alpha); (b, \beta) \mid 0] = \Gamma(a) / \Gamma(b)$. -/
@[simp, grind =]
theorem foxWright11_zero (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) :
    foxWright11 a α b β 0 = Gamma a / Gamma b := by
  simp [foxWright11]

/-- Real-parameter formula for `Complex.foxWright11Coeff` in terms of `Real.Gamma`. -/
theorem foxWright11Coeff_ofReal (a α b β : ℝ) (k : ℕ) :
    foxWright11Coeff (a : ℂ) α (b : ℂ) β k =
      ((Real.Gamma (a + α * k) / Real.Gamma (b + β * k) / k.factorial : ℝ) : ℂ) := by
  rw [foxWright11Coeff_apply,
    show (a : ℂ) + (α : ℂ) * (k : ℂ) = ((a + α * k : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + (β : ℂ) * (k : ℂ) = ((b + β * k : ℝ) : ℂ) by push_cast; ring,
    Gamma_ofReal, Gamma_ofReal]
  push_cast
  rfl

/-- Complex conjugation of `Complex.foxWright11Coeff` conjugates the shift parameters while
preserving the real scaling parameters. -/
theorem star_foxWright11Coeff (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (k : ℕ) :
    star (foxWright11Coeff a α b β k) = foxWright11Coeff (star a) α (star b) β k := by
  have ha : (fun i : Fin 1 ↦ (star (![(a, α)] i).1, (![(a, α)] i).2)) = ![(star a, α)] := by
    ext i <;> fin_cases i <;> rfl
  have hb : (fun j : Fin 1 ↦ (star (![(b, β)] j).1, (![(b, β)] j).2)) = ![(star b, β)] := by
    ext j <;> fin_cases j <;> rfl
  rw [foxWright11Coeff, star_foxWrightCoeff, ha, hb, foxWright11Coeff]

/-- Complex conjugation identity for `Complex.foxWright11`. -/
theorem star_foxWright11 (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (z : ℂ) :
    star (foxWright11 a α b β z) = foxWright11 (star a) α (star b) β (star z) := by
  have ha : (fun i : Fin 1 ↦ (star (![(a, α)] i).1, (![(a, α)] i).2)) = ![(star a, α)] := by
    ext i <;> fin_cases i <;> rfl
  have hb : (fun j : Fin 1 ↦ (star (![(b, β)] j).1, (![(b, β)] j).2)) = ![(star b, β)] := by
    ext j <;> fin_cases j <;> rfl
  rw [foxWright11, star_foxWright, ha, hb, foxWright11]

/-- Schwarz reflection symmetry for `Complex.foxWright11` with real parameters. -/
theorem star_foxWright11_ofReal (a α b β : ℝ) (z : ℂ) :
    star (foxWright11 (a : ℂ) α (b : ℂ) β z) = foxWright11 (a : ℂ) α (b : ℂ) β (star z) := by
  rw [star_foxWright11, Complex.star_def, conj_ofReal, conj_ofReal, ← Complex.star_def]

/-- Exponential reduction ${}_1\Psi_1[(a, \alpha); (a, \alpha) \mid z] = e^z$ whenever
$a + \alpha k$ avoids all nonpositive integers. -/
theorem foxWright11_self_eq_exp {a : ℂ} {α : ℝ}
    (ha : ∀ k m : ℕ, a + (α : ℂ) * (k : ℂ) ≠ -(m : ℂ)) (z : ℂ) :
    foxWright11 a α a α z = exp z := by
  refine foxWright_self_eq_exp (fun i k m ↦ ?_) z
  fin_cases i
  exact ha k m

/-- Exponential reduction ${}_1\Psi_1[(a, \alpha); (a, \alpha) \mid z] = e^z$ for
$\mathrm{Re}(a) > 0$ and $\alpha \ge 0$. -/
theorem foxWright11_self_eq_exp_of_re_pos {a : ℂ} {α : ℝ} (ha : 0 < a.re) (hα : 0 ≤ α)
    (z : ℂ) : foxWright11 a α a α z = exp z := by
  refine foxWright11_self_eq_exp (fun k m h ↦ ?_) z
  have hre := congrArg re h
  simp only [add_re, mul_re, ofReal_re, natCast_re, ofReal_im, natCast_im, mul_zero, sub_zero,
    neg_re] at hre
  have hk : 0 ≤ α * (k : ℝ) := mul_nonneg hα (Nat.cast_nonneg k)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-! ### Stirling Asymptotics and Global Entirety -/

/-- Bounded remainder in Stirling's asymptotic expansion for $\log \|\Gamma(c + \gamma k)\|$ as
$k \to \infty$ for $c \in \mathbb{C}$ and $\gamma > 0$:
$$\log \|\Gamma(c + \gamma k)\| = \gamma k \log k + (\gamma \log \gamma - \gamma) k
  + \bigl(\mathrm{Re}(c) - \tfrac{1}{2}\bigr) \log k + O(1).$$ -/
theorem exists_abs_log_norm_Gamma_linear_sub_le (c : ℂ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k : ℕ in atTop,
      0 < (c + (γ : ℂ) * (k : ℂ)).re ∧
      |Real.log ‖Gamma (c + (γ : ℂ) * (k : ℂ))‖ -
        (γ * (k : ℝ) * Real.log (k : ℝ) + (γ * Real.log γ - γ) * (k : ℝ) +
          (c.re - 1 / 2) * Real.log (k : ℝ))| ≤ M := by
  obtain ⟨B, N, _, hN⟩ := exists_abs_log_norm_Gamma_shift_sub_le c hγ
  have hB : 0 ≤ B := (abs_nonneg _).trans (hN N le_rfl).2.2
  refine ⟨B, hB, eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩⟩
  have hk_prop := hN k hk
  exact ⟨by linarith [hk_prop.1], hk_prop.2.2⟩

private lemma foxWright11_ha (a : ℂ) {α : ℝ} (hα : 0 < α) :
    ∀ i : Fin 1, 0 < ((![(a, α)] : Fin 1 → ℂ × ℝ) i).2 := by
  intro i; fin_cases i; exact hα

private lemma foxWright11_hb (b : ℂ) {β : ℝ} (hβ : 0 < β) :
    ∀ j : Fin 1, 0 < ((![(b, β)] : Fin 1 → ℂ × ℝ) j).2 := by
  intro j; fin_cases j; exact hβ

private lemma foxWright11_hΔ (a : ℂ) (α : ℝ) (b : ℂ) (β : ℝ) (hΔ : -1 < β - α) :
    -1 < foxWrightIndex ![(a, α)] ![(b, β)] := by
  simpa [foxWrightIndex_def] using hΔ

/-- Uniform geometric majorization of the $(1, 1)$ Fox–Wright terms on every disk of radius
$R \ge 0$ when $\alpha > 0$, $\beta > 0$, and $\beta - \alpha > -1$. -/
theorem exists_norm_foxWright11Coeff_mul_pow_le_geometric
    {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ k : ℕ, ‖foxWright11Coeff a α b β k‖ * R ^ k ≤ C * (1 / 2 : ℝ) ^ k := by
  have hsum := summable_norm_foxWrightCoeff_mul_pow ![(a, α)] ![(b, β)]
    (foxWright11_ha a hα) (foxWright11_hb b hβ) (foxWright11_hΔ a α b β hΔ)
    (R := 2 * R) (by positivity)
  have hev : ∀ᶠ k : ℕ in atTop, ‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k ≤ 1 :=
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).mono fun k hk ↦ hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let C : ℝ := 1 + ∑ m ∈ Finset.range N, ‖foxWright11Coeff a α b β m‖ * (2 * R) ^ m
  refine ⟨C, fun k ↦ ?_⟩
  have h2R : ‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k ≤ C := by
    by_cases hk : k < N
    · have hle : ‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k ≤
          ∑ m ∈ Finset.range N, ‖foxWright11Coeff a α b β m‖ * (2 * R) ^ m :=
        Finset.single_le_sum (f := fun m : ℕ ↦ ‖foxWright11Coeff a α b β m‖ * (2 * R) ^ m)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk)
      dsimp only [C]
      linarith
    · have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, ‖foxWright11Coeff a α b β m‖ * (2 * R) ^ m :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc ‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k ≤ 1 := hN k (le_of_not_gt hk)
        _ ≤ C := by dsimp only [C]; linarith
  calc ‖foxWright11Coeff a α b β k‖ * R ^ k
      = (‖foxWright11Coeff a α b β k‖ * (2 * R) ^ k) * (1 / 2 : ℝ) ^ k := by
        rw [mul_assoc, ← mul_pow]
        ring_nf
    _ ≤ C * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h2R (by positivity)

/-- Norm-summability of the $(1, 1)$ Fox–Wright series for $\alpha > 0$, $\beta > 0$, and
$\beta - \alpha > -1$. -/
theorem summable_norm_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖foxWright11Coeff a α b β k * z ^ k‖ :=
  summable_norm_foxWrightTerm ![(a, α)] ![(b, β)]
    (foxWright11_ha a hα) (foxWright11_hb b hβ) (foxWright11_hΔ a α b β hΔ) z

/-- Summability of the $(1, 1)$ Fox–Wright series for $\alpha > 0$, $\beta > 0$, and
$\beta - \alpha > -1$. -/
theorem summable_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) (z : ℂ) :
    Summable fun k : ℕ ↦ foxWright11Coeff a α b β k * z ^ k :=
  summable_foxWrightTerm ![(a, α)] ![(b, β)]
    (foxWright11_ha a hα) (foxWright11_hb b hβ) (foxWright11_hΔ a α b β hΔ) z

/-- Unconditional series convergence of `Complex.foxWright11` on $\mathbb{C}$ for $\alpha > 0$,
$\beta > 0$, and $\beta - \alpha > -1$. -/
theorem hasSum_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) (z : ℂ) :
    HasSum (fun k : ℕ ↦ foxWright11Coeff a α b β k * z ^ k) (foxWright11 a α b β z) :=
  hasSum_foxWright ![(a, α)] ![(b, β)]
    (foxWright11_ha a hα) (foxWright11_hb b hβ) (foxWright11_hΔ a α b β hΔ) z

/-- Global formal power-series representation of `Complex.foxWright11` with infinite radius for
$\alpha > 0$, $\beta > 0$, and $\beta - \alpha > -1$. -/
theorem hasFPowerSeriesOnBall_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) :
    HasFPowerSeriesOnBall (foxWright11 a α b β)
      (FormalMultilinearSeries.ofScalars ℂ (foxWright11Coeff a α b β)) 0 ⊤ :=
  hasFPowerSeriesOnBall_foxWright ![(a, α)] ![(b, β)]
    (foxWright11_ha a hα) (foxWright11_hb b hβ) (foxWright11_hΔ a α b β hΔ)

/-- Entire analyticity of `Complex.foxWright11` on $\mathbb{C}$ for $\alpha > 0$, $\beta > 0$, and
$\beta - \alpha > -1$. -/
theorem analyticOnNhd_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) :
    AnalyticOnNhd ℂ (foxWright11 a α b β) univ :=
  analyticOnNhd_foxWright ![(a, α)] ![(b, β)]
    (foxWright11_ha a hα) (foxWright11_hb b hβ) (foxWright11_hΔ a α b β hΔ)

/-- Complex differentiability of `Complex.foxWright11` across $\mathbb{C}$ for $\alpha > 0$,
$\beta > 0$, and $\beta - \alpha > -1$. -/
theorem differentiable_foxWright11 {a : ℂ} {α : ℝ} {b : ℂ} {β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : -1 < β - α) :
    Differentiable ℂ (foxWright11 a α b β) :=
  differentiable_foxWright ![(a, α)] ![(b, β)]
    (foxWright11_ha a hα) (foxWright11_hb b hβ) (foxWright11_hΔ a α b β hΔ)

/-! ### Critical-Boundary Divergence at `β - α = -1` -/

private lemma four_pow_mul_sq_factorial_le (k : ℕ) :
    4 ^ k * k.factorial * k.factorial ≤ (2 * k + 1) * (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2k : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    calc 4 ^ (k + 1) * (k + 1).factorial * (k + 1).factorial
        = (4 * (k + 1) * (k + 1)) * (4 ^ k * k.factorial * k.factorial) := by
          rw [pow_succ', Nat.factorial_succ]; ring
      _ ≤ (4 * (k + 1) * (k + 1)) * ((2 * k + 1) * (2 * k).factorial) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ ((2 * (k + 1) + 1) * (2 * k + 2)) * ((2 * k + 1) * (2 * k).factorial) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (2 * (k + 1) + 1) * (2 * (k + 1)).factorial := by
          rw [h2k]; ring

/-- Central-binomial evaluation of `Complex.foxWright11Coeff` at the critical-boundary parameters
$(a, \alpha) = (1, 2)$ and $(b, \beta) = (1, 1)$, where $\beta - \alpha = -1$. -/
theorem foxWright11Coeff_one_two_one_one (k : ℕ) :
    foxWright11Coeff 1 2 1 1 k = ((2 * k).choose k : ℂ) := by
  rw [foxWright11Coeff_apply,
    show (1 : ℂ) + ((2 : ℝ) : ℂ) * (k : ℂ) = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring,
    show (1 : ℂ) + ((1 : ℝ) : ℂ) * (k : ℂ) = (k : ℂ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  have hchoose_nat : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k two_pos)
    rwa [show 2 * k - k = k by omega] at h
  have hchoose : ((2 * k).choose k : ℂ) * (k.factorial : ℂ) * (k.factorial : ℂ) =
      ((2 * k).factorial : ℂ) := by exact_mod_cast hchoose_nat
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_eq_iff hfac_ne, div_eq_iff hfac_ne]
  exact hchoose.symm

/-- Failure of unconditional (equivalently, absolute) summability of the critical-boundary
Fox–Wright series ${}_1\Psi_1[(1, 2); (1, 1) \mid z]$ at every $z \in \mathbb{C}$ with
$\|z\| \ge 1/4$, establishing sharpness of the entirety condition $\beta - \alpha > -1$. -/
theorem not_summable_foxWright11Coeff_boundary_of_norm_ge {z : ℂ} (hz : (4⁻¹ : ℝ) ≤ ‖z‖) :
    ¬ Summable fun k : ℕ ↦ foxWright11Coeff 1 2 1 1 k * z ^ k := by
  intro hsum
  have hnorm : Summable fun k : ℕ ↦ ‖foxWright11Coeff 1 2 1 1 k * z ^ k‖ := hsum.norm
  have hharm : Summable fun k : ℕ ↦ (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hnorm
    rw [foxWright11Coeff_one_two_one_one, norm_mul, norm_natCast, norm_pow]
    have hpow : (4⁻¹ : ℝ) ^ k ≤ ‖z‖ ^ k := pow_le_pow_left₀ (by positivity) hz k
    have hbinom : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      have hnat := four_pow_mul_sq_factorial_le k
      have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k two_pos)
      rw [show 2 * k - k = k by omega] at hchoose
      rw [← hchoose] at hnat
      have hfac_pos : 0 < k.factorial * k.factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
      have hmul_le : 4 ^ k * (k.factorial * k.factorial) ≤
          ((2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial) := by
        calc 4 ^ k * (k.factorial * k.factorial)
            = 4 ^ k * k.factorial * k.factorial := by ring
          _ ≤ (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := hnat
          _ = ((2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial) := by ring
      exact_mod_cast Nat.le_of_mul_le_mul_right hmul_le hfac_pos
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have h2kpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    calc (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))
        ≤ 1 / (2 * (k : ℝ) + 1) := by gcongr; push_cast; linarith
      _ ≤ ((2 * k).choose k : ℝ) * (4⁻¹ : ℝ) ^ k := by
          rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h2kpos h4pos]
          linarith
      _ ≤ ((2 * k).choose k : ℝ) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hinv : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹ := by
    refine (hharm.mul_left 2).congr fun k ↦ ?_
    field_simp
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

/-- Divergence of the critical-boundary Fox–Wright series ${}_1\Psi_1[(1, 2); (1, 1) \mid z]$ at
the radius endpoint $z = 1/4$. -/
theorem not_summable_foxWright11Coeff_boundary :
    ¬ Summable fun k : ℕ ↦ foxWright11Coeff 1 2 1 1 k * (4⁻¹ : ℂ) ^ k := by
  refine not_summable_foxWright11Coeff_boundary_of_norm_ge ?_
  norm_num

end Complex
