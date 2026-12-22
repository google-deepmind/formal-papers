module

public import PaperLib.Analysis.Polynomial.Moments.SublevelCorridor

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Müger–Tuset Positivity Theorem for Polynomial Interval Power Moments

Strict positivity of the asymptotic root-moment growth rate
$\Gamma(P; a, b) = \limsup_{p \to \infty} \left|\int_a^b P(x)^p \, dx\right|^{1/p}$ for arbitrary
nonzero complex polynomials $P \in \mathbb{C}[X]$ on nondegenerate compact real intervals $[a, b]$
($a < b$), proved via partial-fraction continuation of the unit-interval Cauchy transform across
star-shaped logarithmic slit corridors and Liouville's theorem:

1. **Cauchy transform partial fractions, analytic continuation, and left half-strip growth**:
   simple-root partial-fraction decomposition of $(w - P(x))^{-1}$, evaluation of
   $\int_0^1 (w - P(x))^{-1} \, dx$ via principal logarithms when root moduli exceed $2$, identity-
   theorem continuation across `PaperLib.Complex.logCorridor r₀ ε₀`, and linear growth bounds in
   $|\mathrm{Re}\,u|$ for the calibrated logarithm branches on left half-strips.
2. **Müger–Tuset positivity theorem**: if $\Gamma(P; 0, 1) = 0$ for $\deg P \ge 1$, the moment
   generating series $F(z) = \sum_{p=0}^\infty M_p(P; 0, 1) z^p$ defines an entire function with
   $F(0) = 1$ whose corridor continuation forces $F(z) \to 0$ as $|z| \to \infty$, contradicting
   Liouville's theorem; affine reparametrization extends $\Gamma(P; a, b) > 0$ to all $a < b$.
3. **Normalized moment-to-supremum ratio bounds**: $0 < \Gamma(P; a, b) / \|P\|_{L^\infty([a, b])}
   \le 1$ for every nonzero $P \in \mathbb{C}[X]$ and $a < b$, with equality on the right whenever
   $P$ has real coefficients or $\deg P \le 1$.

## Main definitions

None. See `PaperLib.Analysis.Polynomial.Moments.Basic` and
`PaperLib.Analysis.Polynomial.Moments.SublevelCorridor`.

## Main results

- `PaperLib.Polynomial.inv_sub_eval_eq_sum_inv_derivative_mul`,
  `PaperLib.Polynomial.integral_zero_one_inv_sub_eval_eq_neg_sum_log`,
  `PaperLib.Polynomial.exists_cauchyTransform_continuation_on_logCorridor`
- `PaperLib.Polynomial.asympMomentGrowth_unit_pos`,
  `PaperLib.Polynomial.asympMomentGrowth_pos`
- `PaperLib.Polynomial.asympMomentGrowth_div_intervalSupNorm_pos`,
  `PaperLib.Polynomial.asympMomentGrowth_div_intervalSupNorm_le_one`,
  `PaperLib.Polynomial.asympMomentGrowth_div_intervalSupNorm_eq_one_of_coeff_im_eq_zero`,
  `PaperLib.Polynomial.asympMomentGrowth_div_intervalSupNorm_eq_one_of_natDegree_le_one`

## References

- M. Müger and L. Tuset, *On the moments of a polynomial in one variable*, Indag. Math. (N.S.) 31
  (2020), 147–151, DOI: 10.1016/j.indag.2019.11.003.
- F. Pakovich and M. Muzychuk, *Solution of the polynomial moment problem*, Proc. Lond. Math. Soc.
  (3) 99 (2009), 633–657, DOI: 10.1112/plms/pdp010.
- F. Pakovich, *On the polynomial moment problem*, Math. Res. Lett. 10 (2003),
  DOI: 10.4310/mrl.2003.v10.n3.a9.
- R. Wong, *Asymptotic Approximations of Integrals*, Classics Appl. Math. 34, SIAM, 2001,
  DOI: 10.1137/1.9780898719260.
- K. Schmüdgen, *The Moment Problem*, Grad. Texts in Math. 277, Springer, 2017,
  DOI: 10.1007/978-3-319-64546-9.
* Greg Markowsky, Dylan Phung, *Remarks on results by Müger and Tuset on the moments of
  polynomials*, arXiv:2011.06344 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped Polynomial Topology

namespace PaperLib.Polynomial

open _root_.Polynomial _root_.MeasureTheory

/-! ### 1. Cauchy Transform Partial Fractions, Continuation, and Left Half-Strip Growth -/

private lemma derivative_eval_eq_leadingCoeff_mul_prod_erase {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    {w : ℂ} {ζ : Fin P.natDegree → ℂ} (hinj : Function.Injective ζ)
    (hfac : P - C w = C P.leadingCoeff * ∏ j : Fin P.natDegree, (X - C (ζ j)))
    (m : Fin P.natDegree) :
    P.derivative.eval (ζ m) = P.leadingCoeff * ∏ k ∈ Finset.univ.erase m, (ζ m - ζ k) ∧
      P.derivative.eval (ζ m) ≠ 0 := by
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hderiv_eq : P.derivative = (P - C w).derivative := by
    rw [derivative_sub, derivative_C, sub_zero]
  have hval : P.derivative.eval (ζ m) =
      P.leadingCoeff * ∏ k ∈ Finset.univ.erase m, (ζ m - ζ k) := by
    rw [hderiv_eq, hfac, derivative_C_mul, derivative_prod_finset, eval_mul, eval_C,
      eval_finsetSum]
    rw [Finset.sum_eq_single m]
    · simp [eval_prod]
    · intro j _ hjm
      rw [eval_mul, derivative_X_sub_C, eval_one, mul_one, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩) ?_
      simp
    · intro hnot
      exact absurd (Finset.mem_univ m) hnot
  refine ⟨hval, ?_⟩
  rw [hval]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hP0) ?_
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  exact sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hk).symm)

/-- **Partial-fraction decomposition at simple polynomial values**: if `P : ℂ[X]` has degree
$n \ge 1$ and $P(X) - w = a_n \prod_{j=1}^n (X - \zeta_j)$ for pairwise distinct roots
$\zeta_j \in \mathbb{C}$, then for every $x \in \mathbb{C} \setminus \{\zeta_1, \dots, \zeta_n\}$,
$(w - P(x))^{-1} = \sum_{j=1}^n (P'(\zeta_j)(\zeta_j - x))^{-1}$. -/
theorem inv_sub_eval_eq_sum_inv_derivative_mul {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) {w : ℂ}
    {ζ : Fin P.natDegree → ℂ} (hinj : Function.Injective ζ)
    (hfac : P - C w = C P.leadingCoeff * ∏ j : Fin P.natDegree, (X - C (ζ j))) {x : ℂ}
    (hx : ∀ j : Fin P.natDegree, x ≠ ζ j) :
    (w - P.eval x)⁻¹ = ∑ j : Fin P.natDegree, (P.derivative.eval (ζ j) * (ζ j - x))⁻¹ := by
  let Q : ℂ[X] := ∑ j : Fin P.natDegree,
    C (P.leadingCoeff / P.derivative.eval (ζ j)) * ∏ k ∈ Finset.univ.erase j, (X - C (ζ k))
  have hQ_deg : Q.natDegree < P.natDegree := by
    refine (natDegree_sum_le_of_forall_le (s := Finset.univ) (n := P.natDegree - 1) _
      fun j _ ↦ ?_).trans_lt (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (ζ k)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hQ_eval_root : ∀ m : Fin P.natDegree, (1 : ℂ[X]).eval (ζ m) = Q.eval (ζ m) := by
    intro m
    rcases derivative_eval_eq_leadingCoeff_mul_prod_erase hdeg hinj hfac m with ⟨hval, hne⟩
    rw [eval_one, eval_finsetSum, Finset.sum_eq_single m]
    · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      rw [div_mul_eq_mul_div, ← hval, div_self hne]
    · intro j _ hjm
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      refine mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩) ?_)
      simp
    · intro hnot
      exact absurd (Finset.mem_univ m) hnot
  have h1_eq_Q : (1 : ℂ[X]) = Q := by
    refine eq_of_natDegree_lt_card_of_eval_eq 1 Q hinj hQ_eval_root ?_
    rw [Fintype.card_fin, natDegree_one]
    exact max_lt hdeg hQ_deg
  have hQ_x : Q.eval x = 1 := by
    simpa using (congrArg (eval x) h1_eq_Q).symm
  have hw_sub : w - P.eval x = -(P.leadingCoeff * ∏ k : Fin P.natDegree, (x - ζ k)) := by
    have hev := congrArg (eval x) hfac
    simp only [eval_sub, eval_C, eval_mul, eval_prod, eval_X] at hev
    linear_combination -hev
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Finset.mul_sum, ← hQ_x]
  dsimp [Q]
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd_ne : P.derivative.eval (ζ j) ≠ 0 :=
    (derivative_eval_eq_leadingCoeff_mul_prod_erase hdeg hinj hfac j).2
  have hzx_ne : ζ j - x ≠ 0 := sub_ne_zero.mpr (hx j).symm
  have hsplit : ∏ k : Fin P.natDegree, (x - ζ k) =
      (x - ζ j) * ∏ k ∈ Finset.univ.erase j, (x - ζ k) :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ x - ζ k) (Finset.mem_univ j)).symm
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [hw_sub, hsplit]
  field_simp [hd_ne, hzx_ne]
  ring

private lemma one_sub_ofReal_div_mem_slitPlane {ζ : ℂ} (hζ : 2 < ‖ζ‖) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - (x : ℂ) / ζ ∈ Complex.slitPlane ∧ ζ - (x : ℂ) ≠ 0 := by
  have hζ_pos : 0 < ‖ζ‖ := by linarith
  have hx_norm : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2
  have hdiv_lt : ‖(x : ℂ) / ζ‖ < 1 / 2 := by
    rw [norm_div, div_lt_iff₀ hζ_pos]
    linarith
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl ?_), ?_⟩
  · have hre_le : ((x : ℂ) / ζ).re ≤ ‖(x : ℂ) / ζ‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.one_re]
    linarith
  · intro hsub
    have heq : ζ = (x : ℂ) := sub_eq_zero.mp hsub
    rw [heq] at hζ
    linarith

private lemma integral_zero_one_inv_sub_ofReal {ζ : ℂ} (hζ : 2 < ‖ζ‖) :
    ∫ x in (0 : ℝ)..1, (ζ - (x : ℂ))⁻¹ = -Complex.log (1 - ζ⁻¹) := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  let g : ℝ → ℂ := fun x ↦ -Complex.log (1 - (x : ℂ) / ζ)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g ((ζ - (x : ℂ))⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    rcases one_sub_ofReal_div_mem_slitPlane hζ hx with ⟨hslit, hne⟩
    have hinner : HasDerivAt (fun w : ℂ ↦ 1 - w / ζ) (-ζ⁻¹) (x : ℂ) := by
      simpa [one_div] using ((hasDerivAt_id (x : ℂ)).div_const ζ).const_sub (1 : ℂ)
    have hlog : HasDerivAt (fun w : ℂ ↦ -Complex.log (1 - w / ζ)) ((ζ - (x : ℂ))⁻¹) (x : ℂ) := by
      refine (hinner.clog hslit).neg.congr_deriv ?_
      field_simp [hζ0, hne]
    exact hlog.comp_ofReal
  have hint : IntervalIntegrable (fun x : ℝ ↦ (ζ - (x : ℂ))⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀ (continuous_const.sub Complex.continuous_ofReal).continuousOn
      fun x hx ↦ (one_sub_ofReal_div_mem_slitPlane hζ hx).2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [g, one_div]

/-- **Unit-interval Cauchy transform via principal logarithms**: if `P : ℂ[X]` has degree
$n \ge 1$ and $P(X) - w = a_n \prod_{j=1}^n (X - \zeta_j)$ for pairwise distinct roots $\zeta_j$
satisfying $|\zeta_j| > 2$, then
$\int_0^1 (w - P(x))^{-1} \, dx = -\sum_{j=1}^n \mathrm{Log}(1 - \zeta_j^{-1}) / P'(\zeta_j)$. -/
theorem integral_zero_one_inv_sub_eval_eq_neg_sum_log {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    {w : ℂ} {ζ : Fin P.natDegree → ℂ} (hinj : Function.Injective ζ)
    (hfac : P - C w = C P.leadingCoeff * ∏ j : Fin P.natDegree, (X - C (ζ j)))
    (hζ : ∀ j : Fin P.natDegree, 2 < ‖ζ j‖) :
    ∫ x in (0 : ℝ)..1, (w - P.eval (x : ℂ))⁻¹ =
      -∑ j : Fin P.natDegree, Complex.log (1 - (ζ j)⁻¹) / P.derivative.eval (ζ j) := by
  have hcongr : ∫ x in (0 : ℝ)..1, (w - P.eval (x : ℂ))⁻¹ =
      ∫ x in (0 : ℝ)..1, ∑ j : Fin P.natDegree,
        (P.derivative.eval (ζ j))⁻¹ * (ζ j - (x : ℂ))⁻¹ := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hx_ne : ∀ j : Fin P.natDegree, (x : ℂ) ≠ ζ j := fun j hxj ↦
      (one_sub_ofReal_div_mem_slitPlane (hζ j) hx).2 (sub_eq_zero.mpr hxj.symm)
    rw [inv_sub_eval_eq_sum_inv_derivative_mul hdeg hinj hfac hx_ne]
    exact Finset.sum_congr rfl fun j _ ↦ mul_inv _ _
  have hint_each : ∀ j ∈ (Finset.univ : Finset (Fin P.natDegree)),
      IntervalIntegrable (fun x : ℝ ↦ (P.derivative.eval (ζ j))⁻¹ * (ζ j - (x : ℂ))⁻¹)
        volume 0 1 := by
    intro j _
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ?_)
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀ (continuous_const.sub Complex.continuous_ofReal).continuousOn
      fun x hx ↦ (one_sub_ofReal_div_mem_slitPlane (hζ j) hx).2
  rw [hcongr, intervalIntegral.integral_finsetSum hint_each, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_zero_one_inv_sub_ofReal (hζ j), div_eq_mul_inv]
  ring

private lemma eqOn_logCorridor_of_eqOn_rightHalfStrip {r₀ ε₀ σ_inf : ℝ} (hr₀ : 0 < r₀)
    (hε₀ : 0 < ε₀) {G₁ G₂ : ℂ → ℂ}
    (hG₁ : DifferentiableOn ℂ G₁ (PaperLib.Complex.logCorridor r₀ ε₀))
    (hG₂ : DifferentiableOn ℂ G₂ (PaperLib.Complex.logCorridor r₀ ε₀))
    (heq : ∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ → G₁ u = G₂ u) :
    ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀, G₁ u = G₂ u := by
  let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
  let T_plus : Set ℂ := {u : ℂ | σ_inf < u.re ∧ |u.im| < ε₀}
  have hT_open : IsOpen T := PaperLib.Complex.isOpen_logCorridor r₀ ε₀
  have hT_plus_open : IsOpen T_plus :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  let u₁ : ℂ := ((σ_inf + 1 : ℝ) : ℂ)
  have hu₁_plus : u₁ ∈ T_plus := ⟨by simp [u₁], by simp [u₁, hε₀]⟩
  have hu₁_T : u₁ ∈ T := PaperLib.Complex.mem_logCorridor.mpr (Or.inr hu₁_plus.2)
  have hev : G₁ =ᶠ[𝓝 u₁] G₂ := by
    filter_upwards [hT_plus_open.mem_nhds hu₁_plus] with v hv using heq v hv.1 hv.2
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hG₁.analyticOnNhd hT_open)
    (hG₂.analyticOnNhd hT_open)
    (PaperLib.Complex.isConnected_logCorridor hr₀ ε₀).isPreconnected hu₁_T hev

private lemma norm_deriv_logBranch_le_inv {P : ℂ[X]} {r₀ ε₀ θ₀ c : ℝ} (hr₀ : 0 < r₀)
    (hc : 0 < c) {z L : Fin P.natDegree → ℂ → ℂ}
    (hsub : ∀ z₀ : ℂ, ‖P.eval z₀‖ ≤ r₀ / 2 →
      c * ‖P.eval z₀‖ ≤ ‖P.derivative.eval z₀ * z₀ * (z₀ - 1)‖)
    (hz_eval : ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀, ∀ j : Fin P.natDegree,
      P.eval (z j u) = Complex.exp (u + θ₀ * Complex.I))
    (hL_deriv : ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀, ∀ j : Fin P.natDegree,
      HasDerivAt (L j)
        (Complex.exp (u + θ₀ * Complex.I) /
          (P.derivative.eval (z j u) * z j u * (z j u - 1))) u) :
    ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀, u.re ≤ Real.log (r₀ / 2) → ∀ j : Fin P.natDegree,
      ‖deriv (L j) u‖ ≤ c⁻¹ := by
  intro u hu hre j
  let ωu : ℂ := Complex.exp (u + θ₀ * Complex.I)
  have hω_norm : ‖ωu‖ = Real.exp u.re := by
    dsimp [ωu]; rw [Complex.norm_exp]; simp
  have hω_pos : 0 < ‖ωu‖ := hω_norm ▸ Real.exp_pos u.re
  have hPz_le : ‖P.eval (z j u)‖ ≤ r₀ / 2 := by
    rw [hz_eval u hu j, hω_norm, ← Real.exp_log (half_pos hr₀)]
    exact Real.exp_le_exp.mpr hre
  have hden_ge : c * ‖ωu‖ ≤ ‖P.derivative.eval (z j u) * z j u * (z j u - 1)‖ := by
    simpa only [hz_eval u hu j] using hsub (z j u) hPz_le
  have hden_pos : 0 < ‖P.derivative.eval (z j u) * z j u * (z j u - 1)‖ :=
    (mul_pos hc hω_pos).trans_le hden_ge
  rw [(hL_deriv u hu j).deriv, norm_div, div_le_iff₀ hden_pos]
  calc ‖ωu‖ = c⁻¹ * (c * ‖ωu‖) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * ‖P.derivative.eval (z j u) * z j u * (z j u - 1)‖ :=
        mul_le_mul_of_nonneg_left hden_ge (inv_nonneg.mpr hc.le)

private lemma exists_norm_logBranch_le_on_leftHalfStrip {n : ℕ} {r₀ ε₀ c : ℝ} (hr₀ : 0 < r₀)
    (hc : 0 < c) {L : Fin n → ℂ → ℂ}
    (hL_diff : ∀ j : Fin n, DifferentiableOn ℂ (L j) (PaperLib.Complex.logCorridor r₀ ε₀))
    (hL_bound : ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀, u.re ≤ Real.log (r₀ / 2) → ∀ j : Fin n,
      ‖deriv (L j) u‖ ≤ c⁻¹)
    (B_im : ℝ) :
    ∃ C₀ > 0, ∀ j : Fin n, ∀ u : ℂ, u.re ≤ Real.log (r₀ / 2) → |u.im| ≤ B_im →
      ‖L j u‖ ≤ C₀ + c⁻¹ * |u.re| := by
  let σ₀ : ℝ := Real.log (r₀ / 2)
  have hσ₀_lt : σ₀ < Real.log r₀ := Real.log_lt_log (half_pos hr₀) (half_lt_self hr₀)
  have hmem_of_re : ∀ v : ℂ, v.re ≤ σ₀ → v ∈ PaperLib.Complex.logCorridor r₀ ε₀ := fun v hv ↦
    PaperLib.Complex.mem_logCorridor.mpr (Or.inl (hv.trans_lt hσ₀_lt))
  have hT_open : IsOpen (PaperLib.Complex.logCorridor r₀ ε₀) :=
    PaperLib.Complex.isOpen_logCorridor r₀ ε₀
  let B : ℝ := max 0 B_im
  have hB_nn : 0 ≤ B := le_max_left 0 B_im
  let Φ : ℝ → ℝ := fun τ ↦ ∑ k : Fin n, ‖L k ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖
  have hΦ_cont : Continuous Φ := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ Continuous.norm ?_
    rw [continuous_iff_continuousAt]
    intro τ
    have hv : ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) ∈ PaperLib.Complex.logCorridor r₀ ε₀ :=
      hmem_of_re _ (by simp)
    have hL_at : ContinuousAt (L k) ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) :=
      ((hL_diff k).differentiableAt (hT_open.mem_nhds hv)).continuousAt
    exact ContinuousAt.comp (g := L k) (f := fun t : ℝ ↦ (σ₀ : ℂ) + (t : ℂ) * Complex.I)
      hL_at (by fun_prop)
  obtain ⟨τ_max, -, hτ_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -B ≤ B)) hΦ_cont.continuousOn
  let M₀ : ℝ := Φ τ_max
  have : 0 ≤ M₀ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  let C₀ : ℝ := M₀ + c⁻¹ * |σ₀| + 1
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun j u hre him ↦ ?_⟩
  let τ : ℝ := u.im
  have hτ_mem : τ ∈ Set.Icc (-B) B := abs_le.mp (him.trans (le_max_right 0 B_im))
  have hΦ_le : Φ τ ≤ M₀ := hτ_max hτ_mem
  have hbase_le : ‖L j ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ M₀ :=
    (Finset.single_le_sum (f := fun k : Fin n ↦ ‖L k ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)‖)
      (fun k _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans hΦ_le
  let γ : ℝ → ℂ := fun s ↦ (s : ℂ) + (τ : ℂ) * Complex.I
  let g : ℝ → ℂ := fun s ↦ L j (γ s)
  have hg_deriv : ∀ s ∈ Set.Icc u.re σ₀,
      HasDerivWithinAt g (deriv (L j) (γ s)) (Set.Icc u.re σ₀) s := by
    intro s hs
    have hγ_mem : γ s ∈ PaperLib.Complex.logCorridor r₀ ε₀ :=
      hmem_of_re (γ s) (by simpa [γ] using hs.2)
    have hLj_d : HasDerivAt (L j) (deriv (L j) (γ s)) (γ s) :=
      ((hL_diff j).differentiableAt (hT_open.mem_nhds hγ_mem)).hasDerivAt
    have hγ_d : HasDerivAt γ 1 s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((τ : ℂ) * Complex.I)).congr_deriv
        (by simp)
    exact (by simpa only [Function.comp_def, one_smul] using hLj_d.scomp s hγ_d :
      HasDerivAt g (deriv (L j) (γ s)) s).hasDerivWithinAt
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hg_deriv
    (fun s hs ↦ hL_bound (γ s) (hmem_of_re (γ s) (by simpa [γ] using hs.2.le))
      (by simpa [γ] using hs.2.le) j)
    σ₀ (Set.right_mem_Icc.mpr hre)
  have hγ_u : γ u.re = u := Complex.re_add_im u
  have hdiff_le : ‖L j u - L j (γ σ₀)‖ ≤ c⁻¹ * (σ₀ - u.re) := by
    simpa only [g, hγ_u, norm_sub_rev] using hseg
  have htri : ‖L j u‖ ≤ ‖L j (γ σ₀)‖ + ‖L j u - L j (γ σ₀)‖ := norm_le_insert' _ _
  have hlin : σ₀ - u.re ≤ |σ₀| + |u.re| := by
    linarith [le_abs_self σ₀, neg_le_abs u.re]
  have hmul_le : c⁻¹ * (σ₀ - u.re) ≤ c⁻¹ * |σ₀| + c⁻¹ * |u.re| := by
    calc c⁻¹ * (σ₀ - u.re) ≤ c⁻¹ * (|σ₀| + |u.re|) :=
          mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hc.le)
      _ = c⁻¹ * |σ₀| + c⁻¹ * |u.re| := mul_add _ _ _
  dsimp [C₀, γ] at hbase_le hdiff_le htri ⊢
  linarith

/-- **Cauchy transform partial fractions, continuation, and logarithmic growth on the corridor**:
for any complex polynomial `P` of degree $n \ge 1$ and any $r_0 > 0$ strictly below every nonzero
modulus in `PaperLib.Polynomial.criticalEndpointValues P 0 1`, there exist a sublevel constant
$c > 0$, a sector angle $\theta_0 \in \mathbb{R}$, a half-width $\varepsilon_0 \in (0, \pi / 2)$,
a threshold $\sigma_\infty > \max(0, \log r_0)$, and holomorphic root and logarithm branches `z j`,
`L j` on `T = PaperLib.Complex.logCorridor r₀ ε₀` such that
$H(u) = -\sum_{j=1}^n L_j(u) / P'(z_j(u))$ is holomorphic on `T`, equals
$\int_0^1 (\omega(u) - P(x))^{-1} \, dx$ on the right half-strip
$\{\mathrm{Re}\,u > \sigma_\infty,\; |\mathrm{Im}\,u| < \varepsilon_0\}$, uniquely continues every
holomorphic function matching that Cauchy transform on the right half-strip, and satisfies
$|L_j'(u)| \le c^{-1}$ and $|L_j(u)| \le C_0 + c^{-1} |\mathrm{Re}\,u|$ on left half-strips
$\{\mathrm{Re}\,u \le \log(r_0 / 2),\; |\mathrm{Im}\,u| \le B_{\mathrm{im}}\}$. -/
theorem exists_cauchyTransform_continuation_on_logCorridor {P : ℂ[X]}
    (hdeg : 1 ≤ P.natDegree) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hS : ∀ s ∈ criticalEndpointValues P 0 1, s ≠ 0 → r₀ < ‖s‖) :
    ∃ (c θ₀ ε₀ σ_inf : ℝ) (z L : Fin P.natDegree → ℂ → ℂ),
      let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
      let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
      let H : ℂ → ℂ := fun u ↦ -∑ j : Fin P.natDegree, L j u / P.derivative.eval (z j u)
      0 < c ∧
      (0 < ε₀ ∧ ε₀ < Real.pi / 2) ∧
      max 0 (Real.log r₀) < σ_inf ∧
      DifferentiableOn ℂ H T ∧
      (∀ u ∈ T, ∀ j : Fin P.natDegree,
        P.eval (z j u) = ω u ∧ P.derivative.eval (z j u) ≠ 0) ∧
      (∀ z₀ : ℂ, ‖P.eval z₀‖ ≤ r₀ / 2 →
        c * ‖P.eval z₀‖ ^ (P.natDegree - 1) ≤ ‖P.derivative.eval z₀‖ ^ P.natDegree ∧
        c * ‖P.eval z₀‖ ≤ ‖P.derivative.eval z₀ * z₀ * (z₀ - 1)‖) ∧
      (∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ →
        Real.exp u.re > intervalSupNorm P 0 1 ∧
        ∫ x in (0 : ℝ)..1, (ω u - P.eval (x : ℂ))⁻¹ = H u) ∧
      (∀ G_tilde : ℂ → ℂ, DifferentiableOn ℂ G_tilde T →
        (∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ →
          G_tilde u = ∫ x in (0 : ℝ)..1, (ω u - P.eval (x : ℂ))⁻¹) →
        ∀ u ∈ T, G_tilde u = H u) ∧
      (∀ u ∈ T, u.re ≤ Real.log (r₀ / 2) → ∀ j : Fin P.natDegree,
        ‖deriv (L j) u‖ ≤ c⁻¹) ∧
      (∀ B_im : ℝ, ∃ C₀ > 0, ∀ j : Fin P.natDegree, ∀ u : ℂ,
        u.re ≤ Real.log (r₀ / 2) → |u.im| ≤ B_im →
        ‖L j u‖ ≤ C₀ + c⁻¹ * |u.re|) := by
  obtain ⟨c, hc_pos, hsub⟩ := exists_sublevel_derivative_lower_bounds hdeg hr₀ hS
  obtain ⟨θ₀, ε₀, σ_inf, z, L, hε₀, hσ_inf, -, hz_diff, hL_diff, hz_inj, hz_props, hP_fac, -,
    hL_T, hlarge⟩ := exists_holomorphic_root_and_log_branches_on_logCorridor hdeg hr₀ hS
  let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
  let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
  let H : ℂ → ℂ := fun u ↦ -∑ j : Fin P.natDegree, L j u / P.derivative.eval (z j u)
  have hT_open : IsOpen T := PaperLib.Complex.isOpen_logCorridor r₀ ε₀
  have hH_diff : DifferentiableOn ℂ H T := by
    refine DifferentiableOn.neg (DifferentiableOn.fun_sum fun j _ u hu ↦ ?_)
    have hL_at : DifferentiableAt ℂ (L j) u := (hL_diff j).differentiableAt (hT_open.mem_nhds hu)
    have hz_at : DifferentiableAt ℂ (z j) u := (hz_diff j).differentiableAt (hT_open.mem_nhds hu)
    have hd_at : DifferentiableAt ℂ (fun v ↦ P.derivative.eval (z j v)) u :=
      (P.derivative.hasDerivAt (z j u)).differentiableAt.comp u hz_at
    exact (hL_at.div hd_at (hz_props u hu j).2.2.2).differentiableWithinAt
  have hright : ∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ →
      Real.exp u.re > intervalSupNorm P 0 1 ∧
      ∫ x in (0 : ℝ)..1, (ω u - P.eval (x : ℂ))⁻¹ = H u := by
    intro u hre him
    have huT : u ∈ T := PaperLib.Complex.mem_logCorridor.mpr (Or.inr him)
    rcases hlarge u hre him with ⟨hsup_lt, hbranches⟩
    refine ⟨hsup_lt, ?_⟩
    rw [integral_zero_one_inv_sub_eval_eq_neg_sum_log hdeg (hz_inj u huT) (hP_fac u huT)
      (fun j ↦ (hbranches j).1)]
    dsimp [H]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hbranches j).2]
  have hL_deriv_bound : ∀ u ∈ T, u.re ≤ Real.log (r₀ / 2) → ∀ j : Fin P.natDegree,
      ‖deriv (L j) u‖ ≤ c⁻¹ :=
    norm_deriv_logBranch_le_inv hr₀ hc_pos (fun z₀ hz₀ ↦ (hsub z₀ hz₀).2)
      (fun u hu j ↦ (hz_props u hu j).1) (fun u hu j ↦ (hL_T u hu j).2)
  refine ⟨c, θ₀, ε₀, σ_inf, z, L, hc_pos, hε₀, hσ_inf, hH_diff,
    fun u hu j ↦ ⟨(hz_props u hu j).1, (hz_props u hu j).2.2.2⟩, hsub, hright,
    fun G_tilde hG_diff hG_eq ↦ eqOn_logCorridor_of_eqOn_rightHalfStrip hr₀ hε₀.1 hG_diff hH_diff
      (fun u hre him ↦ (hG_eq u hre him).trans (hright u hre him).2),
    hL_deriv_bound,
    exists_norm_logBranch_le_on_leftHalfStrip hr₀ hc_pos hL_diff hL_deriv_bound⟩

/-! ### 2. The Müger–Tuset Positivity Theorem -/

private lemma summable_norm_intervalMoment_mul_pow_of_asympMomentGrowth_le_zero {P : ℂ[X]}
    (h0 : asympMomentGrowth P 0 1 ≤ 0) {R : ℝ} (hR : 0 < R) :
    Summable (fun p : ℕ ↦ ‖intervalMoment P 0 1 p‖ * R ^ p) := by
  have hls : Filter.limsup (fun p : ℕ ↦ ‖intervalMoment P 0 1 p‖ ^ ((1 : ℝ) / (p : ℝ)))
      Filter.atTop ≤ 0 := by
    simpa only [PaperLib.Polynomial.asympMomentGrowth_def,
      PaperLib.MeasureTheory.asympMomentGrowth_def,
      ← PaperLib.Polynomial.intervalMoment_def] using h0
  have hε : 0 < (2 * R)⁻¹ := by positivity
  have hev := Filter.eventually_lt_of_limsup_lt (hls.trans_lt hε)
    (isBoundedUnder_le_root_intervalMoment P 0 1)
  have hbound : ∀ᶠ p : ℕ in Filter.atTop,
      ‖‖intervalMoment P 0 1 p‖ * R ^ p‖ ≤ (1 / 2 : ℝ) ^ p := by
    filter_upwards [hev, Filter.eventually_ne_atTop 0] with p hp hp0
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    have hmom_le : ‖intervalMoment P 0 1 p‖ ≤ ((2 * R)⁻¹) ^ p := by
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hp.le hp_pos.le
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hrpow
      exact hrpow
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le p))]
    calc ‖intervalMoment P 0 1 p‖ * R ^ p
        ≤ ((2 * R)⁻¹) ^ p * R ^ p := mul_le_mul_of_nonneg_right hmom_le (pow_nonneg hR.le p)
      _ = ((2 * R)⁻¹ * R) ^ p := (mul_pow _ _ _).symm
      _ = (1 / 2 : ℝ) ^ p := by congr 1; field_simp [hR.ne']
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hbound

private lemma exists_entire_momentSeries_of_asympMomentGrowth_le_zero {P : ℂ[X]}
    (h0 : asympMomentGrowth P 0 1 ≤ 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 1 ∧
      ∀ w : ℂ, intervalSupNorm P 0 1 < ‖w‖ →
        w⁻¹ * F w⁻¹ = ∫ x in (0 : ℝ)..1, (w - P.eval (x : ℂ))⁻¹ := by
  let F : ℂ → ℂ := fun z ↦ ∑' p : ℕ, intervalMoment P 0 1 p * z ^ p
  have hF0 : F 0 = 1 := by
    dsimp [F]
    rw [tsum_eq_single 0]
    · simp
    · intro p hp; simp [zero_pow hp]
  have hF_diff : Differentiable ℂ F := by
    intro z₀
    let R : ℝ := ‖z₀‖ + 1
    have hR_pos : 0 < R := by positivity
    have hsum := summable_norm_intervalMoment_mul_pow_of_asympMomentGrowth_le_zero h0 hR_pos
    have hball : DifferentiableOn ℂ F (Metric.ball 0 R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsum
        (fun p ↦ by fun_prop) Metric.isOpen_ball fun p w hw ↦ ?_
      have hw_le : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le p) (norm_nonneg _)
    exact hball.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))
  refine ⟨F, hF_diff, hF0, fun w hw ↦ ?_⟩
  have hw_pos : 0 < ‖w‖ := (intervalSupNorm_nonneg P zero_le_one).trans_lt hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
  let q : ℝ := intervalSupNorm P 0 1 / ‖w‖
  have hq0 : 0 ≤ q := div_nonneg (intervalSupNorm_nonneg P zero_le_one) hw_pos.le
  have hq1 : q < 1 := (div_lt_one hw_pos).mpr hw
  have hq_sum : Summable (fun p : ℕ ↦ ‖w‖⁻¹ * q ^ p) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left ‖w‖⁻¹
  have hint_sum : HasSum (fun p : ℕ ↦ ∫ x in (0 : ℝ)..1, P.eval (x : ℂ) ^ p / w ^ (p + 1))
      (∫ x in (0 : ℝ)..1, (w - P.eval (x : ℂ))⁻¹) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ ↦ ‖w‖⁻¹ * q ^ p)
      (fun p ↦ (by fun_prop : Continuous fun x : ℝ ↦
        P.eval (x : ℂ) ^ p / w ^ (p + 1)).aestronglyMeasurable)
      (fun p ↦ Filter.Eventually.of_forall fun x hx ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦ hq_sum)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x hx ↦ ?_)
    · have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact Set.Ioc_subset_Icc_self hx
      have hPx : ‖P.eval (x : ℂ)‖ ≤ intervalSupNorm P 0 1 := norm_eval_le_intervalSupNorm P hx_Icc
      have hrew : ‖P.eval (x : ℂ) ^ p / w ^ (p + 1)‖ =
          ‖w‖⁻¹ * (‖P.eval (x : ℂ)‖ / ‖w‖) ^ p := by
        rw [norm_div, norm_pow, norm_pow, pow_succ, div_pow]
        field_simp [hw_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hw_pos.le)
          (div_le_div_of_nonneg_right hPx hw_pos.le) p)
        (inv_nonneg.mpr hw_pos.le)
    · have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact Set.Ioc_subset_Icc_self hx
      have hPx_lt : ‖P.eval (x : ℂ)‖ < ‖w‖ :=
        (norm_eval_le_intervalSupNorm P hx_Icc).trans_lt hw
      have hr_lt : ‖P.eval (x : ℂ) / w‖ < 1 := by
        rw [norm_div, div_lt_one hw_pos]
        exact hPx_lt
      have hsub_ne : w - P.eval (x : ℂ) ≠ 0 := fun h0_sub ↦ by
        rw [sub_eq_zero.mp h0_sub] at hPx_lt
        exact lt_irrefl _ hPx_lt
      convert (hasSum_geometric_of_norm_lt_one hr_lt).mul_left w⁻¹ using 1
      · ext p; rw [div_pow, pow_succ]; field_simp [hw0]
      · field_simp [hw0, hsub_ne]
  have hF_sum : HasSum (fun p : ℕ ↦ ∫ x in (0 : ℝ)..1, P.eval (x : ℂ) ^ p / w ^ (p + 1))
      (w⁻¹ * F w⁻¹) := by
    have hR_inv : 0 < ‖w⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hw0)
    have hterm_sum : Summable (fun p : ℕ ↦ intervalMoment P 0 1 p * (w⁻¹) ^ p) := by
      refine Summable.of_norm ?_
      simpa only [norm_mul, norm_pow] using
        summable_norm_intervalMoment_mul_pow_of_asympMomentGrowth_le_zero h0 hR_inv
    convert hterm_sum.hasSum.mul_left w⁻¹ using 1
    ext p
    have hfun : (fun x : ℝ ↦ P.eval (x : ℂ) ^ p / w ^ (p + 1)) =
        fun x : ℝ ↦ (w⁻¹ * (w⁻¹) ^ p) * P.eval (x : ℂ) ^ p := by
      ext x; rw [pow_succ, inv_pow]; field_simp [hw0]
    rw [hfun, intervalIntegral.integral_const_mul, ← intervalMoment_eq_integral]
    ring
  exact hF_sum.unique hint_sum

private lemma norm_entire_le_div_rpow_of_corridor_continuation {P : ℂ[X]}
    (hdeg : 1 ≤ P.natDegree) {r₀ ε₀ θ₀ c C₀ : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c) (hC₀ : 0 < C₀)
    {z L : Fin P.natDegree → ℂ → ℂ} {F : ℂ → ℂ}
    (hz_T : ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀, ∀ j : Fin P.natDegree,
      P.eval (z j u) = Complex.exp (u + θ₀ * Complex.I) ∧ P.derivative.eval (z j u) ≠ 0)
    (hsub : ∀ z₀ : ℂ, ‖P.eval z₀‖ ≤ r₀ / 2 →
      c * ‖P.eval z₀‖ ^ (P.natDegree - 1) ≤ ‖P.derivative.eval z₀‖ ^ P.natDegree)
    (hF_eq : ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀,
      (Complex.exp (u + θ₀ * Complex.I))⁻¹ * F (Complex.exp (u + θ₀ * Complex.I))⁻¹ =
        -∑ j : Fin P.natDegree, L j u / P.derivative.eval (z j u))
    (hL_growth : ∀ j : Fin P.natDegree, ∀ u : ℂ,
      u.re ≤ Real.log (r₀ / 2) → |u.im| ≤ Real.pi + |θ₀| →
      ‖L j u‖ ≤ C₀ + c⁻¹ * |u.re|) :
    let n : ℕ := P.natDegree
    let K_const : ℝ :=
      (n : ℝ) * ((C₀ + 2 * (n : ℝ) * c⁻¹) / (c ^ ((1 : ℝ) / (n : ℝ))))
    ∀ w : ℂ, max (2 / r₀) (Real.exp 1) ≤ ‖w‖ →
      ‖F w‖ ≤ K_const / ‖w‖ ^ ((1 : ℝ) / (2 * (n : ℝ))) := by
  intro n K_const w hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ge_exp1 : Real.exp 1 ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hw_gt_one : 1 < ‖w‖ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hw_ge_exp1
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw_gt_one
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hw_ge_two_div : 2 / r₀ ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hinv_le : ‖w‖⁻¹ ≤ r₀ / 2 := by
    rw [inv_le_comm₀ hw_pos (half_pos hr₀), inv_div]
    exact hw_ge_two_div
  let τ : ℝ := -Complex.arg w - θ₀
  let u : ℂ := ((-Real.log ‖w‖ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  have hu_re : u.re = -Real.log ‖w‖ := by simp [u]
  have hu_im : u.im = τ := by simp [u]
  have hu_re_le : u.re ≤ Real.log (r₀ / 2) := by
    rw [hu_re, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hw_pos) hinv_le
  have hu_T : u ∈ PaperLib.Complex.logCorridor r₀ ε₀ :=
    PaperLib.Complex.mem_logCorridor.mpr
      (Or.inl (hu_re_le.trans_lt (Real.log_lt_log (half_pos hr₀) (half_lt_self hr₀))))
  have hu_im_le : |u.im| ≤ Real.pi + |θ₀| := by
    rw [hu_im]
    dsimp [τ]
    calc |-Complex.arg w - θ₀| = |-(Complex.arg w + θ₀)| := by ring_nf
      _ = |Complex.arg w + θ₀| := abs_neg _
      _ ≤ |Complex.arg w| + |θ₀| := abs_add_le _ _
      _ ≤ Real.pi + |θ₀| := add_le_add_left (Complex.abs_arg_le_pi w) _
  have hω_eq : Complex.exp (u + θ₀ * Complex.I) = w⁻¹ := by
    have hexp_arg : u + θ₀ * Complex.I =
        -(((Real.log ‖w‖ : ℝ) : ℂ) + (Complex.arg w : ℂ) * Complex.I) := by
      dsimp [u, τ]; push_cast; ring
    rw [hexp_arg, Complex.exp_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hw_pos,
      Complex.norm_mul_exp_arg_mul_I]
  have hFw_eq : F w = -w⁻¹ * ∑ j : Fin n, L j u / P.derivative.eval (z j u) := by
    have hid := hF_eq u hu_T
    rw [hω_eq, inv_inv] at hid
    calc F w = w⁻¹ * (w * F w) := by field_simp [hw_ne]
      _ = w⁻¹ * (-∑ j : Fin n, L j u / P.derivative.eval (z j u)) := by rw [hid]
      _ = -w⁻¹ * ∑ j : Fin n, L j u / P.derivative.eval (z j u) := by ring
  let t : ℝ := ‖w‖ ^ ((1 : ℝ) / (2 * (n : ℝ)))
  have ht_ge_one : 1 ≤ t := Real.one_le_rpow hw_gt_one.le (by positivity)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge_one
  let c_rt : ℝ := c ^ ((1 : ℝ) / (n : ℝ))
  have hc_rt_pos : 0 < c_rt := Real.rpow_pos_of_pos hc _
  have hlog_pos : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hw_gt_one.le
  have hlog_le : Real.log ‖w‖ ≤ 2 * (n : ℝ) * t := by
    have hexp_s := Real.add_one_le_exp (Real.log ‖w‖ / (2 * (n : ℝ)))
    have hexp_eq : Real.exp (Real.log ‖w‖ / (2 * (n : ℝ))) = t := by
      dsimp [t]
      rw [Real.rpow_def_of_pos hw_pos, mul_one_div]
    rw [hexp_eq, div_add_one (by positivity), div_le_iff₀ (by positivity)] at hexp_s
    linarith
  have hcrt_t_pow : (c_rt * t ^ 2) ^ n = c * ‖w‖ := by
    have hcrt_n : c_rt ^ n = c := by
      dsimp [c_rt]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have ht2_n : (t ^ 2) ^ n = ‖w‖ := by
      dsimp [t]
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]
      have hexp_one : (1 : ℝ) / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [hn_pos.ne']
      rw [hexp_one, Real.rpow_one]
    rw [mul_pow, hcrt_n, ht2_n]
  have hterm_le : ∀ j : Fin n,
      ‖w‖⁻¹ * ‖L j u / P.derivative.eval (z j u)‖ ≤
        ((C₀ + 2 * (n : ℝ) * c⁻¹) / c_rt) / t := by
    intro j
    rcases hz_T u hu_T j with ⟨hz_ev, hd_ne⟩
    have hd_pos : 0 < ‖P.derivative.eval (z j u)‖ := norm_pos_iff.mpr hd_ne
    have hPz_norm : ‖P.eval (z j u)‖ = ‖w‖⁻¹ := by
      rw [hz_ev, hω_eq, norm_inv]
    have hsub_j : c * (‖w‖⁻¹) ^ (n - 1) ≤ ‖P.derivative.eval (z j u)‖ ^ n := by
      simpa only [hPz_norm] using hsub (z j u) (hPz_norm.trans_le hinv_le)
    have hpow_le : (c_rt * t ^ 2) ^ n ≤ (‖w‖ * ‖P.derivative.eval (z j u)‖) ^ n := by
      rw [hcrt_t_pow, mul_pow]
      have hw_split : ‖w‖ ^ n * (‖w‖⁻¹) ^ (n - 1) = ‖w‖ := by
        have hn_pos_nat : 1 ≤ n := hdeg
        have hn_eq : ‖w‖ ^ n = ‖w‖ * ‖w‖ ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn_pos_nat, pow_succ']
        rw [hn_eq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hw_pos.ne', one_pow, mul_one]
      calc c * ‖w‖ = c * (‖w‖ ^ n * (‖w‖⁻¹) ^ (n - 1)) := by rw [hw_split]
        _ = ‖w‖ ^ n * (c * (‖w‖⁻¹) ^ (n - 1)) := by ring
        _ ≤ ‖w‖ ^ n * ‖P.derivative.eval (z j u)‖ ^ n :=
            mul_le_mul_of_nonneg_left hsub_j (pow_nonneg hw_pos.le n)
    have hprod_ge : c_rt * t ^ 2 ≤ ‖w‖ * ‖P.derivative.eval (z j u)‖ :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : n ≠ 0)).mp hpow_le
    have hL_le : ‖L j u‖ ≤ (C₀ + 2 * (n : ℝ) * c⁻¹) * t := by
      have h1 := hL_growth j u hu_re_le hu_im_le
      rw [hu_re, abs_neg, abs_of_nonneg hlog_pos] at h1
      calc ‖L j u‖ ≤ C₀ + c⁻¹ * Real.log ‖w‖ := h1
        _ ≤ C₀ * t + c⁻¹ * (2 * (n : ℝ) * t) :=
            add_le_add (le_mul_of_one_le_right hC₀.le ht_ge_one)
              (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hc.le))
        _ = (C₀ + 2 * (n : ℝ) * c⁻¹) * t := by ring
    have hdiv_rew : ‖w‖⁻¹ * ‖L j u / P.derivative.eval (z j u)‖ =
        ‖L j u‖ / (‖w‖ * ‖P.derivative.eval (z j u)‖) := by
      rw [norm_div]
      field_simp [hw_pos.ne', hd_pos.ne']
    rw [hdiv_rew]
    calc ‖L j u‖ / (‖w‖ * ‖P.derivative.eval (z j u)‖)
        ≤ ((C₀ + 2 * (n : ℝ) * c⁻¹) * t) / (c_rt * t ^ 2) :=
          div_le_div₀ (by positivity) hL_le (by positivity) hprod_ge
      _ = ((C₀ + 2 * (n : ℝ) * c⁻¹) / c_rt) / t := by
          field_simp [hc_rt_pos.ne', ht_pos.ne']
  rw [hFw_eq, norm_mul, norm_neg, norm_inv]
  calc ‖w‖⁻¹ * ‖∑ j : Fin n, L j u / P.derivative.eval (z j u)‖
      ≤ ‖w‖⁻¹ * ∑ j : Fin n, ‖L j u / P.derivative.eval (z j u)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hw_pos.le)
    _ = ∑ j : Fin n, ‖w‖⁻¹ * ‖L j u / P.derivative.eval (z j u)‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _j : Fin n, (((C₀ + 2 * (n : ℝ) * c⁻¹) / c_rt) / t) :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = K_const / t := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        dsimp [K_const]
        ring

/-- **Müger–Tuset positivity theorem on the unit interval**: for every nonzero complex polynomial
`P : ℂ[X]`, the asymptotic root-moment growth rate `PaperLib.Polynomial.asympMomentGrowth P 0 1` on
$[0, 1]$ is strictly positive. -/
theorem asympMomentGrowth_unit_pos {P : ℂ[X]} (hP : P ≠ 0) :
    0 < asympMomentGrowth P 0 1 := by
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg
  · rw [eq_C_of_natDegree_eq_zero hdeg0] at hP ⊢
    have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by simp [h0])
    rw [asympMomentGrowth_C zero_lt_one]
    exact norm_pos_iff.mpr hc0
  · by_contra! hle
    obtain ⟨F, hF_diff, hF0, hF_cauchy⟩ :=
      exists_entire_momentSeries_of_asympMomentGrowth_le_zero hle
    obtain ⟨r₀, hr₀_pos, -, hS⟩ := exists_pos_lt_norm_criticalEndpointValues (P := P) hdeg
    obtain ⟨c, θ₀, ε₀, σ_inf, z, L, hc_pos, -, -, -, hz_T, hsub, hright, hcont, -, hgrowth⟩ :=
      exists_cauchyTransform_continuation_on_logCorridor hdeg hr₀_pos hS
    obtain ⟨C₀, hC₀_pos, hL_growth⟩ := hgrowth (Real.pi + |θ₀|)
    let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
    let G_tilde : ℂ → ℂ := fun u ↦ (ω u)⁻¹ * F (ω u)⁻¹
    have hω_diff : Differentiable ℂ ω := by dsimp [ω]; fun_prop
    have hω_ne : ∀ u : ℂ, ω u ≠ 0 := fun u ↦ Complex.exp_ne_zero _
    have hG_diff : DifferentiableOn ℂ G_tilde (PaperLib.Complex.logCorridor r₀ ε₀) := by
      refine Differentiable.differentiableOn ?_
      intro u
      exact (hω_diff.differentiableAt.inv (hω_ne u)).mul
        (hF_diff.differentiableAt.comp u (hω_diff.differentiableAt.inv (hω_ne u)))
    have hG_right : ∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ →
        G_tilde u = ∫ x in (0 : ℝ)..1, (ω u - P.eval (x : ℂ))⁻¹ := by
      intro u hre him
      have hnorm_ω : ‖ω u‖ = Real.exp u.re := by
        dsimp [ω]; rw [Complex.norm_exp]; simp
      exact hF_cauchy (ω u) (hnorm_ω ▸ (hright u hre him).1)
    have hG_T := hcont G_tilde hG_diff hG_right
    let n : ℕ := P.natDegree
    let K_const : ℝ := (n : ℝ) * ((C₀ + 2 * (n : ℝ) * c⁻¹) / (c ^ ((1 : ℝ) / (n : ℝ))))
    have hK_pos : 0 < K_const := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have : 0 < c ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hc_pos _
      dsimp [K_const]; positivity
    let R₁ : ℝ := max (2 / r₀) (Real.exp 1)
    have hR₁_gt_one : 1 < R₁ :=
      (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (le_max_right _ _)
    have hdecay : ∀ w : ℂ, R₁ ≤ ‖w‖ →
        ‖F w‖ ≤ K_const / ‖w‖ ^ ((1 : ℝ) / (2 * (n : ℝ))) :=
      norm_entire_le_div_rpow_of_corridor_continuation hdeg hr₀_pos hc_pos hC₀_pos hz_T
        (fun z₀ hz₀ ↦ (hsub z₀ hz₀).1) hG_T hL_growth
    obtain ⟨M_ball, hM_ball⟩ :=
      ((isCompact_closedBall (0 : ℂ) R₁).image hF_diff.continuous.norm).bddAbove
    have hF_bdd : Bornology.IsBounded (Set.range F) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max M_ball K_const, ?_⟩
      rintro _ ⟨w, rfl⟩
      rcases le_or_gt ‖w‖ R₁ with hw_in | hw_out
      · have hw_ball : w ∈ Metric.closedBall (0 : ℂ) R₁ := by
          simpa [Metric.mem_closedBall] using hw_in
        exact (hM_ball (Set.mem_image_of_mem _ hw_ball)).trans (le_max_left _ _)
      · have ht1 : 1 ≤ ‖w‖ ^ ((1 : ℝ) / (2 * (n : ℝ))) :=
          Real.one_le_rpow (hR₁_gt_one.le.trans hw_out.le) (by positivity)
        exact ((hdecay w hw_out.le).trans (div_le_self hK_pos.le ht1)).trans (le_max_right _ _)
    let x_big : ℝ := max R₁ ((2 * K_const + 1) ^ (2 * n))
    have hx_ge_R₁ : R₁ ≤ x_big := le_max_left _ _
    have hx_pos : 0 < x_big := (zero_lt_one.trans hR₁_gt_one).trans_le hx_ge_R₁
    have hnorm_x : ‖(x_big : ℂ)‖ = x_big := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have ht_big : 2 * K_const + 1 ≤ ‖(x_big : ℂ)‖ ^ ((1 : ℝ) / (2 * (n : ℝ))) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_le : (2 * K_const + 1) ^ (2 * n) ≤ ‖(x_big : ℂ)‖ := by
        rw [hnorm_x]; exact le_max_right R₁ _
      have hrpow := Real.rpow_le_rpow (by positivity) hpow_le
        (by positivity : 0 ≤ (1 : ℝ) / (2 * (n : ℝ)))
      rw [← Real.rpow_natCast (2 * K_const + 1) (2 * n), ← Real.rpow_mul (by positivity)] at hrpow
      have hexp_one : ((2 * n : ℕ) : ℝ) * ((1 : ℝ) / (2 * (n : ℝ))) = 1 := by
        push_cast; field_simp [hn_pos.ne']
      rwa [hexp_one, Real.rpow_one] at hrpow
    have hFx_eq_one : F (x_big : ℂ) = 1 :=
      (hF_diff.apply_eq_apply_of_bounded hF_bdd (x_big : ℂ) 0).trans hF0
    have hFx_le : ‖F (x_big : ℂ)‖ ≤ K_const / (2 * K_const + 1) :=
      (hdecay (x_big : ℂ) (by rw [hnorm_x]; exact hx_ge_R₁)).trans
        (div_le_div_of_nonneg_left hK_pos.le (by positivity) ht_big)
    rw [hFx_eq_one, norm_one, le_div_iff₀ (by positivity), one_mul] at hFx_le
    linarith

/-- **Müger–Tuset positivity theorem**: for every nonzero complex polynomial `P : ℂ[X]` and every
nondegenerate compact interval $[a, b]$ ($a < b$), the asymptotic root-moment growth rate
`PaperLib.Polynomial.asympMomentGrowth P a b` is strictly positive. -/
theorem asympMomentGrowth_pos {P : ℂ[X]} {a b : ℝ} (hab : a < b) (hP : P ≠ 0) :
    0 < asympMomentGrowth P a b := by
  rw [← asympMomentGrowth_comp_affineIntervalPoly P hab zero_lt_one]
  exact asympMomentGrowth_unit_pos ((comp_affineIntervalPoly_ne_zero_iff P hab zero_lt_one).mpr hP)

/-! ### 3. Normalized Moment-to-Supremum Ratio Bounds -/

/-- For every nonzero complex polynomial `P : ℂ[X]` and $a < b$, the normalized asymptotic moment
ratio `PaperLib.Polynomial.asympMomentGrowth P a b / PaperLib.Polynomial.intervalSupNorm P a b` is
strictly positive. -/
theorem asympMomentGrowth_div_intervalSupNorm_pos {P : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hP : P ≠ 0) :
    0 < asympMomentGrowth P a b / intervalSupNorm P a b :=
  div_pos (asympMomentGrowth_pos hab hP) (intervalSupNorm_pos hab hP)

/-- For every complex polynomial `P : ℂ[X]` and $a \le b$, the normalized asymptotic moment ratio
`PaperLib.Polynomial.asympMomentGrowth P a b / PaperLib.Polynomial.intervalSupNorm P a b` is at most
$1$. -/
theorem asympMomentGrowth_div_intervalSupNorm_le_one (P : ℂ[X]) {a b : ℝ}
    (hab : a ≤ b) :
    asympMomentGrowth P a b / intervalSupNorm P a b ≤ 1 := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [asympMomentGrowth_zero, zero_div]
    exact zero_le_one
  · rcases hab.eq_or_lt with rfl | hlt
    · rw [asympMomentGrowth_same, zero_div]
      exact zero_le_one
    · exact (div_le_one (intervalSupNorm_pos hlt hP)).mpr
        (asympMomentGrowth_le_intervalSupNorm P hab)

/-- For every nonzero complex polynomial `P : ℂ[X]` with real coefficients and $a < b$, the
normalized asymptotic moment ratio
`PaperLib.Polynomial.asympMomentGrowth P a b / PaperLib.Polynomial.intervalSupNorm P a b` equals
$1$. -/
theorem asympMomentGrowth_div_intervalSupNorm_eq_one_of_coeff_im_eq_zero {P : ℂ[X]}
    {a b : ℝ} (hab : a < b) (hP : P ≠ 0) (hcoeff : ∀ n : ℕ, (P.coeff n).im = 0) :
    asympMomentGrowth P a b / intervalSupNorm P a b = 1 := by
  rw [asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero hab hcoeff]
  exact div_self (intervalSupNorm_pos hab hP).ne'

/-- For every nonzero complex polynomial `P : ℂ[X]` of degree at most $1$ and $a < b$, the
normalized asymptotic moment ratio
`PaperLib.Polynomial.asympMomentGrowth P a b / PaperLib.Polynomial.intervalSupNorm P a b` equals
$1$. -/
theorem asympMomentGrowth_div_intervalSupNorm_eq_one_of_natDegree_le_one {P : ℂ[X]}
    {a b : ℝ} (hab : a < b) (hP : P ≠ 0) (hdeg : P.natDegree ≤ 1) :
    asympMomentGrowth P a b / intervalSupNorm P a b = 1 := by
  rw [asympMomentGrowth_eq_intervalSupNorm_of_natDegree_le_one hab hdeg]
  exact div_self (intervalSupNorm_pos hab hP).ne'

end PaperLib.Polynomial
