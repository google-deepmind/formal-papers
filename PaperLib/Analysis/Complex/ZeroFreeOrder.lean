module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import TauCeti.Analysis.Complex.BorelCaratheodory
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Complex.Liouville

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Exponential Representation of Zero-Free Entire Functions of Finite Order

By Borel–Carathéodory bounds for entire logarithms (`Differentiable.isBigO_of_cexp_isBigO`) and
the polynomial Liouville growth theorem
(`Differentiable.exists_eq_polynomial_eval_of_isLittleO_pow`), every zero-free entire function
`f : ℂ → ℂ` of growth order strictly below `d + 1` admits a global exponential representation
`f z = Complex.exp (P.eval z)` for a complex polynomial `P` of degree at most `d`.

Specializing to order at most `2` yields the quadratic exponential representation
`f z = Complex.exp (a₀ + a₁ * z + a₂ * z ^ 2)` used in Hadamard factorization, Cramér's
decomposition theorem, and the Marcinkiewicz–Lukacs characterization of Gaussian laws. Pushing this
representation onto complex lines `w ↦ f (w • v)` in an arbitrary complex normed vector space `E`
and identifying the Taylor coefficients at `0` via the first and second Fréchet derivatives yields
a global quadratic exponential representation `f z = Complex.exp (c₀ + L z + B z z)` in terms of a
continuous `ℂ`-linear functional `L : E →L[ℂ] ℂ` and a symmetric continuous `ℂ`-bilinear form
`B : E →L[ℂ] E →L[ℂ] ℂ`.

## Main declarations

* `Differentiable.exists_eq_polynomial_eval_of_isBigO_exp_rpow`: if `H : ℂ → ℂ` is entire and
  `Complex.exp ∘ H =O[cobounded ℂ] (fun z ↦ Real.exp (‖z‖ ^ p))` with `0 ≤ p < d + 1`, then `H` is
  a complex polynomial of degree at most `d`.
* `Differentiable.exists_eq_cexp_polynomial_eval_of_isBigO_exp_rpow`: zero-free entire functions of
  growth order `< d + 1` equal `Complex.exp (P.eval z)` with `P.natDegree ≤ d`.
* `Differentiable.exists_eq_cexp_quadratic_of_norm_le_exp_sq`,
  `Differentiable.exists_eq_cexp_quadratic_of_norm_le_exp_sq_of_map_zero`: quadratic exponential
  representation `Complex.exp (a₀ + a₁ * z + a₂ * z ^ 2)` (and `a₀ = 0` when `f 0 = 1`) under
  Gaussian-type growth `‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2)`.
* `Differentiable.exists_eq_cexp_quadratic_of_line_norm_le_exp_sq`: multivariate complex quadratic
  exponential representation `f z = Complex.exp (c₀ + L z + B z z)` on any complex normed space `E`
  from slice-wise order-2 bounds along lines `w ↦ f (w • v)`.
* `Complex.exists_entire_zeroFree_not_cexp_quadratic`,
  `Complex.exists_entire_bounded_exp_sq_not_cexp`: sharpness witnesses showing that neither the
  order-2 growth bound (`z ↦ Complex.exp (z ^ 3)`) nor the nonvanishing hypothesis (`z ↦ z`) can
  be dropped.

## References

* G. M. Feldman, *On a characterization theorem in the space $\mathbb{R}^n$*, arXiv:2307.01132
  (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Asymptotics Bornology Complex Filter Set Topology

section OneDim

private lemma rpow_isLittleO_pow_succ {p : ℝ} {d : ℕ} (hpd : p < (d + 1 : ℝ)) :
    (fun z : ℂ ↦ ‖z‖ ^ p) =o[cobounded ℂ] (· ^ (d + 1)) := by
  have hdiff : 0 < (d + 1 : ℝ) - p := sub_pos.mpr hpd
  have hreal : (fun r : ℝ ↦ r ^ p) =o[atTop] (fun r : ℝ ↦ r ^ (d + 1)) := by
    have hgf : ∀ᶠ r : ℝ in atTop, r ^ (d + 1) = 0 → r ^ p = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hz
      exact False.elim ((pow_ne_zero (d + 1) hr.ne') hz)
    refine (isLittleO_iff_tendsto' hgf).mpr ?_
    refine (tendsto_rpow_neg_atTop hdiff).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← Real.rpow_natCast r (d + 1), ← Real.rpow_sub hr]
    push_cast
    ring_nf
  have hcomp : (fun z : ℂ ↦ ‖z‖ ^ p) =o[cobounded ℂ] (fun z : ℂ ↦ ‖z‖ ^ (d + 1)) :=
    (hreal.comp_tendsto tendsto_norm_cobounded_atTop).congr (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hnorm : (fun z : ℂ ↦ ‖z‖ ^ (d + 1)) =O[cobounded ℂ] (· ^ (d + 1) : ℂ → ℂ) :=
    isBigO_of_le _ fun z ↦ by simp [norm_pow]
  exact hcomp.trans_isBigO hnorm

private lemma isBigO_exp_rpow_half_of_norm_le_exp_sq {f : ℂ → ℂ} {C A : ℝ}
    (hf : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2)) :
    f =O[cobounded ℂ] (fun z : ℂ ↦ Real.exp (‖z‖ ^ ((5 : ℝ) / 2))) := by
  have hC : 0 ≤ C := by
    have h0 := hf 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one] at h0
    exact (norm_nonneg (f 0)).trans h0
  refine IsBigO.of_bound (max C 1) ?_
  have hthr : ∀ᶠ z : ℂ in cobounded ℂ, max 1 |A| ≤ ‖z‖ ^ ((1 : ℝ) / 2) := by
    have hlim : Tendsto (fun z : ℂ ↦ ‖z‖ ^ ((1 : ℝ) / 2)) (cobounded ℂ) atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_norm_cobounded_atTop
    exact hlim.eventually (eventually_ge_atTop (max 1 |A|))
  filter_upwards [hthr] with z hz
  have hz1 : 1 ≤ ‖z‖ ^ ((1 : ℝ) / 2) := (le_max_left 1 |A|).trans hz
  have hzA : A ≤ ‖z‖ ^ ((1 : ℝ) / 2) := (le_abs_self A).trans ((le_max_right 1 |A|).trans hz)
  have hnonneg : 0 ≤ ‖z‖ ^ ((1 : ℝ) / 2) := zero_le_one.trans hz1
  have hsq : A * ‖z‖ ^ 2 ≤ ‖z‖ ^ ((5 : ℝ) / 2) := by
    calc A * ‖z‖ ^ 2 ≤ ‖z‖ ^ ((1 : ℝ) / 2) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hzA (sq_nonneg ‖z‖)
      _ = ‖z‖ ^ ((1 : ℝ) / 2) * ‖z‖ ^ ((2 : ℝ)) := by norm_cast
      _ = ‖z‖ ^ (((1 : ℝ) / 2) + 2) := (Real.rpow_add' (norm_nonneg z) (by norm_num)).symm
      _ = ‖z‖ ^ ((5 : ℝ) / 2) := by norm_num
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2) := hf z
    _ ≤ max C 1 * Real.exp (A * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_nonneg _)
    _ ≤ max C 1 * Real.exp (‖z‖ ^ ((5 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)

/-- An entire exponent `H : ℂ → ℂ` whose exponential satisfies
`Complex.exp (H z) =O[cobounded ℂ] Real.exp (‖z‖ ^ p)` for some `0 ≤ p < d + 1` is a complex
polynomial of degree at most `d`. -/
theorem Differentiable.exists_eq_polynomial_eval_of_isBigO_exp_rpow {H : ℂ → ℂ} {p : ℝ} {d : ℕ}
    (hH : Differentiable ℂ H) (hp0 : 0 ≤ p) (hpd : p < (d + 1 : ℝ))
    (h : (fun z ↦ Complex.exp (H z)) =O[cobounded ℂ] (fun z ↦ Real.exp (‖z‖ ^ p))) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ H = P.eval :=
  hH.exists_eq_polynomial_eval_of_isLittleO_pow
    ((hH.isBigO_of_cexp_isBigO hp0 h).trans_isLittleO (rpow_isLittleO_pow_succ hpd))

/-- A zero-free entire function `f : ℂ → ℂ` satisfying `f =O[cobounded ℂ] Real.exp (‖z‖ ^ p)`
for some `0 ≤ p < d + 1` admits a representation `f z = Complex.exp (P.eval z)` with
`P.natDegree ≤ d`. -/
theorem Differentiable.exists_eq_cexp_polynomial_eval_of_isBigO_exp_rpow {f : ℂ → ℂ} {p : ℝ}
    {d : ℕ} (hf : Differentiable ℂ f) (hf0 : ∀ z : ℂ, f z ≠ 0) (hp0 : 0 ≤ p)
    (hpd : p < (d + 1 : ℝ)) (h : f =O[cobounded ℂ] (fun z ↦ Real.exp (‖z‖ ^ p))) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ ∀ z : ℂ, f z = Complex.exp (P.eval z) := by
  obtain ⟨H, hHd, heq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf.differentiableOn
    (by simpa only [Set.mem_image, Set.mem_univ, true_and, not_exists] using hf0)
  have hfun : (fun z ↦ Complex.exp (H z)) = f := funext fun z ↦ heq (Set.mem_univ z)
  obtain ⟨P, hPdeg, rfl⟩ :=
    (differentiableOn_univ.mp hHd).exists_eq_polynomial_eval_of_isBigO_exp_rpow
      hp0 hpd (hfun.symm ▸ h)
  exact ⟨P, hPdeg, fun z ↦ (heq (Set.mem_univ z)).symm⟩

/-- A zero-free entire function `f : ℂ → ℂ` bounded by `‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2)` is
the exponential of a quadratic polynomial `a₀ + a₁ * z + a₂ * z ^ 2`. -/
theorem Differentiable.exists_eq_cexp_quadratic_of_norm_le_exp_sq {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∀ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C A : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2)) :
    ∃ a₀ a₁ a₂ : ℂ, ∀ z : ℂ, f z = Complex.exp (a₀ + a₁ * z + a₂ * z ^ 2) := by
  obtain ⟨C, A, hCA⟩ := hgrowth
  obtain ⟨P, hPdeg, hP⟩ := hf.exists_eq_cexp_polynomial_eval_of_isBigO_exp_rpow (d := 2) hf0
    (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num : (5 : ℝ) / 2 < (2 : ℕ) + 1)
    (isBigO_exp_rpow_half_of_norm_le_exp_sq hCA)
  let a₀ : ℂ := P.coeff 0
  let a₁ : ℂ := P.coeff 1
  let a₂ : ℂ := P.coeff 2
  refine ⟨a₀, a₁, a₂, fun z ↦ ?_⟩
  rw [hP z]
  congr 1
  rw [P.as_sum_range' (n := 3) (Nat.lt_succ_of_le hPdeg)]
  simp only [a₀, a₁, a₂, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_monomial, pow_zero, mul_one, pow_one]

/-- Normalized specialization of `Differentiable.exists_eq_cexp_quadratic_of_norm_le_exp_sq`: if
`f 0 = 1`, the constant term in the quadratic exponent vanishes. -/
theorem Differentiable.exists_eq_cexp_quadratic_of_norm_le_exp_sq_of_map_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∀ z : ℂ, f z ≠ 0) (hf_zero : f 0 = 1)
    (hgrowth : ∃ C A : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2)) :
    ∃ a₁ a₂ : ℂ, ∀ z : ℂ, f z = Complex.exp (a₁ * z + a₂ * z ^ 2) := by
  obtain ⟨a₀, a₁, a₂, hP⟩ := hf.exists_eq_cexp_quadratic_of_norm_le_exp_sq hf0 hgrowth
  have hexp0 : Complex.exp a₀ = 1 := by
    have h0 := hP 0
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      hf_zero] at h0
    exact h0.symm
  refine ⟨a₁, a₂, fun z ↦ ?_⟩
  rw [hP z, add_assoc, Complex.exp_add, hexp0, one_mul]

end OneDim

section Multivariate

private lemma quadratic_coeff_one_eq_deriv {a₀ a₁ a₂ : ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, g w = Complex.exp (a₀ + a₁ * w + a₂ * w ^ 2)) :
    deriv g 0 = Complex.exp a₀ * a₁ := by
  have hfun : g = fun w : ℂ ↦ Complex.exp (a₀ + a₁ * w + a₂ * w ^ 2) := funext hg
  have hd : HasDerivAt (fun w : ℂ ↦ a₀ + a₁ * w + a₂ * w ^ 2) a₁ 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ a₀ + a₁ * w) a₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a₁).const_add a₀
    have h2 : HasDerivAt (fun w : ℂ ↦ a₂ * w ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul a₂)
    simpa using h1.fun_add h2
  rw [hfun, (hd.cexp).deriv]
  simp

private lemma quadratic_coeff_two_eq_second_deriv {a₀ a₁ a₂ : ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, g w = Complex.exp (a₀ + a₁ * w + a₂ * w ^ 2)) :
    deriv (deriv g) 0 = Complex.exp a₀ * (a₁ ^ 2 + 2 * a₂) := by
  have hfun : g = fun w : ℂ ↦ Complex.exp (a₀ + a₁ * w + a₂ * w ^ 2) := funext hg
  have hd1 : ∀ w : ℂ,
      deriv g w = Complex.exp (a₀ + a₁ * w + a₂ * w ^ 2) * (a₁ + 2 * a₂ * w) := by
    intro w
    have hpoly : HasDerivAt (fun z : ℂ ↦ a₀ + a₁ * z + a₂ * z ^ 2) (a₁ + 2 * a₂ * w) w := by
      have h1 : HasDerivAt (fun z : ℂ ↦ a₀ + a₁ * z) a₁ w := by
        simpa using ((hasDerivAt_id w).const_mul a₁).const_add a₀
      have h2 : HasDerivAt (fun z : ℂ ↦ a₂ * z ^ 2) (2 * a₂ * w) w := by
        convert (hasDerivAt_pow 2 w).const_mul a₂ using 1
        ring
      exact h1.fun_add h2
    rw [hfun, (hpoly.cexp).deriv]
  have hd1fun : deriv g =
      fun w : ℂ ↦ Complex.exp (a₀ + a₁ * w + a₂ * w ^ 2) * (a₁ + 2 * a₂ * w) := funext hd1
  have hpoly0 : HasDerivAt (fun w : ℂ ↦ a₀ + a₁ * w + a₂ * w ^ 2) a₁ 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ a₀ + a₁ * w) a₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a₁).const_add a₀
    have h2 : HasDerivAt (fun w : ℂ ↦ a₂ * w ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul a₂)
    simpa using h1.fun_add h2
  have hlin0 : HasDerivAt (fun w : ℂ ↦ a₁ + 2 * a₂ * w) (2 * a₂) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * a₂)).const_add a₁
  rw [hd1fun, (hpoly0.cexp.fun_mul hlin0).deriv]
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

private lemma exists_eq_cexp_quadratic_of_line_norm_le_exp_sq_pi
    {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∀ z : Fin d → ℂ, f z ≠ 0)
    (hslice : ∀ v : Fin d → ℂ, ∃ C A : ℝ, ∀ w : ℂ, ‖f (w • v)‖ ≤ C * Real.exp (A * ‖w‖ ^ 2)) :
    ∃ (c₀ : ℂ) (L : (Fin d → ℂ) →L[ℂ] ℂ) (B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) →L[ℂ] ℂ),
      (∀ u v : Fin d → ℂ, B u v = B v u) ∧
      (∀ z : Fin d → ℂ, f z = Complex.exp (c₀ + L z + B z z)) := by
  let c₀ : ℂ := Complex.log (f 0)
  have hc₀ : Complex.exp c₀ = f 0 := Complex.exp_log (hf0 0)
  let L : (Fin d → ℂ) →L[ℂ] ℂ := (f 0)⁻¹ • fderiv ℂ f 0
  let H₂ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) →L[ℂ] ℂ := fderiv ℂ (fderiv ℂ f) 0
  let B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) →L[ℂ] ℂ :=
    ((1 / 2 : ℂ) * (f 0)⁻¹) • H₂ - ((1 / 2 : ℂ)) • (L.smulRight L)
  have hH₂_symm : ∀ u v : Fin d → ℂ, H₂ u v = H₂ v u := fun u v ↦
    ((hf.contDiff_of_finiteDimensional (n := 2)).contDiffAt).isSymmSndFDerivAt (by simp) u v
  have hB_symm : ∀ u v : Fin d → ℂ, B u v = B v u := by
    intro u v
    simp only [B, L, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [hH₂_symm u v]
    ring
  refine ⟨c₀, L, B, hB_symm, fun v ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ f (w • v)
  have hg_diff : Differentiable ℂ g := hf.comp ((differentiable_id).smul_const v)
  obtain ⟨a₀, a₁, a₂, ha⟩ := hg_diff.exists_eq_cexp_quadratic_of_norm_le_exp_sq
    (fun w ↦ hf0 (w • v)) (hslice v)
  have ha₀ : Complex.exp a₀ = f 0 := by
    have h0 := ha 0
    simpa [g] using h0.symm
  have hd1 : _root_.deriv g 0 = fderiv ℂ f 0 v := by
    have hchain : HasDerivAt (f ∘ fun w : ℂ ↦ w • v)
        (fderiv ℂ f ((0 : ℂ) • v) ((1 : ℂ) • v)) 0 := by
      have hsmul : HasDerivAt (fun w : ℂ ↦ w • v) ((1 : ℂ) • v) (0 : ℂ) :=
        (hasDerivAt_id (0 : ℂ)).smul_const v
      exact (hf.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hsmul
    simpa [g, Function.comp_def] using hchain.deriv
  have hd2 : _root_.deriv (_root_.deriv g) 0 = H₂ v v := by
    have hdg : _root_.deriv g = fun w : ℂ ↦ fderiv ℂ f (w • v) v := by
      funext w
      have hchain : HasDerivAt (f ∘ fun s : ℂ ↦ s • v) (fderiv ℂ f (w • v) ((1 : ℂ) • v)) w := by
        have hsmul : HasDerivAt (fun s : ℂ ↦ s • v) ((1 : ℂ) • v) w :=
          (hasDerivAt_id w).smul_const v
        exact (hf.differentiableAt.hasFDerivAt).comp_hasDerivAt w hsmul
      simpa [g, Function.comp_def] using hchain.deriv
    have hf' : Differentiable ℂ (fderiv ℂ f) := hf.fderiv_of_finiteDimensional
    have hmap : HasDerivAt (fderiv ℂ f ∘ fun w : ℂ ↦ w • v)
        (fderiv ℂ (fderiv ℂ f) ((0 : ℂ) • v) ((1 : ℂ) • v)) 0 := by
      have hsmul : HasDerivAt (fun w : ℂ ↦ w • v) ((1 : ℂ) • v) (0 : ℂ) :=
        (hasDerivAt_id (0 : ℂ)).smul_const v
      exact (hf'.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hsmul
    have hchain2 : HasDerivAt ((ContinuousLinearMap.apply ℂ ℂ v) ∘
        (fderiv ℂ f ∘ fun w : ℂ ↦ w • v))
        ((ContinuousLinearMap.apply ℂ ℂ v)
          (fderiv ℂ (fderiv ℂ f) ((0 : ℂ) • v) ((1 : ℂ) • v))) 0 :=
      (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp_hasDerivAt 0 hmap
    rw [hdg]
    simpa [H₂, Function.comp_def] using hchain2.deriv
  have ha₁ : a₁ = L v := by
    have h1 := quadratic_coeff_one_eq_deriv ha
    rw [hd1, ha₀] at h1
    have hf0_ne : f 0 ≠ 0 := hf0 0
    simp only [L, smul_apply, smul_eq_mul]
    calc a₁ = (f 0)⁻¹ * (f 0 * a₁) := by field_simp [hf0_ne]
      _ = (f 0)⁻¹ * fderiv ℂ f 0 v := by rw [← h1]
  have ha₂ : a₂ = B v v := by
    have h2 := quadratic_coeff_two_eq_second_deriv ha
    rw [hd2, ha₀, ha₁] at h2
    have hf0_ne : f 0 ≠ 0 := hf0 0
    simp only [B, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    calc a₂ = (1 / 2 : ℂ) * ((f 0)⁻¹ * (f 0 * (L v ^ 2 + 2 * a₂)) - L v * L v) := by
          field_simp [hf0_ne]
          ring
      _ = (1 / 2 : ℂ) * (f 0)⁻¹ * H₂ v v - (1 / 2 : ℂ) * (L v * L v) := by
          rw [← h2]
          ring
  have hg1 := ha 1
  simp only [g, one_smul, mul_one, one_pow] at hg1
  rw [hg1, add_assoc, add_assoc, Complex.exp_add, Complex.exp_add, ha₀, ← hc₀, ← Complex.exp_add,
    ← Complex.exp_add, ha₁, ha₂]

/-- **Multivariate quadratic exponential representation on finite-dimensional complex spaces.**
If `f : E → ℂ` is entire and nowhere vanishing on a finite-dimensional complex normed space `E`,
and its restriction `w ↦ f (w • v)` to every complex line satisfies a Gaussian-type growth bound
`‖f (w • v)‖ ≤ C * exp(A * ‖w‖ ^ 2)`, then `f z = Complex.exp (c₀ + L z + B z z)` for a scalar
`c₀ : ℂ`, a continuous `ℂ`-linear functional `L : E →L[ℂ] ℂ`, and a symmetric continuous
`ℂ`-bilinear form `B : E →L[ℂ] E →L[ℂ] ℂ`. -/
theorem Differentiable.exists_eq_cexp_quadratic_of_line_norm_le_exp_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∀ z : E, f z ≠ 0)
    (hslice : ∀ v : E, ∃ C A : ℝ, ∀ w : ℂ, ‖f (w • v)‖ ≤ C * Real.exp (A * ‖w‖ ^ 2)) :
    ∃ (c₀ : ℂ) (L : E →L[ℂ] ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ),
      (∀ u v : E, B u v = B v u) ∧
      (∀ z : E, f z = Complex.exp (c₀ + L z + B z z)) := by
  let b := Module.finBasis ℂ E
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := b.equivFun.toContinuousLinearEquiv
  let f' : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := fun x ↦ f (e.symm x)
  have hf' : Differentiable ℂ f' := hf.comp e.symm.differentiable
  have hf'0 : ∀ x, f' x ≠ 0 := fun x ↦ hf0 (e.symm x)
  have hslice' : ∀ v, ∃ C A : ℝ, ∀ w : ℂ, ‖f' (w • v)‖ ≤ C * Real.exp (A * ‖w‖ ^ 2) := by
    intro v
    obtain ⟨C, A, hCA⟩ := hslice (e.symm v)
    refine ⟨C, A, fun w ↦ ?_⟩
    simpa [f', map_smul] using hCA w
  obtain ⟨c₀, L', B', hB'_symm, hrepr⟩ :=
    exists_eq_cexp_quadratic_of_line_norm_le_exp_sq_pi hf' hf'0 hslice'
  let eCLM : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := e.toContinuousLinearMap
  refine ⟨c₀, L'.comp eCLM, B'.bilinearComp eCLM eCLM,
    fun u v ↦ by simpa [eCLM] using hB'_symm (e u) (e v), fun z ↦ ?_⟩
  have hz := hrepr (e z)
  simpa [f', eCLM] using hz

end Multivariate

section Sharpness

/-- **Sharpness witness (order bound cannot be omitted)**: `z ↦ Complex.exp (z ^ 3)` is entire and
nowhere zero, yet cannot be written as `Complex.exp (a₀ + a₁ * z + a₂ * z ^ 2)`. -/
theorem Complex.exists_entire_zeroFree_not_cexp_quadratic :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z : ℂ, f z ≠ 0) ∧
      ¬ ∃ a₀ a₁ a₂ : ℂ, ∀ z : ℂ, f z = Complex.exp (a₀ + a₁ * z + a₂ * z ^ 2) := by
  refine ⟨fun z ↦ Complex.exp (z ^ 3), (differentiable_id.pow 3).cexp,
    fun z ↦ Complex.exp_ne_zero _, ?_⟩
  rintro ⟨a₀, a₁, a₂, h⟩
  have h0 : Complex.exp a₀ = 1 := by
    have := h 0
    simpa using this.symm
  have h1 : Complex.exp (a₁ + a₂) = Complex.exp 1 := by
    have := h 1
    simp only [one_pow, mul_one] at this
    rw [this]
    simp_rw [Complex.exp_add]
    rw [h0, one_mul]
  have hm1 : Complex.exp (-a₁ + a₂) = Complex.exp (-1) := by
    have := h (-1)
    simp only [Odd.neg_pow (by decide : Odd 3), one_pow, mul_neg, mul_one, neg_sq] at this
    rw [this]
    simp_rw [Complex.exp_add]
    rw [h0, one_mul]
  have h2 : Complex.exp (2 * a₁ + 4 * a₂) = Complex.exp 8 := by
    have := h 2
    norm_num at this
    rw [this]
    simp_rw [Complex.exp_add]
    rw [h0, one_mul]
    ring_nf
  have hm2 : Complex.exp (-2 * a₁ + 4 * a₂) = Complex.exp (-8) := by
    have := h (-2)
    norm_num at this
    rw [this]
    simp_rw [Complex.exp_add]
    rw [h0, one_mul]
    ring_nf
  have hexp6 : Complex.exp (6 : ℂ) = 1 := by
    have hplus : Complex.exp (2 * a₂) = 1 := by
      calc Complex.exp (2 * a₂) = Complex.exp ((a₁ + a₂) + (-a₁ + a₂)) := by ring_nf
        _ = Complex.exp (a₁ + a₂) * Complex.exp (-a₁ + a₂) := Complex.exp_add _ _
        _ = Complex.exp 1 * Complex.exp (-1) := by rw [h1, hm1]
        _ = Complex.exp (1 + (-1)) := (Complex.exp_add _ _).symm
        _ = 1 := by simp
    have hplus4 : Complex.exp (8 * a₂) = 1 := by
      calc Complex.exp (8 * a₂) = Complex.exp ((2 * a₁ + 4 * a₂) + (-2 * a₁ + 4 * a₂)) := by
            ring_nf
        _ = Complex.exp (2 * a₁ + 4 * a₂) * Complex.exp (-2 * a₁ + 4 * a₂) := Complex.exp_add _ _
        _ = Complex.exp 8 * Complex.exp (-8) := by rw [h2, hm2]
        _ = Complex.exp (8 + (-8)) := (Complex.exp_add _ _).symm
        _ = 1 := by simp
    have hdiff1 : Complex.exp (2 * a₁) = Complex.exp 2 := by
      have hsq : Complex.exp (2 * a₁ + 2 * a₂) = Complex.exp 2 := by
        calc Complex.exp (2 * a₁ + 2 * a₂) =
              Complex.exp (a₁ + a₂) * Complex.exp (a₁ + a₂) := by
                rw [← Complex.exp_add]; ring_nf
          _ = Complex.exp 1 * Complex.exp 1 := by rw [h1]
          _ = Complex.exp 2 := by rw [← Complex.exp_add]; norm_num
      rwa [Complex.exp_add, hplus, mul_one] at hsq
    have hdiff2 : Complex.exp (4 * a₁) = Complex.exp 16 := by
      have hsq : Complex.exp (4 * a₁ + 8 * a₂) = Complex.exp 16 := by
        calc Complex.exp (4 * a₁ + 8 * a₂) =
              Complex.exp (2 * a₁ + 4 * a₂) * Complex.exp (2 * a₁ + 4 * a₂) := by
                rw [← Complex.exp_add]; ring_nf
          _ = Complex.exp 8 * Complex.exp 8 := by rw [h2]
          _ = Complex.exp 16 := by rw [← Complex.exp_add]; norm_num
      rwa [Complex.exp_add, hplus4, mul_one] at hsq
    have h4a : Complex.exp (4 * a₁) = Complex.exp 4 := by
      calc Complex.exp (4 * a₁) = Complex.exp (2 * a₁) * Complex.exp (2 * a₁) := by
            rw [← Complex.exp_add]; ring_nf
        _ = Complex.exp 2 * Complex.exp 2 := by rw [hdiff1]
        _ = Complex.exp 4 := by rw [← Complex.exp_add]; norm_num
    have h16 : Complex.exp (16 : ℂ) = Complex.exp 4 := hdiff2.symm.trans h4a
    have h12 : Complex.exp (12 : ℂ) = 1 := by
      have hmul := congrArg (· * Complex.exp (-4)) h16
      simp only [← Complex.exp_add] at hmul
      norm_num at hmul
      exact hmul
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h12
    simp only [Complex.norm_exp, Complex.re_ofNat, norm_one] at hnorm
    linarith [Real.add_one_le_exp (12 : ℝ)]
  have hnorm6 := congrArg (fun z : ℂ ↦ ‖z‖) hexp6
  simp only [Complex.norm_exp, Complex.re_ofNat, norm_one] at hnorm6
  linarith [Real.add_one_le_exp (6 : ℝ)]

/-- **Sharpness witness (zero-free hypothesis cannot be omitted)**: the identity function `z ↦ z`
is entire and satisfies `‖z‖ ≤ 1 * Real.exp (1 * ‖z‖ ^ 2)`, yet cannot be written as
`Complex.exp (P z)` for any function `P : ℂ → ℂ`. -/
theorem Complex.exists_entire_bounded_exp_sq_not_cexp :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∃ C A : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2)) ∧
      ¬ ∃ P : ℂ → ℂ, ∀ z : ℂ, f z = Complex.exp (P z) := by
  refine ⟨id, differentiable_id, ⟨1, 1, fun z ↦ ?_⟩, ?_⟩
  · simp only [id_eq, one_mul]
    calc ‖z‖ ≤ ‖z‖ ^ 2 + 1 := by nlinarith [norm_nonneg z]
      _ ≤ Real.exp (‖z‖ ^ 2) := Real.add_one_le_exp (‖z‖ ^ 2)
  · rintro ⟨P, hP⟩
    exact Complex.exp_ne_zero (P 0) (hP 0).symm

end Sharpness
