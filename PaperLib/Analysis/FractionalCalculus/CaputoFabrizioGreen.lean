module

public import PaperLib.Analysis.FractionalCalculus.DirichletGreen

/-!
# Caputo–Fabrizio Two-Point Dirichlet Green's Kernel and Integral Decomposition

Defines the two-point Dirichlet Green's kernel $G_{CF}(\alpha; a, b; t, s)$ on $[a, b]$ ($a < b$)
for the Caputo–Fabrizio fractional operator of order $1 < \alpha \le 2$, its lower- and
upper-triangular branches $g_1, g_2$, diagonal restrictions $h_1, h_2$, constant diagonal jump
$h_2(s) - h_1(s) = 2 - \alpha$, agreement with `ODE.profileGreenKernel` at $\alpha = 2$,
interval integrability, and causal integral decomposition.

## Main declarations

- `ODE.caputoFabrizioGreenLower`, `ODE.caputoFabrizioGreenUpper`,
  `ODE.caputoFabrizioGreenDiagLower`, `ODE.caputoFabrizioGreenDiagUpper`,
  `ODE.caputoFabrizioDirichletGreenKernel`.
- `ODE.caputoFabrizioGreenUpper_sub_lower`, `ODE.caputoFabrizioGreenDiagUpper_sub_lower`,
  `ODE.caputoFabrizioDirichletGreenKernel_two`,
  `ODE.caputoFabrizioDirichletGreenKernel_neg_witness`.
- `ODE.intervalIntegrable_caputoFabrizioDirichletGreenKernel_mul`,
  `ODE.intervalIntegrable_caputoFabrizioDirichletGreenKernel_mul_of_continuousOn`,
  `ODE.integral_caputoFabrizioDirichletGreenKernel_mul_eq_add`,
  `ODE.integral_caputoFabrizioDirichletGreenKernel_mul_eq_sub`.

## References

* Zaid Laadjal, *Note on a Lyapunov-type inequality for a fractional boundary value problem with
  Caputo-Fabrizio derivative*, arXiv:1907.06599 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace ODE

section BranchesAndDiagonals

/-- Lower-triangular branch $g_1(t, s) = \frac{b - t}{b - a}((\alpha - 1)(s - a) - 2 + \alpha)$. -/
noncomputable def caputoFabrizioGreenLower (α a b t s : ℝ) : ℝ :=
  ((b - t) / (b - a)) * ((α - 1) * (s - a) - 2 + α)

/-- Definitional unfolding of `ODE.caputoFabrizioGreenLower`. -/
lemma caputoFabrizioGreenLower_def (α a b t s : ℝ) :
    caputoFabrizioGreenLower α a b t s = ((b - t) / (b - a)) * ((α - 1) * (s - a) - 2 + α) := rfl

@[simp, grind =] theorem caputoFabrizioGreenLower_right (α a b s : ℝ) :
    caputoFabrizioGreenLower α a b b s = 0 := by simp [caputoFabrizioGreenLower_def]

/-- Upper-triangular branch $g_2(t, s) = \frac{t - a}{b - a}((\alpha - 1)(b - s) + 2 - \alpha)$. -/
noncomputable def caputoFabrizioGreenUpper (α a b t s : ℝ) : ℝ :=
  ((t - a) / (b - a)) * ((α - 1) * (b - s) + 2 - α)

/-- Definitional unfolding of `ODE.caputoFabrizioGreenUpper`. -/
lemma caputoFabrizioGreenUpper_def (α a b t s : ℝ) :
    caputoFabrizioGreenUpper α a b t s = ((t - a) / (b - a)) * ((α - 1) * (b - s) + 2 - α) := rfl

@[simp, grind =] theorem caputoFabrizioGreenUpper_left (α a b s : ℝ) :
    caputoFabrizioGreenUpper α a b a s = 0 := by simp [caputoFabrizioGreenUpper_def]

/-- Affine difference $g_2(t, s) - g_1(t, s) = (\alpha - 1)(t - s) + (2 - \alpha)$ ($a \ne b$). -/
theorem caputoFabrizioGreenUpper_sub_lower {α a b : ℝ} (hab : a ≠ b) (t s : ℝ) :
    caputoFabrizioGreenUpper α a b t s - caputoFabrizioGreenLower α a b t s =
      (α - 1) * (t - s) + (2 - α) := by
  rw [caputoFabrizioGreenUpper_def, caputoFabrizioGreenLower_def]
  field_simp [sub_ne_zero.mpr hab.symm]; ring

/-- Lower-triangular diagonal restriction $h_1(s) = g_1(s, s)$. -/
noncomputable def caputoFabrizioGreenDiagLower (α a b s : ℝ) : ℝ :=
  caputoFabrizioGreenLower α a b s s

/-- Definitional unfolding of `ODE.caputoFabrizioGreenDiagLower`. -/
lemma caputoFabrizioGreenDiagLower_def (α a b s : ℝ) :
    caputoFabrizioGreenDiagLower α a b s = caputoFabrizioGreenLower α a b s s := rfl

@[simp, grind =] theorem caputoFabrizioGreenDiagLower_right (α a b : ℝ) :
    caputoFabrizioGreenDiagLower α a b b = 0 := caputoFabrizioGreenLower_right α a b b

/-- Left-endpoint evaluation $h_1(a) = -(2 - \alpha)$ ($a \ne b$). -/
theorem caputoFabrizioGreenDiagLower_left {α a b : ℝ} (hab : a ≠ b) :
    caputoFabrizioGreenDiagLower α a b a = -(2 - α) := by
  rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenLower_def, sub_self, mul_zero,
    div_self (sub_ne_zero.mpr hab.symm)]; ring

/-- Interior zero locus $h_1(a + \frac{2 - \alpha}{\alpha - 1}) = 0$ ($\alpha > 1$). -/
theorem caputoFabrizioGreenDiagLower_zero_locus {α : ℝ} (hα : 1 < α) (a b : ℝ) :
    caputoFabrizioGreenDiagLower α a b (a + (2 - α) / (α - 1)) = 0 := by
  rw [caputoFabrizioGreenDiagLower_def, caputoFabrizioGreenLower_def, add_sub_cancel_left,
    mul_div_cancel₀ _ (sub_pos.mpr hα).ne']; ring

/-- Upper-triangular diagonal restriction $h_2(s) = g_2(s, s)$. -/
noncomputable def caputoFabrizioGreenDiagUpper (α a b s : ℝ) : ℝ :=
  caputoFabrizioGreenUpper α a b s s

/-- Definitional unfolding of `ODE.caputoFabrizioGreenDiagUpper`. -/
lemma caputoFabrizioGreenDiagUpper_def (α a b s : ℝ) :
    caputoFabrizioGreenDiagUpper α a b s = caputoFabrizioGreenUpper α a b s s := rfl

@[simp, grind =] theorem caputoFabrizioGreenDiagUpper_left (α a b : ℝ) :
    caputoFabrizioGreenDiagUpper α a b a = 0 := caputoFabrizioGreenUpper_left α a b a

/-- Right-endpoint evaluation $h_2(b) = 2 - \alpha$ ($a \ne b$). -/
theorem caputoFabrizioGreenDiagUpper_right {α a b : ℝ} (hab : a ≠ b) :
    caputoFabrizioGreenDiagUpper α a b b = 2 - α := by
  rw [caputoFabrizioGreenDiagUpper_def, caputoFabrizioGreenUpper_def, sub_self, mul_zero,
    div_self (sub_ne_zero.mpr hab.symm)]; ring

/-- Constant diagonal jump identity $h_2(s) - h_1(s) = 2 - \alpha$ ($a \ne b$). -/
theorem caputoFabrizioGreenDiagUpper_sub_lower {α a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    caputoFabrizioGreenDiagUpper α a b s - caputoFabrizioGreenDiagLower α a b s = 2 - α := by
  simpa [caputoFabrizioGreenDiagUpper_def, caputoFabrizioGreenDiagLower_def] using
    caputoFabrizioGreenUpper_sub_lower (α := α) hab s s

/-- Additive form $h_2(s) = h_1(s) + (2 - \alpha)$ ($a \ne b$). -/
theorem caputoFabrizioGreenDiagUpper_eq_add {α a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    caputoFabrizioGreenDiagUpper α a b s = caputoFabrizioGreenDiagLower α a b s + (2 - α) := by
  linarith [caputoFabrizioGreenDiagUpper_sub_lower (α := α) hab s]

end BranchesAndDiagonals

section PiecewiseKernel

/-- Two-point Dirichlet Green's kernel for the Caputo–Fabrizio fractional BVP on $[a, b]^2$. -/
noncomputable def caputoFabrizioDirichletGreenKernel (α a b t s : ℝ) : ℝ :=
  if t ≤ s then caputoFabrizioGreenUpper α a b t s else caputoFabrizioGreenLower α a b t s

/-- Definitional unfolding of `ODE.caputoFabrizioDirichletGreenKernel`. -/
lemma caputoFabrizioDirichletGreenKernel_def (α a b t s : ℝ) :
    caputoFabrizioDirichletGreenKernel α a b t s =
      if t ≤ s then caputoFabrizioGreenUpper α a b t s else caputoFabrizioGreenLower α a b t s :=
  rfl

/-- Upper-triangular branch evaluation $G(t, s) = g_2(t, s)$ when $t \le s$. -/
@[grind =] theorem caputoFabrizioDirichletGreenKernel_of_le (α a b : ℝ) {t s : ℝ} (hts : t ≤ s) :
    caputoFabrizioDirichletGreenKernel α a b t s = caputoFabrizioGreenUpper α a b t s := by
  simp [caputoFabrizioDirichletGreenKernel_def, hts]

/-- Strict lower-triangular branch evaluation $G(t, s) = g_1(t, s)$ when $s < t$. -/
@[grind =] theorem caputoFabrizioDirichletGreenKernel_of_gt (α a b : ℝ) {t s : ℝ} (hst : s < t) :
    caputoFabrizioDirichletGreenKernel α a b t s = caputoFabrizioGreenLower α a b t s := by
  simp [caputoFabrizioDirichletGreenKernel_def, not_le.mpr hst]

@[simp, grind =] theorem caputoFabrizioDirichletGreenKernel_diag (α a b s : ℝ) :
    caputoFabrizioDirichletGreenKernel α a b s s = caputoFabrizioGreenDiagUpper α a b s := by
  rw [caputoFabrizioDirichletGreenKernel_of_le α a b le_rfl, caputoFabrizioGreenDiagUpper_def]

@[simp, grind =] theorem caputoFabrizioDirichletGreenKernel_left (α a b : ℝ) {s : ℝ} (has : a ≤ s) :
    caputoFabrizioDirichletGreenKernel α a b a s = 0 := by
  rw [caputoFabrizioDirichletGreenKernel_of_le α a b has, caputoFabrizioGreenUpper_left]

@[simp, grind =] theorem caputoFabrizioDirichletGreenKernel_right (α a b : ℝ) {s : ℝ}
    (hsb : s < b) : caputoFabrizioDirichletGreenKernel α a b b s = 0 := by
  rw [caputoFabrizioDirichletGreenKernel_of_gt α a b hsb, caputoFabrizioGreenLower_right]

/-- At $\alpha = 2$ ($a \ne b$), `caputoFabrizioDirichletGreenKernel` agrees with
`ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b`. -/
theorem caputoFabrizioDirichletGreenKernel_two {a b : ℝ} (hab : a ≠ b) (t s : ℝ) :
    caputoFabrizioDirichletGreenKernel 2 a b t s =
      profileGreenKernel (fractionalPowerProfile 2) a b t s := by
  rw [caputoFabrizioDirichletGreenKernel_def, profileGreenKernel_def]
  simp only [fractionalPowerProfile_two, caputoFabrizioGreenUpper_def, caputoFabrizioGreenLower_def]
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · simp only [hlt.le, not_le.mpr hlt, ↓reduceIte]; ring
  · simp only [le_rfl, ↓reduceIte]; ring
  · simp only [not_le.mpr hgt, hgt.le, ↓reduceIte]; field_simp [sub_ne_zero.mpr hab.symm]; ring

/-- Sign-change witness at $\alpha = 3/2$ on $[0, 1]$: $G(1/2, 0) < 0$. -/
theorem caputoFabrizioDirichletGreenKernel_neg_witness :
    caputoFabrizioDirichletGreenKernel (3 / 2) 0 1 (1 / 2) 0 < 0 := by
  rw [caputoFabrizioDirichletGreenKernel_of_gt (3 / 2) 0 1 (by norm_num : (0 : ℝ) < 1 / 2),
    caputoFabrizioGreenLower_def]; norm_num

end PiecewiseKernel

section IntegralDecomposition

/-- Interval integrability of $s \mapsto G(t, s) f(s)$ on $a..b$ ($t \in [a, b]$). -/
theorem intervalIntegrable_caputoFabrizioDirichletGreenKernel_mul {α a b t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Icc a b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ caputoFabrizioDirichletGreenKernel α a b t s * f s) volume a b := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hf_at := hf.mono_set (uIcc_of_le hab ▸ uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)
  have hf_tb := hf.mono_set (uIcc_of_le hab ▸ uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)
  have hg1_c : Continuous (fun s ↦ caputoFabrizioGreenLower α a b t s) := by
    simp only [caputoFabrizioGreenLower_def]; fun_prop
  have hg2_c : Continuous (fun s ↦ caputoFabrizioGreenUpper α a b t s) := by
    simp only [caputoFabrizioGreenUpper_def]; fun_prop
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr <|
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
      (hf_at.continuousOn_mul hg1_c.continuousOn)).congr_fun
        (fun s hs ↦ by
          dsimp only [Pi.mul_apply]; rw [caputoFabrizioDirichletGreenKernel_of_gt α a b hs.2])
        measurableSet_Ioo).trans
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2).mp
        (hf_tb.continuousOn_mul hg2_c.continuousOn)).congr_fun
          (fun s hs ↦ by
            dsimp only [Pi.mul_apply]; rw [caputoFabrizioDirichletGreenKernel_of_le α a b hs.1.le])
          measurableSet_Ioo)

/-- Interval integrability of $s \mapsto G(t, s) f(s)$ on $a..b$ for `ContinuousOn f (Icc a b)`. -/
theorem intervalIntegrable_caputoFabrizioDirichletGreenKernel_mul_of_continuousOn
    {α a b t : ℝ} {f : ℝ → ℝ} (ht : t ∈ Icc a b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun s ↦ caputoFabrizioDirichletGreenKernel α a b t s * f s) volume a b :=
  intervalIntegrable_caputoFabrizioDirichletGreenKernel_mul ht
    (hf.intervalIntegrable_of_Icc (ht.1.trans ht.2))

/-- Splits $\int_a^b G(t, s) f(s)\,\mathrm{d}s$ at $s = t$ into the continuous branch integrals. -/
theorem integral_caputoFabrizioDirichletGreenKernel_mul_eq_add {α a b t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Icc a b) (hf : IntervalIntegrable f volume a b) :
    ∫ s in a..b, caputoFabrizioDirichletGreenKernel α a b t s * f s =
      (∫ s in a..t, caputoFabrizioGreenLower α a b t s * f s) +
        ∫ s in t..b, caputoFabrizioGreenUpper α a b t s * f s := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hG_int := intervalIntegrable_caputoFabrizioDirichletGreenKernel_mul (α := α) ht hf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hG_int.mono_set (uIcc_of_le hab ▸ uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2))
    (hG_int.mono_set (uIcc_of_le hab ▸ uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1))]
  congr 1
  · rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [caputoFabrizioDirichletGreenKernel_of_gt α a b hs.2]
  · rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [caputoFabrizioDirichletGreenKernel_of_le α a b hs.1.le]

/-- Causal integral decomposition of the Caputo–Fabrizio Dirichlet Green's operator on $[a, b]$. -/
theorem integral_caputoFabrizioDirichletGreenKernel_mul_eq_sub {α a b t : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hf : IntervalIntegrable f volume a b) :
    ∫ s in a..b, caputoFabrizioDirichletGreenKernel α a b t s * f s =
      ((t - a) / (b - a)) * (∫ s in a..b, ((α - 1) * (b - s) + (2 - α)) * f s) -
        ∫ s in a..t, ((α - 1) * (t - s) + (2 - α)) * f s := by
  have hf_at := hf.mono_set (uIcc_of_le hab.le ▸ uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)
  have hf_tb := hf.mono_set (uIcc_of_le hab.le ▸ uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)
  have hg2_cont : Continuous (fun s ↦ caputoFabrizioGreenUpper α a b t s) := by
    simp only [caputoFabrizioGreenUpper_def]; fun_prop
  have hk_cont : Continuous (fun s ↦ ((α - 1) * (t - s) + (2 - α))) := by fun_prop
  have hg2_at := hf_at.continuousOn_mul hg2_cont.continuousOn
  have hg2_tb := hf_tb.continuousOn_mul hg2_cont.continuousOn
  rw [integral_caputoFabrizioDirichletGreenKernel_mul_eq_add ht hf]
  have hsub_eq : ∫ s in a..t, caputoFabrizioGreenLower α a b t s * f s =
      (∫ s in a..t, caputoFabrizioGreenUpper α a b t s * f s) -
        ∫ s in a..t, ((α - 1) * (t - s) + (2 - α)) * f s := by
    rw [← intervalIntegral.integral_sub hg2_at (hf_at.continuousOn_mul hk_cont.continuousOn)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      linarith [congrArg (· * f s) (caputoFabrizioGreenUpper_sub_lower (α := α) hab.ne t s),
        sub_mul (caputoFabrizioGreenUpper α a b t s) ((α - 1) * (t - s) + (2 - α)) (f s)]
  rw [hsub_eq, sub_add_eq_add_sub, intervalIntegral.integral_add_adjacent_intervals hg2_at hg2_tb,
    ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [caputoFabrizioGreenUpper_def]; ring

end IntegralDecomposition

end ODE
