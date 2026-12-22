module

public import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Banach-Space Tempered Fractional Calculus and Tempered Gronwall Inequalities

Develops left-sided tempered Riemann–Liouville fractional integrals, first-order tempered
differential operators, Caputo tempered fractional derivatives, and Caputo–Dzhrbashyan tempered
fractional derivatives on normed and Banach spaces over $\mathbb{R}$ at an arbitrary real anchor
$a \in \mathbb{R}$, together with real tempered fractional Gronwall inequalities and Mittag–Leffler
bounds: exponential gauge conjugation to untempered Riemann–Liouville and Caputo operators,
integrability closure and nontriviality witnesses, linearity, Bochner norm bounds, continuity on
compact intervals, the tempered fractional semigroup law, Caputo–Dzhrbashyan $C^1$ agreement, the
tempered Caputo–Volterra right-inverse, the exact continuous Volterra equivalence, almost-everywhere
and everywhere-pointwise tempered fractional Gronwall resolvent bounds, nondecreasing-forcing
Mittag–Leffler bounds for $\rho \ge 0$, and an explicit sharpness counterexample for $\rho < 0$.

## Main declarations

- `MeasureTheory.temperedRLIntegral`, `MeasureTheory.TemperedRLIntegrable`,
  `MeasureTheory.temperedFirstDeriv`, `MeasureTheory.temperedCaputoDeriv`,
  `MeasureTheory.temperedCaputoDzhrbashyanDeriv`: left-sided tempered Riemann–Liouville fractional
  integral, integrability predicate, first-order tempered differential operator, and Caputo and
  Caputo–Dzhrbashyan tempered fractional derivatives.
- `MeasureTheory.temperedRLIntegrable_iff_riemannLiouvilleIntegrable`,
  `MeasureTheory.temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral`,
  `MeasureTheory.temperedRLIntegral_exp_neg_smul`,
  `MeasureTheory.norm_temperedRLIntegral_le_of_norm_le`,
  `MeasureTheory.norm_temperedRLIntegral_le`,
  `MeasureTheory.continuousOn_temperedRLIntegral`,
  `MeasureTheory.temperedRLIntegral_temperedRLIntegral`: exponential gauge conjugation, norm
  estimates, continuity on $[a, b]$, and the tempered fractional semigroup identity.
- `MeasureTheory.temperedCaputoDeriv_eq_exp_smul_caputoDeriv`,
  `MeasureTheory.temperedCaputoDeriv_eq_temperedCaputoDzhrbashyanDeriv`,
  `MeasureTheory.temperedRLIntegral_temperedCaputoDeriv`,
  `MeasureTheory.temperedVolterra_iff_temperedCaputoDzhrbashyan`: Caputo gauge conjugation,
  Caputo–Dzhrbashyan agreement on $C^1([a, b]; E)$, right-inversion, and continuous Volterra
  equivalence.
- `MeasureTheory.temperedGronwallSeries`,
  `MeasureTheory.ae_tempered_fractional_gronwall_Ico`,
  `MeasureTheory.ae_tempered_fractional_gronwall_Ici`,
  `MeasureTheory.tempered_fractional_gronwall_Icc_of_intervalIntegrable`,
  `MeasureTheory.tempered_fractional_gronwall_mittagLeffler_Icc`,
  `MeasureTheory.tempered_fractional_gronwall_mittagLeffler_Ico`,
  `MeasureTheory.tempered_fractional_gronwall_mittagLeffler_Ici`,
  `MeasureTheory.exists_not_tempered_fractional_gronwall_mittagLeffler_of_neg_rho`: tempered
  fractional Gronwall resolvent kernel, almost-everywhere and pointwise Gronwall bounds,
  Mittag–Leffler bounds for $\rho \ge 0$, and negative-tempering sharpness counterexample.

## References

* Hanaa Zitane, Delfim F. M. Torres, *Finite time stability of tempered fractional systems with
  time delays*, arXiv:2311.06608 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

private lemma exp_neg_mul_sub (ρ t s : ℝ) :
    Real.exp (-ρ * (t - s)) = Real.exp (-ρ * t) * Real.exp (ρ * s) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_mul_exp_neg_mul (ρ t : ℝ) : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by
  rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

private lemma exp_mul_exp_neg (ρ t : ℝ) : Real.exp (ρ * t) * Real.exp (-(ρ * t)) = 1 := by
  rw [← neg_mul]; exact exp_mul_exp_neg_mul ρ t

private lemma exp_neg_mul_exp_mul (ρ t : ℝ) : Real.exp (-ρ * t) * Real.exp (ρ * t) = 1 := by
  rw [mul_comm]; exact exp_mul_exp_neg_mul ρ t

private lemma continuous_exp_mul (ρ : ℝ) : Continuous fun s : ℝ ↦ Real.exp (ρ * s) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma contDiff_exp_mul {n : WithTop ℕ∞} (ρ : ℝ) :
    ContDiff ℝ n fun s : ℝ ↦ Real.exp (ρ * s) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-! ### 1. Tempered Fractional Operators and Gauge Conjugation -/

section NormedDefsAndIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided tempered Riemann–Liouville fractional integral
$({}^T I_{a^+}^{\alpha, \rho} v)(t) =
\int_{(a, t)} \frac{\mathrm{e}^{-\rho(t - s)}\,(t - s)^{\alpha - 1}}{\Gamma(\alpha)}\,v(s)\,
\mathrm{d}s$ of order $\alpha \in \mathbb{R}$ with tempering parameter $\rho \in \mathbb{R}$
anchored at $a \in \mathbb{R}$. -/
noncomputable def temperedRLIntegral (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) : E :=
  ∫ s in Ioo a t, (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) / Real.Gamma α) • v s

/-- Definitional unfolding of `MeasureTheory.temperedRLIntegral`. -/
lemma temperedRLIntegral_def (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedRLIntegral α ρ a v t =
      ∫ s in Ioo a t, (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) / Real.Gamma α) • v s := rfl

/-- Integrability predicate for the left-sided tempered Riemann–Liouville fractional integral of
order $\alpha$ and tempering parameter $\rho$ anchored at $a$ evaluated at $t$. -/
def TemperedRLIntegrable (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn
    (fun s ↦ (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) / Real.Gamma α) • v s) (Ioo a t)

/-- Unfolding equivalence for `MeasureTheory.TemperedRLIntegrable`. -/
@[simp, grind =] theorem temperedRLIntegrable_iff {α ρ a : ℝ} {v : ℝ → E} {t : ℝ} :
    TemperedRLIntegrable α ρ a v t ↔
      IntegrableOn
        (fun s ↦ (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) / Real.Gamma α) • v s)
        (Ioo a t) := Iff.rfl

/-- First-order tempered differential operator $(D^{1, \rho} v)(t) = \rho\,v(t) + v'(t)$. -/
noncomputable def temperedFirstDeriv (ρ : ℝ) (v : ℝ → E) (t : ℝ) : E :=
  ρ • v t + deriv v t

/-- Definitional unfolding of `MeasureTheory.temperedFirstDeriv`. -/
lemma temperedFirstDeriv_def (ρ : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedFirstDeriv ρ v t = ρ • v t + deriv v t := rfl

/-- Left-sided Caputo tempered fractional derivative
$({}^T D_{a^+}^{\alpha, \rho} v)(t) = ({}^T I_{a^+}^{1 - \alpha, \rho} (D^{1, \rho} v))(t)$
of order $\alpha \in \mathbb{R}$ with tempering parameter $\rho \in \mathbb{R}$ anchored at
$a \in \mathbb{R}$. -/
noncomputable def temperedCaputoDeriv (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) : E :=
  temperedRLIntegral (1 - α) ρ a (temperedFirstDeriv ρ v) t

/-- Definitional unfolding of `MeasureTheory.temperedCaputoDeriv`. -/
lemma temperedCaputoDeriv_def (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedCaputoDeriv α ρ a v t =
      temperedRLIntegral (1 - α) ρ a (temperedFirstDeriv ρ v) t := rfl

/-- Left-sided Caputo–Dzhrbashyan tempered fractional derivative
$({}^{CD, T} D_{a^+}^{\alpha, \rho} v)(t) = \mathrm{e}^{-\rho t}\,
(D_{a^+}^\alpha (s \mapsto \mathrm{e}^{\rho s} v(s) - \mathrm{e}^{\rho a} v(a)))(t)$
of order $\alpha \in \mathbb{R}$ with tempering parameter $\rho \in \mathbb{R}$ anchored at
$a \in \mathbb{R}$. -/
noncomputable def temperedCaputoDzhrbashyanDeriv (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) : E :=
  Real.exp (-ρ * t) •
    riemannLiouvilleDeriv α a (fun s ↦ Real.exp (ρ * s) • v s - Real.exp (ρ * a) • v a) t

/-- Definitional unfolding of `MeasureTheory.temperedCaputoDzhrbashyanDeriv`. -/
lemma temperedCaputoDzhrbashyanDeriv_def (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedCaputoDzhrbashyanDeriv α ρ a v t =
      Real.exp (-ρ * t) •
        riemannLiouvilleDeriv α a (fun s ↦ Real.exp (ρ * s) • v s - Real.exp (ρ * a) • v a) t :=
  rfl

private lemma tempered_kernel_smul_eq (α ρ t s : ℝ) (x : E) :
    (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) / Real.Gamma α) • x =
      Real.exp (-ρ * t) • (((t - s) ^ (α - 1) / Real.Gamma α) • (Real.exp (ρ * s) • x)) := by
  rw [exp_neg_mul_sub, smul_smul, smul_smul]; congr 1; ring

/-- Exponential gauge conjugation for tempered Riemann–Liouville integrability: $v$ satisfies
`TemperedRLIntegrable α ρ a v t` if and only if $s \mapsto \mathrm{e}^{\rho s} v(s)$ satisfies
`RiemannLiouvilleIntegrable α a _ t`. -/
theorem temperedRLIntegrable_iff_riemannLiouvilleIntegrable {α ρ a : ℝ} {v : ℝ → E} {t : ℝ} :
    TemperedRLIntegrable α ρ a v t ↔
      RiemannLiouvilleIntegrable α a (fun s ↦ Real.exp (ρ * s) • v s) t := by
  rw [temperedRLIntegrable_iff, riemannLiouvilleIntegrable_iff]
  simp_rw [tempered_kernel_smul_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (Real.exp (-ρ * t))⟩
  have h1 := h.smul (Real.exp (ρ * t))
  refine IntegrableOn.congr_fun h1 (fun s _ ↦ ?_) measurableSet_Ioo
  simp only [Pi.smul_apply]
  rw [smul_smul, exp_mul_exp_neg_mul, one_smul]

/-- Exponential gauge conjugation for `temperedRLIntegral`:
$({}^T I_{a^+}^{\alpha, \rho} v)(t) = \mathrm{e}^{-\rho t}\,
(I_{a^+}^\alpha (s \mapsto \mathrm{e}^{\rho s} v(s)))(t)$. -/
theorem temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral
    (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedRLIntegral α ρ a v t =
      Real.exp (-ρ * t) • riemannLiouvilleIntegral α a (fun s ↦ Real.exp (ρ * s) • v s) t := by
  rw [temperedRLIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ tempered_kernel_smul_eq α ρ t s (v s)

/-- At $\rho = 0$, `temperedRLIntegral` reduces to `riemannLiouvilleIntegral`. -/
@[simp, grind =] theorem temperedRLIntegral_zero_rho (α a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedRLIntegral α 0 a v t = riemannLiouvilleIntegral α a v t := by
  simp [temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral]

/-- Whenever $t \le a$, every function vacuously satisfies `TemperedRLIntegrable α ρ a v t`. -/
theorem temperedRLIntegrable_of_le {α ρ a t : ℝ} (h : t ≤ a) (v : ℝ → E) :
    TemperedRLIntegrable α ρ a v t := by
  rw [temperedRLIntegrable_iff_riemannLiouvilleIntegrable]
  exact riemannLiouvilleIntegrable_of_le h _

/-- The zero function satisfies `TemperedRLIntegrable` at every `(α, ρ, a, t)`. -/
theorem temperedRLIntegrable_zero (α ρ a t : ℝ) :
    TemperedRLIntegrable α ρ a (0 : ℝ → E) t := by simp [TemperedRLIntegrable]

/-- `TemperedRLIntegrable` is closed under negation. -/
theorem TemperedRLIntegrable.neg {α ρ a t : ℝ} {v : ℝ → E}
    (hv : TemperedRLIntegrable α ρ a v t) : TemperedRLIntegrable α ρ a (-v) t := by
  rw [temperedRLIntegrable_iff] at hv ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hv.neg

/-- `TemperedRLIntegrable` is closed under real scalar multiplication. -/
theorem TemperedRLIntegrable.smul {α ρ a t : ℝ} {v : ℝ → E} (c : ℝ)
    (hv : TemperedRLIntegrable α ρ a v t) : TemperedRLIntegrable α ρ a (c • v) t := by
  rw [temperedRLIntegrable_iff] at hv ⊢; simp_rw [Pi.smul_apply, smul_comm _ c]; exact hv.smul c

/-- `TemperedRLIntegrable` is closed under addition. -/
theorem TemperedRLIntegrable.add {α ρ a t : ℝ} {v₁ v₂ : ℝ → E}
    (hv₁ : TemperedRLIntegrable α ρ a v₁ t) (hv₂ : TemperedRLIntegrable α ρ a v₂ t) :
    TemperedRLIntegrable α ρ a (v₁ + v₂) t := by
  rw [temperedRLIntegrable_iff] at hv₁ hv₂ ⊢; simp_rw [Pi.add_apply, smul_add]; exact hv₁.add hv₂

/-- `TemperedRLIntegrable` is closed under subtraction. -/
theorem TemperedRLIntegrable.sub {α ρ a t : ℝ} {v₁ v₂ : ℝ → E}
    (hv₁ : TemperedRLIntegrable α ρ a v₁ t) (hv₂ : TemperedRLIntegrable α ρ a v₂ t) :
    TemperedRLIntegrable α ρ a (v₁ - v₂) t := by
  rw [temperedRLIntegrable_iff] at hv₁ hv₂ ⊢; simp_rw [Pi.sub_apply, smul_sub]; exact hv₁.sub hv₂

/-- For $\alpha > 0$, `TemperedRLIntegrable` transfers from $v$ to its pointwise norm
$s \mapsto \|v(s)\|$. -/
theorem TemperedRLIntegrable.norm {α ρ a t : ℝ} {v : ℝ → E} (hα : 0 < α)
    (hv : TemperedRLIntegrable α ρ a v t) :
    TemperedRLIntegrable α ρ a (fun s ↦ ‖v s‖) t := by
  rw [temperedRLIntegrable_iff] at hv ⊢
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  refine IntegrableOn.congr_fun hv.norm (fun s hs ↦ ?_) measurableSet_Ioo
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hpos : 0 < Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) / Real.Gamma α := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_eq_mul]

/-- For $\alpha > 0$, every function $v : \mathbb{R} \to E$ continuous on $[a, t]$ satisfies
`TemperedRLIntegrable α ρ a v t`. -/
theorem ContinuousOn.temperedRLIntegrable {α ρ a t : ℝ} {v : ℝ → E}
    (hα : 0 < α) (hv : ContinuousOn v (Icc a t)) :
    TemperedRLIntegrable α ρ a v t := by
  rw [temperedRLIntegrable_iff_riemannLiouvilleIntegrable]
  exact ContinuousOn.riemannLiouvilleIntegrable hα ((continuous_exp_mul ρ).continuousOn.smul hv)

/-- Positive non-vacuity witness: on any `[Nontrivial E]` normed space over $\mathbb{R}$, for
$\alpha > 0$ and $a, t, \rho \in \mathbb{R}$, there exists a nonzero tempered integrable
function. -/
theorem exists_temperedRLIntegrable [Nontrivial E] {α ρ a t : ℝ} (hα : 0 < α) :
    ∃ v : ℝ → E, v ≠ 0 ∧ TemperedRLIntegrable α ρ a v t := by
  obtain ⟨w, hw_ne, hw_int⟩ := exists_riemannLiouvilleIntegrable (E := E) (a := a) (x := t) hα
  have hcancel : (fun s ↦ Real.exp (ρ * s) • Real.exp (-ρ * s) • w s) = w :=
    funext fun s ↦ by rw [smul_smul, exp_mul_exp_neg_mul, one_smul]
  refine ⟨fun s ↦ Real.exp (-ρ * s) • w s, fun h ↦ hw_ne (funext fun s ↦ ?_), ?_⟩
  · have hs : Real.exp (-ρ * s) • w s = 0 := congrFun h s
    simpa [smul_smul, exp_mul_exp_neg, one_smul] using congrArg (Real.exp (ρ * s) • ·) hs
  · rwa [temperedRLIntegrable_iff_riemannLiouvilleIntegrable, hcancel]

/-- Negative non-tautology witness: on any `[Nontrivial E]` normed space over $\mathbb{R}$, for
$\alpha > 0$ and $a < t$, there exists a function failing `TemperedRLIntegrable α ρ a v t`. -/
theorem exists_not_temperedRLIntegrable [Nontrivial E] {α ρ a t : ℝ}
    (hα : 0 < α) (hat : a < t) :
    ∃ v : ℝ → E, ¬ TemperedRLIntegrable α ρ a v t := by
  obtain ⟨w, hw⟩ := exists_not_riemannLiouvilleIntegrable (E := E) hα hat
  have hcancel : (fun s ↦ Real.exp (ρ * s) • Real.exp (-ρ * s) • w s) = w :=
    funext fun s ↦ by rw [smul_smul, exp_mul_exp_neg_mul, one_smul]
  refine ⟨fun s ↦ Real.exp (-ρ * s) • w s, fun h ↦ hw ?_⟩
  rwa [temperedRLIntegrable_iff_riemannLiouvilleIntegrable, hcancel] at h

/-- Whenever $t \le a$, `temperedRLIntegral α ρ a v t = 0`. -/
@[grind =] theorem temperedRLIntegral_of_le {α ρ a t : ℝ} (h : t ≤ a) (v : ℝ → E) :
    temperedRLIntegral α ρ a v t = 0 := by
  rw [temperedRLIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At the base point `t = a`, `temperedRLIntegral α ρ a v a = 0`. -/
@[simp, grind =] theorem temperedRLIntegral_same (α ρ a : ℝ) (v : ℝ → E) :
    temperedRLIntegral α ρ a v a = 0 := temperedRLIntegral_of_le le_rfl v

/-- `temperedRLIntegral` maps the zero function to `0`. -/
@[simp, grind =] theorem temperedRLIntegral_zero (α ρ a t : ℝ) :
    temperedRLIntegral α ρ a (0 : ℝ → E) t = 0 := by simp [temperedRLIntegral_def]

/-- `temperedRLIntegral` commutes with negation. -/
@[simp, grind =] theorem temperedRLIntegral_neg (α ρ a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedRLIntegral α ρ a (-v) t = -temperedRLIntegral α ρ a v t := by
  simp [temperedRLIntegral_def, integral_neg]

/-- `temperedRLIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem temperedRLIntegral_const_smul (α ρ a c : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedRLIntegral α ρ a (c • v) t = c • temperedRLIntegral α ρ a v t := by
  rw [temperedRLIntegral_def, temperedRLIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_comm _ c (v s)

/-- Additivity of `temperedRLIntegral` on tempered Riemann–Liouville integrable functions. -/
theorem temperedRLIntegral_add {α ρ a t : ℝ} {v₁ v₂ : ℝ → E}
    (hv₁ : TemperedRLIntegrable α ρ a v₁ t) (hv₂ : TemperedRLIntegrable α ρ a v₂ t) :
    temperedRLIntegral α ρ a (v₁ + v₂) t =
      temperedRLIntegral α ρ a v₁ t + temperedRLIntegral α ρ a v₂ t := by
  simp only [temperedRLIntegral_def, Pi.add_apply, smul_add]; exact integral_add hv₁ hv₂

/-- Subtractivity of `temperedRLIntegral` on tempered Riemann–Liouville integrable functions. -/
theorem temperedRLIntegral_sub {α ρ a t : ℝ} {v₁ v₂ : ℝ → E}
    (hv₁ : TemperedRLIntegrable α ρ a v₁ t) (hv₂ : TemperedRLIntegrable α ρ a v₂ t) :
    temperedRLIntegral α ρ a (v₁ - v₂) t =
      temperedRLIntegral α ρ a v₁ t - temperedRLIntegral α ρ a v₂ t := by
  simp only [temperedRLIntegral_def, Pi.sub_apply, smul_sub]; exact integral_sub hv₁ hv₂

/-- `temperedRLIntegral α ρ a v t` depends only on the values of `v` on `Set.Ioo a t`. -/
theorem temperedRLIntegral_congr {α ρ a t : ℝ} {v₁ v₂ : ℝ → E} (h : EqOn v₁ v₂ (Ioo a t)) :
    temperedRLIntegral α ρ a v₁ t = temperedRLIntegral α ρ a v₂ t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- Exponential cancellation identity:
$({}^T I_{a^+}^{\alpha, \rho} (s \mapsto \mathrm{e}^{-\rho s} g(s)))(t) =
\mathrm{e}^{-\rho t}\,(I_{a^+}^\alpha g)(t)$. -/
theorem temperedRLIntegral_exp_neg_smul (α ρ a : ℝ) (g : ℝ → E) (t : ℝ) :
    temperedRLIntegral α ρ a (fun s ↦ Real.exp (-ρ * s) • g s) t =
      Real.exp (-ρ * t) • riemannLiouvilleIntegral α a g t := by
  rw [temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral]; congr 1
  exact riemannLiouvilleIntegral_congr fun s _ ↦ by rw [smul_smul, exp_mul_exp_neg_mul, one_smul]

/-- Scalar majorant norm bound for `temperedRLIntegral`: for $\alpha > 0$, any function
$v : \mathbb{R} \to E$, and any tempered integrable scalar majorant $g : \mathbb{R} \to \mathbb{R}$
satisfying $\|v(s)\| \le g(s)$ on $(a, t)$, one has
$\|({}^T I_{a^+}^{\alpha, \rho} v)(t)\| \le ({}^T I_{a^+}^{\alpha, \rho} g)(t)$. -/
theorem norm_temperedRLIntegral_le_of_norm_le {α ρ a t : ℝ} {v : ℝ → E} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : TemperedRLIntegrable α ρ a g t) (hvg : ∀ s ∈ Ioo a t, ‖v s‖ ≤ g s) :
    ‖temperedRLIntegral α ρ a v t‖ ≤ temperedRLIntegral α ρ a g t := by
  rw [temperedRLIntegral_def, temperedRLIntegral_def]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hpos : 0 < Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) / Real.Gamma α := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hvg s hs) hpos.le

/-- Bochner triangle inequality for `temperedRLIntegral` on tempered integrable functions: for
$\alpha > 0$ and `TemperedRLIntegrable α ρ a v t`,
$\|({}^T I_{a^+}^{\alpha, \rho} v)(t)\| \le
\int_{(a, t)} \frac{\mathrm{e}^{-\rho(t - s)}\,(t - s)^{\alpha - 1}}{\Gamma(\alpha)}\,
\|v(s)\|\,\mathrm{d}s$. -/
theorem norm_temperedRLIntegral_le {α ρ a t : ℝ} {v : ℝ → E}
    (hα : 0 < α) (hv : TemperedRLIntegrable α ρ a v t) :
    ‖temperedRLIntegral α ρ a v t‖ ≤
      ∫ s in Ioo a t, Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) / Real.Gamma α * ‖v s‖ := by
  simpa only [temperedRLIntegral_def, smul_eq_mul] using
    norm_temperedRLIntegral_le_of_norm_le hα (hv.norm hα) fun _ _ ↦ le_rfl

/-- For $\alpha > 0$, $a \le b$, and $v : \mathbb{R} \to E$ continuous on $[a, b]$, the tempered
fractional integral $t \mapsto ({}^T I_{a^+}^{\alpha, \rho} v)(t)$ is continuous on $[a, b]$. -/
theorem continuousOn_temperedRLIntegral {α ρ a b : ℝ} {v : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (temperedRLIntegral α ρ a v) (Icc a b) := by
  rw [funext (temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral α ρ a v)]
  exact (continuous_exp_mul (-ρ)).continuousOn.smul
    (continuousOn_riemannLiouvilleIntegral hα hab ((continuous_exp_mul ρ).continuousOn.smul hv))

/-! ### 2. Basic Reductions and Gauge Conjugation for Tempered Derivatives -/

/-- At $\rho = 0$, `temperedFirstDeriv` reduces to `deriv`. -/
@[simp, grind =] theorem temperedFirstDeriv_zero_rho (v : ℝ → E) (t : ℝ) :
    temperedFirstDeriv 0 v t = deriv v t := by simp [temperedFirstDeriv_def]

/-- At $\rho = 0$, `temperedCaputoDeriv` reduces to `caputoDeriv`. -/
@[simp, grind =] theorem temperedCaputoDeriv_zero_rho (α a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedCaputoDeriv α 0 a v t = caputoDeriv α a v t := by
  rw [temperedCaputoDeriv_def, temperedRLIntegral_zero_rho, caputoDeriv_def]
  congr 1; ext s; exact temperedFirstDeriv_zero_rho v s

/-- Whenever $t \le a$, `temperedCaputoDeriv α ρ a v t = 0`. -/
@[grind =] theorem temperedCaputoDeriv_of_le {α ρ a t : ℝ} (h : t ≤ a) (v : ℝ → E) :
    temperedCaputoDeriv α ρ a v t = 0 := by rw [temperedCaputoDeriv_def, temperedRLIntegral_of_le h]

/-- At the base point `t = a`, `temperedCaputoDeriv α ρ a v a = 0`. -/
@[simp, grind =] theorem temperedCaputoDeriv_same (α ρ a : ℝ) (v : ℝ → E) :
    temperedCaputoDeriv α ρ a v a = 0 := temperedCaputoDeriv_of_le le_rfl v

/-- At $\rho = 0$, `temperedCaputoDzhrbashyanDeriv` reduces to the Riemann–Liouville fractional
derivative of $s \mapsto v(s) - v(a)$. -/
@[simp, grind =] theorem temperedCaputoDzhrbashyanDeriv_zero_rho (α a : ℝ) (v : ℝ → E) (t : ℝ) :
    temperedCaputoDzhrbashyanDeriv α 0 a v t =
      riemannLiouvilleDeriv α a (fun s ↦ v s - v a) t := by
  simp [temperedCaputoDzhrbashyanDeriv_def]

/-- Exponential gauge conjugation for `temperedCaputoDeriv` when $v$ is differentiable on
$(a, t)$: $({}^T D_{a^+}^{\alpha, \rho} v)(t) = \mathrm{e}^{-\rho t}\,
({}^C D_{a^+}^\alpha (s \mapsto \mathrm{e}^{\rho s} v(s)))(t)$. -/
theorem temperedCaputoDeriv_eq_exp_smul_caputoDeriv_of_differentiableOn
    {α ρ a t : ℝ} {v : ℝ → E} (hv : DifferentiableOn ℝ v (Ioo a t)) :
    temperedCaputoDeriv α ρ a v t =
      Real.exp (-ρ * t) • caputoDeriv α a (fun s ↦ Real.exp (ρ * s) • v s) t := by
  rw [temperedCaputoDeriv_def, temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral,
    caputoDeriv_def]
  congr 1; refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hv_diff : DifferentiableAt ℝ v s := hv.differentiableAt (Ioo_mem_nhds hs.1 hs.2)
  have hexp_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (ρ * u)) (Real.exp (ρ * s) * ρ) s := by
    simpa [mul_one] using ((hasDerivAt_id s).const_mul ρ).exp
  change Real.exp (ρ * s) • temperedFirstDeriv ρ v s =
    deriv ((fun u ↦ Real.exp (ρ * u)) • v) s
  rw [(hexp_deriv.smul hv_diff.hasDerivAt).deriv, temperedFirstDeriv_def, smul_add, mul_smul,
    add_comm]

/-- Exponential gauge conjugation for `temperedCaputoDeriv` on $C^1([a, b]; E)$: for every
$t \in [a, b]$, $({}^T D_{a^+}^{\alpha, \rho} v)(t) = \mathrm{e}^{-\rho t}\,
({}^C D_{a^+}^\alpha (s \mapsto \mathrm{e}^{\rho s} v(s)))(t)$. -/
theorem temperedCaputoDeriv_eq_exp_smul_caputoDeriv {α ρ a b t : ℝ} {v : ℝ → E}
    (hv : ContDiffOn ℝ 1 v (Icc a b)) (ht : t ∈ Icc a b) :
    temperedCaputoDeriv α ρ a v t =
      Real.exp (-ρ * t) • caputoDeriv α a (fun s ↦ Real.exp (ρ * s) • v s) t :=
  temperedCaputoDeriv_eq_exp_smul_caputoDeriv_of_differentiableOn fun _ hs ↦
    ((hv.contDiffAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).differentiableAt
      one_ne_zero).differentiableWithinAt

private lemma eq_zero_on_Icc_of_deriv_eq_zero {a b : ℝ} {f : ℝ → E} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hfa : f a = 0)
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    ∀ t ∈ Icc a b, f t = 0 := by
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun t ht ↦
    (hf_deriv t ht).differentiableAt.differentiableWithinAt
  have hzero : EqOn (deriv f) 0 (Ioo a b) := fun t ht ↦ (hf_deriv t ht).deriv
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hconst_Ioo : EqOn f (fun _ ↦ f mid) (Ioo a b) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hzero ht hmid
  have hconst_Icc : EqOn f (fun _ ↦ f mid) (Icc a b) :=
    hconst_Ioo.of_subset_closure hf_cont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  have hmid_zero : f mid = 0 := by
    have := hconst_Icc ⟨le_rfl, hab.le⟩
    rwa [hfa, eq_comm] at this
  intro t ht; rw [hconst_Icc ht, hmid_zero]

end NormedDefsAndIntegral

/-! ### 3. Banach-Space Semigroup Law, Caputo Inversion, and Volterra Equivalence -/

section BanachCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Tempered Riemann–Liouville fractional semigroup theorem**: on a real Banach space $E$, for
$\alpha > 0$, $\beta > 0$, $v : \mathbb{R} \to E$ continuous on $[a, b]$, and $t \in [a, b]$,
$({}^T I_{a^+}^{\alpha, \rho} ({}^T I_{a^+}^{\beta, \rho} v))(t) =
({}^T I_{a^+}^{\alpha + \beta, \rho} v)(t)$. -/
theorem temperedRLIntegral_temperedRLIntegral {α β ρ a b t : ℝ} {v : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hv : ContinuousOn v (Icc a b)) (ht : t ∈ Icc a b) :
    temperedRLIntegral α ρ a (temperedRLIntegral β ρ a v) t =
      temperedRLIntegral (α + β) ρ a v t := by
  let w : ℝ → E := fun s ↦ Real.exp (ρ * s) • v s
  have hw : ContinuousOn w (Icc a b) := (continuous_exp_mul ρ).continuousOn.smul hv
  have hcancel : (fun s ↦ Real.exp (ρ * s) • temperedRLIntegral β ρ a v s) =
      riemannLiouvilleIntegral β a w := funext fun s ↦ by
    rw [temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral, smul_smul,
      exp_mul_exp_neg_mul, one_smul]
  rw [temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral, hcancel,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hw ht,
    ← temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral]

/-- Agreement of the Caputo and Caputo–Dzhrbashyan tempered fractional derivatives on
$C^1([a, b]; E)$: for $\alpha < 1$, $v \in C^1([a, b]; E)$, and $t \in (a, b)$,
$({}^T D_{a^+}^{\alpha, \rho} v)(t) = ({}^{CD, T} D_{a^+}^{\alpha, \rho} v)(t)$. -/
theorem temperedCaputoDeriv_eq_temperedCaputoDzhrbashyanDeriv {α ρ a b t : ℝ} {v : ℝ → E}
    (hα : α < 1) (hv : ContDiffOn ℝ 1 v (Icc a b)) (ht : t ∈ Ioo a b) :
    temperedCaputoDeriv α ρ a v t = temperedCaputoDzhrbashyanDeriv α ρ a v t := by
  let w : ℝ → E := fun s ↦ Real.exp (ρ * s) • v s
  let u : ℝ → E := fun s ↦ w s - w a
  have hw : ContDiffOn ℝ 1 w (Icc a b) := (contDiff_exp_mul ρ).contDiffOn.smul hv
  have hu : ContDiffOn ℝ 1 u (Icc a b) := hw.sub contDiffOn_const
  have hua : u a = 0 := sub_self (w a)
  have hcap_eq : caputoDeriv α a u t = caputoDeriv α a w t := by
    rw [caputoDeriv_def, caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun _ _ ↦ deriv_sub_const (f := w) (w a)
  rw [temperedCaputoDeriv_eq_exp_smul_caputoDeriv hv (Ioo_subset_Icc_self ht),
    temperedCaputoDzhrbashyanDeriv_def]
  congr 1
  rw [riemannLiouvilleDeriv_eq_caputoDeriv_add hα hu ht, hua, smul_zero, add_zero, hcap_eq]

/-- **Tempered Caputo–Volterra right-inverse theorem**: on a real Banach space $E$, for
$0 < \alpha < 1$, $v \in C^1([a, b]; E)$, and $t \in [a, b]$,
$({}^T I_{a^+}^{\alpha, \rho} ({}^T D_{a^+}^{\alpha, \rho} v))(t) =
v(t) - \mathrm{e}^{-\rho(t - a)} v(a)$. -/
theorem temperedRLIntegral_temperedCaputoDeriv {α ρ a b t : ℝ} {v : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : ContDiffOn ℝ 1 v (Icc a b)) (ht : t ∈ Icc a b) :
    temperedRLIntegral α ρ a (temperedCaputoDeriv α ρ a v) t =
      v t - Real.exp (-ρ * (t - a)) • v a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · let w : ℝ → E := fun s ↦ Real.exp (ρ * s) • v s
    have hw : ContDiffOn ℝ 1 w (Icc a b) := (contDiff_exp_mul ρ).contDiffOn.smul hv
    have hcongr : riemannLiouvilleIntegral α a
        (fun s ↦ Real.exp (ρ * s) • temperedCaputoDeriv α ρ a v s) t =
        riemannLiouvilleIntegral α a (caputoDeriv α a w) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [temperedCaputoDeriv_eq_exp_smul_caputoDeriv hv ⟨hs.1.le, hs.2.le.trans ht.2⟩,
          smul_smul, exp_mul_exp_neg_mul, one_smul]
    rw [temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral, hcongr,
      riemannLiouvilleIntegral_caputoDeriv hα0 hα1 hw ht, smul_sub]
    dsimp only [w]
    rw [smul_smul, exp_neg_mul_exp_mul, one_smul, smul_smul, ← exp_neg_mul_sub]

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn_Icc {a b t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ s in Ioo a y, f s) (f t) t := by
  have hab : a ≤ b := ht.1.le.trans ht.2.le
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hmem : ∀ s, clamp s ∈ Icc a b := fun s ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  let fext : ℝ → E := fun s ↦ f (clamp s)
  have hfext : Continuous fext :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hfext_eq : EqOn fext f (Icc a b) := fun s hs ↦ by
    simp [fext, clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hderiv : HasDerivAt (fun y ↦ ∫ s in a..y, fext s) (fext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a t)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self ht)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    (hfext_eq ⟨hs.1.le, hs.2.le.trans hy.2.le⟩).symm

/-- **Tempered Volterra integral equivalence for continuous functions**: on a real Banach space $E$,
for $0 < \alpha < 1$, $a < b$, and $v, g : \mathbb{R} \to E$ continuous on $[a, b]$, the tempered
Volterra equation $v(t) = \mathrm{e}^{-\rho(t - a)} v(a) + ({}^T I_{a^+}^{\alpha, \rho} g)(t)$
holds for all $t \in [a, b]$ if and only if
$I_{a^+}^{1 - \alpha}(s \mapsto \mathrm{e}^{\rho s} v(s) - \mathrm{e}^{\rho a} v(a))$ is
differentiable on $(a, b)$ and $({}^{CD, T} D_{a^+}^{\alpha, \rho} v)(t) = g(t)$ for all
$t \in (a, b)$. -/
theorem temperedVolterra_iff_temperedCaputoDzhrbashyan {α ρ a b : ℝ} {v g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hab : a < b)
    (hv : ContinuousOn v (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∀ t ∈ Icc a b, v t = Real.exp (-ρ * (t - a)) • v a + temperedRLIntegral α ρ a g t) ↔
      DifferentiableOn ℝ
        (riemannLiouvilleIntegral (1 - α) a
          (fun s ↦ Real.exp (ρ * s) • v s - Real.exp (ρ * a) • v a))
        (Ioo a b) ∧
        ∀ t ∈ Ioo a b, temperedCaputoDzhrbashyanDeriv α ρ a v t = g t := by
  let u : ℝ → E := fun s ↦ Real.exp (ρ * s) • v s - Real.exp (ρ * a) • v a
  let h : ℝ → E := fun s ↦ Real.exp (ρ * s) • g s
  have hu : ContinuousOn u (Icc a b) :=
    ((continuous_exp_mul ρ).continuousOn.smul hv).sub continuousOn_const
  have hh : ContinuousOn h (Icc a b) := (continuous_exp_mul ρ).continuousOn.smul hg
  have hvolt_equiv : ∀ t,
      (v t = Real.exp (-ρ * (t - a)) • v a + temperedRLIntegral α ρ a g t) ↔
        u t = riemannLiouvilleIntegral α a h t := fun t ↦ by
    rw [temperedRLIntegral_eq_exp_smul_riemannLiouvilleIntegral]
    dsimp only [u, h]; rw [sub_eq_iff_eq_add']
    refine ⟨fun hvt ↦ ?_, fun hut ↦ ?_⟩
    · simpa only [smul_add, smul_smul, exp_neg_mul_sub, ← mul_assoc, exp_mul_exp_neg_mul,
        one_mul, one_smul] using congrArg (Real.exp (ρ * t) • ·) hvt
    · simpa only [smul_add, smul_smul, exp_neg_mul_exp_mul, one_smul, ← exp_neg_mul_sub] using
        congrArg (Real.exp (-ρ * t) • ·) hut
  constructor
  · intro hvolt
    have hu_eq : ∀ t ∈ Icc a b, u t = riemannLiouvilleIntegral α a h t := fun t ht ↦
      (hvolt_equiv t).mp (hvolt t ht)
    have hF_eq : ∀ y ∈ Icc a b,
        riemannLiouvilleIntegral (1 - α) a u y = ∫ s in Ioo a y, h s := fun y hy ↦ by
      rw [riemannLiouvilleIntegral_congr fun s hs ↦ hu_eq s ⟨hs.1.le, hs.2.le.trans hy.2⟩,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hα0 hh hy,
        sub_add_cancel, riemannLiouvilleIntegral_one]
    have hhas : ∀ t ∈ Ioo a b,
        HasDerivAt (riemannLiouvilleIntegral (1 - α) a u) (h t) t := fun t ht ↦
      (hasDerivAt_setIntegral_Ioo_of_continuousOn_Icc hh ht).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
            exact hF_eq y (Ioo_subset_Icc_self hy))
    refine ⟨fun t ht ↦ (hhas t ht).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
    rw [temperedCaputoDzhrbashyanDeriv_def, riemannLiouvilleDeriv_def]
    change Real.exp (-ρ * t) • deriv (riemannLiouvilleIntegral (1 - α) a u) t = g t
    rw [(hhas t ht).deriv]; dsimp only [h]
    rw [smul_smul, exp_neg_mul_exp_mul, one_smul]
  · rintro ⟨hdiff, hcd⟩
    let F : ℝ → E := riemannLiouvilleIntegral (1 - α) a u
    let H : ℝ → E := riemannLiouvilleIntegral 1 a h
    have hF_cont : ContinuousOn F (Icc a b) :=
      continuousOn_riemannLiouvilleIntegral (by linarith) hab.le hu
    have hH_cont : ContinuousOn H (Icc a b) :=
      continuousOn_riemannLiouvilleIntegral one_pos hab.le hh
    have hFH_deriv : ∀ t ∈ Ioo a b, HasDerivAt (F - H) 0 t := fun t ht ↦ by
      have hF_diff : DifferentiableAt ℝ F t := hdiff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
      have hF_d : deriv F t = h t := by
        have h1 := hcd t ht
        rw [temperedCaputoDzhrbashyanDeriv_def, riemannLiouvilleDeriv_def] at h1
        simpa only [F, u, h, smul_smul, exp_mul_exp_neg_mul, one_smul] using
          congrArg (Real.exp (ρ * t) • ·) h1
      have hH_has : HasDerivAt H (h t) t := by
        rw [show H = fun y ↦ ∫ s in Ioo a y, h s from funext (riemannLiouvilleIntegral_one a h)]
        exact hasDerivAt_setIntegral_Ioo_of_continuousOn_Icc hh ht
      simpa only [sub_self] using (hF_diff.hasDerivAt.congr_deriv hF_d).sub hH_has
    have hFH_eq : ∀ y ∈ Icc a b, F y = H y := fun y hy ↦ sub_eq_zero.mp <|
      eq_zero_on_Icc_of_deriv_eq_zero hab (hF_cont.sub hH_cont) (by simp [F, H]) hFH_deriv y hy
    let w : ℝ → E := u - riemannLiouvilleIntegral α a h
    have hw_cont : ContinuousOn w (Icc a b) :=
      hu.sub (continuousOn_riemannLiouvilleIntegral hα0 hab.le hh)
    have hIw_zero : ∀ y ∈ Icc a b, riemannLiouvilleIntegral (1 - α) a w y = 0 := fun y hy ↦ by
      have hint1 : RiemannLiouvilleIntegrable (1 - α) a u y :=
        ContinuousOn.riemannLiouvilleIntegrable (by linarith)
          (hu.mono (Icc_subset_Icc_right hy.2))
      have hint2 : RiemannLiouvilleIntegrable (1 - α) a (riemannLiouvilleIntegral α a h) y :=
        ContinuousOn.riemannLiouvilleIntegrable (by linarith)
          ((continuousOn_riemannLiouvilleIntegral hα0 hab.le hh).mono (Icc_subset_Icc_right hy.2))
      rw [riemannLiouvilleIntegral_sub hint1 hint2,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hα0 hh hy, sub_add_cancel]
      exact sub_eq_zero.mpr (hFH_eq y hy)
    have hint_w_zero : ∀ y ∈ Icc a b, ∫ s in Ioo a y, w s = 0 := fun y hy ↦ by
      rw [← riemannLiouvilleIntegral_one, show (1 : ℝ) = α + (1 - α) by ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (by linarith) hw_cont hy,
        riemannLiouvilleIntegral_congr (g := (0 : ℝ → E))
          (fun s hs ↦ hIw_zero s ⟨hs.1.le, hs.2.le.trans hy.2⟩),
        riemannLiouvilleIntegral_zero]
    have hw_Ioo : EqOn w 0 (Ioo a b) := fun t ht ↦
      (hasDerivAt_setIntegral_Ioo_of_continuousOn_Icc hw_cont ht).unique <|
        (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
          (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
              exact hint_w_zero y (Ioo_subset_Icc_self hy))
    have hw_Icc : EqOn w 0 (Icc a b) :=
      hw_Ioo.of_subset_closure hw_cont continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo hab.ne])
    exact fun t ht ↦ (hvolt_equiv t).mpr (sub_eq_zero.mp (hw_Icc ht))

end BanachCalculus

/-! ### 4. Tempered Fractional Gronwall Inequalities and Sharpness -/

section TemperedGronwall

/-- Tempered fractional Gronwall resolvent kernel series
$R_{\alpha, \rho, w}(t, s) = \mathrm{e}^{-\rho(t - s)}\,R_{\alpha, w}(t, s)$
of order $\alpha \in \mathbb{R}$, tempering parameter $\rho \in \mathbb{R}$, and weight
$w \in \mathbb{R}$. -/
noncomputable def temperedGronwallSeries (α ρ w t s : ℝ) : ℝ :=
  Real.exp (-ρ * (t - s)) * fractionalGronwallSeries α w t s

/-- Definitional unfolding of `MeasureTheory.temperedGronwallSeries`. -/
lemma temperedGronwallSeries_def (α ρ w t s : ℝ) :
    temperedGronwallSeries α ρ w t s =
      Real.exp (-ρ * (t - s)) * fractionalGronwallSeries α w t s := rfl

/-- At $\rho = 0$, `temperedGronwallSeries` reduces to `fractionalGronwallSeries`. -/
@[simp, grind =] theorem temperedGronwallSeries_zero_rho (α w t s : ℝ) :
    temperedGronwallSeries α 0 w t s = fractionalGronwallSeries α w t s := by
  simp [temperedGronwallSeries_def]

/-- Nonnegativity of `temperedGronwallSeries` for $\alpha > 0$, $w \ge 0$, and $s \le t$. -/
theorem temperedGronwallSeries_nonneg {α ρ w t s : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hst : s ≤ t) :
    0 ≤ temperedGronwallSeries α ρ w t s := by
  rw [temperedGronwallSeries_def]
  exact mul_nonneg (Real.exp_nonneg _) (fractionalGronwallSeries_nonneg hα hw hst)

/-- Convergent power-series representation of `temperedGronwallSeries` via `HasSum` for
$\alpha > 0$ and $s \le t$. -/
theorem hasSum_temperedGronwallSeries {α ρ w t s : ℝ} (hα : 0 < α) (hst : s ≤ t) :
    HasSum
      (fun k : ℕ ↦ (w * Real.Gamma α) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * α) *
        Real.exp (-ρ * (t - s)) * (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1))
      (temperedGronwallSeries α ρ w t s) := by
  rw [temperedGronwallSeries_def, fractionalGronwallSeries_def]
  refine ((summable_fractionalGronwallTerm hα hst).hasSum.mul_left
    (Real.exp (-ρ * (t - s)))).congr_fun fun k ↦ ?_
  rw [fractionalGronwallTerm_def]; ring

/-- Explicit `tsum` expansion of `MeasureTheory.temperedGronwallSeries`. -/
theorem temperedGronwallSeries_eq_tsum (α ρ w t s : ℝ) :
    temperedGronwallSeries α ρ w t s =
      ∑' k : ℕ, (w * Real.Gamma α) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * α) *
        Real.exp (-ρ * (t - s)) * (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1) := by
  rw [temperedGronwallSeries_def, fractionalGronwallSeries_def, ← tsum_mul_left]
  congr 1 with k; rw [fractionalGronwallTerm_def]; ring

/-- For $\alpha > 0$, $t \ge 0$, any $\rho, w \in \mathbb{R}$, and any interval-integrable $f$ on
$[0, t]$ whose singular modes $(k + 1)\alpha < 1$ are interval-integrable on $[0, t]$, the
tempered resolvent product $s \mapsto R_{\alpha, \rho, w}(t, s)\,f(s)$ is interval-integrable on
$[0, t]$. -/
theorem intervalIntegrable_temperedGronwallSeries_mul {α ρ t : ℝ} (w : ℝ) {f : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (hf_int : IntervalIntegrable f volume 0 t)
    (hf_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * α < 1 →
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1) * f s) volume 0 t) :
    IntervalIntegrable (fun s ↦ temperedGronwallSeries α ρ w t s * f s) volume 0 t := by
  have hf_exp : IntervalIntegrable (fun s ↦ Real.exp (ρ * s) * f s) volume 0 t :=
    hf_int.continuousOn_mul (continuous_exp_mul ρ).continuousOn
  have hsing_exp : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * α < 1 →
      IntervalIntegrable
        (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1) * (Real.exp (ρ * s) * f s)) volume 0 t :=
    fun k hk ↦ ((hf_sing k hk).mul_continuousOn (continuous_exp_mul ρ).continuousOn).congr
      fun s _ ↦ by ring
  refine ((intervalIntegrable_fractionalGronwallSeries_mul w hα ht hf_exp hsing_exp).const_mul
    (Real.exp (-ρ * t))).congr fun s _ ↦ ?_
  rw [temperedGronwallSeries_def, exp_neg_mul_sub]; ring

private lemma mul_exp_tempered_kernel_integral (α ρ r : ℝ) (g : ℝ → ℝ) :
    Real.exp (ρ * r) * (∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * g s) =
      ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * (Real.exp (ρ * s) * g s) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [exp_neg_mul_sub]
  linear_combination (Real.exp (ρ * s) * (r - s) ^ (α - 1) * g s) * exp_mul_exp_neg_mul ρ r

private lemma mul_exp_neg_untamed_resolvent_integral (α ρ w t : ℝ) (f : ℝ → ℝ) :
    Real.exp (-ρ * t) *
        (∫ s in (0 : ℝ)..t, fractionalGronwallSeries α w t s * (Real.exp (ρ * s) * f s)) =
      ∫ s in (0 : ℝ)..t, temperedGronwallSeries α ρ w t s * f s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [temperedGronwallSeries_def, exp_neg_mul_sub]; ring

/-- Almost-everywhere $L^1_{\mathrm{loc}}$ tempered fractional Gronwall inequality on $[0, T)$:
for $\alpha > 0$, $\rho \in \mathbb{R}$, nonnegative locally integrable $f, g$ on $[0, T)$, and
nonnegative nondecreasing $h$ on $[0, T)$, the tempered Volterra integral inequality holds almost
everywhere on $[0, T)$ only if $g(t) \le f(t) + \int_0^t R_{\alpha, \rho, h(t)}(t, s)\,f(s)\,
\mathrm{d}s$ almost everywhere on $[0, T)$. -/
theorem ae_tempered_fractional_gronwall_Ico {α ρ T : ℝ} {f g h : ℝ → ℝ} (hα : 0 < α)
    (hf_loc : LocallyIntegrableOn f (Ico 0 T) volume)
    (hg_loc : LocallyIntegrableOn g (Ico 0 T) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Ico 0 T)] f) (hg_nn : 0 ≤ᵐ[volume.restrict (Ico 0 T)] g)
    (hh_nn : ∀ t ∈ Ico 0 T, 0 ≤ h t) (hh_mono : MonotoneOn h (Ico 0 T))
    (hstep : ∀ᵐ t ∂volume.restrict (Ico 0 T),
      g t ≤ f t + h t * ∫ s in (0 : ℝ)..t, Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) * g s) :
    ∀ᵐ t ∂volume.restrict (Ico 0 T),
      g t ≤ f t + ∫ s in (0 : ℝ)..t, temperedGronwallSeries α ρ (h t) t s * f s := by
  have hlc : IsLocallyClosed (Ico (0 : ℝ) T) :=
    isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed
  have hstep_exp : ∀ᵐ t ∂volume.restrict (Ico 0 T),
      Real.exp (ρ * t) * g t ≤ Real.exp (ρ * t) * f t +
        h t * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * (Real.exp (ρ * s) * g s) := by
    filter_upwards [hstep] with t ht
    have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (ρ * t))
    rwa [mul_add, ← mul_assoc, mul_comm (Real.exp (ρ * t)) (h t), mul_assoc,
      mul_exp_tempered_kernel_integral] at hmul
  filter_upwards [ae_fractional_gronwall_Ico hα
    (hf_loc.continuousOn_mul (continuous_exp_mul ρ).continuousOn hlc)
    (hg_loc.continuousOn_mul (continuous_exp_mul ρ).continuousOn hlc)
    (hf_nn.mono fun s hs ↦ mul_nonneg (Real.exp_nonneg _) hs)
    (hg_nn.mono fun s hs ↦ mul_nonneg (Real.exp_nonneg _) hs)
    hh_nn hh_mono hstep_exp] with t ht
  have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (-ρ * t))
  rwa [mul_add, ← mul_assoc, exp_neg_mul_exp_mul, one_mul, ← mul_assoc, exp_neg_mul_exp_mul,
    one_mul, mul_exp_neg_untamed_resolvent_integral] at hmul

/-- Almost-everywhere $L^1_{\mathrm{loc}}$ tempered fractional Gronwall inequality on
$[0, \infty)$. -/
theorem ae_tempered_fractional_gronwall_Ici {α ρ : ℝ} {f g h : ℝ → ℝ} (hα : 0 < α)
    (hf_loc : LocallyIntegrableOn f (Ici 0) volume)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Ici 0)] f) (hg_nn : 0 ≤ᵐ[volume.restrict (Ici 0)] g)
    (hh_nn : ∀ t ∈ Ici 0, 0 ≤ h t) (hh_mono : MonotoneOn h (Ici 0))
    (hstep : ∀ᵐ t ∂volume.restrict (Ici 0),
      g t ≤ f t + h t * ∫ s in (0 : ℝ)..t, Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1) * g s) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      g t ≤ f t + ∫ s in (0 : ℝ)..t, temperedGronwallSeries α ρ (h t) t s * f s := by
  have hlc : IsLocallyClosed (Ici (0 : ℝ)) := isClosed_Ici.isLocallyClosed
  have hstep_exp : ∀ᵐ t ∂volume.restrict (Ici 0),
      Real.exp (ρ * t) * g t ≤ Real.exp (ρ * t) * f t +
        h t * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * (Real.exp (ρ * s) * g s) := by
    filter_upwards [hstep] with t ht
    have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (ρ * t))
    rwa [mul_add, ← mul_assoc, mul_comm (Real.exp (ρ * t)) (h t), mul_assoc,
      mul_exp_tempered_kernel_integral] at hmul
  filter_upwards [ae_fractional_gronwall_Ici hα
    (hf_loc.continuousOn_mul (continuous_exp_mul ρ).continuousOn hlc)
    (hg_loc.continuousOn_mul (continuous_exp_mul ρ).continuousOn hlc)
    (hf_nn.mono fun s hs ↦ mul_nonneg (Real.exp_nonneg _) hs)
    (hg_nn.mono fun s hs ↦ mul_nonneg (Real.exp_nonneg _) hs)
    hh_nn hh_mono hstep_exp] with t ht
  have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (-ρ * t))
  rwa [mul_add, ← mul_assoc, exp_neg_mul_exp_mul, one_mul, ← mul_assoc, exp_neg_mul_exp_mul,
    one_mul, mul_exp_neg_untamed_resolvent_integral] at hmul

/-- Everywhere-pointwise tempered fractional Gronwall inequality on $[0, b]$ under
finite-singular-mode integrability at $t \in [0, b]$. -/
theorem tempered_fractional_gronwall_Icc_of_intervalIntegrable {α ρ b : ℝ} {f g h : ℝ → ℝ}
    (hα : 0 < α)
    (hf_nn : ∀ s ∈ Ioc 0 b, 0 ≤ f s) (hg_nn : ∀ s ∈ Ioc 0 b, 0 ≤ g s)
    (hf_int : IntervalIntegrable f volume 0 b) (hg_int : IntervalIntegrable g volume 0 b)
    (hh_nn : ∀ s ∈ Icc 0 b, 0 ≤ h s) (hh_mono : MonotoneOn h (Icc 0 b))
    (h0 : g 0 ≤ f 0)
    (hstep : ∀ r ∈ Ioc 0 b,
      g r ≤ f r + h r * ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * g s)
    {t : ℝ} (ht : t ∈ Icc 0 b)
    (hf_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * α < 1 →
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1) * f s) volume 0 t) :
    g t ≤ f t + ∫ s in (0 : ℝ)..t, temperedGronwallSeries α ρ (h t) t s * f s := by
  let f' : ℝ → ℝ := fun s ↦ Real.exp (ρ * s) * f s
  let g' : ℝ → ℝ := fun s ↦ Real.exp (ρ * s) * g s
  have hstep' : ∀ r ∈ Ioc 0 b,
      g' r ≤ f' r + h r * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * g' s := fun r hr ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hstep r hr) (Real.exp_nonneg (ρ * r))
    rwa [mul_add, ← mul_assoc, mul_comm (Real.exp (ρ * r)) (h r), mul_assoc,
      mul_exp_tempered_kernel_integral] at hmul
  have hf'_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * α < 1 →
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1) * f' s) volume 0 t :=
    fun k hk ↦ ((hf_sing k hk).mul_continuousOn (continuous_exp_mul ρ).continuousOn).congr
      fun s _ ↦ by dsimp [f']; ring
  have hres := fractional_gronwall_Icc_of_intervalIntegrable hα
    (fun s hs ↦ mul_nonneg (Real.exp_nonneg _) (hf_nn s hs))
    (fun s hs ↦ mul_nonneg (Real.exp_nonneg _) (hg_nn s hs))
    (hf_int.continuousOn_mul (continuous_exp_mul ρ).continuousOn)
    (hg_int.continuousOn_mul (continuous_exp_mul ρ).continuousOn)
    hh_nn hh_mono (by simpa [f', g'] using h0) hstep' ht hf'_sing
  have hmul := mul_le_mul_of_nonneg_left hres (Real.exp_nonneg (-ρ * t))
  rwa [mul_add, ← mul_assoc, exp_neg_mul_exp_mul, one_mul, ← mul_assoc, exp_neg_mul_exp_mul,
    one_mul, mul_exp_neg_untamed_resolvent_integral] at hmul

/-- **Mittag–Leffler bound for the tempered fractional Gronwall inequality on $[0, b]$**: when
$\alpha > 0$, $\rho \ge 0$, $g$ is nonnegative on $(0, b]$ and interval-integrable on $[0, b]$ with
$g(0) \le f(0)$, and $f$ and $h$ are nonnegative and nondecreasing on $[0, b]$, the tempered
Volterra integral inequality on $(0, b]$ implies
$g(t) \le f(t)\,E_\alpha(h(t)\,\Gamma(\alpha)\,t^\alpha)$ for every $t \in [0, b]$. -/
theorem tempered_fractional_gronwall_mittagLeffler_Icc {α ρ b : ℝ} {f g h : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hg_nn : ∀ s ∈ Ioc 0 b, 0 ≤ g s) (hg_int : IntervalIntegrable g volume 0 b)
    (hf_nn : ∀ s ∈ Icc 0 b, 0 ≤ f s) (hf_mono : MonotoneOn f (Icc 0 b))
    (hh_nn : ∀ s ∈ Icc 0 b, 0 ≤ h s) (hh_mono : MonotoneOn h (Icc 0 b))
    (h0 : g 0 ≤ f 0)
    (hstep : ∀ r ∈ Ioc 0 b,
      g r ≤ f r + h r * ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * g s)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    g t ≤ f t * Real.mittagLefflerOne α (h t * Real.Gamma α * t ^ α) := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa [Real.zero_rpow hα.ne'] using h0
  · have hb_nn : 0 ≤ b := ht_pos.le.trans ht.2
    have hft_nn : 0 ≤ f t := hf_nn t ht
    have hht_nn : 0 ≤ h t := hh_nn t ht
    have hsub_cc : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    have hsub_oc : Ioc 0 t ⊆ Ioc 0 b := Ioc_subset_Ioc_right ht.2
    have hg_int_t : IntervalIntegrable g volume 0 t :=
      hg_int.mono_set (by rw [uIcc_of_le ht_pos.le, uIcc_of_le hb_nn]; exact hsub_cc)
    have h0_c : g 0 ≤ f t := h0.trans (hf_mono ⟨le_rfl, hb_nn⟩ ht ht_pos.le)
    have hstep_c : ∀ r ∈ Ioc 0 t,
        g r ≤ f t + h r * ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * g s :=
      fun r hr ↦ by
        linarith [hstep r (hsub_oc hr), hf_mono ⟨hr.1.le, hr.2.trans ht.2⟩ ht hr.2]
    have hsing_c : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * α < 1 →
        IntervalIntegrable
          (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1) * f t) volume 0 t := fun k _ ↦ by
      have hkα : 0 < ((k + 1 : ℕ) : ℝ) * α := by positivity
      have h0_pow : IntervalIntegrable
          (fun u : ℝ ↦ u ^ (((k + 1 : ℕ) : ℝ) * α - 1)) volume 0 t :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1_pow : IntervalIntegrable
          (fun s : ℝ ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1)) volume 0 t := by
        simpa [sub_zero, sub_self] using (h0_pow.comp_sub_left t).symm
      exact h1_pow.mul_const (f t)
    have hgron := tempered_fractional_gronwall_Icc_of_intervalIntegrable
      (f := fun _ ↦ f t) hα (fun _ _ ↦ hft_nn) (fun s hs ↦ hg_nn s (hsub_oc hs))
      intervalIntegrable_const hg_int_t (fun s hs ↦ hh_nn s (hsub_cc hs))
      (hh_mono.mono hsub_cc) h0_c hstep_c ⟨ht_pos.le, le_rfl⟩ hsing_c
    have hmono_int : (∫ s in (0 : ℝ)..t, temperedGronwallSeries α ρ (h t) t s * f t) ≤
        ∫ s in (0 : ℝ)..t, fractionalGronwallSeries α (h t) t s * f t := by
      refine intervalIntegral.integral_mono_on ht_pos.le
        (intervalIntegrable_temperedGronwallSeries_mul (h t) hα ht_pos.le
          intervalIntegrable_const hsing_c)
        (intervalIntegrable_fractionalGronwallSeries_mul (h t) hα ht_pos.le
          intervalIntegrable_const hsing_c) fun s hs ↦ ?_
      rw [temperedGronwallSeries_def]
      have hexp_le : Real.exp (-ρ * (t - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hs.2])
      calc Real.exp (-ρ * (t - s)) * fractionalGronwallSeries α (h t) t s * f t
          ≤ 1 * fractionalGronwallSeries α (h t) t s * f t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp_le
                (fractionalGronwallSeries_nonneg hα hht_nn hs.2)) hft_nn
        _ = fractionalGronwallSeries α (h t) t s * f t := by rw [one_mul]
    have heval := integral_fractionalGronwallSeries_mul_rpow (β := α) (γ := 1) (w := h t)
      hα one_pos hht_nn ht_pos
    simp only [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, one_mul,
      ← Real.mittagLefflerOne_def] at heval
    calc g t ≤ f t + ∫ s in (0 : ℝ)..t, temperedGronwallSeries α ρ (h t) t s * f t := hgron
      _ ≤ f t + ∫ s in (0 : ℝ)..t, fractionalGronwallSeries α (h t) t s * f t :=
          add_le_add_right hmono_int (f t)
      _ = f t * (1 + ∫ s in (0 : ℝ)..t, fractionalGronwallSeries α (h t) t s) := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ = f t * Real.mittagLefflerOne α (h t * Real.Gamma α * t ^ α) := by rw [heval]

/-- Pointwise Mittag–Leffler bound for the tempered fractional Gronwall inequality on $[0, T)$
for locally integrable $g$. -/
theorem tempered_fractional_gronwall_mittagLeffler_Ico {α ρ T : ℝ} {f g h : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hg_loc : LocallyIntegrableOn g (Ico 0 T) volume) (hg_nn : ∀ s ∈ Ico 0 T, 0 ≤ g s)
    (hf_nn : ∀ s ∈ Ico 0 T, 0 ≤ f s) (hf_mono : MonotoneOn f (Ico 0 T))
    (hh_nn : ∀ s ∈ Ico 0 T, 0 ≤ h s) (hh_mono : MonotoneOn h (Ico 0 T))
    (hstep : ∀ r ∈ Ico 0 T,
      g r ≤ f r + h r * ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * g s)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    g t ≤ f t * Real.mittagLefflerOne α (h t * Real.Gamma α * t ^ α) := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hg_int : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr <|
      (hg_loc.integrableOn_compact_subset hsub isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact tempered_fractional_gronwall_mittagLeffler_Icc hα hρ
    (fun s hs ↦ hg_nn s (hsub (Ioc_subset_Icc_self hs))) hg_int
    (fun s hs ↦ hf_nn s (hsub hs)) (hf_mono.mono hsub)
    (fun s hs ↦ hh_nn s (hsub hs)) (hh_mono.mono hsub)
    (by simpa using hstep 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩)
    (fun r hr ↦ hstep r (hsub (Ioc_subset_Icc_self hr))) ⟨ht.1, le_rfl⟩

/-- Pointwise Mittag–Leffler bound for the tempered fractional Gronwall inequality on $[0, \infty)$
for locally integrable $g$. -/
theorem tempered_fractional_gronwall_mittagLeffler_Ici {α ρ : ℝ} {f g h : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume) (hg_nn : ∀ s ∈ Ici 0, 0 ≤ g s)
    (hf_nn : ∀ s ∈ Ici 0, 0 ≤ f s) (hf_mono : MonotoneOn f (Ici 0))
    (hh_nn : ∀ s ∈ Ici 0, 0 ≤ h s) (hh_mono : MonotoneOn h (Ici 0))
    (hstep : ∀ r ∈ Ici 0,
      g r ≤ f r + h r * ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * g s)
    {t : ℝ} (ht : t ∈ Ici 0) :
    g t ≤ f t * Real.mittagLefflerOne α (h t * Real.Gamma α * t ^ α) :=
  tempered_fractional_gronwall_mittagLeffler_Ico (T := t + 1) hα hρ
    (hg_loc.mono_set Ico_subset_Ici_self) (fun s hs ↦ hg_nn s hs.1)
    (fun s hs ↦ hf_nn s hs.1) (hf_mono.mono Ico_subset_Ici_self)
    (fun s hs ↦ hh_nn s hs.1) (hh_mono.mono Ico_subset_Ici_self)
    (fun r hr ↦ hstep r hr.1) ⟨ht, lt_add_one t⟩

/-- **Sharpness of $\rho \ge 0$ in the tempered Mittag–Leffler Gronwall bound**: for $\alpha = 1$,
$\rho = -1 < 0$, $f \equiv 1$, and $h \equiv 1$ on $[0, 1]$, the smooth positive function
$g(t) = (\mathrm{e}^{2 t} + 1) / 2$ satisfies the tempered Volterra integral equation with equality
everywhere on $[0, 1]$, yet strictly violates
$g(1) \le f(1)\,E_\alpha(h(1)\,\Gamma(\alpha)\,1^\alpha)$. -/
theorem exists_not_tempered_fractional_gronwall_mittagLeffler_of_neg_rho :
    ∃ (α ρ b t : ℝ) (f g h : ℝ → ℝ),
      0 < α ∧ ρ < 0 ∧
      (∀ s ∈ Ioc 0 b, 0 ≤ g s) ∧ IntervalIntegrable g volume 0 b ∧
      (∀ s ∈ Icc 0 b, 0 ≤ f s) ∧ MonotoneOn f (Icc 0 b) ∧
      (∀ s ∈ Icc 0 b, 0 ≤ h s) ∧ MonotoneOn h (Icc 0 b) ∧
      g 0 ≤ f 0 ∧
      (∀ r ∈ Icc 0 b,
        g r = f r + h r * ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * g s) ∧
      t ∈ Icc 0 b ∧
      f t * Real.mittagLefflerOne α (h t * Real.Gamma α * t ^ α) < g t := by
  let g : ℝ → ℝ := fun t ↦ (Real.exp (2 * t) + 1) / 2
  have hg_cont : Continuous g :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const).div_const
      2
  refine ⟨1, -1, 1, 1, fun _ ↦ 1, g, fun _ ↦ 1,
    one_pos, neg_one_lt_zero, fun s _ ↦ by dsimp [g]; positivity,
    hg_cont.intervalIntegrable 0 1, fun _ _ ↦ zero_le_one, monotoneOn_const,
    fun _ _ ↦ zero_le_one, monotoneOn_const, by simp [g], fun r _ ↦ ?_, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · let G : ℝ → ℝ := fun s ↦ (Real.exp (r + s) - Real.exp (r - s)) / 2
    have hG_deriv : ∀ s ∈ uIcc 0 r,
        HasDerivAt G (Real.exp (- -1 * (r - s)) * (r - s) ^ ((1 : ℝ) - 1) * g s) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (r + u)) (Real.exp (r + s)) s := by
        simpa using ((hasDerivAt_id s).const_add r).exp
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (r - u)) (-Real.exp (r - s)) s := by
        simpa using ((hasDerivAt_const s r).sub (hasDerivAt_id s)).exp
      refine ((hd1.sub hd2).div_const 2).congr_deriv ?_
      dsimp only [g]
      have hexp : Real.exp (r - s) * Real.exp (2 * s) = Real.exp (r + s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [sub_self, Real.rpow_zero, mul_one, neg_neg, one_mul]
      linear_combination -hexp / 2
    have hint_cont : Continuous
        (fun s : ℝ ↦ Real.exp (- -1 * (r - s)) * (r - s) ^ ((1 : ℝ) - 1) * g s) := by
      rw [show (fun s : ℝ ↦ Real.exp (- -1 * (r - s)) * (r - s) ^ ((1 : ℝ) - 1) * g s) =
        fun s : ℝ ↦ Real.exp (r - s) * g s from funext fun _ ↦ by simp]
      exact (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul hg_cont
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hint_cont.intervalIntegrable 0 r)]
    dsimp only [G, g]
    rw [add_zero, sub_zero, sub_self, Real.exp_zero, show r + r = 2 * r by ring]; ring
  · simp only [one_mul, mul_one, Real.Gamma_one, Real.one_rpow, Real.mittagLefflerOne_one]
    dsimp only [g]
    have hexp2 : Real.exp (2 * 1) = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) * 1 = 1 + 1 by ring, Real.exp_add, sq]
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos))
    rw [hexp2]; linarith

end TemperedGronwall

end MeasureTheory
