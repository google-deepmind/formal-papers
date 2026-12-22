module

public import PaperLib.Analysis.QDifference.NewtonPolygon
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.RingTheory.PowerSeries.Entire.Eval

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# $q$-Borel–Laplace Transforms and Multi-Level $Gq$-Summability

Rigorous analytic definition of $q$-Borel–Laplace summability (`Gq`-summability) at one or
multiple positive integer levels $\vec k = (k_1 < \dots < k_m)$ along directions $\theta \in
\mathbb{R}$ (following Zhang 1999 and Marotte–Zhang 2000):

1. **Directional sectors and continuous logarithm (`QDifference.dirOpenSector`,
   `QDifference.sectorLog`)**: the rotated open sector $S(\theta, \varepsilon) = \{w \ne 0 :
   e^{-i\theta} w \in \Sigma_\varepsilon\}$ and the holomorphic logarithm branch
   $\log_\theta(w) = \log(e^{-i\theta} w) + i\theta$ satisfying $\exp(\log_\theta(w)) = w$.
2. **$q$-Borel transform of order $k$ (`PowerSeries.qBorelTransform`)**:
   $\hat{\mathcal{B}}_{q; k}(\sum a_n x^n) = \sum a_n q^{-k n(n-1)/2} \xi^n$.
3. **$q$-Exponential growth of order $\delta$ (`QDifference.HasQExpGrowthOn`)**:
   holomorphic continuation $G$ on $S(\theta, \varepsilon)$ satisfying
   $\|G(\xi)\| \le C \exp(\frac{1}{2 \delta \ln q} (\ln \|\xi\|)^2 + A |\ln \|\xi\||)$.
4. **Zhang $q$-Laplace integral (`QDifference.qLaplaceTransform`)**:
   $\mathcal{L}_{q; \delta}^\theta(G)(x) = \frac{1}{\sqrt{2\pi \delta \ln q}} \int_{\mathbb{R}}
   G(e^{t + i\theta}) \exp\!\big(-\frac{(t + i\theta - \ln_\theta(x))^2}{2 \delta \ln q} -
   \frac{t + i\theta - \ln_\theta(x)}{2} - \frac{\delta \ln q}{8}\big)\,dt$,
   together with the Gaussian moment formula `qLaplaceTransform_pow` mapping $\xi^n$ to
   $q^{\delta n(n-1)/2} x^n$.
5. **Multi-level `Gq`-summability (`QDifference.IsQGqSummableInDir`,
   `QDifference.IsQGqSummable`)**: inductive multi-level cascade along strictly increasing positive
   integer slopes $\vec k = (k_1 < \dots < k_m)$, returning convergence when $\vec k = \emptyset$
   (`isQGqSummable_empty_iff`).
6. **Witnesses (under standard Lean axioms)**: convergence at level `[]`, unconditional single-level
   $1$-$Gq$-
   summability of every convergent power series (`IsConvergent.isQGqSummable_singleton`), exact
   single-level $1$-$Gq$-summability of the $q$-Euler series
   $\hat E_q(x) = \sum_{n \ge 0} (-1)^n q^{n(n-1)/2} x^n$ (`isQGqSummable_qEulerSeries_one`),
   and divergence failure of $Gq$-summability of level `[1]` for the cubic-exponential series
   $\sum q^{n^3} x^n$ (`not_isQGqSummable_superQuadratic`).

## Main declarations

* `QDifference.realUnit`, `QDifference.coe_realUnit`: unit in `ℂˣ` attached to a real parameter
  `q > 1`.
* `QDifference.dirOpenSector`, `QDifference.sectorLog`, `QDifference.exp_sectorLog`,
  `QDifference.differentiableOn_sectorLog`: rotated sectors and holomorphic logarithm branches.
* `PowerSeries.qBorelTransform`, `PowerSeries.coeff_qBorelTransform`: $q$-Borel transform
  $\hat{\mathcal{B}}_{q; k}$.
* `QDifference.HasQExpGrowthOn`, `QDifference.qLaplaceTransform`,
  `QDifference.qLaplaceTransform_pow`: $q$-exponential growth and Zhang's $q$-Laplace integral.
* `QDifference.CanContinueCascade`, `QDifference.IsQGqSummableInDir`,
  `QDifference.IsQGqSummable`: multi-level `Gq`-summability in a direction and on the circle.
* `QDifference.isQGqSummable_empty_iff`, `QDifference.IsConvergent.isQGqSummable_singleton`,
  `QDifference.isQGqSummable_qEulerSeries_one`, `QDifference.not_isQGqSummable_superQuadratic`:
  pure base cases (under standard Lean axioms) and non-trivial witnesses.

## References

* Changgui Zhang, *On the positive powers of $q$-analogs of Euler series*, arXiv:2107.03536
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex MeasureTheory PowerSeries Set
open scoped PowerSeries Real ENNReal

namespace QDifference

/-- Unit in `ℂˣ` attached to a real parameter `q > 1`. -/
noncomputable def realUnit {q : ℝ} (hq : 1 < q) : ℂˣ :=
  Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne')

theorem realUnit_def {q : ℝ} (hq : 1 < q) :
    realUnit hq = Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne') :=
  rfl

@[simp]
theorem coe_realUnit {q : ℝ} (hq : 1 < q) : ((realUnit hq : ℂˣ) : ℂ) = (q : ℂ) :=
  rfl

/-! ### Directional open sectors and holomorphic logarithm branches -/

section SectorsAndLogs

private lemma abs_arg_eq_arccos {z : ℂ} (hz : z ≠ 0) :
    |z.arg| = Real.arccos (z.re / ‖z‖) := by
  rw [← Complex.cos_arg hz, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]

private lemma continuousAt_abs_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ |w.arg|) z :=
  (Real.continuous_arccos.continuousAt.comp
    (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hz))).congr <| by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (abs_arg_eq_arccos hw).symm

/-- The open complex sector centered along direction angle `θ : ℝ` with half-opening `ε : ℝ`:
$S(\theta, \varepsilon) = \{w \in \mathbb{C} \setminus \{0\} :
|\mathrm{Arg}(e^{-i\theta} w)| < \varepsilon\}$. -/
def dirOpenSector (θ ε : ℝ) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ |(Complex.exp (-(θ : ℂ) * Complex.I) * w).arg| < ε}

theorem dirOpenSector_def (θ ε : ℝ) :
    dirOpenSector θ ε =
      {w : ℂ | w ≠ 0 ∧ |(Complex.exp (-(θ : ℂ) * Complex.I) * w).arg| < ε} :=
  rfl

@[simp, grind =]
theorem mem_dirOpenSector_iff {θ ε : ℝ} {w : ℂ} :
    w ∈ dirOpenSector θ ε ↔
      w ≠ 0 ∧ |(Complex.exp (-(θ : ℂ) * Complex.I) * w).arg| < ε :=
  Iff.rfl

theorem isOpen_dirOpenSector (θ ε : ℝ) : IsOpen (dirOpenSector θ ε) := by
  refine isOpen_iff_mem_nhds.mpr fun w hw ↦ ?_
  have hmul_ne : Complex.exp (-(θ : ℂ) * Complex.I) * w ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) hw.1
  have hcont : ContinuousAt (fun u : ℂ ↦ |(Complex.exp (-(θ : ℂ) * Complex.I) * u).arg|) w :=
    (continuousAt_abs_arg hmul_ne).comp ((continuous_const.mul continuous_id).continuousAt)
  exact Filter.inter_mem (isOpen_ne.mem_nhds hw.1) (hcont.eventually (gt_mem_nhds hw.2))

theorem dirOpenSector_mono {θ ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    dirOpenSector θ ε₁ ⊆ dirOpenSector θ ε₂ :=
  fun _ hw ↦ ⟨hw.1, lt_of_lt_of_le hw.2 h⟩

theorem ne_zero_of_mem_dirOpenSector {θ ε : ℝ} {w : ℂ} (hw : w ∈ dirOpenSector θ ε) : w ≠ 0 :=
  hw.1

theorem exp_add_mul_I_mem_dirOpenSector {θ ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I) ∈ dirOpenSector θ ε := by
  rw [mem_dirOpenSector_iff, ← Complex.exp_add]
  have hrew : -(θ : ℂ) * Complex.I + ((t : ℂ) + (θ : ℂ) * Complex.I) = (t : ℂ) := by ring
  rw [hrew, ← Complex.ofReal_exp, Complex.arg_ofReal_of_nonneg (Real.exp_pos t).le, abs_zero]
  exact ⟨Complex.exp_ne_zero _, hε⟩

/-- Holomorphic logarithm branch $\log_\theta(w) = \log(e^{-i\theta} w) + i\theta$ centered along
direction $\theta$. -/
noncomputable def sectorLog (θ : ℝ) (w : ℂ) : ℂ :=
  Complex.log (Complex.exp (-(θ : ℂ) * Complex.I) * w) + (θ : ℂ) * Complex.I

theorem sectorLog_def (θ : ℝ) (w : ℂ) :
    sectorLog θ w = Complex.log (Complex.exp (-(θ : ℂ) * Complex.I) * w) + (θ : ℂ) * Complex.I :=
  rfl

/-- Exponential inversion $\exp(\log_\theta(w)) = w$ for every nonzero $w \in \mathbb{C}$. -/
@[simp]
theorem exp_sectorLog (θ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (sectorLog θ w) = w := by
  rw [sectorLog_def, Complex.exp_add, Complex.exp_log (mul_ne_zero (Complex.exp_ne_zero _) hw),
    mul_assoc, mul_comm w, ← mul_assoc, ← Complex.exp_add]
  simp

theorem exp_sectorLog_of_mem {θ ε : ℝ} {w : ℂ} (hw : w ∈ dirOpenSector θ ε) :
    Complex.exp (sectorLog θ w) = w :=
  exp_sectorLog θ (ne_zero_of_mem_dirOpenSector hw)

/-- Branch identity on the center ray: $\log_\theta(e^{t + i\theta}) = t + i\theta$. -/
@[simp]
theorem sectorLog_exp_add_mul_I (θ t : ℝ) :
    sectorLog θ (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) = (t : ℂ) + (θ : ℂ) * Complex.I := by
  rw [sectorLog_def, ← Complex.exp_add]
  have hrew : -(θ : ℂ) * Complex.I + ((t : ℂ) + (θ : ℂ) * Complex.I) = (t : ℂ) := by ring
  rw [hrew, Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]

/-- Holomorphy of `sectorLog θ` on `dirOpenSector θ ε` whenever `ε ≤ π`. -/
theorem differentiableOn_sectorLog {θ ε : ℝ} (hε : ε ≤ Real.pi) :
    DifferentiableOn ℂ (sectorLog θ) (dirOpenSector θ ε) := by
  intro w hw
  have hmul_ne : Complex.exp (-(θ : ℂ) * Complex.I) * w ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) hw.1
  have hlt_pi : |(Complex.exp (-(θ : ℂ) * Complex.I) * w).arg| < Real.pi := hw.2.trans_le hε
  have hmem : Complex.exp (-(θ : ℂ) * Complex.I) * w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    have hre_lt : (Complex.exp (-(θ : ℂ) * Complex.I) * w).re < 0 :=
      lt_of_le_of_ne hnot.1 fun hre0 ↦ hmul_ne (Complex.ext hre0 hnot.2)
    have harg_pi : (Complex.exp (-(θ : ℂ) * Complex.I) * w).arg = Real.pi :=
      Complex.arg_eq_pi_iff.mpr ⟨hre_lt, hnot.2⟩
    rw [harg_pi, abs_of_pos Real.pi_pos] at hlt_pi
    exact lt_irrefl _ hlt_pi
  have hlog : DifferentiableAt ℂ
      (fun u : ℂ ↦ Complex.log (Complex.exp (-(θ : ℂ) * Complex.I) * u)) w :=
    (Complex.differentiableAt_log hmem).comp w
      ((differentiableAt_const _).mul differentiableAt_id)
  exact (hlog.add_const _).differentiableWithinAt

/-- Complex differentiability of `sectorLog θ` at every point of `dirOpenSector θ ε` for
`ε ≤ π`. -/
theorem differentiableAt_sectorLog {θ ε : ℝ} (hε : ε ≤ Real.pi) {w : ℂ}
    (hw : w ∈ dirOpenSector θ ε) : DifferentiableAt ℂ (sectorLog θ) w :=
  (differentiableOn_sectorLog hε w hw).differentiableAt
    ((isOpen_dirOpenSector θ ε).mem_nhds hw)

end SectorsAndLogs

end QDifference

/-! ### Formal $q$-Borel transforms -/

namespace PowerSeries

/-- Formal $q$-Borel transform of order $k \in \mathbb{N}$:
$\hat{\mathcal{B}}_{q; k}(\sum_{n \ge 0} a_n x^n) = \sum_{n \ge 0} a_n q^{-k n(n-1)/2} \xi^n$. -/
noncomputable def qBorelTransform {K : Type*} [Field K] (q : K) (k : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n f * q ^ (-(k : ℤ) * (n * (n - 1) / 2))

theorem qBorelTransform_def {K : Type*} [Field K] (q : K) (k : ℕ) (f : K⟦X⟧) :
    qBorelTransform q k f =
      PowerSeries.mk fun n ↦ PowerSeries.coeff n f * q ^ (-(k : ℤ) * (n * (n - 1) / 2)) :=
  rfl

@[simp, grind =]
theorem coeff_qBorelTransform {K : Type*} [Field K] (q : K) (k : ℕ) (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (qBorelTransform q k f) =
      PowerSeries.coeff n f * q ^ (-(k : ℤ) * (n * (n - 1) / 2)) := by
  simp [qBorelTransform_def]

@[simp]
theorem qBorelTransform_zero {K : Type*} [Field K] (q : K) (k : ℕ) :
    qBorelTransform q k (0 : K⟦X⟧) = 0 := by
  ext n; simp

@[simp]
theorem qBorelTransform_add {K : Type*} [Field K] (q : K) (k : ℕ) (f g : K⟦X⟧) :
    qBorelTransform q k (f + g) = qBorelTransform q k f + qBorelTransform q k g := by
  ext n; simp [add_mul]

@[simp]
theorem qBorelTransform_smul {K : Type*} [Field K] (q c : K) (k : ℕ) (f : K⟦X⟧) :
    qBorelTransform q k (c • f) = c • qBorelTransform q k f := by
  ext n; simp [smul_eq_mul, mul_assoc]

@[simp]
theorem qBorelTransform_zero_order {K : Type*} [Field K] (q : K) (f : K⟦X⟧) :
    qBorelTransform q 0 f = f := by
  ext n; simp

@[simp]
theorem qBorelTransform_monomial {K : Type*} [Field K] (q c : K) (k n : ℕ) :
    qBorelTransform q k (PowerSeries.monomial n c) =
      PowerSeries.monomial n (c * q ^ (-(k : ℤ) * (n * (n - 1) / 2))) := by
  ext m
  rw [coeff_qBorelTransform, coeff_monomial, coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · simp

theorem qBorelTransform_compose {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (k₁ k₂ : ℕ)
    (f : K⟦X⟧) :
    qBorelTransform q k₂ (qBorelTransform q k₁ f) = qBorelTransform q (k₁ + k₂) f := by
  ext n
  simp only [coeff_qBorelTransform, mul_assoc]
  rw [← zpow_add₀ hq]
  congr 2
  push_cast
  ring

end PowerSeries

namespace QDifference

/-- Real-order formal $q$-Borel transform for $q > 0$ and $\delta \in \mathbb{R}$:
$\hat{\mathcal{B}}_{q; \delta}(\sum_{n \ge 0} a_n x^n) =
\sum_{n \ge 0} a_n q^{-\delta n(n-1)/2} \xi^n$. -/
noncomputable def qBorelTransformReal (q δ : ℝ) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    PowerSeries.coeff n f * ((q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ)

theorem qBorelTransformReal_def (q δ : ℝ) (f : ℂ⟦X⟧) :
    qBorelTransformReal q δ f =
      PowerSeries.mk fun n ↦
        PowerSeries.coeff n f * ((q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem coeff_qBorelTransformReal (q δ : ℝ) (f : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (qBorelTransformReal q δ f) =
      PowerSeries.coeff n f * ((q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
  simp [qBorelTransformReal_def]

private lemma natCast_mul_pred_div_two (n : ℕ) :
    ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, Int.natCast_ediv]
    have hnum : (((m + 1) * m : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) := by
      push_cast; ring
    rw [hnum]
    rfl

theorem qBorelTransformReal_natCast {q : ℝ} (hq : 0 < q) (k : ℕ) (f : ℂ⟦X⟧) :
    qBorelTransformReal q (k : ℝ) f = PowerSeries.qBorelTransform (q : ℂ) k f := by
  ext n
  rw [coeff_qBorelTransformReal, PowerSeries.coeff_qBorelTransform]
  congr 1
  have hexp_eq :
      (-(k : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1) / 2) =
        ((-(k : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2) : ℤ) : ℝ) := by
    have hz_dvd : (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) := by
      rcases Even.two_dvd (Nat.even_mul_pred_self n) with ⟨t, ht⟩
      refine ⟨(t : ℤ), ?_⟩
      rcases n with _ | m
      · simp at ht; simp [ht]
      · simp only [Nat.add_sub_cancel] at ht
        have ht' : ((m + 1 : ℕ) : ℤ) * ((m : ℕ) : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht
        push_cast
        linarith
    rcases hz_dvd with ⟨t, ht⟩
    have hz_div : (((n : ℤ) * ((n : ℤ) - 1) / 2 : ℤ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have ht_r : (n : ℝ) * ((n : ℝ) - 1) = 2 * (t : ℝ) := by exact_mod_cast ht
      rw [ht, Int.mul_ediv_cancel_left t (by norm_num), ht_r]
      ring
    rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, hz_div]
  rw [Complex.ofReal_cpow hq.le,
    show ((-(k : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℝ) : ℂ) =
      ((-(k : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2) : ℤ) : ℂ) by exact_mod_cast hexp_eq,
    Complex.cpow_intCast]

/-! ### Analytic $q$-exponential growth and Zhang's $q$-Laplace integral -/

section GrowthAndLaplace

/-- A function $G : \mathbb{C} \to \mathbb{C}$ represents the convergent power series
$g \in \mathbb{C}⟦X⟧$ near the origin if $g$ has positive radius of convergence and $G(w) = g(w)$ on
an open ball around $0$. -/
def RepresentsNearZero (g : ℂ⟦X⟧) (G : ℂ → ℂ) : Prop :=
  g.IsConvergent ∧
    ∃ r : ℝ, 0 < r ∧ (ENNReal.ofReal r : ℝ≥0∞) ≤ g.radius ∧ ∀ w : ℂ, ‖w‖ < r → G w = g.evalAt w

theorem representsNearZero_def (g : ℂ⟦X⟧) (G : ℂ → ℂ) :
    RepresentsNearZero g G ↔
      g.IsConvergent ∧
        ∃ r : ℝ, 0 < r ∧ (ENNReal.ofReal r : ℝ≥0∞) ≤ g.radius ∧
          ∀ w : ℂ, ‖w‖ < r → G w = g.evalAt w :=
  Iff.rfl

/-- $q$-exponential growth of order $\delta > 0$ on the directional open sector
$S(\theta, \varepsilon)$: $G$ is holomorphic on $S(\theta, \varepsilon)$, bounded near $0$ on
$S(\theta, \varepsilon) \cap \{\|\xi\| \le 1\}$, and satisfies
$$\|G(\xi)\| \le C \exp\!\left(\frac{(\max(\ln \|\xi\|, 0))^2}{2 \delta \ln q} +
A \max(\ln \|\xi\|, 0)\right)$$
everywhere on $S(\theta, \varepsilon)$. -/
def HasQExpGrowthOn (q δ θ ε : ℝ) (G : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ G (dirOpenSector θ ε) ∧
    ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ ∈ dirOpenSector θ ε,
      ‖G ξ‖ ≤
        C * Real.exp
          ((max (Real.log ‖ξ‖) 0) ^ 2 / (2 * δ * Real.log q) + A * max (Real.log ‖ξ‖) 0)

theorem hasQExpGrowthOn_def (q δ θ ε : ℝ) (G : ℂ → ℂ) :
    HasQExpGrowthOn q δ θ ε G ↔
      DifferentiableOn ℂ G (dirOpenSector θ ε) ∧
        ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ ∈ dirOpenSector θ ε,
          ‖G ξ‖ ≤
            C * Real.exp
              ((max (Real.log ‖ξ‖) 0) ^ 2 / (2 * δ * Real.log q) + A * max (Real.log ‖ξ‖) 0) :=
  Iff.rfl

theorem HasQExpGrowthOn.mono_angle {q δ θ ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {G : ℂ → ℂ}
    (hG : HasQExpGrowthOn q δ θ ε₂ G) : HasQExpGrowthOn q δ θ ε₁ G :=
  ⟨hG.1.mono (dirOpenSector_mono hε),
    let ⟨C, hC, A, hA, hb⟩ := hG.2
    ⟨C, hC, A, hA, fun ξ hξ ↦ hb ξ (dirOpenSector_mono hε hξ)⟩⟩

/-- Zhang's $q$-Laplace integral transform along direction $\theta$ at level $\delta > 0$:
$$\mathcal{L}_{q; \delta}^\theta(G)(x) = \frac{1}{\sqrt{2\pi \delta \ln q}} \int_{\mathbb{R}}
  G(e^{t + i\theta}) \exp\!\left(
    -\frac{(t + i\theta - \ln_\theta(x))^2}{2 \delta \ln q}
    - \frac{t + i\theta - \ln_\theta(x)}{2}
    - \frac{\delta \ln q}{8}
  \right)\,dt$$
whose monomial action sends $\xi^n$ to $q^{\delta n(n-1)/2} x^n$. -/
noncomputable def qLaplaceTransform (q δ θ : ℝ) (G : ℂ → ℂ) (x : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * δ * Real.log q) : ℂ)⁻¹) *
    ∫ t : ℝ, G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
      Complex.exp
        (-((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) ^ 2 / (2 * (δ : ℂ) * (Real.log q : ℂ)) -
          ((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) / 2 -
          ((δ : ℂ) * (Real.log q : ℂ) / 8))

theorem qLaplaceTransform_def (q δ θ : ℝ) (G : ℂ → ℂ) (x : ℂ) :
    qLaplaceTransform q δ θ G x =
      ((Real.sqrt (2 * Real.pi * δ * Real.log q) : ℂ)⁻¹) *
        ∫ t : ℝ, G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
          Complex.exp
            (-((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) ^ 2 /
                (2 * (δ : ℂ) * (Real.log q : ℂ)) -
              ((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) / 2 -
              ((δ : ℂ) * (Real.log q : ℂ) / 8)) :=
  rfl

/-- **Exact monomial evaluation of Zhang's $q$-Laplace transform**:
for $q > 1$, $\delta > 0$, $\theta \in \mathbb{R}$, and $x \in \mathbb{C} \setminus \{0\}$,
$$\mathcal{L}_{q; \delta}^\theta(\xi \mapsto \xi^n)(x) = q^{\delta n(n-1)/2} x^n.$$ -/
theorem qLaplaceTransform_pow {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (θ : ℝ) (n : ℕ)
    {x : ℂ} (hx : x ≠ 0) :
    qLaplaceTransform q δ θ (fun ξ : ℂ ↦ ξ ^ n) x =
      ((q : ℂ) ^ (δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℂ)) * x ^ n := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hsqrt_ne : (Real.sqrt (2 * Real.pi * δ * Real.log q) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  set a : ℝ := δ * Real.log q
  have ha : 0 < a := mul_pos hδ hlq
  set ℓ : ℂ := sectorLog θ x - (θ : ℂ) * Complex.I
  let b : ℂ := -(2 * (a : ℂ))⁻¹
  let c : ℂ := (n : ℂ) + ℓ / (a : ℂ) - 1 / 2
  let d : ℂ := (n : ℂ) * ((θ : ℂ) * Complex.I) - ℓ ^ 2 / (2 * (a : ℂ)) + ℓ / 2 - (a : ℂ) / 8
  have hba : b.re < 0 := by
    change (-(2 * (a : ℂ))⁻¹).re < 0
    rw [Complex.neg_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
      Complex.ofReal_re]
    have hinv : 0 < (2 * a)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hmul_a : (δ : ℂ) * (Real.log q : ℂ) = (a : ℂ) := by
    dsimp only [a]; push_cast; rfl
  have hexp (t : ℝ) :
      (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) ^ n *
          Complex.exp
            (-((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) ^ 2 /
                (2 * (δ : ℂ) * (Real.log q : ℂ)) -
              ((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) / 2 -
              ((δ : ℂ) * (Real.log q : ℂ) / 8)) =
        Complex.exp (b * (t : ℂ) ^ 2 + c * (t : ℂ) + d) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    dsimp only [b, c, d, ℓ]
    rw [mul_assoc (2 : ℂ) (δ : ℂ) (Real.log q : ℂ), hmul_a]
    field_simp [ha_c]
    ring
  rw [qLaplaceTransform_def]
  simp_rw [hexp]
  rw [integral_cexp_quadratic hba c d]
  have hsqrt : (Real.pi / -b) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi * δ * Real.log q) : ℂ) := by
    have hnb : (Real.pi / -b : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) := by
      dsimp only [b]
      rw [neg_neg, div_inv_eq_mul]
      push_cast
      ring
    rw [hnb, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 2
    dsimp only [a]
    ring
  rw [hsqrt, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  have hqpow : ((q : ℂ) ^ (δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℂ)) * x ^ n =
      Complex.exp (d - c ^ 2 / (4 * b)) := by
    have hxp : x ^ n = Complex.exp ((n : ℂ) * sectorLog θ x) := by
      rw [Complex.exp_natCast_mul, exp_sectorLog θ hx]
    have hqp : (q : ℂ) ^ (δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℂ) =
        Complex.exp ((Real.log q : ℂ) * (δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq_pos.ne'), Complex.ofReal_log hq_pos.le]
    rw [hqp, hxp, ← Complex.exp_add]
    congr 1
    dsimp only [b, c, d, ℓ]
    have hmul_a' : (Real.log q : ℂ) * (δ : ℂ) = (a : ℂ) := by
      rw [mul_comm, hmul_a]
    have h1 : (Real.log q : ℂ) * ((δ : ℂ) * (((n : ℝ) : ℂ) * (((n : ℝ) : ℂ) - 1) / 2)) =
        (a : ℂ) * ((n : ℂ) * ((n : ℂ) - 1) / 2) := by
      rw [← mul_assoc, hmul_a']
      simp
    rw [h1]
    field_simp [ha_c]
    ring
  exact hqpow.symm

/-- Monomial round-trip between real-order $q$-Borel and Zhang's $q$-Laplace transforms:
for $q > 1$, $\delta > 0$, $c \in \mathbb{C}$, $x \ne 0$,
$\mathcal{L}_{q; \delta}^\theta(\hat{\mathcal{B}}_{q; \delta}(c X^n))(x) = c x^n$. -/
theorem qLaplaceTransform_qBorelTransformReal_monomial {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (θ : ℝ) (c : ℂ) (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    qLaplaceTransform q δ θ
        (fun ξ : ℂ ↦ (qBorelTransformReal q δ (PowerSeries.monomial n c)).evalAt ξ) x =
      c * x ^ n := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hfun : (fun ξ : ℂ ↦ (qBorelTransformReal q δ (PowerSeries.monomial n c)).evalAt ξ) =
      fun ξ : ℂ ↦ (c * ((q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ)) * ξ ^ n := by
    ext ξ
    rw [PowerSeries.evalAt_def, tsum_eq_single n]
    · simp [coeff_qBorelTransformReal, smul_eq_mul]
    · intro m hm
      rw [coeff_qBorelTransformReal, PowerSeries.coeff_monomial, ite_eq_right hm, zero_mul,
        zero_smul]
  rw [hfun]
  let kconst : ℂ := c * ((q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ)
  have hlin : qLaplaceTransform q δ θ (fun ξ : ℂ ↦ kconst * ξ ^ n) x =
      kconst * qLaplaceTransform q δ θ (fun ξ : ℂ ↦ ξ ^ n) x := by
    rw [qLaplaceTransform_def, qLaplaceTransform_def]
    have heq : (fun t : ℝ ↦ kconst * (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) ^ n *
          Complex.exp
            (-((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) ^ 2 /
                (2 * (δ : ℂ) * (Real.log q : ℂ)) -
              ((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) / 2 -
              ((δ : ℂ) * (Real.log q : ℂ) / 8))) =
        fun t : ℝ ↦ kconst * ((Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) ^ n *
          Complex.exp
            (-((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) ^ 2 /
                (2 * (δ : ℂ) * (Real.log q : ℂ)) -
              ((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) / 2 -
              ((δ : ℂ) * (Real.log q : ℂ) / 8))) := by
      ext t; ring
    rw [heq, MeasureTheory.integral_const_mul, mul_left_comm]
  rw [hlin, qLaplaceTransform_pow hq hδ θ n hx]
  have hcancel : ((q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
      ((q : ℂ) ^ (δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℂ)) = 1 := by
    rw [Complex.ofReal_cpow hq_pos.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq_pos.ne')]
    push_cast
    simp
  dsimp only [kconst]
  calc c * ((q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
        ((q : ℂ) ^ (δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℂ) * x ^ n)
      = c * (((q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
          (q : ℂ) ^ (δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) : ℂ)) * x ^ n := by ring
    _ = c * x ^ n := by rw [hcancel, mul_one]

end GrowthAndLaplace

/-! ### Multi-level `Gq`-summability cascade -/

section GqSummability

/-- Sectorial $q$-Laplace analytic continuation cascade along a strictly increasing list of
positive integer slopes `ks = [k₁, ..., kₘ]` (corresponding to $q$-Gevrey orders
$k_1^{-1} > k_2^{-1} > \dots > k_m^{-1}$), following Marotte–Zhang (2000, §3.3.5). -/
def CanContinueCascade (q : ℝ) (θ : ℝ) : List ℕ+ → ℝ → (ℂ → ℂ) → Prop
  | [], _, _ => True
  | [k], ε, G => 0 < ε ∧ ε ≤ Real.pi ∧ HasQExpGrowthOn q (k : ℝ)⁻¹ θ ε G
  | k :: k' :: rest, ε, G =>
    0 < ε ∧ ε ≤ Real.pi ∧
      HasQExpGrowthOn q ((k : ℝ)⁻¹ - (k' : ℝ)⁻¹) θ ε G ∧
      ∃ (ε' r : ℝ) (G' : ℂ → ℂ), 0 < ε' ∧ ε' ≤ Real.pi ∧ 0 < r ∧
        (∀ x ∈ dirOpenSector θ ε', ‖x‖ < r →
          G' x = qLaplaceTransform q ((k : ℝ)⁻¹ - (k' : ℝ)⁻¹) θ G x) ∧
        CanContinueCascade q θ (k' :: rest) ε' G'

/-- Directional $Gq$-summability of order $\vec k = (k_1 < \dots < k_m)$ along direction
$\theta \in \mathbb{R}$ for $q > 1$. -/
def IsQGqSummableInDir (q : ℝ) (ks : List ℕ+) (θ : ℝ) (f : ℂ⟦X⟧) : Prop :=
  1 < q ∧ ks.Pairwise (· < ·) ∧
    match ks with
    | [] => f.IsConvergent
    | k :: rest =>
      ∃ (ε : ℝ) (G : ℂ → ℂ),
        RepresentsNearZero (qBorelTransformReal q (k : ℝ)⁻¹ f) G ∧
        CanContinueCascade q θ (k :: rest) ε G

/-- A formal power series $\hat f \in \mathbb{C}⟦X⟧$ is $Gq$-summable of multi-level order
$\vec k = (k_1 < \dots < k_m)$ (with respect to $q > 1$) if it is $Gq$-summable along all
directions $\theta \in \mathbb{R}$ outside a finite set of singular directions modulo $2\pi$. -/
def IsQGqSummable (q : ℝ) (ks : List ℕ+) (f : ℂ⟦X⟧) : Prop :=
  1 < q ∧ ks.Pairwise (· < ·) ∧
    ∃ singular : Finset ℝ, ∀ θ : ℝ,
      (∀ θ₀ ∈ singular, ¬ ∃ m : ℤ, θ = θ₀ + m * (2 * Real.pi)) →
        IsQGqSummableInDir q ks θ f

theorem isQGqSummableInDir_def (q : ℝ) (ks : List ℕ+) (θ : ℝ) (f : ℂ⟦X⟧) :
    IsQGqSummableInDir q ks θ f ↔
      1 < q ∧ ks.Pairwise (· < ·) ∧
        match ks with
        | [] => f.IsConvergent
        | k :: rest =>
          ∃ (ε : ℝ) (G : ℂ → ℂ),
            RepresentsNearZero (qBorelTransformReal q (k : ℝ)⁻¹ f) G ∧
            CanContinueCascade q θ (k :: rest) ε G :=
  Iff.rfl

theorem isQGqSummable_def (q : ℝ) (ks : List ℕ+) (f : ℂ⟦X⟧) :
    IsQGqSummable q ks f ↔
      1 < q ∧ ks.Pairwise (· < ·) ∧
        ∃ singular : Finset ℝ, ∀ θ : ℝ,
          (∀ θ₀ ∈ singular, ¬ ∃ m : ℤ, θ = θ₀ + m * (2 * Real.pi)) →
            IsQGqSummableInDir q ks θ f :=
  Iff.rfl

/-- Equivalent single-level characterization of `IsQGqSummableInDir q [k] θ f`. -/
theorem isQGqSummableInDir_singleton_iff {q : ℝ} {k : ℕ+} {θ : ℝ} {f : ℂ⟦X⟧} :
    IsQGqSummableInDir q [k] θ f ↔
      1 < q ∧ ∃ (ε : ℝ) (G : ℂ → ℂ), 0 < ε ∧ ε ≤ Real.pi ∧
        RepresentsNearZero (qBorelTransformReal q (k : ℝ)⁻¹ f) G ∧
        HasQExpGrowthOn q (k : ℝ)⁻¹ θ ε G := by
  rw [isQGqSummableInDir_def]
  simp only [CanContinueCascade, List.pairwise_singleton, true_and]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨ε, G, hrep, hε0, hεpi, hg⟩
    exact ⟨ε, G, hε0, hεpi, hrep, hg⟩
  · rintro ⟨ε, G, hε0, hεpi, hrep, hg⟩
    exact ⟨ε, G, hrep, hε0, hεpi, hg⟩

/-- For $\vec k = \emptyset$, $Gq$-summability reduces to power-series convergence (assuming
$q > 1$). -/
theorem isQGqSummable_empty_iff {q : ℝ} (hq : 1 < q) (f : ℂ⟦X⟧) :
    IsQGqSummable q [] f ↔ f.IsConvergent := by
  rw [isQGqSummable_def]
  refine ⟨?_, fun hf ↦ ⟨hq, List.Pairwise.nil, ∅, fun _ _ ↦ ⟨hq, List.Pairwise.nil, hf⟩⟩⟩
  rintro ⟨_, _, S, hS⟩
  classical
  have havoid : ∃ θ : ℝ, ∀ θ₀ ∈ S, ¬ ∃ m : ℤ, θ = θ₀ + m * (2 * Real.pi) := by
    let T : Set ℝ := ⋃ θ₀ ∈ (S : Set ℝ), Set.range (fun m : ℤ ↦ θ₀ + m * (2 * Real.pi))
    have hT : Countable T :=
      (S.finite_toSet.countable).biUnion fun _ _ ↦ Set.countable_range _
    have hne : (Set.univ \ T).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have huniv : (Set.univ : Set ℝ) ⊆ T := fun x hx ↦ by
        by_contra hnx
        have hxmem : x ∈ Set.univ \ T := ⟨hx, hnx⟩
        rw [hempty] at hxmem
        exact hxmem
      have hcount : Countable (Set.univ : Set ℝ) := Set.Countable.mono huniv hT
      exact Uncountable.not_countable (Set.countable_univ_iff.mp hcount)
    obtain ⟨θ, _, hθ⟩ := hne
    refine ⟨θ, fun θ₀ hθ₀ ⟨m, hm⟩ ↦ hθ ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨θ₀, hθ₀, m, hm.symm⟩
  obtain ⟨θ, hθ⟩ := havoid
  exact (hS θ hθ).2.2

end GqSummability

/-! ### Base cases (under standard Lean axioms) and positive/negative witnesses -/

section Witnesses

private lemma real_mul_q_inv_tri_bound {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (M : ℝ)
    (hM : 0 ≤ M) (n : ℕ) :
    M ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) ≤
      Real.exp
        ((max (Real.log M) 0) ^ 2 / (2 * δ * Real.log q) +
          (1 / 2 : ℝ) * max (Real.log M) 0 + δ * Real.log q / 8) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hlq : 0 < Real.log q := Real.log_pos hq
  set α : ℝ := δ * Real.log q
  have hα : 0 < α := mul_pos hδ hlq
  let L : ℝ := Real.log (max M 1)
  have hL_eq : L = max (Real.log M) 0 := by
    dsimp only [L]
    rcases le_or_gt M 1 with hle | hgt
    · rw [max_eq_right hle, Real.log_one]
      have hlog : Real.log M ≤ 0 := by
        rcases eq_or_lt_of_le hM with rfl | hMpos
        · simp
        · exact Real.log_nonpos hMpos.le hle
      exact (max_eq_right hlog).symm
    · rw [max_eq_left hgt.le, max_eq_left (Real.log_pos hgt).le]
  have hM_le : M ^ n ≤ (max M 1) ^ n := pow_le_pow_left₀ hM (le_max_left M 1) n
  have hpow_exp : (max M 1) ^ n = Real.exp (n * L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1))]
    congr 1; ring
  have hq_exp : q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
      Real.exp (-α * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
    rw [Real.rpow_def_of_pos hq_pos]
    congr 1; dsimp only [α]; ring
  have hprod : M ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) ≤
      Real.exp (n * L - α * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
    refine (mul_le_mul_of_nonneg_right hM_le (by positivity)).trans ?_
    rw [hpow_exp, hq_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hquad : n * L - α * ((n : ℝ) * ((n : ℝ) - 1) / 2) =
      -(α / 2) * ((n : ℝ) - (L / α + 1 / 2)) ^ 2 +
        (L ^ 2 / (2 * α) + L / 2 + α / 8) := by
    field_simp [hα.ne']
    ring
  have hsq : -(α / 2) * ((n : ℝ) - (L / α + 1 / 2)) ^ 2 ≤ 0 := by
    have hsq0 : 0 ≤ ((n : ℝ) - (L / α + 1 / 2)) ^ 2 := sq_nonneg _
    nlinarith
  have hden : 2 * δ * Real.log q = 2 * α := by dsimp only [α]; ring
  rw [← hL_eq, hden]
  have hlin_true : L / 2 = (1 / 2 : ℝ) * L := by ring
  linarith [hquad, hsq, hlin_true]

private lemma tsum_le_sum_bound {C A q δ : ℝ} {g : ℂ⟦X⟧} (hq : 1 < q) (hδ : 0 < δ)
    (hA0 : 0 ≤ A)
    (hg_coeff : ∀ n, ‖PowerSeries.coeff n g‖ ≤
      C * A ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)))
    (ξ : ℂ) (hg_entire : g.IsEntire) :
    ∑' n : ℕ, ‖PowerSeries.coeff n g‖ * ‖ξ‖ ^ n ≤
      (2 * C + 1) * Real.exp
        ((max (Real.log (2 * A * ‖ξ‖)) 0) ^ 2 / (2 * δ * Real.log q) +
          (1 / 2 : ℝ) * max (Real.log (2 * A * ‖ξ‖)) 0 + δ * Real.log q / 8) := by
  let U : ℝ := Real.exp
    ((max (Real.log (2 * A * ‖ξ‖)) 0) ^ 2 / (2 * δ * Real.log q) +
      (1 / 2 : ℝ) * max (Real.log (2 * A * ‖ξ‖)) 0 + δ * Real.log q / 8)
  have hC0 : 0 ≤ C := by
    have h0 := (norm_nonneg (PowerSeries.coeff 0 g)).trans (hg_coeff 0)
    simpa using h0
  have hterm (n : ℕ) : ‖PowerSeries.coeff n g‖ * ‖ξ‖ ^ n ≤ (C * U) * (1 / 2 : ℝ) ^ n := by
    calc ‖PowerSeries.coeff n g‖ * ‖ξ‖ ^ n
        ≤ (C * A ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2))) * ‖ξ‖ ^ n :=
          mul_le_mul_of_nonneg_right (hg_coeff n) (by positivity)
      _ = (C * ((2 * A * ‖ξ‖) ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)))) *
            (1 / 2 : ℝ) ^ n := by
          rw [mul_pow, mul_pow, one_div, inv_pow]
          have h2 : (2 : ℝ) ^ n * (2 ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n (by norm_num))
          calc C * A ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) * ‖ξ‖ ^ n
              = C * (A ^ n * ‖ξ‖ ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2))) * 1 := by
                ring
            _ = C * (A ^ n * ‖ξ‖ ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2))) *
                  ((2 : ℝ) ^ n * (2 ^ n)⁻¹) := by
                rw [h2]
            _ = C * (2 ^ n * A ^ n * ‖ξ‖ ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2))) *
                  (2 ^ n)⁻¹ := by
                ring
      _ ≤ (C * U) * (1 / 2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (by positivity)
          exact real_mul_q_inv_tri_bound hq hδ (2 * A * ‖ξ‖) (by positivity) n
  have hs1 : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n g‖ * ‖ξ‖ ^ n :=
    hg_entire.summable_norm_coeff_mul_pow ‖ξ‖
  have hs2 : Summable fun n : ℕ ↦ (C * U) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_two).mul_left (C * U)
  have hts := hs1.tsum_le_tsum hterm hs2
  rw [tsum_mul_left, tsum_geometric_two] at hts
  have hU : 0 ≤ U := (Real.exp_pos _).le
  nlinarith

private lemma isBounded_qBorel_sum_of_convergent {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    {f : ℂ⟦X⟧} (hf : f.IsConvergent) :
    ∃ (G : ℂ → ℂ),
      (∀ w : ℂ, G w = (qBorelTransformReal q δ f).evalAt w) ∧
      (qBorelTransformReal q δ f).IsEntire ∧
      Differentiable ℂ G ∧
      ∀ θ : ℝ, HasQExpGrowthOn q δ θ (Real.pi / 2) G := by
  obtain ⟨C, A, hC0, hA, hbd⟩ := hf.exists_bound
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hlq : 0 < Real.log q := Real.log_pos hq
  let g : ℂ⟦X⟧ := qBorelTransformReal q δ f
  have hg_coeff (n : ℕ) : ‖PowerSeries.coeff n g‖ ≤
      C * A ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
    change ‖PowerSeries.coeff n (qBorelTransformReal q δ f)‖ ≤ _
    rw [coeff_qBorelTransformReal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
    exact mul_le_mul_of_nonneg_right (hbd n) (Real.rpow_nonneg hq_pos.le _)
  have hg_entire : g.IsEntire := by
    rw [PowerSeries.isEntire_iff_forall_pos]
    intro r hr
    rw [PowerSeries.isRestricted_iff']
    have hcoeff_bd (n : ℕ) : ‖PowerSeries.coeff n g‖ * r ^ n ≤
        (C * ((2 * A * r) ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)))) * (1 / 2 : ℝ) ^ n := by
      calc ‖PowerSeries.coeff n g‖ * r ^ n
          ≤ (C * A ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2))) * r ^ n :=
            mul_le_mul_of_nonneg_right (hg_coeff n) (by positivity)
        _ = (C * ((2 * A * r) ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)))) *
              (1 / 2 : ℝ) ^ n := by
            rw [mul_pow, mul_pow, one_div, inv_pow]
            have h2 : (2 : ℝ) ^ n * (2 ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n (by norm_num))
            calc (C * A ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2))) * r ^ n
                = C * (A ^ n * r ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2))) * 1 := by
                  ring
              _ = C * (A ^ n * r ^ n * q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2))) *
                    ((2 : ℝ) ^ n * (2 ^ n)⁻¹) := by
                  rw [h2]
              _ = (C * (2 ^ n * A ^ n * r ^ n *
                    q ^ (-δ * ((n : ℝ) * ((n : ℝ) - 1) / 2)))) * (2 ^ n)⁻¹ := by
                  ring
    let B : ℝ := C * Real.exp
      ((max (Real.log (2 * A * r)) 0) ^ 2 / (2 * δ * Real.log q) +
        (1 / 2 : ℝ) * max (Real.log (2 * A * r)) 0 + δ * Real.log q / 8)
    have hle_B (n : ℕ) : ‖PowerSeries.coeff n g‖ * r ^ n ≤ B * (1 / 2 : ℝ) ^ n := by
      refine (hcoeff_bd n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left
        (real_mul_q_inv_tri_bound hq hδ (2 * A * r) (by positivity) n) hC0
    have htend : Filter.Tendsto (fun n : ℕ ↦ B * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
    exact squeeze_zero (fun n ↦ by positivity) hle_B htend
  let F : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n g
  have hFrad : F.radius = ⊤ := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ g, PowerSeries.radius_eq_top_iff]
    exact hg_entire
  let G : ℂ → ℂ := fun w ↦ g.evalAt w
  have hG_eq : G = F.sum := by
    ext w
    change g.evalAt w = (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n g).sum w
    rw [PowerSeries.evalAt_eq_ofScalarsSum (E := ℂ) g w]
    rfl
  have hG_ana : AnalyticOnNhd ℂ G Set.univ := by
    rw [hG_eq]
    intro w _
    have hball : w ∈ Metric.eball (0 : ℂ) F.radius := by
      rw [hFrad, Metric.mem_eball]
      exact edist_lt_top w 0
    exact F.analyticOnNhd w hball
  have hG_diff : Differentiable ℂ G :=
    differentiableOn_univ.mp hG_ana.differentiableOn
  have hgrowth (θ : ℝ) : HasQExpGrowthOn q δ θ (Real.pi / 2) G := by
    let B₁ : ℝ := max (Real.log (2 * A)) 0
    have hL_le (ξ : ℂ) (hξ0 : ξ ≠ 0) :
        0 ≤ max (Real.log (2 * A * ‖ξ‖)) 0 ∧
          max (Real.log (2 * A * ‖ξ‖)) 0 ≤ B₁ + max (Real.log ‖ξ‖) 0 := by
      refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
      have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      calc Real.log (2 * A * ‖ξ‖) = Real.log (2 * A) + Real.log ‖ξ‖ :=
            Real.log_mul (by positivity) hnorm.ne'
        _ ≤ B₁ + max (Real.log ‖ξ‖) 0 :=
            add_le_add (le_max_left _ _) (le_max_left _ _)
    let E₀ : ℝ :=
      Real.exp (B₁ ^ 2 / (2 * δ * Real.log q) + (1 / 2 : ℝ) * B₁ + δ * Real.log q / 8)
    let C' : ℝ := (2 * C + 1) * E₀
    have hC' : 0 < C' := by positivity
    let A' : ℝ := B₁ / (δ * Real.log q) + 1 / 2
    have hA' : 0 ≤ A' := by positivity
    refine ⟨hG_diff.differentiableOn, C', hC', A', hA', fun ξ hξ ↦ ?_⟩
    have hξ0 : ξ ≠ 0 := ne_zero_of_mem_dirOpenSector hξ
    obtain ⟨hL0, hL_ub⟩ := hL_le ξ hξ0
    have hnorm := (hg_entire.norm_evalAt_le (A := ℂ) ξ).trans
      (tsum_le_sum_bound hq hδ hA.le hg_coeff ξ hg_entire)
    have hexp_le :
        (max (Real.log (2 * A * ‖ξ‖)) 0) ^ 2 / (2 * δ * Real.log q) +
          (1 / 2 : ℝ) * max (Real.log (2 * A * ‖ξ‖)) 0 + δ * Real.log q / 8 ≤
          (B₁ ^ 2 / (2 * δ * Real.log q) + (1 / 2 : ℝ) * B₁ + δ * Real.log q / 8) +
          ((max (Real.log ‖ξ‖) 0) ^ 2 / (2 * δ * Real.log q) + A' * max (Real.log ‖ξ‖) 0) := by
      have hLsq : (max (Real.log (2 * A * ‖ξ‖)) 0) ^ 2 ≤
          B₁ ^ 2 + 2 * B₁ * max (Real.log ‖ξ‖) 0 + (max (Real.log ‖ξ‖) 0) ^ 2 := by
        calc (max (Real.log (2 * A * ‖ξ‖)) 0) ^ 2
            ≤ (B₁ + max (Real.log ‖ξ‖) 0) ^ 2 := pow_le_pow_left₀ hL0 hL_ub 2
          _ = B₁ ^ 2 + 2 * B₁ * max (Real.log ‖ξ‖) 0 + (max (Real.log ‖ξ‖) 0) ^ 2 := by ring
      have hden : 0 < 2 * δ * Real.log q := by positivity
      have hdiv : (max (Real.log (2 * A * ‖ξ‖)) 0) ^ 2 / (2 * δ * Real.log q) ≤
          (B₁ ^ 2 + 2 * B₁ * max (Real.log ‖ξ‖) 0 + (max (Real.log ‖ξ‖) 0) ^ 2) /
            (2 * δ * Real.log q) :=
        div_le_div_of_nonneg_right hLsq hden.le
      have h2B : 2 * B₁ * max (Real.log ‖ξ‖) 0 / (2 * δ * Real.log q) =
          B₁ / (δ * Real.log q) * max (Real.log ‖ξ‖) 0 := by
        field_simp [hδ.ne', hlq.ne']
      have hsplit : (B₁ ^ 2 + 2 * B₁ * max (Real.log ‖ξ‖) 0 + (max (Real.log ‖ξ‖) 0) ^ 2) /
            (2 * δ * Real.log q) =
          B₁ ^ 2 / (2 * δ * Real.log q) +
            B₁ / (δ * Real.log q) * max (Real.log ‖ξ‖) 0 +
            (max (Real.log ‖ξ‖) 0) ^ 2 / (2 * δ * Real.log q) := by
        rw [← h2B]; ring
      have hA'eq : A' * max (Real.log ‖ξ‖) 0 =
          B₁ / (δ * Real.log q) * max (Real.log ‖ξ‖) 0 +
            (1 / 2 : ℝ) * max (Real.log ‖ξ‖) 0 := by
        dsimp only [A']; ring
      linarith [hdiv, hsplit, hL_ub, hA'eq]
    have hfin :=
      hnorm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
    simpa only [Real.exp_add, C', E₀, mul_assoc] using hfin
  refine ⟨G, fun _ ↦ rfl, hg_entire, hG_diff, hgrowth⟩

/-- Base case (under standard Lean axioms): every convergent power series is $Gq$-summable at
any single positive integer level `[k]` for every $q > 1$. -/
theorem IsConvergent.isQGqSummable_singleton {q : ℝ} (hq : 1 < q) (k : ℕ+)
    {f : ℂ⟦X⟧} (hf : f.IsConvergent) :
    IsQGqSummable q [k] f := by
  have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr k.pos)
  obtain ⟨G, hG_eq, hg_ent, _, hgrowth⟩ := isBounded_qBorel_sum_of_convergent hq hkpos hf
  refine ⟨hq, List.pairwise_singleton _ _, ∅, fun θ _ ↦ ?_⟩
  rw [isQGqSummableInDir_singleton_iff]
  refine ⟨hq, Real.pi / 2, G, Real.pi_div_two_pos, by linarith [Real.pi_pos], ?_, hgrowth θ⟩
  refine ⟨hg_ent.isConvergent, 1, zero_lt_one, ?_, fun w _ ↦ hG_eq w⟩
  rw [PowerSeries.radius_eq_top_iff.mpr hg_ent]
  exact le_top

/-- The formal $q$-Euler series $\hat E_q(x) = \sum_{n \ge 0} (-1)^n q^{n(n-1)/2} x^n$ in
$\mathbb{C}⟦X⟧$. -/
noncomputable def qEulerSeries (q : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2)

@[simp]
theorem coeff_qEulerSeries (q : ℂ) (n : ℕ) :
    PowerSeries.coeff n (qEulerSeries q) = (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) := by
  simp [qEulerSeries]

/-- Positive witness (under standard Lean axioms): for $q > 1$, the $q$-Euler series $\hat E_q(x)$
is $Gq$-summable of single-level order `[1]`, with $1$-Borel transform $(1 + \xi)^{-1}$ having
singular direction $\pi$ modulo $2\pi$. -/
theorem isQGqSummable_qEulerSeries_one {q : ℝ} (hq : 1 < q) :
    IsQGqSummable q [1] (qEulerSeries (q : ℂ)) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hborel : qBorelTransformReal q ((1 : ℕ+) : ℝ)⁻¹ (qEulerSeries (q : ℂ)) =
      PowerSeries.mk fun n : ℕ ↦ (-1 : ℂ) ^ n := by
    have h1 : (((1 : ℕ+) : ℝ)⁻¹ : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    rw [h1, qBorelTransformReal_natCast hq_pos]
    ext n
    rw [PowerSeries.coeff_qBorelTransform, coeff_qEulerSeries, PowerSeries.coeff_mk, mul_assoc]
    have hpow : (q : ℂ) ^ (n * (n - 1) / 2) *
        (q : ℂ) ^ (-((1 : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2)) = 1 := by
      rw [← natCast_mul_pred_div_two n, ← zpow_natCast, ← zpow_add₀ hq_ne]
      simp
    rw [hpow, mul_one]
  let g : ℂ⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ (-1 : ℂ) ^ n
  have hgrad : g.radius = 1 := by
    simpa [g] using PowerSeries.radius_mk_pow (-1 : ℂ)
  have hgconv : g.IsConvergent := by
    rw [PowerSeries.isConvergent_iff, hgrad]
    exact zero_lt_one
  let G : ℂ → ℂ := fun ξ ↦ (1 + ξ)⁻¹
  have hrep : RepresentsNearZero g G := by
    refine ⟨hgconv, 1, zero_lt_one, by rw [hgrad, ENNReal.ofReal_one], fun w hw ↦ ?_⟩
    have hsum : HasSum (fun n : ℕ ↦ (-w) ^ n) (1 - (-w))⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by simpa using hw)
    have hval : g.evalAt w = (1 + w)⁻¹ := by
      rw [PowerSeries.evalAt_def]
      refine HasSum.tsum_eq ?_
      have hsum' : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * w ^ n) (1 + w)⁻¹ := by
        simpa only [neg_mul, one_mul, ← mul_pow, sub_neg_eq_add] using
          (by simpa [sub_neg_eq_add] using hsum : HasSum (fun n : ℕ ↦ (-w) ^ n) (1 + w)⁻¹)
      exact hsum'.congr_fun fun n ↦ by simp [g, smul_eq_mul]
    exact hval.symm
  refine ⟨hq, List.pairwise_singleton _ _, {Real.pi}, fun θ hθ ↦ ?_⟩
  rw [isQGqSummableInDir_singleton_iff, hborel]
  have hθ_avoid : ¬ ∃ m : ℤ, θ = Real.pi + m * (2 * Real.pi) :=
    hθ Real.pi (Finset.mem_singleton_self Real.pi)
  have hsin_or : Complex.exp (-(θ : ℂ) * Complex.I) ≠ -1 := by
    intro heq
    have heq' : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      simpa using heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq'
    apply hθ_avoid
    refine ⟨-(k + 1 : ℤ), ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_im] at him
    have hpi : -θ = Real.pi + (k : ℝ) * (2 * Real.pi) := by simpa using him
    push_cast
    linarith
  let u : ℂ := -Complex.exp (-(θ : ℂ) * Complex.I)
  have hu_ne1 : u ≠ 1 := by
    intro h
    apply hsin_or
    have : Complex.exp (-(θ : ℂ) * Complex.I) = -u := by simp [u]
    rw [this, h]
  have hnorm_u : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_neg, show -(θ : ℂ) * Complex.I = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have harg_pos : 0 < |u.arg| := by
    rw [abs_pos]
    intro harg0
    have hpair := Complex.arg_eq_zero_iff.mp harg0
    have him : u.im = 0 := hpair.2
    have hre_nonneg : 0 ≤ u.re := hpair.1
    have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h := Complex.sq_norm u
      rw [hnorm_u, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
      exact h.symm
    rw [him, sq, zero_pow (by norm_num), add_zero] at hsq
    have hre1 : u.re = 1 := by nlinarith
    exact hu_ne1 (Complex.ext hre1 him)
  let ε : ℝ := min (|u.arg| / 2) (Real.pi / 2)
  have hε0 : 0 < ε := lt_min (half_pos harg_pos) Real.pi_div_two_pos
  have hε_le : ε ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0
    ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  have hdist_min : ∀ ξ ∈ dirOpenSector θ ε, Real.sin ε ≤ ‖1 + ξ‖ := by
    intro ξ hξ
    have h1 : Complex.exp (-(θ : ℂ) * Complex.I) * (1 + ξ) =
        Complex.exp (-(θ : ℂ) * Complex.I) * ξ - u := by
      dsimp only [u]; ring
    have hnorm1 : ‖1 + ξ‖ = ‖Complex.exp (-(θ : ℂ) * Complex.I) * ξ - u‖ := by
      rw [← h1, norm_mul, show -(θ : ℂ) * Complex.I = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnorm1]
    set z : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * ξ
    have hz_pair : z ≠ 0 ∧ |z.arg| < ε :=
      ⟨mul_ne_zero (Complex.exp_ne_zero _) hξ.1, hξ.2⟩
    have hdiff : ε ≤ |z.arg - u.arg| := by
      have hzarg : |z.arg| < ε := hz_pair.2
      have h1 : ε ≤ |u.arg| - |z.arg| := by
        linarith [min_le_left (|u.arg| / 2) (Real.pi / 2)]
      exact h1.trans ((abs_sub_abs_le_abs_sub u.arg z.arg).trans_eq (abs_sub_comm _ _))
    have hcos_le : Real.cos (z.arg - u.arg) ≤ Real.cos ε := by
      have hmax : |z.arg - u.arg| ≤ 2 * Real.pi - ε := by
        have hzu : |z.arg - u.arg| ≤ |z.arg| + |u.arg| := abs_sub _ _
        have h1 : |u.arg| ≤ Real.pi := Complex.abs_arg_le_pi u
        have h2 : |z.arg| < Real.pi / 2 := hz_pair.2.trans_le (min_le_right _ _)
        linarith [min_le_right (|u.arg| / 2) (Real.pi / 2)]
      rw [← Real.cos_abs (z.arg - u.arg)]
      rcases le_or_gt |z.arg - u.arg| Real.pi with hpi | hpi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hε0.le hpi hdiff
      · have heq : Real.cos |z.arg - u.arg| = Real.cos (2 * Real.pi - |z.arg - u.arg|) := by
          rw [Real.cos_two_pi_sub]
        rw [heq]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hε0.le (by linarith) (by linarith)
    have hsq : (Real.sin ε) ^ 2 ≤ ‖z - u‖ ^ 2 := by
      have hinner : z.re * u.re + z.im * u.im = ‖z‖ * Real.cos (z.arg - u.arg) := by
        have hre_z : z.re = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
        have him_z : z.im = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
        have hre_u : u.re = ‖u‖ * Real.cos u.arg := (Complex.norm_mul_cos_arg u).symm
        have him_u : u.im = ‖u‖ * Real.sin u.arg := (Complex.norm_mul_sin_arg u).symm
        rw [hre_z, him_z, hre_u, him_u, hnorm_u, one_mul, one_mul, Real.cos_sub]
        ring
      have hnorm_sq : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos (z.arg - u.arg) + 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
        have h2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
        rw [hnorm_u, one_pow] at h2
        calc (z - u).re * (z - u).re + (z - u).im * (z - u).im
            = (z.re ^ 2 + z.im ^ 2) - 2 * (z.re * u.re + z.im * u.im) +
                (u.re ^ 2 + u.im ^ 2) := by
              simp only [Complex.sub_re, Complex.sub_im]; ring
          _ = ‖z‖ ^ 2 - 2 * (‖z‖ * Real.cos (z.arg - u.arg)) + 1 := by
              rw [← h1, ← h2, hinner]
          _ = ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos (z.arg - u.arg) + 1 := by ring
      have hge_cos : ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos ε + 1 ≤ ‖z - u‖ ^ 2 := by
        rw [hnorm_sq]
        linarith [mul_le_mul_of_nonneg_left hcos_le (by positivity : 0 ≤ 2 * ‖z‖)]
      have hcomp : (Real.sin ε) ^ 2 ≤ ‖z‖ ^ 2 - 2 * ‖z‖ * Real.cos ε + 1 := by
        have hsincos : (Real.sin ε) ^ 2 = 1 - (Real.cos ε) ^ 2 := Real.sin_sq ε
        nlinarith [sq_nonneg (‖z‖ - Real.cos ε), hsincos]
      exact hcomp.trans hge_cos
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  refine ⟨hq, ε, G, hε0, hε_le, hrep, ?_⟩
  refine ⟨?_, (Real.sin ε)⁻¹, inv_pos.mpr hcos_pos, 0, le_rfl, fun ξ hξ ↦ ?_⟩
  · refine ((differentiableOn_const 1).add differentiableOn_id).inv fun ξ hξ ↦ ?_
    exact norm_pos_iff.mp (lt_of_lt_of_le hcos_pos (hdist_min ξ hξ))
  · have hpos_arg : 0 ≤ (max (Real.log ‖ξ‖) 0) ^ 2 / (2 * ((1 : ℕ+) : ℝ)⁻¹ * Real.log q) +
        0 * max (Real.log ‖ξ‖) 0 := by
      have hlq : 0 < Real.log q := Real.log_pos hq
      positivity
    calc ‖G ξ‖ = ‖1 + ξ‖⁻¹ := by simp [G]
      _ ≤ (Real.sin ε)⁻¹ := inv_anti₀ hcos_pos (hdist_min ξ hξ)
      _ ≤ (Real.sin ε)⁻¹ * Real.exp
            ((max (Real.log ‖ξ‖) 0) ^ 2 / (2 * ((1 : ℕ+) : ℝ)⁻¹ * Real.log q) +
              0 * max (Real.log ‖ξ‖) 0) :=
          le_mul_of_one_le_right (inv_pos.mpr hcos_pos).le (Real.one_le_exp hpos_arg)

/-- Negative witness (under standard Lean axioms): the super-quadratic series
$\sum_{n \ge 0} q^{n^3} x^n$ (for $q > 1$) is NOT $Gq$-summable of order `[1]` in any direction
because its $1$-Borel transform $\sum_{n \ge 0} q^{n^3 - n(n-1)/2} \xi^n$ has radius of convergence
zero. -/
theorem not_isQGqSummable_superQuadratic {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    ¬ IsQGqSummableInDir q [1] θ (PowerSeries.mk fun n : ℕ ↦ (q : ℂ) ^ (n ^ 3)) := by
  intro h
  rw [isQGqSummableInDir_singleton_iff] at h
  rcases h with ⟨_, ε, G, _, _, ⟨hconv, _⟩, _⟩
  obtain ⟨r, hr, hres⟩ := (PowerSeries.isConvergent_iff_exists_isRestricted _).mp hconv
  obtain ⟨C, _, hbd⟩ := hres.exists_nonneg_norm_coeff_mul_pow_le
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hterm (n : ℕ) (hn : 2 ≤ n) :
      (q : ℝ) ^ ((n ^ 2 : ℝ)) * r ^ n ≤ C := by
    have hcoeff : ‖PowerSeries.coeff n
        (qBorelTransformReal q ((1 : ℕ+) : ℝ)⁻¹
          (PowerSeries.mk fun m : ℕ ↦ (q : ℂ) ^ (m ^ 3)))‖ =
        q ^ (((n ^ 3 : ℕ) : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) := by
      have h1 : (((1 : ℕ+) : ℝ)⁻¹ : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
      rw [h1, qBorelTransformReal_natCast hq_pos, PowerSeries.coeff_qBorelTransform,
        PowerSeries.coeff_mk, ← zpow_natCast, ← zpow_add₀ hq_ne, Complex.norm_zpow,
        Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
      congr 1
      rw [← natCast_mul_pred_div_two n]
      omega
    have hle_C : ‖PowerSeries.coeff n
        (qBorelTransformReal q ((1 : ℕ+) : ℝ)⁻¹
          (PowerSeries.mk fun m : ℕ ↦ (q : ℂ) ^ (m ^ 3)))‖ * r ^ n ≤ C := by
      have hn' := hbd n
      rw [abs_of_pos hr] at hn'
      exact hn'
    rw [hcoeff] at hle_C
    have hexp_ge : (n ^ 2 : ℝ) ≤ (((n ^ 3 : ℕ) : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ) : ℤ) := by
      have hdiv : n * (n - 1) / 2 ≤ n * n :=
        (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have hn3 : 2 * (n * n) ≤ n * (n * n) :=
        Nat.mul_le_mul_right (n * n) hn
      have hnat_le : n ^ 2 + n * (n - 1) / 2 ≤ n ^ 3 := by
        have hsq : n ^ 2 = n * n := sq n
        have hcu : n ^ 3 = n * (n * n) := by ring
        rw [hsq, hcu]
        omega
      have hle_int : ((n ^ 2 : ℕ) : ℤ) ≤ ((n ^ 3 : ℕ) : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ) := by
        omega
      exact_mod_cast hle_int
    have hq_ge : (q : ℝ) ^ ((n ^ 2 : ℝ)) ≤
        q ^ (((n ^ 3 : ℕ) : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) := by
      rw [← Real.rpow_intCast q]
      exact Real.rpow_le_rpow_of_exponent_le hq.le hexp_ge
    exact (mul_le_mul_of_nonneg_right hq_ge (by positivity)).trans hle_C
  have hrewrite (n : ℕ) : (q : ℝ) ^ ((n ^ 2 : ℝ)) * r ^ n = (q ^ (n : ℝ) * r) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast (q ^ (n : ℝ)), ← Real.rpow_mul hq_pos.le, mul_comm (n : ℝ),
      sq]
  have hcontra : Filter.Tendsto (fun n : ℕ ↦ (q ^ (n : ℝ) * r) ^ n) Filter.atTop Filter.atTop := by
    have hq_tend : Filter.Tendsto (fun n : ℕ ↦ q ^ (n : ℝ)) Filter.atTop Filter.atTop := by
      simpa only [Real.rpow_natCast] using tendsto_pow_atTop_atTop_of_one_lt hq
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hq_tend.eventually_ge_atTop (2 / r))
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h2
    filter_upwards [Filter.eventually_ge_atTop K] with n hn
    refine pow_le_pow_left₀ (by norm_num) ?_ n
    exact (div_le_iff₀ hr).mp (hK n hn)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hcontra.eventually_gt_atTop C).and (Filter.eventually_ge_atTop 2))
  obtain ⟨hn1, hn2⟩ := hN N le_rfl
  have h1 := hterm N hn2
  rw [hrewrite] at h1
  linarith

end Witnesses

end QDifference
