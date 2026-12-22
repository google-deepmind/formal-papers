module

public import PaperLib.Analysis.PDE.Nonlocal
public import TauCeti.Analysis.Fourier.Laplacian.Symbol

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier Symbol of the Logarithmic Laplacian and Local $L^2$ Integrability

This module develops the Fourier multiplier symbol $\psi_{\ln}(\xi) = 2 \ln(2\pi \|\xi\|)$ of the
logarithmic Laplacian $\ln(-\Delta)$ on a normed real vector space or finite-dimensional real
inner product space $E$:

1. **Symbol calculus** (`PDE.logLaplacianSymbol`): definition, vanishing at $0$, radiality,
   evenness, linear-isometry invariance, identification with $\ln(-\lambda_\Delta(\xi))$ and with
   the $s = 0$ derivative $\left.\frac{d}{ds}\right|_{s = 0} (2\pi \|\xi\|)^{2s}$ on $E \setminus
   \{0\}$, logarithmic scaling law $\psi_{\ln}(c\xi) = \psi_{\ln}(\xi) + 2\ln|c|$, sign trichotomy
   around $\|\xi\| = (2\pi)^{-1}$, continuity on $E \setminus \{0\}$, Borel measurability, and
   level-set / surjectivity properties when `[Nontrivial E]`.
2. **Singularity bounds and local $L^2$ integrability**: elementary algebraic bounds
   $|\ln r| \le 4 r^{-1/4}$ on $(0, 1]$ and $0 \le \ln r \le r$ on $[1, \infty)$, local $L^2$
   integrability of $\psi_{\ln}$ on any bounded subset $B \subseteq E$ for nontrivial
   finite-dimensional $E$, and $L^2(E)$ membership of $\psi_{\ln} \cdot \varphi$ for every
   Schwartz test function $\varphi \in \mathcal{S}(E, \mathbb{C})$ or $\mathcal{S}(E, \mathbb{R})$.

## Main declarations

* `PDE.logLaplacianSymbol`: the logarithmic Laplacian Fourier symbol
  $\xi \mapsto 2 \ln(2\pi \|\xi\|)$.
* `PDE.logLaplacianSymbol_neg`, `PDE.logLaplacianSymbol_comp_linearIsometry`,
  `PDE.logLaplacianSymbol_smul`, `PDE.logLaplacianSymbol_eq_log_neg_laplacianSymbol`: invariance,
  scaling, and relation to the classical Laplacian symbol.
* `PDE.logLaplacianSymbol_eq_zero_iff`, `PDE.logLaplacianSymbol_lt_zero_iff`,
  `PDE.logLaplacianSymbol_gt_zero_iff`: sign trichotomy away from the origin.
* `PDE.continuousOn_logLaplacianSymbol`, `PDE.measurable_logLaplacianSymbol`,
  `PDE.exists_logLaplacianSymbol_eq`: regularity and surjectivity onto $\mathbb{R}$.
* `PDE.hasDerivAt_fractionalLaplacianSymbol_zero`,
  `PDE.tendsto_fractionalLaplacianSymbol_sub_one_div`: generator formula at $s = 0$.
* `PDE.abs_log_le_four_mul_rpow_neg_quarter`,
  `PDE.integrableOn_sq_logLaplacianSymbol_of_isBounded`,
  `PDE.memLp_logLaplacianSymbol_restrict`,
  `PDE.memLp_logLaplacianSymbol_mul_schwartz`,
  `PDE.memLp_logLaplacianSymbol_mul_schwartz_real`: local $L^2$ integrability and Schwartz
  multiplier bounds.
* `PDE.logLaplacianSymbol_real_inv_two_pi`, `PDE.logLaplacianSymbol_real_unit_level`: concrete
  zero-node and unit-level witnesses on $\mathbb{R}$.

## References

* Yuming Chen, Vitali Vougalter, *Existence of solutions for a class of integro-differential
  equations with the logarithmic Laplacian and transport*, arXiv:2404.09019 (2024) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open _root_.MeasureTheory Filter Metric Set Module TauCeti.PDE
open scoped ENNReal SchwartzMap Topology

/-! ### 1. Definition and Algebraic / Infinitesimal Symbol Calculus -/

section SymbolCalculus

/-- Fourier multiplier symbol $\psi_{\ln}(\xi) = 2 \ln(2\pi \|\xi\|)$ of the logarithmic Laplacian
$\ln(-\Delta)$ on a seminormed real vector space $E$. At $\xi = 0$ (or whenever $\|\xi\| = 0$),
this evaluates to $0$ by Mathlib's totalized logarithm convention `Real.log 0 = 0`. -/
def logLaplacianSymbol {E : Type*} [SeminormedAddCommGroup E] (ξ : E) : ℝ :=
  2 * Real.log (2 * Real.pi * ‖ξ‖)

/-- Definitional unfolding of `logLaplacianSymbol`. -/
theorem logLaplacianSymbol_def {E : Type*} [SeminormedAddCommGroup E] (ξ : E) :
    logLaplacianSymbol ξ = 2 * Real.log (2 * Real.pi * ‖ξ‖) := by rfl

/-- Evaluation formula $\psi_{\ln}(\xi) = 2 \ln(2\pi \|\xi\|)$. -/
@[grind =]
theorem logLaplacianSymbol_apply {E : Type*} [SeminormedAddCommGroup E] (ξ : E) :
    logLaplacianSymbol ξ = 2 * Real.log (2 * Real.pi * ‖ξ‖) := by rfl

/-- At the origin $\xi = 0$, the totalized symbol evaluates to $0$. -/
@[simp, grind =]
theorem logLaplacianSymbol_zero {E : Type*} [SeminormedAddCommGroup E] :
    logLaplacianSymbol (0 : E) = 0 := by
  simp [logLaplacianSymbol]

/-- Explicit piecewise representation highlighting the branch convention at $\|\xi\| = 0$. -/
theorem logLaplacianSymbol_eq_ite {E : Type*} [SeminormedAddCommGroup E] (ξ : E) :
    logLaplacianSymbol ξ =
      if ‖ξ‖ = 0 then 0 else 2 * Real.log (2 * Real.pi * ‖ξ‖) := by
  split_ifs with h
  · simp [logLaplacianSymbol, h]
  · rfl

/-- Evenness $\psi_{\ln}(-\xi) = \psi_{\ln}(\xi)$ of the logarithmic Laplacian symbol. -/
@[simp, grind =]
theorem logLaplacianSymbol_neg {E : Type*} [SeminormedAddCommGroup E] (ξ : E) :
    logLaplacianSymbol (-ξ) = logLaplacianSymbol ξ := by
  simp [logLaplacianSymbol, norm_neg]

/-- Linear isometries preserve `logLaplacianSymbol`. -/
theorem logLaplacianSymbol_comp_linearIsometry {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E →ₗᵢ[ℝ] F) (ξ : E) :
    logLaplacianSymbol (U ξ) = logLaplacianSymbol ξ := by
  simp [logLaplacianSymbol, U.norm_map]

/-- Relation to the classical Laplacian symbol $\lambda_\Delta(\xi) = -4\pi^2 \|\xi\|^2$:
away from $\xi = 0$, $\psi_{\ln}(\xi) = \ln(-\lambda_\Delta(\xi))$. -/
theorem logLaplacianSymbol_eq_log_neg_laplacianSymbol {E : Type*} [NormedAddCommGroup E]
    {ξ : E} (hξ : ξ ≠ 0) :
    logLaplacianSymbol ξ = Real.log (-TauCeti.laplacianSymbol ξ) := by
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity [norm_pos_iff.mpr hξ, Real.pi_pos]
  rw [logLaplacianSymbol_apply, TauCeti.laplacianSymbol_apply, neg_neg,
    show 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 = (2 * Real.pi * ‖ξ‖) ^ 2 by ring,
    Real.log_pow, Nat.cast_ofNat]

/-- Logarithmic scaling law $\psi_{\ln}(c \cdot \xi) = \psi_{\ln}(\xi) + 2 \ln |c|$ for
$c \ne 0$ and $\xi \ne 0$. -/
theorem logLaplacianSymbol_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) {ξ : E} (hξ : ξ ≠ 0) :
    logLaplacianSymbol (c • ξ) = logLaplacianSymbol ξ + 2 * Real.log |c| := by
  have h1 : 2 * Real.pi * ‖ξ‖ ≠ 0 := by positivity [norm_pos_iff.mpr hξ, Real.pi_pos]
  have h2 : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [logLaplacianSymbol_apply, logLaplacianSymbol_apply, norm_smul, Real.norm_eq_abs,
    show 2 * Real.pi * (|c| * ‖ξ‖) = (2 * Real.pi * ‖ξ‖) * |c| by ring,
    Real.log_mul h1 h2, mul_add]

/-- On $E \setminus \{0\}$, $\psi_{\ln}(\xi) = 0$ iff $\|\xi\| = (2\pi)^{-1}$. -/
theorem logLaplacianSymbol_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    {ξ : E} (hξ : ξ ≠ 0) :
    logLaplacianSymbol ξ = 0 ↔ ‖ξ‖ = (2 * Real.pi)⁻¹ := by
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity [norm_pos_iff.mpr hξ, Real.pi_pos]
  rw [logLaplacianSymbol_apply, mul_eq_zero, or_iff_right two_ne_zero]
  constructor
  · intro h
    have hexp := congrArg Real.exp h
    rw [Real.exp_log hpos, Real.exp_zero] at hexp
    field_simp [Real.pi_ne_zero]
    linarith
  · intro h
    rw [h, mul_inv_cancel₀ (by positivity [Real.pi_pos]), Real.log_one]

/-- On $E \setminus \{0\}$, $\psi_{\ln}(\xi) < 0$ iff $\|\xi\| < (2\pi)^{-1}$. -/
theorem logLaplacianSymbol_lt_zero_iff {E : Type*} [NormedAddCommGroup E]
    {ξ : E} (hξ : ξ ≠ 0) :
    logLaplacianSymbol ξ < 0 ↔ ‖ξ‖ < (2 * Real.pi)⁻¹ := by
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity [norm_pos_iff.mpr hξ, Real.pi_pos]
  rw [logLaplacianSymbol_apply, mul_neg_iff, or_iff_left (not_and.mpr fun h _ ↦ by linarith),
    and_iff_right (by norm_num : (0 : ℝ) < 2), Real.log_neg_iff hpos, ← one_div,
    lt_div_iff₀ (by positivity [Real.pi_pos]), mul_comm]

/-- On $E \setminus \{0\}$, $\psi_{\ln}(\xi) > 0$ iff $(2\pi)^{-1} < \|\xi\|$. -/
theorem logLaplacianSymbol_gt_zero_iff {E : Type*} [NormedAddCommGroup E]
    {ξ : E} (hξ : ξ ≠ 0) :
    0 < logLaplacianSymbol ξ ↔ (2 * Real.pi)⁻¹ < ‖ξ‖ := by
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity [norm_pos_iff.mpr hξ, Real.pi_pos]
  rw [logLaplacianSymbol_apply, mul_pos_iff_of_pos_left two_pos, Real.log_pos_iff hpos.le,
    inv_lt_iff_one_lt_mul₀' (by positivity [Real.pi_pos])]

/-- The logarithmic Laplacian symbol is continuous away from the origin. -/
theorem continuousOn_logLaplacianSymbol {E : Type*} [NormedAddCommGroup E] :
    ContinuousOn (logLaplacianSymbol (E := E)) {0}ᶜ := by
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.log (continuous_const.mul continuous_norm).continuousOn fun ξ hξ ↦ ?_
  have hne : (ξ : E) ≠ 0 := hξ
  exact (by positivity [norm_pos_iff.mpr hne, Real.pi_pos] : 0 < 2 * Real.pi * ‖ξ‖).ne'

/-- The logarithmic Laplacian symbol is Borel measurable on every seminormed space. -/
@[fun_prop]
theorem measurable_logLaplacianSymbol {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (logLaplacianSymbol (E := E)) := by
  exact measurable_const.mul ((measurable_const.mul continuous_norm.measurable).log)

/-- On any normed space $E$, the level set of $\psi_{\ln} = t$ on $E \setminus \{0\}$
is the sphere of radius $(2\pi)^{-1} e^{t/2}$. -/
theorem logLaplacianSymbol_eq_iff_norm_eq {E : Type*} [NormedAddCommGroup E]
    {ξ : E} (hξ : ξ ≠ 0) (t : ℝ) :
    logLaplacianSymbol ξ = t ↔ ‖ξ‖ = (2 * Real.pi)⁻¹ * Real.exp (t / 2) := by
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity [norm_pos_iff.mpr hξ, Real.pi_pos]
  rw [logLaplacianSymbol_apply]
  constructor
  · intro h
    have hl : Real.log (2 * Real.pi * ‖ξ‖) = t / 2 := by linarith
    have hexp := congrArg Real.exp hl
    rw [Real.exp_log hpos] at hexp
    calc
      ‖ξ‖ = (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖ξ‖) := by
        field_simp [Real.pi_ne_zero]
      _ = (2 * Real.pi)⁻¹ * Real.exp (t / 2) := by rw [hexp]
  · intro h
    have hmul : 2 * Real.pi * ‖ξ‖ = Real.exp (t / 2) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity [Real.pi_pos]), one_mul]
    rw [hmul, Real.log_exp]
    ring

/-- On any nontrivial normed vector space $E$, $\psi_{\ln}$ maps $E \setminus \{0\}$ surjectively
onto $\mathbb{R}$. -/
theorem exists_logLaplacianSymbol_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (t : ℝ) :
    ∃ ξ : E, ξ ≠ 0 ∧ logLaplacianSymbol ξ = t := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set r : ℝ := (2 * Real.pi)⁻¹ * Real.exp (t / 2)
  have hr : 0 < r := by positivity [Real.pi_pos]
  set u : E := (‖v‖⁻¹) • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨r • u, ?_, ?_⟩
  · exact smul_ne_zero hr.ne' fun h0 ↦ by simp [h0] at hu
  · rw [logLaplacianSymbol_eq_iff_norm_eq
        (smul_ne_zero hr.ne' fun h0 ↦ by simp [h0] at hu) t,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]

/-- Generator formula $\left.\frac{d}{ds}\right|_{s=0} (2\pi \|\xi\|)^{2s} = \psi_{\ln}(\xi)$ on
$E \setminus \{0\}$. -/
theorem hasDerivAt_fractionalLaplacianSymbol_zero {E : Type*} [NormedAddCommGroup E]
    {ξ : E} (hξ : ξ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ fractionalLaplacianSymbol s ξ) (logLaplacianSymbol ξ) 0 := by
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity [norm_pos_iff.mpr hξ, Real.pi_pos]
  have hfn : (fun s : ℝ ↦ fractionalLaplacianSymbol s ξ) =
      fun s : ℝ ↦ Real.exp ((2 * Real.log (2 * Real.pi * ‖ξ‖)) * s) := by
    ext s
    rw [fractionalLaplacianSymbol_apply, Real.rpow_def_of_pos hpos]
    ring_nf
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ ↦ (2 * Real.log (2 * Real.pi * ‖ξ‖)) * s)
      (2 * Real.log (2 * Real.pi * ‖ξ‖)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.log (2 * Real.pi * ‖ξ‖))
  simpa [logLaplacianSymbol] using hd.exp

/-- Infinitesimal difference-quotient limit
$\lim_{s \to 0} s^{-1}\bigl(\sigma_s(\xi) - 1\bigr) = \psi_{\ln}(\xi)$ for $\xi \ne 0$. -/
theorem tendsto_fractionalLaplacianSymbol_sub_one_div {E : Type*} [NormedAddCommGroup E]
    {ξ : E} (hξ : ξ ≠ 0) :
    Tendsto (fun s : ℝ ↦ (fractionalLaplacianSymbol s ξ - 1) / s)
      (𝓝[≠] 0) (𝓝 (logLaplacianSymbol ξ)) := by
  have hd := (hasDerivAt_fractionalLaplacianSymbol_zero hξ).tendsto_slope_zero
  simpa [slope_def_field, fractionalLaplacianSymbol_zero_order, div_eq_inv_mul] using hd

end SymbolCalculus

/-! ### 2. Algebraic Singularity Bounds, Local $L^2$ Integrability, and Schwartz Membership -/

section LocalL2AndSchwartz

/-- On $(0, 1]$, $|\ln r| \le 4 r^{-1/4}$. -/
theorem abs_log_le_four_mul_rpow_neg_quarter {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |Real.log r| ≤ 4 * r ^ (-(1 / 4 : ℝ)) := by
  have hlog_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  rw [abs_of_nonpos hlog_nonpos]
  have h14 : 0 < r ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hr0 _
  have hlog_eq : Real.log (r ^ (-(1 / 4 : ℝ))) = -(1 / 4 : ℝ) * Real.log r :=
    Real.log_rpow hr0 _
  have hle : Real.log (r ^ (-(1 / 4 : ℝ))) ≤ r ^ (-(1 / 4 : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos h14
  linarith

/-- On $[1, \infty)$, $0 \le \ln r \le r$. -/
theorem abs_log_le_self_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ Real.log r ∧ Real.log r ≤ r := by
  have hpos : 0 < r := zero_lt_one.trans_le hr
  exact ⟨Real.log_nonneg hr, (Real.log_le_sub_one_of_pos hpos).trans (by linarith)⟩

/-- Above the frequency threshold $\|\xi\| \ge (2\pi)^{-1}$, $\psi_{\ln}(\xi)$ satisfies
$0 \le \psi_{\ln}(\xi) \le 4\pi \|\xi\|$. -/
theorem logLaplacianSymbol_le_four_pi_mul_norm {E : Type*} [SeminormedAddCommGroup E]
    {ξ : E} (hξ : (2 * Real.pi)⁻¹ ≤ ‖ξ‖) :
    0 ≤ logLaplacianSymbol ξ ∧ logLaplacianSymbol ξ ≤ 4 * Real.pi * ‖ξ‖ := by
  have hr : 1 ≤ 2 * Real.pi * ‖ξ‖ := by
    calc
      (1 : ℝ) = 2 * Real.pi * (2 * Real.pi)⁻¹ :=
        (mul_inv_cancel₀ (by positivity [Real.pi_pos])).symm
      _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ (by positivity [Real.pi_pos])
  obtain ⟨h0, h1⟩ := abs_log_le_self_of_one_le hr
  rw [logLaplacianSymbol_apply]
  exact ⟨mul_nonneg two_pos.le h0, by linarith⟩

/-- Auxiliary 1D integrability of `(x ↦ ‖x‖ ^ (-(1 / 2 : ℝ)))` on `[-r₀, r₀]` for `r₀ ≥ 0`. -/
private theorem integrableOn_norm_rpow_neg_half_Icc (r₀ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ (-(1 / 2 : ℝ))) (Set.Icc (-r₀) r₀) volume := by
  rcases le_or_gt r₀ 0 with hr₀ | hr₀
  · by_cases h0 : r₀ = 0
    · subst h0
      simp only [neg_zero, Set.Icc_self]
      exact integrableOn_singleton (by simp) (by simp)
    · have hemp : Set.Icc (-r₀) r₀ = ∅ :=
        Set.Icc_eq_empty_of_lt (by
          have hr₀_lt : r₀ < 0 := lt_of_le_of_ne hr₀ h0
          linarith)
      rw [hemp]
      exact integrableOn_empty
  · have hpos_half : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 r₀ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint_Ioc : IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 r₀) volume := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le).mp hpos_half).congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioc
      rw [Real.norm_of_nonneg hx.1.le]
    have hint_Icc0 : IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ (-(1 / 2 : ℝ))) (Set.Icc 0 r₀) volume := by
      have hsub : Set.Icc 0 r₀ = {0} ∪ Set.Ioc 0 r₀ := by
        ext x
        simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · intro hx
          rcases eq_or_lt_of_le hx.1 with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨hgt, hx.2⟩
        · rintro (rfl | hx)
          · exact ⟨le_rfl, hr₀.le⟩
          · exact ⟨hx.1.le, hx.2⟩
      rw [hsub]
      exact (integrableOn_singleton (by simp) (by simp)).union hint_Ioc
    have hneg_Icc : IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ (-(1 / 2 : ℝ))) (Set.Icc (-r₀) 0) volume := by
      have hpre : Set.Icc (-r₀) 0 = (Neg.neg) ⁻¹' Set.Icc 0 r₀ := by
        ext x
        simp only [Set.mem_Icc, Set.mem_preimage]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hpre]
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (measurableEmbedding_neg (α := ℝ)) (s := Set.Icc 0 r₀)
        (f := fun x : ℝ ↦ ‖x‖ ^ (-(1 / 2 : ℝ)))
      refine (hmp.mpr hint_Icc0).congr_fun (fun x _ ↦ ?_)
        (measurableSet_Icc.preimage measurable_neg)
      simp only [Function.comp_apply, norm_neg]
    have hunion : Set.Icc (-r₀) r₀ = Set.Icc (-r₀) 0 ∪ Set.Icc 0 r₀ := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro hx
        rcases le_total x 0 with hx0 | hx0
        · exact Or.inl ⟨hx.1, hx0⟩
        · exact Or.inr ⟨hx0, hx.2⟩
      · rintro (hx | hx) <;> exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    rw [hunion]
    exact hneg_Icc.union hint_Icc0

/-- Local $L^2$ integrability of $\psi_{\ln}$ on the small ball `closedBall 0 (2 * π)⁻¹`
inside any nontrivial finite-dimensional real inner product space $E$. -/
private theorem integrableOn_sq_logLaplacianSymbol_smallBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] :
    IntegrableOn (fun ξ : E ↦ (logLaplacianSymbol ξ) ^ 2)
      (closedBall (0 : E) (2 * Real.pi)⁻¹) volume := by
  set r₀ : ℝ := (2 * Real.pi)⁻¹
  have hr₀ : 0 < r₀ := by positivity [Real.pi_pos]
  set d : ℕ := finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
  let e : (Fin (m + 1) → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).trans b.measurableEquiv.symm
  have he : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ)) (volume : Measure E) :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).trans b.measurePreserving_measurableEquiv.symm
  have he_norm : ∀ x : Fin (m + 1) → ℝ, ‖e x‖ = ‖WithLp.toLp 2 x‖ := by
    intro x
    change ‖b.repr.symm (WithLp.toLp 2 x)‖ = ‖WithLp.toLp 2 x‖
    exact b.repr.symm.norm_map _
  have he_coord_le : ∀ x : Fin (m + 1) → ℝ, |x 0| ≤ ‖e x‖ := by
    intro x
    rw [he_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) 0
  let cube : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-r₀) r₀
  let f : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
    64 * ‖x 0‖ ^ (-(1 / 2 : ℝ)) *
      ∏ i : Fin m, (Set.Icc (-r₀) r₀).indicator (fun _ : ℝ ↦ (1 : ℝ)) (x i.succ)
  have hf_int : IntegrableOn f cube volume := by
    have hsplit : (volume : Measure (Fin (m + 1) → ℝ)) =
        Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) := rfl
    have hcube_meas : MeasurableSet cube :=
      MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Icc
    have hf0 : IntegrableOn (fun x : Fin (m + 1) → ℝ ↦
        64 * ‖x 0‖ ^ (-(1 / 2 : ℝ))) cube volume := by
      let g : Fin (m + 1) → ℝ → ℝ := fun i ↦
        if i = 0 then (Set.Icc (-r₀) r₀).indicator (fun t : ℝ ↦ 64 * ‖t‖ ^ (-(1 / 2 : ℝ)))
        else (Set.Icc (-r₀) r₀).indicator (fun _ : ℝ ↦ (1 : ℝ))
      have hg_int : ∀ i : Fin (m + 1), Integrable (g i) volume := by
        intro i
        by_cases hi : i = 0
        · simp only [g, hi, ↓reduceIte, integrable_indicator_iff measurableSet_Icc]
          exact (integrableOn_norm_rpow_neg_half_Icc r₀).const_mul 64
        · simp only [g, hi, ↓reduceIte, integrable_indicator_iff measurableSet_Icc]
          exact integrableOn_const (by simp)
      have hprod_int :=
        Integrable.fintype_prod (μ := fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) hg_int
      change IntegrableOn (fun x : Fin (m + 1) → ℝ ↦ 64 * ‖x 0‖ ^ (-(1 / 2 : ℝ))) cube volume
      rw [← integrable_indicator_iff hcube_meas]
      refine hprod_int.congr (ae_of_all _ fun x ↦ Eq.symm ?_)
      dsimp only
      by_cases hx : x ∈ cube
      · rw [Set.indicator_of_mem hx, Fin.prod_univ_succ]
        have hx0 : x 0 ∈ Set.Icc (-r₀) r₀ := hx 0 (Set.mem_univ _)
        have hxi : ∀ j : Fin m, x j.succ ∈ Set.Icc (-r₀) r₀ := fun j ↦ hx j.succ (Set.mem_univ _)
        have hprod1 : (∏ j : Fin m, g j.succ (x j.succ)) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by
            simp [g, Fin.succ_ne_zero, Set.indicator_of_mem (hxi j)]
        simp only [g, ↓reduceIte, Set.indicator_of_mem hx0, hprod1, mul_one]
      · rw [Set.indicator_of_notMem hx]
        simp only [cube, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
        obtain ⟨i₀, hi₀⟩ := hx
        refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
        dsimp only [g]
        split_ifs <;> exact Set.indicator_of_notMem hi₀ _
    exact hf0.congr_fun (fun x hx ↦ by
      have hxi : ∀ j : Fin m, x j.succ ∈ Set.Icc (-r₀) r₀ := fun j ↦ hx j.succ (Set.mem_univ _)
      have hprod1 :
          (∏ j : Fin m, (Set.Icc (-r₀) r₀).indicator (fun _ : ℝ ↦ (1 : ℝ)) (x j.succ)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by rw [Set.indicator_of_mem (hxi j)]
      simp only [f, hprod1, mul_one]) hcube_meas
  have hball_pre : e ⁻¹' closedBall (0 : E) r₀ ⊆ cube := by
    intro x hx i _
    have hxi : |x i| ≤ r₀ := by
      calc
        |x i| = ‖(WithLp.toLp 2 x) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖WithLp.toLp 2 x‖ := PiLp.norm_apply_le _ i
        _ = ‖e x‖ := (he_norm x).symm
        _ ≤ r₀ := by simpa [mem_closedBall, dist_zero_right] using hx
    exact abs_le.mp hxi
  have hnull_zero : (volume : Measure (Fin (m + 1) → ℝ)) {x | x 0 = 0} = 0 := by
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
    have hpre : {x : Fin (m + 1) → ℝ | x 0 = 0} =
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0) ⁻¹'
          (({0} : Set ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ))) := by
      ext x
      simp [MeasurableEquiv.piFinSuccAbove]
    have hmset : MeasurableSet (({0} : Set ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ))) :=
      (measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ
    rw [hpre, hmp.measure_preimage hmset.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  rw [← he.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding e)]
  refine (hf_int.mono_set hball_pre).mono' ?_ ?_
  · exact ((measurable_logLaplacianSymbol.pow_const 2).comp e.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_closedBall.preimage e.measurable),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_zero)] with x hxball hx0
    have hx_cube : x ∈ cube := hball_pre hxball
    have hnorm_le : ‖e x‖ ≤ r₀ := by simpa [mem_closedBall, dist_zero_right] using hxball
    have hx0_pos : 0 < |x 0| := abs_pos.mpr hx0
    have hex_pos : 0 < ‖e x‖ := hx0_pos.trans_le (he_coord_le x)
    have hr_le : 2 * Real.pi * ‖e x‖ ≤ 1 := by
      calc
        2 * Real.pi * ‖e x‖ ≤ 2 * Real.pi * r₀ :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity [Real.pi_pos])
        _ = 1 := mul_inv_cancel₀ (by positivity [Real.pi_pos])
    have hr_pos : 0 < 2 * Real.pi * ‖e x‖ := by positivity [Real.pi_pos]
    have hx0_le : 2 * Real.pi * |x 0| ≤ 2 * Real.pi * ‖e x‖ :=
      mul_le_mul_of_nonneg_left (he_coord_le x) (by positivity [Real.pi_pos])
    have hlog_neg : Real.log (2 * Real.pi * ‖e x‖) ≤ 0 :=
      Real.log_nonpos hr_pos.le hr_le
    have hlog_mono : Real.log (2 * Real.pi * |x 0|) ≤ Real.log (2 * Real.pi * ‖e x‖) :=
      Real.log_le_log (by positivity [Real.pi_pos]) hx0_le
    have hlog_abs : |Real.log (2 * Real.pi * ‖e x‖)| ≤ |Real.log (2 * Real.pi * |x 0|)| := by
      rw [abs_of_nonpos hlog_neg,
        abs_of_nonpos (Real.log_nonpos (by positivity [Real.pi_pos]) (hx0_le.trans hr_le))]
      linarith
    have hpow_mono : (2 * Real.pi * |x 0|) ^ (-(1 / 4 : ℝ)) ≤ |x 0| ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (by positivity [Real.pi_pos]), Real.rpow_neg hx0_pos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hx0_pos _) ?_
      refine Real.rpow_le_rpow hx0_pos.le ?_ (by norm_num)
      have h2pi : 1 ≤ 2 * Real.pi := by nlinarith [Real.two_le_pi]
      exact le_mul_of_one_le_left hx0_pos.le h2pi
    have hsym_le : |logLaplacianSymbol (e x)| ≤ 8 * ‖x 0‖ ^ (-(1 / 4 : ℝ)) := by
      rw [logLaplacianSymbol_apply, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs]
      calc
        2 * |Real.log (2 * Real.pi * ‖e x‖)|
            ≤ 2 * |Real.log (2 * Real.pi * |x 0|)| := by gcongr
        _ ≤ 2 * (4 * (2 * Real.pi * |x 0|) ^ (-(1 / 4 : ℝ))) := by
            gcongr
            exact abs_log_le_four_mul_rpow_neg_quarter (by positivity [Real.pi_pos])
              (hx0_le.trans hr_le)
        _ ≤ 2 * (4 * |x 0| ^ (-(1 / 4 : ℝ))) := by gcongr
        _ = 8 * |x 0| ^ (-(1 / 4 : ℝ)) := by ring
    have hsq_le : ((logLaplacianSymbol (e x)) ^ 2 : ℝ) ≤ 64 * ‖x 0‖ ^ (-(1 / 2 : ℝ)) := by
      have h1 : |logLaplacianSymbol (e x)| ^ 2 ≤ (8 * ‖x 0‖ ^ (-(1 / 4 : ℝ))) ^ 2 := by
        gcongr
      rw [sq_abs] at h1
      calc
        (logLaplacianSymbol (e x)) ^ 2 ≤ (8 * ‖x 0‖ ^ (-(1 / 4 : ℝ))) ^ 2 := h1
        _ = 64 * (‖x 0‖ ^ (-(1 / 4 : ℝ)) * ‖x 0‖ ^ (-(1 / 4 : ℝ))) := by ring
        _ = 64 * ‖x 0‖ ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add (norm_pos_iff.mpr hx0)]
            norm_num
    have hxi : ∀ j : Fin m, x j.succ ∈ Set.Icc (-r₀) r₀ := fun j ↦ hx_cube j.succ (Set.mem_univ _)
    have hf_eq : f x = 64 * ‖x 0‖ ^ (-(1 / 2 : ℝ)) := by
      have hprod1 :
          (∏ j : Fin m, (Set.Icc (-r₀) r₀).indicator (fun _ : ℝ ↦ (1 : ℝ)) (x j.succ)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by rw [Set.indicator_of_mem (hxi j)]
      simp only [f, hprod1, mul_one]
    change ‖((fun ξ ↦ logLaplacianSymbol ξ ^ 2) ∘ ⇑e) x‖ ≤ f x
    rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _), hf_eq]
    exact hsq_le

/-- Local $L^2$ integrability of $\psi_{\ln}^2$ on every bounded subset $B \subseteq E$ for
nontrivial finite-dimensional inner product spaces $E$. -/
theorem integrableOn_sq_logLaplacianSymbol_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {B : Set E} (hB : Bornology.IsBounded B) :
    IntegrableOn (fun ξ : E ↦ (logLaplacianSymbol ξ) ^ 2) B volume := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : E)
  set r₀ : ℝ := (2 * Real.pi)⁻¹
  have hsmall := integrableOn_sq_logLaplacianSymbol_smallBall (E := E)
  have houter : IntegrableOn (fun ξ : E ↦ (logLaplacianSymbol ξ) ^ 2)
      (closedBall (0 : E) R \ ball (0 : E) r₀) volume := by
    have hcompact : IsCompact (closedBall (0 : E) R \ ball (0 : E) r₀) :=
      (isCompact_closedBall (0 : E) R).diff isOpen_ball
    have hsub : closedBall (0 : E) R \ ball (0 : E) r₀ ⊆ ({0} : Set E)ᶜ := by
      intro ξ hξ h0
      subst h0
      apply hξ.2
      simp [r₀, Real.pi_pos]
    exact ((continuousOn_logLaplacianSymbol.pow 2).mono hsub).integrableOn_compact hcompact
  have hcover : closedBall (0 : E) R ⊆
      closedBall (0 : E) r₀ ∪ (closedBall (0 : E) R \ ball (0 : E) r₀) := by
    intro ξ hξ
    by_cases hlt : ‖ξ‖ < r₀
    · exact Or.inl (by simp [mem_closedBall, dist_zero_right, hlt.le])
    · exact Or.inr ⟨hξ, by simp [mem_ball, dist_zero_right, not_lt.mp hlt]⟩
  exact (hsmall.union houter).mono_set (hR.trans hcover)

/-- Local $L^2$ membership of $\psi_{\ln}$ on any bounded subset $B \subseteq E$ for nontrivial
finite-dimensional $E$. -/
theorem memLp_logLaplacianSymbol_restrict {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {B : Set E} (hB : Bornology.IsBounded B) :
    MemLp (logLaplacianSymbol (E := E)) 2 (volume.restrict B) := by
  rw [memLp_two_iff_integrable_sq measurable_logLaplacianSymbol.aestronglyMeasurable]
  exact integrableOn_sq_logLaplacianSymbol_of_isBounded hB

/-- Every complex Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{C})$ on a nontrivial
finite-dimensional real inner product space $E$ is square-integrable against $\psi_{\ln}$. -/
theorem memLp_logLaplacianSymbol_mul_schwartz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (φ : 𝓢(E, ℂ)) :
    MemLp (fun ξ : E ↦ (logLaplacianSymbol ξ : ℂ) * φ ξ) 2 (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ (logLaplacianSymbol ξ : ℂ) * φ ξ) volume :=
    ((Complex.continuous_ofReal.measurable.comp measurable_logLaplacianSymbol).mul
      φ.continuous.measurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  set B₁ : Set E := closedBall (0 : E) 1
  have hB₁_int : IntegrableOn (fun ξ : E ↦ ‖(logLaplacianSymbol ξ : ℂ) * φ ξ‖ ^ 2) B₁ volume := by
    obtain ⟨C₀, _, hC₀⟩ := φ.decay 0 0
    have hC₀' : ∀ ξ : E, ‖φ ξ‖ ≤ C₀ := fun ξ ↦ by simpa using hC₀ ξ
    refine ((integrableOn_sq_logLaplacianSymbol_of_isBounded isBounded_closedBall).const_mul
      (C₀ ^ 2)).mono' ?_ ?_
    · exact (hmeas.norm.pow 2).restrict
    · refine ae_of_all _ fun ξ ↦ ?_
      have hsq : ‖(logLaplacianSymbol ξ : ℂ) * φ ξ‖ ^ 2 ≤ C₀ ^ 2 * (logLaplacianSymbol ξ) ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (by gcongr; exact hC₀' ξ) (sq_nonneg _)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq
  have houter_int : IntegrableOn
      (fun ξ : E ↦ ‖(logLaplacianSymbol ξ : ℂ) * φ ξ‖ ^ 2) B₁ᶜ volume := by
    have htg : (volume : Measure E).HasTemperateGrowth := inferInstance
    obtain ⟨k, hk⟩ := htg.exists_eLpNorm_lt_top (p := (2 : ℝ≥0∞))
    have hk_meas : AEStronglyMeasurable (fun ξ : E ↦ (1 + ‖ξ‖) ^ (-k : ℝ)) volume :=
      (Continuous.rpow_const (by fun_prop) fun ξ ↦ Or.inl (by positivity)).aestronglyMeasurable
    have hpow_int : Integrable (fun ξ : E ↦ (1 + ‖ξ‖) ^ (-(2 * (k : ℝ)))) volume := by
      have hmem : MemLp (fun ξ : E ↦ (1 + ‖ξ‖) ^ (-k : ℝ)) 2 volume :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr hk
      rw [memLp_two_iff_integrable_sq hk_meas] at hmem
      refine hmem.congr (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      have hpos : 0 < 1 + ‖ξ‖ := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      congr 1
      push_cast
      ring
    let D : ℝ := 2 ^ (k + 1) * (Finset.Iic (k + 1, 0)).sup (schwartzSeminormFamily ℝ E ℂ) φ
    have hD_nonneg : 0 ≤ D := mul_nonneg (by positivity) (apply_nonneg _ _)
    refine (hpow_int.integrableOn.const_mul ((4 * Real.pi * D) ^ 2)).mono' ?_ ?_
    · exact (hmeas.norm.pow 2).restrict
    · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
      have hnorm_ge : 1 ≤ ‖ξ‖ := by
        simp only [B₁, Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hξ
        exact hξ.le
      have hthresh : (2 * Real.pi)⁻¹ ≤ ‖ξ‖ := by
        calc
          (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])
          _ ≤ ‖ξ‖ := hnorm_ge
      obtain ⟨hsym0, hsym_le⟩ := logLaplacianSymbol_le_four_pi_mul_norm hthresh
      have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + 1, 0))
        (le_refl (k + 1)) (le_refl 0) φ ξ
      rw [norm_iteratedFDeriv_zero] at hsem
      have h1add_pos : 0 < 1 + ‖ξ‖ := by positivity
      have hmul_le : ‖(logLaplacianSymbol ξ : ℂ) * φ ξ‖ ≤
          4 * Real.pi * D * (1 + ‖ξ‖) ^ (-(k : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsym0]
        calc
          logLaplacianSymbol ξ * ‖φ ξ‖
              ≤ (4 * Real.pi * ‖ξ‖) * ‖φ ξ‖ := by gcongr
          _ ≤ (4 * Real.pi * (1 + ‖ξ‖)) * ‖φ ξ‖ := by
              gcongr; linarith
          _ = 4 * Real.pi * ((1 + ‖ξ‖) * ‖φ ξ‖) := by ring
          _ ≤ 4 * Real.pi * (D * (1 + ‖ξ‖) ^ (-(k : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
              rw [Real.rpow_neg h1add_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
                le_div_iff₀ (pow_pos h1add_pos k)]
              calc
                (1 + ‖ξ‖) * ‖φ ξ‖ * (1 + ‖ξ‖) ^ k = (1 + ‖ξ‖) ^ (k + 1) * ‖φ ξ‖ := by
                  rw [pow_succ]; ring
                _ ≤ D := hsem
          _ = 4 * Real.pi * D * (1 + ‖ξ‖) ^ (-(k : ℝ)) := by ring
      have hsq : ‖(logLaplacianSymbol ξ : ℂ) * φ ξ‖ ^ 2 ≤
          (4 * Real.pi * D) ^ 2 * (1 + ‖ξ‖) ^ (-(2 * (k : ℝ))) := by
        have hsq' : ‖(logLaplacianSymbol ξ : ℂ) * φ ξ‖ ^ 2 ≤
            (4 * Real.pi * D * (1 + ‖ξ‖) ^ (-(k : ℝ))) ^ 2 := by
          gcongr
        calc
          ‖(logLaplacianSymbol ξ : ℂ) * φ ξ‖ ^ 2
              ≤ (4 * Real.pi * D * (1 + ‖ξ‖) ^ (-(k : ℝ))) ^ 2 := hsq'
          _ = (4 * Real.pi * D) ^ 2 *
                ((1 + ‖ξ‖) ^ (-(k : ℝ)) * (1 + ‖ξ‖) ^ (-(k : ℝ))) := by ring
          _ = (4 * Real.pi * D) ^ 2 * (1 + ‖ξ‖) ^ (-(2 * (k : ℝ))) := by
                rw [← Real.rpow_add h1add_pos]
                congr 2
                ring
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq
  have hcomb : Integrable (fun ξ : E ↦ ‖(logLaplacianSymbol ξ : ℂ) * φ ξ‖ ^ 2) volume := by
    rw [← integrableOn_univ, show (Set.univ : Set E) = B₁ ∪ B₁ᶜ by simp]
    exact hB₁_int.union houter_int
  exact hcomb

/-- Every real Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{R})$ on a nontrivial
finite-dimensional real inner product space $E$ is square-integrable against $\psi_{\ln}$. -/
theorem memLp_logLaplacianSymbol_mul_schwartz_real {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (φ : 𝓢(E, ℝ)) :
    MemLp (fun ξ : E ↦ logLaplacianSymbol ξ * φ ξ) 2 (volume : Measure E) := by
  have hcomplex := memLp_logLaplacianSymbol_mul_schwartz (φ.postcompCLM Complex.ofRealCLM)
  have hre : AEStronglyMeasurable (fun ξ : E ↦ logLaplacianSymbol ξ * φ ξ) volume :=
    ((measurable_logLaplacianSymbol).mul φ.continuous.measurable).aestronglyMeasurable
  have hnorm : ∀ᵐ ξ ∂(volume : Measure E),
      ‖logLaplacianSymbol ξ * φ ξ‖ ≤
        ‖(logLaplacianSymbol ξ : ℂ) * (φ.postcompCLM Complex.ofRealCLM) ξ‖ :=
    ae_of_all _ fun ξ ↦ by
      simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← Complex.ofReal_mul,
        Complex.norm_real]
      exact le_rfl
  exact hcomplex.mono hre hnorm

end LocalL2AndSchwartz

/-! ### 3. Concrete Symbol Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Concrete zero-node witness on $\mathbb{R}$: $\psi_{\ln}((2\pi)^{-1}) = 0$. -/
theorem logLaplacianSymbol_real_inv_two_pi :
    logLaplacianSymbol ((2 * Real.pi)⁻¹ : ℝ) = 0 := by
  rw [logLaplacianSymbol_eq_zero_iff (inv_ne_zero (by positivity [Real.pi_pos])),
    Real.norm_eq_abs, abs_of_pos (by positivity [Real.pi_pos])]

/-- Concrete positive-value witness on $\mathbb{R}$:
$\psi_{\ln}((2\pi)^{-1} e^{1/2}) = 1$ (and symmetrically at its negative). -/
theorem logLaplacianSymbol_real_unit_level :
    logLaplacianSymbol ((2 * Real.pi)⁻¹ * Real.exp (1 / 2) : ℝ) = 1 := by
  have hne : ((2 * Real.pi)⁻¹ * Real.exp (1 / 2) : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  rw [logLaplacianSymbol_eq_iff_norm_eq hne 1, Real.norm_eq_abs,
    abs_of_pos (by positivity [Real.pi_pos])]

end Witnesses

end PDE

end
