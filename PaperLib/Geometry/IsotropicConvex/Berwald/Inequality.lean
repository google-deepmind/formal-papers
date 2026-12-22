module

public import PaperLib.Geometry.IsotropicConvex.Berwald.Basic
public import PaperLib.Geometry.IsotropicConvex.Covariogram

import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convex.Body
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Continuous Berwald's Inequality and Radial Mean Bodies

This module builds directly on `PaperLib.Geometry.IsotropicConvex.Berwald.Basic` to prove:

- **Brunn's superlevel concavity** (`Convex.isAlphaConcaveOn_volumeReal_superlevel_of_concaveOn`
  and `Convex.isAlphaConcaveOn_measureReal_superlevel_of_concaveOn`): for a compact convex body
  $K \subseteq E$ and concave $f \colon K \to \mathbb{R}$,
  $t \mapsto \mu_{\mathbb{R}}(\{x \in K \mid t \le f(x)\})$ is $(1/\dim E)$-concave on $[0, M]$
  whenever $M \le f(x_0)$ on $K$.
- **One-dimensional Berwald inequality** (`Convex.one_dim_berwald_pos`): for any
  $(1/n)$-concave measurable function $\psi$ on $[0, M]$ with $\psi(0) > 0$ and $0 < p \le q$,
  \[
    \Bigl(\binom{n + q}{n} \frac{1}{\psi(0)}
      \int_{(0, M]} q t^{q - 1} \psi(t)\,\mathrm{d}t\Bigr)^{1/q}
    \le
    \Bigl(\binom{n + p}{n} \frac{1}{\psi(0)}
      \int_{(0, M]} p t^{p - 1} \psi(t)\,\mathrm{d}t\Bigr)^{1/p}.
  \]
- **Continuous Berwald's inequality** (`Convex.berwald_integral_rpow_le`,
  `Convex.berwald_integral_rpow_le_one`, `Convex.berwald_apply_le_integral_rpow_of_mem_interior`,
  `Convex.berwald_apply_le_integral_rpow_of_continuousOn`, and the general additive Haar measure
  form `Convex.berwald_integral_rpow_le_of_isAddHaarMeasure`): for a full-dimensional compact
  convex body $K \subseteq E$ ($0 < \mu(K)$), a nonnegative concave function $f$ on $K$, and
  $0 < p \le q$,
  \[
    \Bigl(\binom{n + q}{n}\,\mu(K)^{-1} \int_K f(x)^q\,\mathrm{d}\mu(x)\Bigr)^{1/q}
    \le
    \Bigl(\binom{n + p}{n}\,\mu(K)^{-1} \int_K f(x)^p\,\mathrm{d}\mu(x)\Bigr)^{1/p},
  \]
  together with the $p = 1$ specialization and the $q \to \infty$ supremum limit.
- **Gardner--Zhang and $(1/k)$-concave Ball-body inclusions**
  (`Convex.ballBodyIntegral_realBinom_le_of_isAlphaConcave`,
  `Convex.ballBody_realBinom_subset_of_isAlphaConcave`, and
  `Convex.ballBody_covariogram_subset`): for $0 < p \le q$ and a compact convex body $K$ with
  positive volume,
  \[
    \binom{n + q}{n}^{1/q} K_q(g_K) \subseteq \binom{n + p}{n}^{1/p} K_p(g_K).
  \]

All results are proved under standard Lean axioms.

## References

* David Alonso-Gutiérrez, Eduardo Lucas, Javier Martín Goñi, *A discrete approach to Zhang's
  projection inequality*, arXiv:2509.14986 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

section ContinuousBerwald

/-! ### 1. Sublevel-measure $\alpha$-concavity (Brunn's principle on $K$) and 1D Berwald core -/

section SublevelConcavity

/-- **Brunn's concavity principle for superlevel sets of a concave function** (canonical `volume`):
if $K \subseteq E$ is compact and convex in a nontrivial finite-dimensional real inner product space
$E$ of dimension $n$, $f \colon K \to \mathbb{R}$ is concave on $K$, and $M \in \mathbb{R}$ is
attained on $K$ ($M \le f(x_0)$ for some $x_0 \in K$), then the superlevel volume function
$t \mapsto \mathrm{vol}_{\mathbb{R}}(\{x \in K \mid t \le f(x)\})$ is $(1/n)$-concave
(`IsAlphaConcaveOn`) on $[0, M]$. -/
theorem isAlphaConcaveOn_volumeReal_superlevel_of_concaveOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    {f : E → ℝ} (hf_conc : ConcaveOn ℝ K f)
    {M : ℝ} (hM_mem : ∃ x ∈ K, M ≤ f x) :
    IsAlphaConcaveOn ((Module.finrank ℝ E : ℝ)⁻¹) (Icc (0 : ℝ) M)
      (fun t ↦ volume.real {x ∈ K | t ≤ f x}) := by
  have hn_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hn_ne : Module.finrank ℝ E ≠ 0 := hn_pos.ne'
  have hα : (0 : ℝ) < (Module.finrank ℝ E : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  refine isAlphaConcaveOn_of_concaveOn hα (fun _ _ ↦ measureReal_nonneg) ?_
  refine ⟨convex_Icc 0 M, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  set S : ℝ → Set E := fun t ↦ {x ∈ K | t ≤ f x}
  have hS_conv : ∀ t : ℝ, Convex ℝ (S t) := fun t x hx y hy c d hc hd hcd ↦
    ⟨hK_conv hx.1 hy.1 hc hd hcd, by
      have h1 : c * t + d * t ≤ c * f x + d * f y :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 hc) (mul_le_mul_of_nonneg_left hy.2 hd)
      have h2 : c * f x + d * f y ≤ f (c • x + d • y) := by
        simpa only [smul_eq_mul] using hf_conc.2 hx.1 hy.1 hc hd hcd
      have hct : c * t + d * t = t := by rw [← add_mul, hcd, one_mul]
      exact (hct.symm.trans_le h1).trans h2⟩
  have hS_ne : ∀ t ∈ Icc (0 : ℝ) M, (S t).Nonempty := fun t ht ↦ by
    obtain ⟨x₀, hx₀, hfx₀⟩ := hM_mem
    exact ⟨x₀, hx₀, ht.2.trans hfx₀⟩
  have hS_sub : a • S t₁ + b • S t₂ ⊆ S (a * t₁ + b * t₂) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨hK_conv hx.1 hy.1 ha hb hab, by
      have h1 : a * t₁ + b * t₂ ≤ a * f x + b * f y :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      have h2 : a * f x + b * f y ≤ f (a • x + b • y) := by
        simpa only [smul_eq_mul] using hf_conc.2 hx.1 hy.1 ha hb hab
      exact h1.trans h2⟩
  have hS_fin : volume (S (a * t₁ + b * t₂)) ≠ ∞ :=
    ne_top_of_le_ne_top hK_cpt.measure_lt_top.ne (measure_mono fun _ h ↦ h.1)
  have hBM := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hn_ne
    (hS_ne t₁ ht₁) (hS_ne t₂ ht₂) ((hS_conv t₂).nullMeasurableSet (μ := volume)) ha hb
    (ne_top_of_le_ne_top hS_fin (measure_mono hS_sub))
  have hmono : volume.real (a • S t₁ + b • S t₂) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
      volume.real (S (a * t₁ + b * t₂)) ^ ((Module.finrank ℝ E : ℝ)⁻¹) :=
    Real.rpow_le_rpow measureReal_nonneg (measureReal_mono hS_sub hS_fin) hα.le
  simpa only [smul_eq_mul] using hBM.trans hmono

/-- **Brunn's concavity principle for superlevel sets of a concave function** under any additive
Haar measure $\mu$: deduced immediately from the canonical `volume` case since
$\mu = c \cdot \mathrm{vol}$ for $c = \mathrm{addHaarScalarFactor}\,\mu\,\mathrm{vol}$. -/
theorem isAlphaConcaveOn_measureReal_superlevel_of_concaveOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    {f : E → ℝ} (hf_conc : ConcaveOn ℝ K f)
    {M : ℝ} (hM_mem : ∃ x ∈ K, M ≤ f x) :
    IsAlphaConcaveOn ((Module.finrank ℝ E : ℝ)⁻¹) (Icc (0 : ℝ) M)
      (fun t ↦ μ.real {x ∈ K | t ≤ f x}) := by
  have hbase := isAlphaConcaveOn_volumeReal_superlevel_of_concaveOn hK_conv hK_cpt hf_conc hM_mem
  have hmu : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul_of_innerRegular μ volume
  have hfun : (fun t ↦ μ.real {x ∈ K | t ≤ f x}) =
      fun t ↦ (Measure.addHaarScalarFactor μ volume : ℝ) *
        volume.real {x ∈ K | t ≤ f x} := funext fun t ↦ by
    rw [measureReal_def, measureReal_def]
    conv_lhs => rw [hmu]
    change ((Measure.addHaarScalarFactor μ volume : ℝ≥0∞) *
      volume {x ∈ K | t ≤ f x}).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  rw [hfun]
  exact hbase.const_mul (NNReal.coe_nonneg _)

/-- Measurability of $t \mapsto \mu_{\mathbb{R}}(\{x \in K \mid t \le f(x)\})$
when $\mu(K) < \infty$: it is antitone on $\mathbb{R}$, hence Borel measurable everywhere. -/
theorem measurable_measureReal_superlevel {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {K : Set E} (hK_fin : μ K ≠ ∞) (f : E → ℝ) :
    Measurable fun t : ℝ ↦ μ.real {x ∈ K | t ≤ f x} :=
  (show Antitone (fun t : ℝ ↦ μ.real {x ∈ K | t ≤ f x}) from fun _ _ hst ↦
    measureReal_mono (fun _ hx ↦ ⟨hx.1, hst.trans hx.2⟩)
      (ne_top_of_le_ne_top hK_fin (measure_mono fun _ h ↦ h.1))).measurable

end SublevelConcavity

section OneDimBerwald

/-- Integrability of $t \mapsto r t^{r-1} \varphi(t)$ on $(0, M]$ when $r > 0$ and $\varphi$ is
bounded and measurable on $(0, M]$. -/
private lemma integrableOn_Ioc_rpow_mul_of_bdd {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) M, |φ t| ≤ C) :
    IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) (Ioc 0 M) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  have hwt : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1)) (Ioc 0 M) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := M) (r := r - 1)
        (by linarith))).const_mul r
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ r * t ^ (r - 1) * φ t)
      (volume.restrict (Ioc 0 M)) :=
    ((measurable_const.mul (measurable_id.pow_const _)).mul hφ_meas).aestronglyMeasurable
  refine (hwt.const_mul (max C 0)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htn : 0 ≤ r * t ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htn]
  calc r * t ^ (r - 1) * |φ t|
      ≤ r * t ^ (r - 1) * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC t ht).trans (le_max_left _ _)) htn
    _ = max C 0 * (r * t ^ (r - 1)) := by ring

/-- **1D cone moment comparison for nonnegative $(1/n)$-concave functions on $[0, M]$,
positive exponent regime $0 < p \le q$**:
if $n \ge 1$ and $\varphi \colon \mathbb{R} \to \mathbb{R}$ is measurable and $(1/n)$-concave on
$[0, M]$ ($M > 0$) with $\varphi(0) > 0$ and $\varphi \ge 0$ on $[0, M]$, then for $0 < p \le q$
(assuming boundedness on $(0, M]$, e.g. from monotonicity or concavity),
$\bigl(\binom{n + q}{n}\,\varphi(0)^{-1} \int_0^M q t^{q - 1} \varphi(t)\,dt\bigr)^{1/q} \le
 \bigl(\binom{n + p}{n}\,\varphi(0)^{-1} \int_0^M p t^{p - 1} \varphi(t)\,dt\bigr)^{1/p}$. -/
theorem one_dim_berwald_pos {n : ℕ} (hn : 1 ≤ n) {p q M : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hM : 0 < M) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_conc : IsAlphaConcaveOn ((n : ℝ)⁻¹) (Icc (0 : ℝ) M) φ)
    (hφ_nn : ∀ t ∈ Icc (0 : ℝ) M, 0 ≤ φ t) (hφ0 : 0 < φ 0)
    (hφ_bdd : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) M, |φ t| ≤ C) :
    (realBinom n q * (φ 0)⁻¹ * ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t) ^ q⁻¹ ≤
      (realBinom n p * (φ 0)⁻¹ * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φ t) ^ p⁻¹ := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hbn_p : 0 < realBinom n p := realBinom_pos n (by linarith)
  have hbn_q : 0 < realBinom n q := realBinom_pos n (by linarith)
  let ψ : ℝ → ℝ := (Icc (0 : ℝ) M).indicator (fun t ↦ φ t / φ 0)
  have hψ_meas : Measurable ψ := (hφ_meas.div_const (φ 0)).indicator measurableSet_Icc
  have hψ0 : ψ 0 = 1 := by
    dsimp [ψ]
    rw [indicator_of_mem (left_mem_Icc.mpr hM.le), div_self hφ0.ne']
  have hψ_nn : ∀ t : ℝ, 0 ≤ ψ t := fun t ↦ by
    dsimp [ψ]
    by_cases ht : t ∈ Icc (0 : ℝ) M
    · rw [indicator_of_mem ht]; exact div_nonneg (hφ_nn t ht) hφ0.le
    · rw [indicator_of_notMem ht]
  have hψ_conc : IsAlphaConcaveOn ((n : ℝ)⁻¹) (Icc (0 : ℝ) M) ψ :=
    (hφ_conc.const_mul (inv_nonneg.mpr hφ0.le)).congr fun t ht ↦ by
      dsimp [ψ]; rw [indicator_of_mem ht, div_eq_mul_inv, mul_comm]
  have hψ_bdd : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) M, |ψ t| ≤ C := by
    obtain ⟨C, hC⟩ := hφ_bdd
    refine ⟨max C 0 / φ 0, fun t ht ↦ ?_⟩
    dsimp [ψ]
    rw [indicator_of_mem (Ioc_subset_Icc_self ht), abs_div, abs_of_pos hφ0]
    exact div_le_div_of_nonneg_right ((hC t ht).trans (le_max_left _ _)) hφ0.le
  have hint_fn : ∀ {r : ℝ} (hr : 0 < r),
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * ψ t) (Ioc 0 M) ∧
      ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * ψ t =
        (φ 0)⁻¹ * ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * φ t := fun {r} hr ↦ by
    have hint_φ : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) (Ioc 0 M) :=
      integrableOn_Ioc_rpow_mul_of_bdd hr hM.le hφ_meas hφ_bdd
    have hint_ψ : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * ψ t) (Ioc 0 M) :=
      integrableOn_Ioc_rpow_mul_of_bdd hr hM.le hψ_meas hψ_bdd
    refine ⟨hint_ψ, ?_⟩
    have hcongr : ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * ψ t =
        ∫ t in Ioc (0 : ℝ) M, (φ 0)⁻¹ * (r * t ^ (r - 1) * φ t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      dsimp [ψ]; rw [indicator_of_mem (Ioc_subset_Icc_self ht)]; ring
    rw [hcongr, integral_const_mul]
  obtain ⟨hint_ψp, hval_p⟩ := hint_fn hp
  obtain ⟨hint_ψq, hval_q⟩ := hint_fn hq
  rw [show realBinom n p * (φ 0)⁻¹ * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φ t =
      realBinom n p * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * ψ t by rw [mul_assoc, hval_p],
    show realBinom n q * (φ 0)⁻¹ * ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t =
      realBinom n q * ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * ψ t by rw [mul_assoc, hval_q]]
  set Ip : ℝ := ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * ψ t
  set Iq : ℝ := ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * ψ t
  have hIp_nn : 0 ≤ Ip := setIntegral_nonneg measurableSet_Ioc fun t ht ↦
    mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)) (hψ_nn t)
  have hIq_nn : 0 ≤ Iq := setIntegral_nonneg measurableSet_Ioc fun t ht ↦
    mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg ht.1.le _)) (hψ_nn t)
  rcases hIq_nn.eq_or_lt with hIq0 | hIq_pos
  · rw [← hIq0, mul_zero, Real.zero_rpow (inv_ne_zero hq.ne')]
    exact Real.rpow_nonneg (mul_nonneg hbn_p.le hIp_nn) _
  have hIp_pos : 0 < Ip := by
    by_contra hnp
    have hIp0 : Ip = 0 := le_antisymm (le_of_not_gt hnp) hIp_nn
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) M)), p * t ^ (p - 1) * ψ t = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ mul_nonneg
          (mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)) (hψ_nn t)) hint_ψp).mp hIp0
    have hae_q : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) M)), q * t ^ (q - 1) * ψ t = 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with t ht htp
      have hfac : p * t ^ (p - 1) ≠ 0 := mul_ne_zero hp.ne' (Real.rpow_pos_of_pos htp.1 _).ne'
      have hψt0 : ψ t = 0 := (mul_eq_zero.mp ht).resolve_left hfac
      simp [hψt0]
    have hIq0 : Iq = 0 := MeasureTheory.integral_eq_zero_of_ae hae_q
    linarith
  set m : ℝ := (realBinom n p * Ip) ^ p⁻¹
  have hm : 0 < m := Real.rpow_pos_of_pos (mul_pos hbn_p hIp_pos) _
  have hmp : m ^ p = realBinom n p * Ip :=
    Real.rpow_inv_rpow (mul_pos hbn_p hIp_pos).le hp.ne'
  let cone : ℝ → ℝ := fun t ↦ (Icc (0 : ℝ) m).indicator (fun t ↦ (1 - t / m) ^ n) t
  have hcone_nn : ∀ t : ℝ, 0 ≤ cone t := fun t ↦ by
    dsimp [cone]
    by_cases ht : t ∈ Icc (0 : ℝ) m
    · rw [indicator_of_mem ht]
      exact pow_nonneg (sub_nonneg.mpr ((div_le_one hm).mpr ht.2)) n
    · rw [indicator_of_notMem ht]
  have hcone_int : ∀ {r : ℝ} (hr : 0 < r),
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * cone t) (Ioi 0) ∧
      realBinom n r * ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * cone t = m ^ r := fun {r} hr ↦ by
    have hbdd : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) m, |cone t| ≤ C := ⟨1, fun t ht ↦ by
      dsimp [cone]
      rw [indicator_of_mem (Ioc_subset_Icc_self ht), abs_of_nonneg
        (pow_nonneg (sub_nonneg.mpr ((div_le_one hm).mpr ht.2)) n)]
      exact pow_le_one₀ (sub_nonneg.mpr ((div_le_one hm).mpr ht.2))
        (sub_le_self _ (div_nonneg ht.1.le hm.le))⟩
    have hmeas_c : Measurable cone :=
      ((measurable_const.sub (measurable_id.div_const m)).pow_const n).indicator measurableSet_Icc
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * cone t) (Ioc 0 m) :=
      integrableOn_Ioc_rpow_mul_of_bdd hr hm.le hmeas_c hbdd
    have hint_ioi : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * cone t) (Ioi 0) := by
      have hsupp : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * cone t) =
          (Ioc (0 : ℝ) m).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * cone t) := by
        ext t
        by_cases ht0 : 0 < t
        · by_cases htm : t ≤ m
          · simp [mem_Ioi.mpr ht0, show t ∈ Ioc (0 : ℝ) m from ⟨ht0, htm⟩]
          · simp only [indicator_of_mem (mem_Ioi.mpr ht0),
              indicator_of_notMem (show t ∉ Ioc (0 : ℝ) m from fun h ↦ htm h.2),
              indicator_of_notMem (show t ∉ Icc (0 : ℝ) m from fun h ↦ htm h.2), cone, mul_zero]
        · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
            indicator_of_notMem (show t ∉ Ioc (0 : ℝ) m from fun h ↦ ht0 h.1)]
      rw [← integrable_indicator_iff measurableSet_Ioi, hsupp,
        integrable_indicator_iff measurableSet_Ioc]
      exact hint_ioc
    refine ⟨hint_ioi, ?_⟩
    have heq_cone : (fun t : ℝ ↦ r * t ^ (r - 1) * cone t) =
        fun t ↦ (Icc (0 : ℝ) m).indicator (fun t ↦ r * t ^ (r - 1) * (1 - t / m) ^ n) t := by
      ext t
      by_cases ht : t ∈ Icc (0 : ℝ) m <;> simp [cone, ht]
    rw [heq_cone, realBinom_mul_integral_scaled_cone n hr hm]
  obtain ⟨hint_cp, hval_cp⟩ := hcone_int hp
  obtain ⟨hint_cq, hval_cq⟩ := hcone_int hq
  set S : ℝ := sSup (Icc (0 : ℝ) M ∩ Function.support ψ)
  have hS_bdd : BddAbove (Icc (0 : ℝ) M ∩ Function.support ψ) := ⟨M, fun _ h ↦ h.1.2⟩
  have h0_mem_supp : (0 : ℝ) ∈ Icc (0 : ℝ) M ∩ Function.support ψ :=
    ⟨left_mem_Icc.mpr hM.le, by rw [Function.mem_support, hψ0]; exact one_ne_zero⟩
  have hS_le_M : S ≤ M := csSup_le ⟨0, h0_mem_supp⟩ fun _ h ↦ h.1.2
  have hψ_out_S : ∀ t : ℝ, S < t → ψ t = 0 := fun t ht ↦ by
    by_cases htM : t ∈ Icc (0 : ℝ) M
    · by_contra hne
      exact not_lt_of_ge (le_csSup hS_bdd ⟨htM, hne⟩) ht
    · dsimp [ψ]; exact indicator_of_notMem htM _
  have hS_pos : 0 < S := by
    by_contra hnp
    have hS0 : S ≤ 0 := not_lt.mp hnp
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) M)), p * t ^ (p - 1) * ψ t = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hψ_out_S t (hS0.trans_lt ht.1), mul_zero]
    have hIp0 : Ip = 0 := MeasureTheory.integral_eq_zero_of_ae hae
    linarith
  have hψ_pos_Ico : ∀ t ∈ Ico (0 : ℝ) S, 0 < ψ t := fun t ht ↦ by
    obtain ⟨u, hu, htu⟩ := (lt_csSup_iff hS_bdd ⟨0, h0_mem_supp⟩).mp ht.2
    have hu_pos : 0 < ψ u := lt_of_le_of_ne (hψ_nn u) (Ne.symm hu.2)
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [hψ0]; exact one_pos
    · have hu_pos_t : 0 < u := ht0.trans htu
      set lam : ℝ := t / u
      have hlam0 : 0 ≤ lam := div_nonneg ht.1 hu_pos_t.le
      have hlam1 : lam ≤ 1 := (div_le_one hu_pos_t).mpr htu.le
      have hpos := hψ_conc.apply_pos_of_pos (left_mem_Icc.mpr hM.le) hu.1
        (by rw [hψ0]; exact one_pos) hu_pos (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
      rwa [smul_zero, zero_add, smul_eq_mul,
        show lam * u = t by dsimp [lam]; field_simp [hu_pos_t.ne']] at hpos
  have hIq_le_cone : realBinom n q * Iq ≤ m ^ q := by
    have hψ_supp_eq : ∀ {r : ℝ},
        (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * ψ t) =
          (Ioc (0 : ℝ) M).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * ψ t) := fun {r} ↦ by
      ext t
      by_cases ht0 : 0 < t
      · by_cases htM : t ≤ M
        · simp [mem_Ioi.mpr ht0, show t ∈ Ioc (0 : ℝ) M from ⟨ht0, htM⟩]
        · simp [indicator_of_mem (mem_Ioi.mpr ht0),
            indicator_of_notMem (show t ∉ Ioc (0 : ℝ) M from fun h ↦ htM h.2),
            indicator_of_notMem (show t ∉ Icc (0 : ℝ) M from fun h ↦ htM h.2), ψ]
      · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
          indicator_of_notMem (show t ∉ Ioc (0 : ℝ) M from fun h ↦ ht0 h.1)]
    have hint_ψp_Ioi : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * ψ t) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi, hψ_supp_eq,
        integrable_indicator_iff measurableSet_Ioc]
      exact hint_ψp
    have hint_ψq_Ioi : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * ψ t) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi, hψ_supp_eq,
        integrable_indicator_iff measurableSet_Ioc]
      exact hint_ψq
    have hIp_Ioi : ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * ψ t = Ip := by
      rw [← integral_indicator measurableSet_Ioi, hψ_supp_eq, integral_indicator measurableSet_Ioc]
    have hIq_Ioi : ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * ψ t = Iq := by
      rw [← integral_indicator measurableSet_Ioi, hψ_supp_eq, integral_indicator measurableSet_Ioc]
    have hdiff_p : ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * (ψ t - cone t) = 0 := by
      have hsub : (fun t : ℝ ↦ p * t ^ (p - 1) * (ψ t - cone t)) =
          fun t ↦ p * t ^ (p - 1) * ψ t - p * t ^ (p - 1) * cone t := by ext t; ring
      have hc_eq : ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) * cone t = Ip := by
        have h1 := hval_cp
        rw [hmp] at h1
        exact mul_left_cancel₀ hbn_p.ne' h1
      rw [hsub, integral_sub hint_ψp_Ioi hint_cp, hIp_Ioi, hc_eq, sub_self]
    suffices hIq_raw : ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * ψ t ≤
        ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * cone t by
      rw [hIq_Ioi] at hIq_raw
      calc realBinom n q * Iq ≤ realBinom n q * ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * cone t :=
            mul_le_mul_of_nonneg_left hIq_raw hbn_q.le
        _ = m ^ q := hval_cq
    by_cases hmS : m ≤ S
    · have hge_all : ∀ t ∈ Ioi (0 : ℝ), cone t ≤ ψ t := fun t ht ↦ by
        by_cases htm : t < m
        · have ht_pos : 0 < t := mem_Ioi.mp ht
          have hlo : 1 - t / m ≤ ψ t ^ (n : ℝ)⁻¹ := by
            refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
            have hlim : Tendsto (fun u : ℝ ↦ 1 - t / u) (𝓝[<] m) (𝓝 (1 - t / m)) := by
              have hc : ContinuousAt (fun u : ℝ ↦ 1 - t / u) m :=
                continuousAt_const.sub (continuousAt_const.div continuousAt_id hm.ne')
              exact hc.continuousWithinAt.tendsto
            have hev : ∀ᶠ u in 𝓝[<] m, 1 - t / u ≤ ψ t ^ (n : ℝ)⁻¹ := by
              filter_upwards [Ioo_mem_nhdsLT htm] with u hu
              have hu_pos : 0 < u := ht_pos.trans hu.1
              have huS : u < S := hu.2.trans_le hmS
              have hψu : 0 < ψ u := hψ_pos_Ico u ⟨hu_pos.le, huS⟩
              have hu_mem : u ∈ Icc (0 : ℝ) M := ⟨hu_pos.le, huS.le.trans hS_le_M⟩
              set lam : ℝ := t / u
              have hlam0 : 0 ≤ lam := div_nonneg ht_pos.le hu_pos.le
              have hlam1 : lam ≤ 1 := (div_le_one hu_pos).mpr hu.1.le
              have hcc := hψ_conc.apply_rpow_le (left_mem_Icc.mpr hM.le) hu_mem
                (by rw [hψ0]; exact one_pos) hψu (sub_nonneg.mpr hlam1) hlam0
                (sub_add_cancel 1 lam)
              rw [smul_zero, zero_add, smul_eq_mul,
                show lam * u = t by dsimp [lam]; field_simp [hu_pos.ne'],
                hψ0, Real.one_rpow, mul_one] at hcc
              have h1 : 1 - t / u ≤ (1 - lam) + lam * ψ u ^ (n : ℝ)⁻¹ := by
                have h2 : 0 ≤ lam * ψ u ^ (n : ℝ)⁻¹ :=
                  mul_nonneg hlam0 (Real.rpow_nonneg hψu.le _)
                dsimp [lam]; linarith
              exact h1.trans hcc
            exact (le_of_tendsto hlim hev).trans' (le_of_lt hr)
          have hrpow : (1 - t / m) ^ n ≤ (ψ t ^ (n : ℝ)⁻¹) ^ n :=
            pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hm).mpr htm.le)) hlo n
          rw [← Real.rpow_natCast (ψ t ^ (n : ℝ)⁻¹) n,
            ← Real.rpow_mul (hψ_nn t), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one] at hrpow
          simpa [cone, indicator_of_mem (show t ∈ Icc (0 : ℝ) m from ⟨ht_pos.le, htm.le⟩)]
            using hrpow
        · have hcone0 : cone t = 0 := by
            dsimp [cone]
            rcases eq_or_lt_of_le (not_lt.mp htm) with rfl | hgt
            · rw [indicator_of_mem (right_mem_Icc.mpr hm.le), div_self hm.ne', sub_self,
                zero_pow (by omega)]
            · exact indicator_of_notMem (fun (h : t ∈ Icc (0 : ℝ) m) ↦ not_lt_of_ge h.2 hgt) _
          rw [hcone0]
          exact hψ_nn t
      have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          p * t ^ (p - 1) * (ψ t - cone t) = 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg
            (mul_nonneg hp.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
            (sub_nonneg.mpr (hge_all t ht)))
          ((hint_ψp_Ioi.sub hint_cp).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
            simp only [Pi.sub_apply]; ring))).mp hdiff_p
      have hae_q : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          q * t ^ (q - 1) * ψ t = q * t ^ (q - 1) * cone t := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht htp
        have hfac : p * t ^ (p - 1) ≠ 0 :=
          mul_ne_zero hp.ne' (Real.rpow_pos_of_pos (mem_Ioi.mp htp) _).ne'
        have hψt : ψ t = cone t := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hfac)
        rw [hψt]
      exact (integral_congr_ae hae_q).le
    · push Not at hmS
      let T : Set ℝ := {t : ℝ | t ∈ Ioo (0 : ℝ) S ∧ ψ t < cone t}
      have hT_bdd : BddBelow T := ⟨0, fun _ h ↦ h.1.1.le⟩
      by_cases hT : T.Nonempty
      · set t_star : ℝ := sInf T
        have ht_star_nn : 0 ≤ t_star := Real.sInf_nonneg fun _ ht ↦ ht.1.1.le
        have ht_star_le_S : t_star ≤ S := by
          obtain ⟨s, hs⟩ := hT
          exact (csInf_le hT_bdd hs).trans hs.1.2.le
        have hge_below : ∀ t ∈ Ioo (0 : ℝ) t_star, cone t ≤ ψ t := fun t ht ↦ by
          by_contra hbad
          push Not at hbad
          exact not_lt_of_ge (csInf_le hT_bdd ⟨⟨ht.1, ht.2.trans_le ht_star_le_S⟩, hbad⟩) ht.2
        have hle_above : ∀ t ∈ Ioi t_star, t ≠ S → ψ t ≤ cone t := fun t ht htne ↦ by
          rcases lt_or_gt_of_ne htne with htS | hgt
          · obtain ⟨s, hsT, hst⟩ := (csInf_lt_iff hT_bdd hT).mp ht
            by_contra hbad
            push Not at hbad
            have ht_pos : 0 < t := hsT.1.1.trans hst
            have ht_mem : t ∈ Icc (0 : ℝ) M := ⟨ht_pos.le, htS.le.trans hS_le_M⟩
            have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) M := left_mem_Icc.mpr hM.le
            have hsm : s ≤ m := hsT.1.2.le.trans hmS.le
            have htm : t ≤ m := htS.le.trans hmS.le
            have hψt_pos : 0 < ψ t := hψ_pos_Ico t ⟨ht_pos.le, htS⟩
            set lam : ℝ := s / t
            have hlam0 : 0 ≤ lam := div_nonneg hsT.1.1.le ht_pos.le
            have hlam1 : lam ≤ 1 := (div_le_one ht_pos).mpr hst.le
            have hcc := hψ_conc.apply_rpow_le h0_mem ht_mem (by rw [hψ0]; exact one_pos) hψt_pos
              (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
            rw [smul_zero, zero_add, smul_eq_mul,
              show lam * t = s by dsimp [lam]; field_simp [ht_pos.ne'],
              hψ0, Real.one_rpow, mul_one] at hcc
            have hcone_t : cone t = (1 - t / m) ^ n := by
              dsimp [cone]; exact indicator_of_mem (show t ∈ Icc (0 : ℝ) m from ⟨ht_pos.le, htm⟩) _
            have hcone_s : cone s = (1 - s / m) ^ n := by
              dsimp [cone]
              exact indicator_of_mem (show s ∈ Icc (0 : ℝ) m from ⟨hsT.1.1.le, hsm⟩) _
            rw [hcone_t] at hbad
            have hcs : ψ s < (1 - s / m) ^ n := hcone_s ▸ hsT.2
            have hlin_t : 1 - t / m < ψ t ^ (n : ℝ)⁻¹ := by
              have h1 := Real.rpow_lt_rpow
                (pow_nonneg (sub_nonneg.mpr ((div_le_one hm).mpr htm)) n) hbad hα_pos
              rwa [← Real.rpow_natCast (1 - t / m) n, ← Real.rpow_mul
                (sub_nonneg.mpr ((div_le_one hm).mpr htm)), mul_inv_cancel₀ hn_pos.ne',
                Real.rpow_one] at h1
            have hlin_s : ψ s ^ (n : ℝ)⁻¹ < 1 - s / m := by
              have h1 := Real.rpow_lt_rpow (hψ_nn s) hcs hα_pos
              rwa [← Real.rpow_natCast (1 - s / m) n, ← Real.rpow_mul
                (sub_nonneg.mpr ((div_le_one hm).mpr hsm)), mul_inv_cancel₀ hn_pos.ne',
                Real.rpow_one] at h1
            have hlin_comb : (1 - lam) + lam * (1 - t / m) = 1 - s / m := by
              dsimp [lam]; field_simp [ht_pos.ne', hm.ne']; ring
            have hlt_comb : 1 - s / m < (1 - lam) + lam * ψ t ^ (n : ℝ)⁻¹ := by
              rw [← hlin_comb]
              exact add_lt_add_right (mul_lt_mul_of_pos_left hlin_t (div_pos hsT.1.1 ht_pos))
                (1 - lam)
            linarith
          · rw [hψ_out_S t hgt]; exact hcone_nn t
        have hS_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ S := by
          rw [ae_iff]
          exact measure_mono_null (fun x hx ↦ not_not.mp hx) (measure_singleton S)
        rcases ht_star_nn.eq_or_lt with ht0 | ht_star_pos
        · have hle_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
              q * t ^ (q - 1) * ψ t ≤ q * t ^ (q - 1) * cone t := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi, hS_ae] with t ht htne
            have ht' : t ∈ Ioi t_star := by simpa [← ht0] using ht
            exact mul_le_mul_of_nonneg_left (hle_above t ht' htne)
              (mul_nonneg hq.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
          exact integral_mono_ae hint_ψq_Ioi hint_cq hle_ae
        · set c : ℝ := (q / p) * t_star ^ (q - p)
          have hc : 0 ≤ c := by positivity
          have hdiff_q_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
              q * t ^ (q - 1) * (ψ t - cone t) ≤ c * (p * t ^ (p - 1) * (ψ t - cone t)) := by
            have hne : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ t_star := by
              rw [ae_iff]
              exact measure_mono_null (fun x hx ↦ not_not.mp hx) (measure_singleton t_star)
            filter_upwards [ae_restrict_mem measurableSet_Ioi, hne, hS_ae] with t ht htne htS
            have ht_pos : 0 < t := mem_Ioi.mp ht
            rcases lt_or_gt_of_ne htne with hlt | hgt
            · have hfn : 0 ≤ ψ t - cone t := sub_nonneg.mpr (hge_below t ⟨ht_pos, hlt⟩)
              have hpow : t ^ (q - 1) ≤ t_star ^ (q - p) * t ^ (p - 1) := by
                rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
                  rw [← Real.rpow_add ht_pos]; congr 1; ring]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow ht_pos.le hlt.le (sub_nonneg.mpr hpq))
                  (Real.rpow_nonneg ht_pos.le _)
              have hfac : q * t ^ (q - 1) ≤ c * (p * t ^ (p - 1)) := by
                calc q * t ^ (q - 1) ≤ q * (t_star ^ (q - p) * t ^ (p - 1)) :=
                      mul_le_mul_of_nonneg_left hpow hq.le
                  _ = c * (p * t ^ (p - 1)) := by dsimp [c]; field_simp [hp.ne']
              exact (mul_le_mul_of_nonneg_right hfac hfn).trans_eq (mul_assoc _ _ _)
            · have hfn : ψ t - cone t ≤ 0 := sub_nonpos.mpr (hle_above t hgt htS)
              have hpow : t_star ^ (q - p) * t ^ (p - 1) ≤ t ^ (q - 1) := by
                rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
                  rw [← Real.rpow_add ht_pos]; congr 1; ring]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow ht_star_pos.le hgt.le (sub_nonneg.mpr hpq))
                  (Real.rpow_nonneg ht_pos.le _)
              have hfac : c * (p * t ^ (p - 1)) ≤ q * t ^ (q - 1) := by
                calc c * (p * t ^ (p - 1)) = q * (t_star ^ (q - p) * t ^ (p - 1)) := by
                      dsimp [c]; field_simp [hp.ne']
                  _ ≤ q * t ^ (q - 1) := mul_le_mul_of_nonneg_left hpow hq.le
              nlinarith
          have hint_diff_p : IntegrableOn
              (fun t : ℝ ↦ c * (p * t ^ (p - 1) * (ψ t - cone t))) (Ioi 0) :=
            ((hint_ψp_Ioi.sub hint_cp).congr (ae_restrict_of_forall_mem measurableSet_Ioi
              fun t _ ↦ by simp only [Pi.sub_apply]; ring)).const_mul c
          have hint_diff_q : IntegrableOn
              (fun t : ℝ ↦ q * t ^ (q - 1) * (ψ t - cone t)) (Ioi 0) :=
            (hint_ψq_Ioi.sub hint_cq).congr (ae_restrict_of_forall_mem measurableSet_Ioi
              fun t _ ↦ by simp only [Pi.sub_apply]; ring)
          have hle_int := integral_mono_ae hint_diff_q hint_diff_p hdiff_q_bound
          rw [integral_const_mul, hdiff_p, mul_zero] at hle_int
          have hsub : (fun t ↦ q * t ^ (q - 1) * (ψ t - cone t)) =
              fun t ↦ q * t ^ (q - 1) * ψ t - q * t ^ (q - 1) * cone t := by ext t; ring
          rw [hsub, integral_sub hint_ψq_Ioi hint_cq, sub_nonpos] at hle_int
          exact hle_int
      · have hge_below : ∀ t ∈ Ioo (0 : ℝ) S, cone t ≤ ψ t := fun t ht ↦ by
          by_contra hbad
          push Not at hbad
          exact hT ⟨t, ht, hbad⟩
        have hle_above : ∀ t ∈ Ioi S, ψ t ≤ cone t := fun t ht ↦ by
          rw [hψ_out_S t ht]; exact hcone_nn t
        set c : ℝ := (q / p) * S ^ (q - p)
        have hc : 0 ≤ c := by positivity
        have hdiff_q_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
            q * t ^ (q - 1) * (ψ t - cone t) ≤ c * (p * t ^ (p - 1) * (ψ t - cone t)) := by
          have hS_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ S := by
            rw [ae_iff]
            exact measure_mono_null (fun x hx ↦ not_not.mp hx) (measure_singleton S)
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hS_ae] with t ht htS
          have ht_pos : 0 < t := mem_Ioi.mp ht
          rcases lt_or_gt_of_ne htS with hlt | hgt
          · have hfn : 0 ≤ ψ t - cone t := sub_nonneg.mpr (hge_below t ⟨ht_pos, hlt⟩)
            have hpow : t ^ (q - 1) ≤ S ^ (q - p) * t ^ (p - 1) := by
              rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
                rw [← Real.rpow_add ht_pos]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow ht_pos.le hlt.le (sub_nonneg.mpr hpq))
                (Real.rpow_nonneg ht_pos.le _)
            have hfac : q * t ^ (q - 1) ≤ c * (p * t ^ (p - 1)) := by
              calc q * t ^ (q - 1) ≤ q * (S ^ (q - p) * t ^ (p - 1)) :=
                    mul_le_mul_of_nonneg_left hpow hq.le
                _ = c * (p * t ^ (p - 1)) := by dsimp [c]; field_simp [hp.ne']
            exact (mul_le_mul_of_nonneg_right hfac hfn).trans_eq (mul_assoc _ _ _)
          · have hfn : ψ t - cone t ≤ 0 := sub_nonpos.mpr (hle_above t hgt)
            have hpow : S ^ (q - p) * t ^ (p - 1) ≤ t ^ (q - 1) := by
              rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
                rw [← Real.rpow_add ht_pos]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hS_pos.le hgt.le (sub_nonneg.mpr hpq))
                (Real.rpow_nonneg ht_pos.le _)
            have hfac : c * (p * t ^ (p - 1)) ≤ q * t ^ (q - 1) := by
              calc c * (p * t ^ (p - 1)) = q * (S ^ (q - p) * t ^ (p - 1)) := by
                    dsimp [c]; field_simp [hp.ne']
                _ ≤ q * t ^ (q - 1) := mul_le_mul_of_nonneg_left hpow hq.le
            nlinarith
        have hint_diff_p : IntegrableOn
            (fun t : ℝ ↦ c * (p * t ^ (p - 1) * (ψ t - cone t))) (Ioi 0) :=
          ((hint_ψp_Ioi.sub hint_cp).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
            simp only [Pi.sub_apply]; ring)).const_mul c
        have hint_diff_q : IntegrableOn
            (fun t : ℝ ↦ q * t ^ (q - 1) * (ψ t - cone t)) (Ioi 0) :=
          (hint_ψq_Ioi.sub hint_cq).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
            simp only [Pi.sub_apply]; ring)
        have hle_int := integral_mono_ae hint_diff_q hint_diff_p hdiff_q_bound
        rw [integral_const_mul, hdiff_p, mul_zero] at hle_int
        have hsub : (fun t ↦ q * t ^ (q - 1) * (ψ t - cone t)) =
            fun t ↦ q * t ^ (q - 1) * ψ t - q * t ^ (q - 1) * cone t := by ext t; ring
        rw [hsub, integral_sub hint_ψq_Ioi hint_cq, sub_nonpos] at hle_int
        exact hle_int
  have hrpow := Real.rpow_le_rpow (mul_nonneg hbn_q.le hIq_nn) hIq_le_cone (inv_nonneg.mpr hq.le)
  rwa [← Real.rpow_mul hm.le, mul_inv_cancel₀ hq.ne', Real.rpow_one] at hrpow

/-- **Layer-cake formula for $f^r$ on a finite-measure set $K$** ($r > 0$):
if $K \subseteq E$ has $\mu(K) < \infty$ and $f \colon E \to \mathbb{R}$ is measurable on $K$ with
$0 \le f(x) \le M$ on $K$, then
$\int_K f(x)^r\,\mathrm{d}\mu(x) =
 \int_{(0, M]} r t^{r-1} \mu_{\mathbb{R}}(\{x \in K \mid t \le f(x)\})\,\mathrm{d}t$. -/
theorem setIntegral_rpow_eq_integral_Ioc_superlevel
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {K : Set E} (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ∞)
    {f : E → ℝ} (hf_meas : AEMeasurable f (μ.restrict K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ x ∈ K, f x ≤ M)
    {r : ℝ} (hr : 0 < r) :
    ∫ x in K, f x ^ r ∂μ =
      ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * μ.real {x ∈ K | t ≤ f x} := by
  let μK : Measure E := μ.restrict K
  have : IsFiniteMeasure μK := ⟨by simp [μK, hK_fin.lt_top]⟩
  have hf_nn_ae : 0 ≤ᵐ[μK] f := ae_restrict_of_forall_mem hK_meas hf_nn
  have hg_intble : ∀ t > 0, IntervalIntegrable (fun s : ℝ ↦ r * s ^ (r - 1)) volume 0 t :=
    fun t _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul r
  have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ r * t ^ (r - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hr.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul μK hf_nn_ae hf_meas hg_intble hg_nn
  have hL_eq : ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..f x, r * t ^ (r - 1)) ∂μK =
      ∫⁻ x in K, ENNReal.ofReal (f x ^ r) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf_nn_ae] with x (hfx : 0 ≤ f x)
    rcases hfx.eq_or_lt with h0 | hpos
    · rw [← h0, intervalIntegral.integral_same, Real.zero_rpow hr.ne']
    · rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)),
        show r - 1 + 1 = r by ring, Real.zero_rpow hr.ne', sub_zero,
        mul_div_cancel₀ _ hr.ne']
  have hR_eq : ∫⁻ t in Ioi (0 : ℝ), μK {x | t ≤ f x} * ENNReal.ofReal (r * t ^ (r - 1)) =
      ∫⁻ t in Ioc (0 : ℝ) M, ENNReal.ofReal (r * t ^ (r - 1) * μ.real {x ∈ K | t ≤ f x}) := by
    have hsupp : ∫⁻ t in Ioi (0 : ℝ), μK {x | t ≤ f x} * ENNReal.ofReal (r * t ^ (r - 1)) =
        ∫⁻ t in Ioc (0 : ℝ) M, μK {x | t ≤ f x} * ENNReal.ofReal (r * t ^ (r - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : 0 < t
      · by_cases htM : t ≤ M
        · simp [mem_Ioi.mpr ht0, show t ∈ Ioc (0 : ℝ) M from ⟨ht0, htM⟩]
        · push Not at htM
          have hempty : {x ∈ K | t ≤ f x} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
            not_le_of_gt htM (hx.2.trans (hf_le x hx.1))
          have hμ0 : μK {x | t ≤ f x} = 0 := by
            rw [Measure.restrict_apply₀' hK_meas.nullMeasurableSet]
            simp only [show {x | t ≤ f x} ∩ K = {x ∈ K | t ≤ f x} by ext; simp [and_comm],
              hempty, measure_empty]
          rw [indicator_of_mem (mem_Ioi.mpr ht0),
            indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) M) ↦ not_le_of_gt htM h.2),
            hμ0, zero_mul]
      · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
          indicator_of_notMem (show t ∉ Ioc (0 : ℝ) M from fun h ↦ ht0 h.1)]
    rw [hsupp]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hK_eq : μK {x | t ≤ f x} = μ {x ∈ K | t ≤ f x} := by
      rw [Measure.restrict_apply₀' hK_meas.nullMeasurableSet]
      simp only [show {x | t ≤ f x} ∩ K = {x ∈ K | t ≤ f x} by ext; simp [and_comm]]
    have hfin_t : μ {x ∈ K | t ≤ f x} ≠ ∞ :=
      ne_top_of_le_ne_top hK_fin (measure_mono fun _ h ↦ h.1)
    rw [hK_eq, ← ENNReal.ofReal_toReal hfin_t, ← measureReal_def,
      ← ENNReal.ofReal_mul measureReal_nonneg, mul_comm]
  have hint_L : IntegrableOn (fun x ↦ f x ^ r) K μ := by
    have hmeas_pow : AEStronglyMeasurable (fun x ↦ f x ^ r) μK :=
      (hf_meas.pow_const r).aestronglyMeasurable
    refine (integrableOn_const (hs := hK_fin) (C := M ^ r)).mono' hmeas_pow ?_
    filter_upwards [ae_restrict_mem hK_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf_nn x hx) _)]
    exact Real.rpow_le_rpow (hf_nn x hx) (hf_le x hx) hr.le
  have hint_R : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * μ.real {x ∈ K | t ≤ f x})
      (Ioc 0 M) :=
    integrableOn_Ioc_rpow_mul_of_bdd hr hM (measurable_measureReal_superlevel μ hK_fin f)
      ⟨μ.real K, fun t _ ↦ by
        rw [abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (fun _ h ↦ h.1) hK_fin⟩
  have hofReal_eq : ENNReal.ofReal (∫ x in K, f x ^ r ∂μ) =
      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * μ.real {x ∈ K | t ≤ f x}) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_L
        (ae_restrict_of_forall_mem hK_meas fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) _),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_R
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)) measureReal_nonneg)]
    rw [← hL_eq, hlc, hR_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg hK_meas fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) _)
    (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)) measureReal_nonneg)).mp
    hofReal_eq

/-- Every nonnegative concave function on a bounded convex set $K$ with positive volume in a
finite-dimensional normed space is automatically bounded above on $K$ (no continuity needed!). -/
private lemma exists_upper_bound_of_concaveOn_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, f x ≤ M := by
  have hint_ne : (interior K).Nonempty := by
    by_contra hemp
    have hemp' : interior K = ∅ := not_nonempty_iff_eq_empty.mp hemp
    have hK_eq_front : K ⊆ frontier K := fun x hx ↦
      ⟨subset_closure hx, by rw [hemp']; exact notMem_empty x⟩
    have hzero : volume K = 0 :=
      measure_mono_null hK_eq_front (hK_conv.addHaar_frontier volume)
    have hvol0 : volume.real K = 0 := by rw [measureReal_def, hzero, ENNReal.toReal_zero]
    linarith
  obtain ⟨x₀, hx₀⟩ := hint_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hx₀K : x₀ ∈ K := interior_subset hx₀
  obtain ⟨R, hR_pos, hR_bnd⟩ : ∃ R > 0, ∀ y ∈ K, ‖y - x₀‖ ≤ R := by
    obtain ⟨C, hC⟩ := hK_cpt.isBounded.exists_norm_le
    refine ⟨max (C + ‖x₀‖) 1, by positivity, fun y hy ↦ ?_⟩
    calc ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
      _ ≤ C + ‖x₀‖ := by linarith [hC y hy]
      _ ≤ max (C + ‖x₀‖) 1 := le_max_left _ _
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  refine ⟨(1 + R / (r / 2)) * f x₀, mul_nonneg (by positivity) (hf_nn x₀ hx₀K), fun y hy ↦ ?_⟩
  rcases eq_or_ne y x₀ with hyx | hyx₀
  · rw [hyx]
    calc f x₀ = 1 * f x₀ := (one_mul _).symm
      _ ≤ (1 + R / (r / 2)) * f x₀ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hf_nn x₀ hx₀K)
  · have hd_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.mpr hyx₀.symm
    let z : E := x₀ + ((r / 2) / ‖x₀ - y‖) • (x₀ - y)
    have hz_ball : z ∈ Metric.ball x₀ r := by
      have hzsub : z - x₀ = ((r / 2) / ‖x₀ - y‖) • (x₀ - y) := add_sub_cancel_left _ _
      rw [Metric.mem_ball, dist_eq_norm, hzsub, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd_pos.ne']
      linarith
    have hzK : z ∈ K := hr_sub hz_ball
    set lam : ℝ := (r / 2) / (‖x₀ - y‖ + r / 2)
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt : lam < 1 := (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ hd_pos)
    have hcomb : lam • y + (1 - lam) • z = x₀ := by
      have hden : ‖x₀ - y‖ + r / 2 ≠ 0 := by positivity
      have h1lam : 1 - lam = ‖x₀ - y‖ / (‖x₀ - y‖ + r / 2) := by
        dsimp [lam]; field_simp [hden]; ring
      dsimp [z]
      rw [h1lam, smul_add, smul_smul]
      have hmul : (‖x₀ - y‖ / (‖x₀ - y‖ + r / 2)) * ((r / 2) / ‖x₀ - y‖) = lam := by
        dsimp [lam]; field_simp [hden, hd_pos.ne']
      rw [hmul]
      have hsum : lam • y + ((‖x₀ - y‖ / (‖x₀ - y‖ + r / 2)) • x₀ + lam • (x₀ - y)) =
          (lam + ‖x₀ - y‖ / (‖x₀ - y‖ + r / 2)) • x₀ := by module
      rw [hsum, ← h1lam, add_sub_cancel, one_smul]
    have hconc := hf_conc.2 hy hzK hlam_pos.le (sub_nonneg.mpr hlam_lt.le) (add_sub_cancel _ _)
    rw [hcomb] at hconc
    have hlo : lam * f y ≤ f x₀ := by
      have h0 : 0 ≤ (1 - lam) • f z := smul_nonneg (sub_nonneg.mpr hlam_lt.le) (hf_nn z hzK)
      simpa only [smul_eq_mul] using le_trans (le_add_of_nonneg_right h0) hconc
    have hinv_le : lam⁻¹ ≤ 1 + R / (r / 2) := by
      dsimp [lam]
      rw [inv_div, add_div, div_self hr2_pos.ne', add_comm]
      have hnorm : ‖x₀ - y‖ ≤ R := by rw [norm_sub_rev]; exact hR_bnd y hy
      exact add_le_add_right (div_le_div_of_nonneg_right hnorm hr2_pos.le) 1
    calc f y = lam⁻¹ * (lam * f y) := by rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      _ ≤ lam⁻¹ * f x₀ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlam_pos.le)
      _ ≤ (1 + R / (r / 2)) * f x₀ := mul_le_mul_of_nonneg_right hinv_le (hf_nn x₀ hx₀K)

/-- **Continuous Berwald's inequality** ($0 < p \le q$, finite-dimensional compact convex body $K$):
if $K \subseteq E$ is compact and convex with $0 < \mathrm{vol}_{\mathbb{R}}(K)$ in a nontrivial
finite-dimensional real inner product space $E$ of dimension $n = \dim_{\mathbb{R}} E$, and
$f \colon E \to \mathbb{R}$ is measurable on $K$, nonnegative and concave on $K$, then for any
$0 < p \le q$,
\[
  \left(\binom{n + q}{n}\,\frac{1}{|K|} \int_K f(x)^q\,\mathrm{d}x\right)^{1/q}
  \le \left(\binom{n + p}{n}\,\frac{1}{|K|} \int_K f(x)^p\,\mathrm{d}x\right)^{1/p}.
\] -/
theorem berwald_integral_rpow_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_meas : AEMeasurable f (volume.restrict K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (realBinom (Module.finrank ℝ E) q * (volume.real K)⁻¹ * ∫ x in K, f x ^ q) ^ q⁻¹ ≤
      (realBinom (Module.finrank ℝ E) p * (volume.real K)⁻¹ * ∫ x in K, f x ^ p) ^ p⁻¹ := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hK_fin : volume K ≠ ∞ := hK_cpt.measure_lt_top.ne
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  obtain ⟨B, hB_nn, hB_le⟩ :=
    exists_upper_bound_of_concaveOn_nonneg hK_conv hK_cpt hK_pos hf_nn hf_conc
  let φ : ℝ → ℝ := fun t ↦ volume.real {x ∈ K | t ≤ f x}
  have hφ_meas : Measurable φ := measurable_measureReal_superlevel volume hK_fin f
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun _ ↦ measureReal_nonneg
  have hφ0 : 0 < φ 0 := by
    have heq : {x ∈ K | (0 : ℝ) ≤ f x} = K := by
      ext x; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hf_nn x hx⟩⟩
    simpa [φ, heq] using hK_pos
  have hφ_bdd : ∀ (M : ℝ), ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) M, |φ t| ≤ C := fun _ ↦
    ⟨volume.real K, fun _ _ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (fun _ h ↦ h.1) hK_fin⟩
  let S : Set ℝ := {t : ℝ | ∃ x ∈ K, t ≤ f x}
  have hS_bdd : BddAbove S := ⟨B, fun _ ⟨x, hx, hxt⟩ ↦ hxt.trans (hB_le x hx)⟩
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_pos
    exact lt_irrefl 0 hK_pos
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact ⟨0, x₀, hx₀, hf_nn x₀ hx₀⟩
  set M₀ : ℝ := sSup S
  have hM₀_nn : 0 ≤ M₀ := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact le_csSup hS_bdd ⟨x₀, hx₀, hf_nn x₀ hx₀⟩
  rcases hM₀_nn.eq_or_lt with hM₀0 | hM₀_pos
  · have hf0_on : ∀ x ∈ K, f x = 0 := fun x hx ↦
      le_antisymm (hM₀0 ▸ le_csSup hS_bdd ⟨x, hx, le_rfl⟩) (hf_nn x hx)
    have hint0 : ∀ r : ℝ, 0 < r → ∫ x in K, f x ^ r = 0 := fun r hr ↦
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hf0_on x hx, Real.zero_rpow hr.ne']
    rw [hint0 q hq, hint0 p hp, mul_zero, mul_zero,
      Real.zero_rpow (inv_ne_zero hq.ne'), Real.zero_rpow (inv_ne_zero hp.ne')]
  · have hlc_p := setIntegral_rpow_eq_integral_Ioc_superlevel volume hK_meas hK_fin
      hf_meas hf_nn hM₀_nn (fun x hx ↦ le_csSup hS_bdd ⟨x, hx, le_rfl⟩) hp
    have hlc_q := setIntegral_rpow_eq_integral_Ioc_superlevel volume hK_meas hK_fin
      hf_meas hf_nn hM₀_nn (fun x hx ↦ le_csSup hS_bdd ⟨x, hx, le_rfl⟩) hq
    have hφ0_eq : φ 0 = volume.real K := by
      have heq : {x ∈ K | (0 : ℝ) ≤ f x} = K := by
        ext x; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hf_nn x hx⟩⟩
      simp [φ, heq]
    rw [hlc_p, hlc_q, ← hφ0_eq]
    have hbound_M : ∀ M : ℝ, 0 < M → M < M₀ →
        (realBinom (Module.finrank ℝ E) q * (φ 0)⁻¹ *
            ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t) ^ q⁻¹ ≤
          (realBinom (Module.finrank ℝ E) p * (φ 0)⁻¹ *
            ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φ t) ^ p⁻¹ := fun M hM hMM₀ ↦ by
      obtain ⟨t, ⟨x, hxK, hxt⟩, hMt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hMM₀
      have hconc_M := isAlphaConcaveOn_volumeReal_superlevel_of_concaveOn hK_conv hK_cpt hf_conc
        ⟨x, hxK, hMt.le.trans hxt⟩
      exact one_dim_berwald_pos hn hp hpq hM hφ_meas hconc_M (fun t _ ↦ measureReal_nonneg)
        hφ0 (hφ_bdd M)
    let seq : ℕ → ℝ := fun k ↦ M₀ * (1 - 1 / ((k : ℝ) + 2))
    have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h1 : 0 < 1 - 1 / ((k : ℝ) + 2) :=
        sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
      exact mul_pos hM₀_pos h1
    have hseq_lt : ∀ k : ℕ, seq k < M₀ := fun k ↦ by
      have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      dsimp [seq]
      nlinarith
    have hseq_lim : Tendsto seq atTop (𝓝 M₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim' : Tendsto (fun k : ℕ ↦ M₀ * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (M₀ * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
      simpa only [sub_zero, mul_one] using hlim'
    have htend_int : ∀ {r : ℝ} (hr : 0 < r),
        Tendsto (fun k : ℕ ↦ ∫ t in Ioc (0 : ℝ) (seq k), r * t ^ (r - 1) * φ t) atTop
          (𝓝 (∫ t in Ioc (0 : ℝ) M₀, r * t ^ (r - 1) * φ t)) := fun {r} hr ↦ by
      have hint_full : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) (Ioc 0 M₀) :=
        integrableOn_Ioc_rpow_mul_of_bdd hr hM₀_nn hφ_meas (hφ_bdd M₀)
      have hrew : ∀ k : ℕ, ∫ t in Ioc (0 : ℝ) (seq k), r * t ^ (r - 1) * φ t =
          ∫ t in Ioc (0 : ℝ) M₀,
            (Ioc (0 : ℝ) (seq k)).indicator (fun t ↦ r * t ^ (r - 1) * φ t) t := fun k ↦ by
        rw [setIntegral_indicator measurableSet_Ioc,
          show Ioc (0 : ℝ) M₀ ∩ Ioc (0 : ℝ) (seq k) = Ioc (0 : ℝ) (seq k) by
            ext t; exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans (hseq_lt k).le⟩, h⟩⟩]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖r * t ^ (r - 1) * φ t‖)
        (fun k ↦ (((measurable_const.mul (measurable_id.pow_const _)).mul
          hφ_meas).indicator measurableSet_Ioc).aestronglyMeasurable)
        hint_full.norm (fun k ↦ ae_of_all _ fun t ↦ ?_) ?_
      · by_cases ht : t ∈ Ioc (0 : ℝ) (seq k)
        · simp [ht]
        · rw [indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
      · have hM₀_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) M₀)), t ≠ M₀ := by
          rw [ae_iff]
          exact measure_mono_null (fun x hx ↦ not_not.mp hx) (measure_singleton M₀)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hM₀_ae] with t ht htne
        have ht_lt : t < M₀ := lt_of_le_of_ne ht.2 htne
        have hev : ∀ᶠ k in atTop, t < seq k := (tendsto_order.mp hseq_lim).1 t ht_lt
        rw [eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
        dsimp only
        rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) (seq k) from ⟨ht.1, (hN k hk).le⟩)]
    have htend_L : Tendsto (fun k : ℕ ↦
        (realBinom (Module.finrank ℝ E) q * (φ 0)⁻¹ *
          ∫ t in Ioc (0 : ℝ) (seq k), q * t ^ (q - 1) * φ t) ^ q⁻¹) atTop
        (𝓝 ((realBinom (Module.finrank ℝ E) q * (φ 0)⁻¹ *
          ∫ t in Ioc (0 : ℝ) M₀, q * t ^ (q - 1) * φ t) ^ q⁻¹)) :=
      ((tendsto_const_nhds.mul (htend_int hq)).rpow_const
        (Or.inr (inv_nonneg.mpr hq.le)))
    have htend_R : Tendsto (fun k : ℕ ↦
        (realBinom (Module.finrank ℝ E) p * (φ 0)⁻¹ *
          ∫ t in Ioc (0 : ℝ) (seq k), p * t ^ (p - 1) * φ t) ^ p⁻¹) atTop
        (𝓝 ((realBinom (Module.finrank ℝ E) p * (φ 0)⁻¹ *
          ∫ t in Ioc (0 : ℝ) M₀, p * t ^ (p - 1) * φ t) ^ p⁻¹)) :=
      ((tendsto_const_nhds.mul (htend_int hp)).rpow_const
        (Or.inr (inv_nonneg.mpr hp.le)))
    exact le_of_tendsto_of_tendsto htend_L htend_R
      (Eventually.of_forall fun k ↦ hbound_M (seq k) (hseq_pos k) (hseq_lt k))

/-- **Normalized $p = 1$ specialization of Continuous Berwald's inequality**:
for any $q \ge 1$ and nonnegative concave $f$ on a compact convex body $K$ with
$\mathrm{vol}_{\mathbb{R}}(K) > 0$ in dimension $n \ge 1$,
\[
  \left(\binom{n + q}{n}\,\frac{1}{|K|}\int_K f(x)^q\,\mathrm{d}x\right)^{1/q}
  \le (n + 1)\,\frac{1}{|K|} \int_K f(x)\,\mathrm{d}x.
\] -/
theorem berwald_integral_rpow_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_meas : AEMeasurable f (volume.restrict K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {q : ℝ} (hq : 1 ≤ q) :
    (realBinom (Module.finrank ℝ E) q * (volume.real K)⁻¹ * ∫ x in K, f x ^ q) ^ q⁻¹ ≤
      ((Module.finrank ℝ E : ℝ) + 1) * (volume.real K)⁻¹ * ∫ x in K, f x := by
  have h := berwald_integral_rpow_le hK_conv hK_cpt hK_pos hf_meas hf_nn hf_conc zero_lt_one hq
  simpa only [realBinom_one, Real.rpow_one, inv_one] using h

/-- **$q \to \infty$ supremum limit of Continuous Berwald's inequality**:
if $K \subseteq E$ is compact and convex with $\mathrm{vol}_{\mathbb{R}}(K) > 0$ in dimension
$n \ge 1$, and $f \colon E \to \mathbb{R}$ is measurable, nonnegative, and concave on $K$, then
for every $p > 0$ and every $x \in \mathrm{int}(K)$,
\[
  f(x) \le \left(\binom{n + p}{n}\,\frac{1}{|K|} \int_K f(y)^p\,\mathrm{d}y\right)^{1/p}.
\] -/
theorem berwald_apply_le_integral_rpow_of_mem_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_meas : AEMeasurable f (volume.restrict K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {p : ℝ} (hp : 0 < p) {x : E} (hx : x ∈ interior K) :
    f x ≤ (realBinom (Module.finrank ℝ E) p * (volume.real K)⁻¹ * ∫ y in K, f y ^ p) ^ p⁻¹ := by
  have hK_fin : volume K ≠ ∞ := hK_cpt.measure_lt_top.ne
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  have hint_nn : 0 ≤ ∫ y in K, f y ^ p :=
    setIntegral_nonneg hK_meas fun y hy ↦ Real.rpow_nonneg (hf_nn y hy) _
  have hRHS_nn : 0 ≤ (realBinom (Module.finrank ℝ E) p * (volume.real K)⁻¹ *
      ∫ y in K, f y ^ p) ^ p⁻¹ :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (realBinom_nonneg _ (by linarith))
      (inv_nonneg.mpr hK_pos.le)) hint_nn) _
  rcases (hf_nn x (interior_subset hx)).eq_or_lt with hfx0 | hfx_pos
  · linarith
  · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    rcases le_or_gt t 0 with ht0 | ht_pos
    · exact ht0.trans hRHS_nn
    · have hf_cont : ContinuousOn f (interior K) :=
        (hf_conc.subset interior_subset hK_conv.interior).continuousOn isOpen_interior
      let U : Set E := {y ∈ interior K | t < f y}
      have hU_open : IsOpen U := by
        have hopen_in : IsOpen {y : interior K | t < f y} :=
          isOpen_Ioi.preimage hf_cont.domRestrict
        obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hopen_in
        have hU_eq : U = interior K ∩ W := by
          ext y; constructor
          · rintro ⟨hy, hty⟩; exact ⟨hy, (Set.ext_iff.mp hW_eq ⟨y, hy⟩).mpr hty⟩
          · rintro ⟨hy, hyW⟩; exact ⟨hy, (Set.ext_iff.mp hW_eq ⟨y, hy⟩).mp hyW⟩
        rw [hU_eq]; exact isOpen_interior.inter hW_open
      have hU_ne : U.Nonempty := ⟨x, hx, ht⟩
      have hU_pos : 0 < volume.real U := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne'
          (ne_top_of_le_ne_top hK_fin (measure_mono (fun _ hy ↦ interior_subset hy.1)))
      have hU_sub : U ⊆ K := fun _ hy ↦ interior_subset hy.1
      have hU_meas : MeasurableSet U := hU_open.measurableSet
      have hU_fin : volume U ≠ ∞ := ne_top_of_le_ne_top hK_fin (measure_mono hU_sub)
      obtain ⟨B, _, hB_le⟩ := exists_upper_bound_of_concaveOn_nonneg hK_conv hK_cpt hK_pos hf_nn
        hf_conc
      have hbound_q : ∀ q : ℝ, max p 1 ≤ q →
          (realBinom (Module.finrank ℝ E) q * (volume.real K)⁻¹ * volume.real U) ^ q⁻¹ * t ≤
            (realBinom (Module.finrank ℝ E) p * (volume.real K)⁻¹ * ∫ y in K, f y ^ p) ^ p⁻¹ :=
        fun q hq ↦ by
          have hqp : p ≤ q := (le_max_left p 1).trans hq
          have hq_pos : 0 < q := lt_of_lt_of_le hp hqp
          have hber := berwald_integral_rpow_le hK_conv hK_cpt hK_pos hf_meas hf_nn hf_conc hp hqp
          have hint_q_int : IntegrableOn (fun y ↦ f y ^ q) K := by
            refine (integrableOn_const (hs := hK_fin) (C := B ^ q)).mono'
              (hf_meas.pow_const q).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem hK_meas] with y hy
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf_nn y hy) _)]
            exact Real.rpow_le_rpow (hf_nn y hy) (hB_le y hy) hq_pos.le
          have hlow : volume.real U * t ^ q ≤ ∫ y in K, f y ^ q := by
            calc volume.real U * t ^ q = ∫ _ in U, t ^ q := by
                  rw [setIntegral_const, smul_eq_mul]
              _ ≤ ∫ y in U, f y ^ q := setIntegral_mono_on
                  (integrableOn_const (hs := hU_fin)) (hint_q_int.mono_set hU_sub) hU_meas
                  fun y hy ↦ Real.rpow_le_rpow ht_pos.le hy.2.le hq_pos.le
              _ ≤ ∫ y in K, f y ^ q := setIntegral_mono_set hint_q_int
                  (ae_restrict_of_forall_mem hK_meas fun y hy ↦ Real.rpow_nonneg (hf_nn y hy) _)
                  (Eventually.of_forall hU_sub)
          have hcoef : 0 ≤ realBinom (Module.finrank ℝ E) q * (volume.real K)⁻¹ :=
            mul_nonneg (realBinom_nonneg _ (by linarith)) (inv_nonneg.mpr hK_pos.le)
          have hpow := Real.rpow_le_rpow (mul_nonneg hcoef (mul_nonneg hU_pos.le
            (Real.rpow_nonneg ht_pos.le _))) (mul_le_mul_of_nonneg_left hlow hcoef)
            (inv_nonneg.mpr hq_pos.le)
          rw [← mul_assoc, Real.mul_rpow (mul_nonneg hcoef hU_pos.le)
              (Real.rpow_nonneg ht_pos.le _),
            ← Real.rpow_mul ht_pos.le, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hpow
          exact hpow.trans hber
      have hlim_bn : Tendsto (fun q : ℝ ↦ (realBinom (Module.finrank ℝ E) q) ^ (1 / q))
          atTop (𝓝 1) := tendsto_realBinom_rpow_inv_atTop _
      have hlim_c : Tendsto (fun q : ℝ ↦
          ((volume.real K)⁻¹ * volume.real U) ^ (1 / q)) atTop (𝓝 1) := by
        have hpos_c : 0 < (volume.real K)⁻¹ * volume.real U := mul_pos (inv_pos.mpr hK_pos) hU_pos
        have h1 : Tendsto (fun q : ℝ ↦ (1 : ℝ) / q) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using (Tendsto.rpow tendsto_const_nhds h1 (Or.inl hpos_c.ne'))
      have hlim_L : Tendsto (fun q : ℝ ↦
          (realBinom (Module.finrank ℝ E) q * (volume.real K)⁻¹ * volume.real U) ^ q⁻¹ * t)
          atTop (𝓝 (1 * 1 * t)) := by
        have hmul := (hlim_bn.mul hlim_c).mul_const t
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
        rw [one_div, ← Real.mul_rpow (realBinom_nonneg _ (by linarith))
          (mul_nonneg (inv_nonneg.mpr hK_pos.le) hU_pos.le), mul_assoc]
      have hle_lim : 1 * 1 * t ≤
          (realBinom (Module.finrank ℝ E) p * (volume.real K)⁻¹ * ∫ y in K, f y ^ p) ^ p⁻¹ :=
        le_of_tendsto hlim_L (eventually_atTop.mpr ⟨max p 1, hbound_q⟩)
      simpa using hle_lim

/-- **Supremum bound across all $x \in K$ when $f$ is continuous on $K$**:
if $K \subseteq E$ is compact and convex with $\mathrm{vol}_{\mathbb{R}}(K) > 0$ in dimension
$n \ge 1$, and $f \colon E \to \mathbb{R}$ is continuous, nonnegative, and concave on $K$, then
for every $p > 0$ and every $x \in K$,
\[
  f(x) \le \left(\binom{n + p}{n}\,\frac{1}{|K|} \int_K f(y)^p\,\mathrm{d}y\right)^{1/p}.
\] -/
theorem berwald_apply_le_integral_rpow_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_cont : ContinuousOn f K)
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {p : ℝ} (hp : 0 < p) {x : E} (hx : x ∈ K) :
    f x ≤ (realBinom (Module.finrank ℝ E) p * (volume.real K)⁻¹ * ∫ y in K, f y ^ p) ^ p⁻¹ := by
  have hint_ne : (interior K).Nonempty := by
    by_contra hemp
    have hemp' : interior K = ∅ := not_nonempty_iff_eq_empty.mp hemp
    have hK_eq_front : K ⊆ frontier K := fun y hy ↦
      ⟨subset_closure hy, by rw [hemp']; exact notMem_empty y⟩
    have hzero : volume K = 0 :=
      measure_mono_null hK_eq_front (hK_conv.addHaar_frontier volume)
    have hvol0 : volume.real K = 0 := by rw [measureReal_def, hzero, ENNReal.toReal_zero]
    linarith
  have hcl : x ∈ closure (interior K) := by
    rw [hK_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne]
    exact subset_closure hx
  obtain ⟨u, hu_int, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hf_meas : AEMeasurable f (volume.restrict K) :=
    hf_cont.aemeasurable hK_cpt.isClosed.measurableSet
  have hbound : ∀ k : ℕ,
      f (u k) ≤ (realBinom (Module.finrank ℝ E) p * (volume.real K)⁻¹ * ∫ y in K, f y ^ p) ^ p⁻¹ :=
    fun k ↦ berwald_apply_le_integral_rpow_of_mem_interior hK_conv hK_cpt hK_pos hf_meas hf_nn
      hf_conc hp (hu_int k)
  have hf_lim : Tendsto (fun k : ℕ ↦ f (u k)) atTop (𝓝 (f x)) :=
    (hf_cont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall fun k ↦ interior_subset (hu_int k)))
  exact le_of_tendsto hf_lim (Eventually.of_forall hbound)

/-- **Continuous Berwald's inequality for an arbitrary additive Haar measure $\mu$**:
for $K \subseteq E$ compact and convex with $0 < \mu_{\mathbb{R}}(K)$, nonnegative concave $f$
on $K$, and $0 < p \le q$,
\[
  \left(\binom{n + q}{n}\,\frac{1}{\mu(K)}\int_K f(x)^q\,\mathrm{d}\mu(x)\right)^{1/q}
  \le \left(\binom{n + p}{n}\,\frac{1}{\mu(K)}\int_K f(x)^p\,\mathrm{d}\mu(x)\right)^{1/p}.
\] -/
theorem berwald_integral_rpow_le_of_isAddHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < μ.real K)
    {f : E → ℝ} (hf_meas : AEMeasurable f (μ.restrict K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (realBinom (Module.finrank ℝ E) q * (μ.real K)⁻¹ * ∫ x in K, f x ^ q ∂μ) ^ q⁻¹ ≤
      (realBinom (Module.finrank ℝ E) p * (μ.real K)⁻¹ * ∫ x in K, f x ^ p ∂μ) ^ p⁻¹ := by
  have hmu : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul_of_innerRegular μ volume
  set c : ℝ := (Measure.addHaarScalarFactor μ volume : ℝ)
  have hc_pos : 0 < c := by
    rw [NNReal.coe_pos]
    exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have hvol_pos : 0 < volume.real K := by
    have heq : μ.real K = c * volume.real K := by
      rw [measureReal_def, measureReal_def]
      conv_lhs => rw [hmu]
      change ((Measure.addHaarScalarFactor μ volume : ℝ≥0∞) * volume K).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    nlinarith
  have hmeas_v : AEMeasurable f (volume.restrict K) := by
    obtain ⟨g, hg, hfg⟩ := hf_meas
    refine ⟨g, hg, ?_⟩
    have hres : μ.restrict K =
        (Measure.addHaarScalarFactor μ volume : ℝ≥0∞) • (volume.restrict K) := by
      conv_lhs => rw [hmu]
      rw [Measure.restrict_smul]
      rfl
    rw [hres, Filter.EventuallyEq, ae_iff] at hfg
    rw [Filter.EventuallyEq, ae_iff]
    change (volume.restrict K) {a | f a ≠ g a} = 0
    have hmul0 : ((Measure.addHaarScalarFactor μ volume : ℝ≥0∞) *
        (volume.restrict K) {a | f a ≠ g a}) = 0 := hfg
    have hne : (Measure.addHaarScalarFactor μ volume : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
    exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hconv : ∀ r : ℝ,
      (μ.real K)⁻¹ * ∫ x in K, f x ^ r ∂μ = (volume.real K)⁻¹ * ∫ x in K, f x ^ r := fun r ↦ by
    have hK_eq : μ.real K = c * volume.real K := by
      rw [measureReal_def, measureReal_def]
      conv_lhs => rw [hmu]
      change ((Measure.addHaarScalarFactor μ volume : ℝ≥0∞) * volume K).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    have hint_eq : ∫ x in K, f x ^ r ∂μ = c * ∫ x in K, f x ^ r := by
      conv_lhs => rw [hmu, Measure.restrict_smul, integral_smul_nnreal_measure]
      rfl
    rw [hK_eq, hint_eq, mul_inv, mul_assoc, mul_left_comm (c⁻¹), ← mul_assoc c⁻¹,
      inv_mul_cancel₀ hc_pos.ne', one_mul]
  rw [mul_assoc _ (μ.real K)⁻¹ _, hconv q, ← mul_assoc,
    mul_assoc _ (μ.real K)⁻¹ _, hconv p, ← mul_assoc]
  exact berwald_integral_rpow_le hK_conv hK_cpt hvol_pos hmeas_v hf_nn hf_conc hp hpq

end OneDimBerwald

section BallBodyBerwald

/-- **Ray-wise Ball-body Berwald monotonicity for $(1/k)$-concave functions ($k \ge 1$)**:
if $k \ge 1$, $0 < p \le q$, $g \colon E \to \mathbb{R}$ is $(1/k)$-concave on $E$ with $g(0) > 0$
and $t \mapsto g(tx)$ is measurable with bounded support on $(0, \infty)$ (specifically
$g(tx) = 0$ for $t > M > 0$ and bounded on $(0, M]$), then
\[
  \left(\binom{k + q}{k}\,\frac{I_q(g, x)}{g(0)}\right)^{1/q}
  \le \left(\binom{k + p}{k}\,\frac{I_p(g, x)}{g(0)}\right)^{1/p}.
\] -/
theorem ballBodyIntegral_realBinom_le_of_isAlphaConcave
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {k : ℕ} (hk : 1 ≤ k) {p q M : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hM : 0 < M)
    {g : E → ℝ} (hg_conc : IsAlphaConcave ((k : ℝ)⁻¹) g) (hg0 : 0 < g 0)
    {x : E} (hx_meas : Measurable fun t : ℝ ↦ g (t • x))
    (hx_supp : ∀ t : ℝ, M < t → g (t • x) = 0)
    (hx_bdd : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) M, |g (t • x)| ≤ C) :
    (realBinom k q * (g 0)⁻¹ * (ballBodyIntegral q g x).toReal) ^ q⁻¹ ≤
      (realBinom k p * (g 0)⁻¹ * (ballBodyIntegral p g x).toReal) ^ p⁻¹ := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let φ : ℝ → ℝ := fun t ↦ g (t • x)
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦ hg_conc.nonneg (t • x)
  have hφ_conc : IsAlphaConcaveOn ((k : ℝ)⁻¹) (Icc (0 : ℝ) M) φ :=
    (isAlphaConcave_iff_isAlphaConcaveOn_univ.mp
      (hg_conc.comp_linearMap (LinearMap.toSpanSingleton ℝ E x))).mono_set
      (subset_univ _) (convex_Icc 0 M)
  have hφ0 : 0 < φ 0 := by simpa [φ] using hg0
  have hint_fn : ∀ {r : ℝ} (hr : 0 < r),
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) (Ioi 0) ∧
      ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * φ t = (ballBodyIntegral r g x).toReal :=
    fun {r} hr ↦ by
      have hint_ioc : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) (Ioc 0 M) :=
        integrableOn_Ioc_rpow_mul_of_bdd hr hM.le hx_meas hx_bdd
      have hsupp : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) =
          (Ioc (0 : ℝ) M).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) := by
        ext t
        by_cases ht0 : 0 < t
        · by_cases htM : t ≤ M
          · simp [mem_Ioi.mpr ht0, show t ∈ Ioc (0 : ℝ) M from ⟨ht0, htM⟩]
          · push Not at htM
            simp [indicator_of_mem (mem_Ioi.mpr ht0),
              indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) M) ↦ not_le_of_gt htM h.2),
              φ, hx_supp t htM]
        · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
            indicator_of_notMem (show t ∉ Ioc (0 : ℝ) M from fun h ↦ ht0 h.1)]
      have hint_ioi : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) (Ioi 0) := by
        rw [← integrable_indicator_iff measurableSet_Ioi, hsupp,
          integrable_indicator_iff measurableSet_Ioc]
        exact hint_ioc
      refine ⟨hint_ioi, ?_⟩
      rw [← integral_indicator measurableSet_Ioc, ← hsupp, integral_indicator measurableSet_Ioi]
      exact (toReal_ballBodyIntegral_eq_integral (g := g) (x := x) hr
        (fun _ _ ↦ hg_conc.nonneg _) hint_ioi).symm
  have h1d := one_dim_berwald_pos hk hp hpq hM hx_meas hφ_conc
    (fun t _ ↦ hφ_nn t) hφ0 hx_bdd
  rw [(hint_fn hp).2, (hint_fn hq).2] at h1d
  simpa only [zero_smul] using h1d

/-- **Ball-body normalized inclusion for $(1/k)$-concave functions ($k \ge 1$)**:
if $g \colon E \to \mathbb{R}$ is $(1/k)$-concave on $E$ with $g(0) > 0$, $0 < p \le q$, and
along ray $x$ the trace $t \mapsto g(tx)$ is measurable, bounded on $(0, M]$, and vanishes for
$t > M$, then $x \in K_q(g)$ implies
$\bigl(\binom{k + q}{k}^{1/q} / \binom{k + p}{k}^{1/p}\bigr) x \in K_p(g)$,
i.e. $\binom{k + q}{k}^{1/q} K_q(g) \subseteq \binom{k + p}{k}^{1/p} K_p(g)$. -/
theorem ballBody_realBinom_subset_of_isAlphaConcave
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {k : ℕ} (hk : 1 ≤ k) {p q M : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hM : 0 < M)
    {g : E → ℝ} (hg_conc : IsAlphaConcave ((k : ℝ)⁻¹) g) (hg0 : 0 < g 0)
    {x : E} (hx : x ∈ ballBody q g)
    (hx_meas : Measurable fun t : ℝ ↦ g (t • x))
    (hx_supp : ∀ t : ℝ, M < t → g (t • x) = 0)
    (hx_bdd : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) M, |g (t • x)| ≤ C) :
    (realBinom k q ^ q⁻¹ / realBinom k p ^ p⁻¹) • x ∈ ballBody p g := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hbp : 0 < realBinom k p := realBinom_pos k (by linarith)
  have hbq : 0 < realBinom k q := realBinom_pos k (by linarith)
  set c : ℝ := realBinom k q ^ q⁻¹ / realBinom k p ^ p⁻¹
  have hc : 0 < c := by positivity
  have hint_fn : ∀ {r : ℝ} (hr : 0 < r),
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * g (t • x)) (Ioi 0) := fun {r} hr ↦ by
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * g (t • x)) (Ioc 0 M) :=
      integrableOn_Ioc_rpow_mul_of_bdd hr hM.le hx_meas hx_bdd
    have hsupp : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * g (t • x)) =
        (Ioc (0 : ℝ) M).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * g (t • x)) := by
      ext t
      by_cases ht0 : 0 < t
      · by_cases htM : t ≤ M
        · simp [mem_Ioi.mpr ht0, show t ∈ Ioc (0 : ℝ) M from ⟨ht0, htM⟩]
        · push Not at htM
          simp [indicator_of_mem (mem_Ioi.mpr ht0),
            indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) M) ↦ not_le_of_gt htM h.2),
            hx_supp t htM]
      · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
          indicator_of_notMem (show t ∉ Ioc (0 : ℝ) M from fun h ↦ ht0 h.1)]
    rw [← integrable_indicator_iff measurableSet_Ioi, hsupp,
      integrable_indicator_iff measurableSet_Ioc]
    exact hint_ioc
  have hfin_p := ballBodyIntegral_lt_top_of_integrableOn hp
    (fun _ _ ↦ hg_conc.nonneg _) (hint_fn hp)
  have hfin_q := ballBodyIntegral_lt_top_of_integrableOn hq
    (fun _ _ ↦ hg_conc.nonneg _) (hint_fn hq)
  rw [smul_mem_ballBody_iff hc, ← ENNReal.ofReal_toReal hfin_p.ne,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
  have hq_ge : 1 ≤ (ballBodyIntegral q g x).toReal / g 0 := by
    have hx' := hx
    rw [mem_ballBody_iff, ← ENNReal.ofReal_toReal hfin_q.ne,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx'
    exact (one_le_div hg0).mpr hx'
  have hq_pow : realBinom k q ^ q⁻¹ ≤
      (realBinom k q * (g 0)⁻¹ * (ballBodyIntegral q g x).toReal) ^ q⁻¹ := by
    have h1 : realBinom k q ≤ realBinom k q * ((ballBodyIntegral q g x).toReal / g 0) :=
      le_mul_of_one_le_right hbq.le hq_ge
    have h2 := Real.rpow_le_rpow hbq.le h1 (inv_nonneg.mpr hq.le)
    rwa [show realBinom k q * ((ballBodyIntegral q g x).toReal / g 0) =
        realBinom k q * (g 0)⁻¹ * (ballBodyIntegral q g x).toReal by ring] at h2
  have hber := ballBodyIntegral_realBinom_le_of_isAlphaConcave hk hp hpq hM hg_conc hg0
    hx_meas hx_supp hx_bdd
  have hcomp : realBinom k q ^ q⁻¹ ≤
      (realBinom k p * (g 0)⁻¹ * (ballBodyIntegral p g x).toReal) ^ p⁻¹ :=
    hq_pow.trans hber
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbq.le _) hcomp hp.le
  rw [Real.rpow_inv_rpow
    (mul_nonneg (mul_nonneg hbp.le (inv_nonneg.mpr hg0.le)) ENNReal.toReal_nonneg) hp.ne'] at hpow
  have hcp : c ^ p * g 0 = (realBinom k q ^ q⁻¹) ^ p * (g 0 * (realBinom k p)⁻¹) := by
    dsimp [c]
    rw [Real.div_rpow (Real.rpow_nonneg hbq.le _) (Real.rpow_nonneg hbp.le _),
      Real.rpow_inv_rpow hbp.le hp.ne']
    ring
  rw [hcp]
  have hmul := mul_le_mul_of_nonneg_right hpow (mul_nonneg hg0.le (inv_nonneg.mpr hbp.le))
  have h2 : (realBinom k p * (g 0)⁻¹ * (ballBodyIntegral p g x).toReal) *
      (g 0 * (realBinom k p)⁻¹) = (ballBodyIntegral p g x).toReal := by
    field_simp [hbp.ne', hg0.ne']
  exact hmul.trans_eq h2

/-- **Gardner--Zhang radial mean body inclusion for the covariogram $g_K$**:
since $g_K$ is $(1/n)$-concave on $K - K$ (`concaveOn_covariogram_rpow`), vanishes outside
$K - K$ (`covariogram_eq_zero_of_notMem_sub`), and satisfies $g_K(0) = |K| > 0$, for any
compact convex body $K \subseteq E$ of positive volume in dimension $n \ge 1$ and $0 < p \le q$,
\[
  \binom{n + q}{n}^{1/q} K_q(g_K) \subseteq \binom{n + p}{n}^{1/p} K_p(g_K),
\]
i.e. $x \in K_q(g_K) \implies \bigl(\binom{n + q}{n}^{1/q} / \binom{n + p}{n}^{1/p}\bigr) x
\in K_p(g_K)$. -/
theorem ballBody_covariogram_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {x : E} (hx : x ∈ ballBody q (covariogram K)) :
    (realBinom (Module.finrank ℝ E) q ^ q⁻¹ /
        realBinom (Module.finrank ℝ E) p ^ p⁻¹) • x ∈ ballBody p (covariogram K) := by
  have hK_fin : volume K ≠ ∞ := hK_cpt.measure_lt_top.ne
  have hK_null : NullMeasurableSet K volume := hK_cpt.isClosed.measurableSet.nullMeasurableSet
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hα : (0 : ℝ) < (Module.finrank ℝ E : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hg_conc : IsAlphaConcave ((Module.finrank ℝ E : ℝ)⁻¹) (covariogram K) := by
    rw [isAlphaConcave_iff]
    refine ⟨hα, fun y ↦ covariogram_nonneg K y, ?_⟩
    intro y₁ y₂ hy₁ hy₂ a b ha hb hab
    have hy₁_sub : y₁ ∈ K - K :=
      support_covariogram_subset_sub K (Function.mem_support.mpr hy₁.ne')
    have hy₂_sub : y₂ ∈ K - K :=
      support_covariogram_subset_sub K (Function.mem_support.mpr hy₂.ne')
    have hconc := (concaveOn_covariogram_rpow hK_conv hK_fin).2 hy₁_sub hy₂_sub ha hb hab
    simpa only [smul_eq_mul] using hconc
  have hg0 : 0 < covariogram K 0 := by rwa [covariogram_zero]
  have hx_meas : Measurable fun t : ℝ ↦ covariogram K (t • x) :=
    (continuous_covariogram hK_null hK_fin).measurable.comp
      ((continuous_id : Continuous (fun t : ℝ ↦ t)).smul continuous_const).measurable
  have hsub_cpt : IsCompact (K - K) := by
    rw [sub_eq_add_neg]
    exact hK_cpt.add hK_cpt.neg
  obtain ⟨R, hR⟩ := hsub_cpt.isBounded.exists_norm_le
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [smul_zero]
    exact zero_mem_ballBody hp (covariogram K)
  · let M : ℝ := max R 1 / ‖x‖
    have hM : 0 < M := div_pos (by positivity) (norm_pos_iff.mpr hx0)
    have hx_supp : ∀ t : ℝ, M < t → covariogram K (t • x) = 0 := fun t ht ↦ by
      apply covariogram_eq_zero_of_notMem_sub
      intro hmem
      have hnorm : ‖t • x‖ ≤ R := hR (t • x) hmem
      have ht_pos : 0 < t := hM.trans ht
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hnorm
      have h1 : R < t * ‖x‖ :=
        (le_max_left R 1).trans_lt ((div_lt_iff₀ (norm_pos_iff.mpr hx0)).mp ht)
      linarith
    have hx_bdd : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) M, |covariogram K (t • x)| ≤ C :=
      ⟨volume.real K, fun t _ ↦ by
        rw [abs_of_nonneg (covariogram_nonneg K _)]
        exact covariogram_le_zero hK_fin _⟩
    exact ballBody_realBinom_subset_of_isAlphaConcave hn hp hpq hM hg_conc hg0 hx hx_meas
      hx_supp hx_bdd

end BallBodyBerwald

end ContinuousBerwald

end Convex
