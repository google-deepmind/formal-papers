module

public import PaperLib.Analysis.FractionalCalculus.ErdelyiKober.Basic
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Erdélyi–Kober Similarity Reductions and Spatial Fractional Bridges

Connects left-sided Riemann–Liouville fractional integrals and arbitrary-order fractional
derivatives anchored at $0$ to the bivariate Erdélyi–Kober fractional integral and derivative
along power-law similarity curves and linear spatial dilations:

- exact equivalence of `MeasureTheory.RiemannLiouvilleIntegrable` and
  `PaperLib.MeasureTheory.EKIntegrableExp`, together with the unconditional Bochner integral
  identity relating `MeasureTheory.riemannLiouvilleIntegral` along
  $s \mapsto \omega(x s^{-p_1}, y s^{-p_2})$ to
  $t^\mu (I_{1, \mu}^{p_1, p_2} \omega)(x t^{-p_1}, y t^{-p_2})$;
- single-step and $n$-fold Euler chain rules differentiating
  $s \mapsto s^{n - \alpha} F(x s^{-p_1}, y s^{-p_2})$ into
  $t^{-\alpha} (P_{n, 1 - \alpha}^{p_1, p_2} F)(x t^{-p_1}, y t^{-p_2})$;
- time-variable similarity reduction of `MeasureTheory.riemannLiouvilleDerivOrder` into
  $t^{-\alpha} (D_{1 - \alpha, \alpha}^{n; p_1, p_2} \omega)(x t^{-p_1}, y t^{-p_2})$, with an
  unconditional specialization and Gamma-ratio evaluation on bivariate power monomials;
- coordinate-swap symmetries for bivariate Erdélyi–Kober operators, linear spatial dilation laws
  for `MeasureTheory.riemannLiouvilleIntegral` and `MeasureTheory.riemannLiouvilleDerivOrder`,
  and negative-exponent $(p_1, p_2) = (-1, 0)$ / $(0, -1)$ spatial Erdélyi–Kober bridges.

## Main declarations

- `PaperLib.MeasureTheory.riemannLiouvilleIntegrable_comp_similarity_rpow_iff`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_comp_similarity_rpow`
- `PaperLib.MeasureTheory.hasDerivAt_rpow_mul_similarity`,
  `PaperLib.MeasureTheory.iteratedDeriv_rpow_mul_similarity`
- `PaperLib.MeasureTheory.riemannLiouvilleDerivOrder_comp_similarity_rpow`,
  `PaperLib.MeasureTheory.riemannLiouvilleDerivOrder_comp_similarity_rpow_mul_rpow`
- `PaperLib.MeasureTheory.riemannLiouvilleIntegral_comp_mul_left`,
  `PaperLib.MeasureTheory.riemannLiouvilleDerivOrder_comp_mul_left`,
  `PaperLib.MeasureTheory.riemannLiouvilleDerivOrder_fst_similarity`,
  `PaperLib.MeasureTheory.riemannLiouvilleDerivOrder_snd_similarity`
- `PaperLib.MeasureTheory.riemannLiouvilleDerivOrder_eq_ekDerivExp_neg_fst`,
  `PaperLib.MeasureTheory.riemannLiouvilleDerivOrder_eq_ekDerivExp_neg_snd`

## References

* Rohollah Bakhshandeh-Chamazkoti, Mohsen Alipour, *Lie symmetries reduction and spectral
  methods on the fractional two-dimensional heat equation*, arXiv:2204.08028 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter _root_.MeasureTheory Set
open scoped Topology

namespace PaperLib.MeasureTheory

/-! ### Riemann–Liouville to Erdélyi–Kober Similarity Integral Bridge -/

section SimilarityIntegral

private lemma mul_left_image_Ioo_zero {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (fun s : ℝ ↦ c * s) '' Ioo (0 : ℝ) x = Ioo (0 : ℝ) (c * x) := by
  ext u
  constructor
  · rintro ⟨s, ⟨hs0, hsx⟩, rfl⟩
    exact ⟨mul_pos hc hs0, mul_lt_mul_of_pos_left hsx hc⟩
  · rintro ⟨hu0, hux⟩
    refine ⟨c⁻¹ * u, ⟨mul_pos (inv_pos.mpr hc) hu0, ?_⟩, mul_inv_cancel_left₀ hc.ne' u⟩
    calc c⁻¹ * u < c⁻¹ * (c * x) := mul_lt_mul_of_pos_left hux (inv_pos.mpr hc)
      _ = x := inv_mul_cancel_left₀ hc.ne' x

private lemma monotoneOn_mul_left_Ioo {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    MonotoneOn (fun r : ℝ ↦ c * r) s :=
  fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left hle hc.le

private lemma hasDerivWithinAt_mul_left_Ioo (c r : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ c * u) c s r :=
  (((hasDerivAt_id r).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt

private lemma similarity_unit_integrand_eq {μ t p₁ p₂ x y r : ℝ} (ω : ℝ → ℝ → ℝ)
    (ht : 0 < t) (hr : r ∈ Ioo (0 : ℝ) 1) :
    t • (((t - t * r) ^ (μ - 1) / Real.Gamma μ) •
        ω (x * (t * r) ^ (-p₁)) (y * (t * r) ^ (-p₂))) =
      (t ^ μ / Real.Gamma μ) *
        ((1 - r) ^ (μ - 1) * r ^ ((1 : ℝ) - 1) *
          ω (x * t ^ (-p₁) * r ^ (-p₁)) (y * t ^ (-p₂) * r ^ (-p₂))) := by
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have hsub : t - t * r = t * (1 - r) := by ring
  have htpow : t * t ^ (μ - 1) = t ^ μ := by
    calc t * t ^ (μ - 1) = t ^ (1 : ℝ) * t ^ (μ - 1) := by rw [Real.rpow_one]
      _ = t ^ μ := by rw [← Real.rpow_add ht, add_sub_cancel]
  simp only [smul_eq_mul, sub_self, Real.rpow_zero, mul_one]
  rw [hsub, Real.mul_rpow ht.le hr1.le, Real.mul_rpow ht.le hr.1.le,
    Real.mul_rpow ht.le hr.1.le]
  calc t * (t ^ (μ - 1) * (1 - r) ^ (μ - 1) / Real.Gamma μ *
        ω (x * (t ^ (-p₁) * r ^ (-p₁))) (y * (t ^ (-p₂) * r ^ (-p₂))))
      = ((t * t ^ (μ - 1)) / Real.Gamma μ) *
          ((1 - r) ^ (μ - 1) *
            ω (x * (t ^ (-p₁) * r ^ (-p₁))) (y * (t ^ (-p₂) * r ^ (-p₂)))) := by ring
    _ = (t ^ μ / Real.Gamma μ) *
          ((1 - r) ^ (μ - 1) *
            ω (x * t ^ (-p₁) * r ^ (-p₁)) (y * t ^ (-p₂) * r ^ (-p₂))) := by
        rw [htpow, ← mul_assoc x, ← mul_assoc y]

private lemma integrableOn_const_mul_iff_of_ne_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) {c : ℝ} (hc : c ≠ 0) :
    IntegrableOn (fun r ↦ c * f r) s ↔ IntegrableOn f s :=
  ⟨fun h ↦ IntegrableOn.congr_fun (h.const_mul c⁻¹)
      (fun _ _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]) hs,
    fun h ↦ h.const_mul c⟩

/-- **Anisotropic similarity integrability bridge**: for $\mu > 0$ and $t > 0$, left-sided
Riemann–Liouville integrability of $s \mapsto \omega(x s^{-p_1}, y s^{-p_2})$ at $(0, t)$ is
equivalent to `EKIntegrableExp 1 μ p₁ p₂ ω (x * t ^ (-p₁)) (y * t ^ (-p₂))`. -/
theorem riemannLiouvilleIntegrable_comp_similarity_rpow₂_iff {μ t p₁ p₂ x y : ℝ}
    {ω : ℝ → ℝ → ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    RiemannLiouvilleIntegrable μ 0 (fun s ↦ ω (x * s ^ (-p₁)) (y * s ^ (-p₂))) t ↔
      EKIntegrableExp 1 μ p₁ p₂ ω (x * t ^ (-p₁)) (y * t ^ (-p₂)) := by
  rw [riemannLiouvilleIntegrable_iff, ekIntegrableExp_iff_integrableOn_Ioo_unit hμ]
  have hcov := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun r _ ↦ hasDerivWithinAt_mul_left_Ioo t r (Ioo 0 1)) (monotoneOn_mul_left_Ioo ht (Ioo 0 1))
    (fun s : ℝ ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) • ω (x * s ^ (-p₁)) (y * s ^ (-p₂)))
  rw [mul_left_image_Ioo_zero ht 1, mul_one] at hcov
  have hc : t ^ μ / Real.Gamma μ ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos ht μ).ne' (Real.Gamma_pos_of_pos hμ).ne'
  rw [hcov, integrableOn_congr_fun
    (fun r hr ↦ similarity_unit_integrand_eq ω ht hr) measurableSet_Ioo,
    integrableOn_const_mul_iff_of_ne_zero measurableSet_Ioo hc]

/-- **Anisotropic similarity integral bridge**: for $\mu > 0$ and $t > 0$,
$(I_{0^+}^\mu (s \mapsto \omega(x s^{-p_1}, y s^{-p_2})))(t) =
t^\mu (I_{1, \mu}^{p_1, p_2} \omega)(x t^{-p_1}, y t^{-p_2})$. -/
theorem riemannLiouvilleIntegral_comp_similarity_rpow₂ {μ t p₁ p₂ x y : ℝ}
    {ω : ℝ → ℝ → ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    riemannLiouvilleIntegral μ 0 (fun s ↦ ω (x * s ^ (-p₁)) (y * s ^ (-p₂))) t =
      t ^ μ * ekIntegralExp 1 μ p₁ p₂ ω (x * t ^ (-p₁)) (y * t ^ (-p₂)) := by
  rw [riemannLiouvilleIntegral_def, ekIntegralExp_eq_integral_Ioo_unit hμ]
  have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun r _ ↦ hasDerivWithinAt_mul_left_Ioo t r (Ioo 0 1)) (monotoneOn_mul_left_Ioo ht (Ioo 0 1))
    (fun s : ℝ ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) • ω (x * s ^ (-p₁)) (y * s ^ (-p₂)))
  rw [mul_left_image_Ioo_zero ht 1, mul_one] at hcov
  rw [hcov, setIntegral_congr_fun measurableSet_Ioo
    (fun r hr ↦ similarity_unit_integrand_eq ω ht hr), integral_const_mul]
  ring

/-- **Similarity integrability bridge**: for $\mu > 0$ and $t > 0$, left-sided Riemann–Liouville
integrability of $s \mapsto \omega(x s^{-p}, y s^{-p})$ at $(0, t)$ is equivalent to
`EKIntegrableExp 1 μ p p ω (x * t ^ (-p)) (y * t ^ (-p))`. -/
theorem riemannLiouvilleIntegrable_comp_similarity_rpow_iff {μ t p x y : ℝ}
    {ω : ℝ → ℝ → ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    RiemannLiouvilleIntegrable μ 0 (fun s ↦ ω (x * s ^ (-p)) (y * s ^ (-p))) t ↔
      EKIntegrableExp 1 μ p p ω (x * t ^ (-p)) (y * t ^ (-p)) :=
  riemannLiouvilleIntegrable_comp_similarity_rpow₂_iff hμ ht

/-- **Similarity integral bridge**: for $\mu > 0$ and $t > 0$,
$(I_{0^+}^\mu (s \mapsto \omega(x s^{-p}, y s^{-p})))(t) =
t^\mu (I_{1, \mu}^{p, p} \omega)(x t^{-p}, y t^{-p})$. -/
theorem riemannLiouvilleIntegral_comp_similarity_rpow {μ t p x y : ℝ}
    {ω : ℝ → ℝ → ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    riemannLiouvilleIntegral μ 0 (fun s ↦ ω (x * s ^ (-p)) (y * s ^ (-p))) t =
      t ^ μ * ekIntegralExp 1 μ p p ω (x * t ^ (-p)) (y * t ^ (-p)) :=
  riemannLiouvilleIntegral_comp_similarity_rpow₂ hμ ht

end SimilarityIntegral

/-! ### Single-Step and Iterated Euler Chain Rules -/

section EulerChainRule

private lemma hasDerivAt_mul_rpow_neg {t : ℝ} (ht : 0 < t) (c p : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ (-p)) (-p * (c * t ^ (-p)) * t⁻¹) t := by
  refine ((Real.hasDerivAt_rpow_const (p := -p) (Or.inl ht.ne')).const_mul c).congr_deriv ?_
  have hpow : t ^ (-p - 1) = t ^ (-p) * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  rw [hpow]; ring

/-- **Single-step anisotropic Euler chain rule**: for $t > 0$ and $F$ Fréchet differentiable at
$(x t^{-p_1}, y t^{-p_2})$, differentiating $s \mapsto s^a F(x s^{-p_1}, y s^{-p_2})$ at $t$
produces $t^{a - 1} (L_a^{p_1, p_2} F)(x t^{-p_1}, y t^{-p_2})$. -/
theorem hasDerivAt_rpow_mul_similarity₂ {a p₁ p₂ x y t : ℝ} {F : ℝ → ℝ → ℝ} (ht : 0 < t)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x * t ^ (-p₁), y * t ^ (-p₂))) :
    HasDerivAt (fun s ↦ s ^ a * F (x * s ^ (-p₁)) (y * s ^ (-p₂)))
      (t ^ (a - 1) * eulerStepOp a p₁ p₂ F (x * t ^ (-p₁)) (y * t ^ (-p₂))) t := by
  set z₁ : ℝ := x * t ^ (-p₁)
  set z₂ : ℝ := y * t ^ (-p₂)
  have hdF := hF.hasFDerivAt
  let L := fderiv ℝ (Function.uncurry F) (z₁, z₂)
  have hslice₁ : HasDerivAt (fun w ↦ F w z₂) (L (1, 0)) z₁ := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hdF.comp_hasDerivAt z₁ ((hasDerivAt_id z₁).prodMk (hasDerivAt_const z₁ z₂))
  have hslice₂ : HasDerivAt (fun w ↦ F z₁ w) (L (0, 1)) z₂ := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hdF.comp_hasDerivAt z₂ ((hasDerivAt_const z₂ z₁).prodMk (hasDerivAt_id z₂))
  have hγ : HasDerivAt (fun s : ℝ ↦ (x * s ^ (-p₁), y * s ^ (-p₂)))
      (-p₁ * z₁ * t⁻¹, -p₂ * z₂ * t⁻¹) t :=
    (hasDerivAt_mul_rpow_neg ht x p₁).prodMk (hasDerivAt_mul_rpow_neg ht y p₂)
  have hcomp : HasDerivAt (fun s ↦ F (x * s ^ (-p₁)) (y * s ^ (-p₂)))
      (L (-p₁ * z₁ * t⁻¹, -p₂ * z₂ * t⁻¹)) t := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hdF.comp_hasDerivAt t hγ
  have hL : L (-p₁ * z₁ * t⁻¹, -p₂ * z₂ * t⁻¹) =
      (-p₁ * z₁ * t⁻¹) * deriv (fun w ↦ F w z₂) z₁ +
        (-p₂ * z₂ * t⁻¹) * deriv (fun w ↦ F z₁ w) z₂ := by
    have hvec : ((-p₁ * z₁ * t⁻¹, -p₂ * z₂ * t⁻¹) : ℝ × ℝ) =
        (-p₁ * z₁ * t⁻¹) • ((1 : ℝ), (0 : ℝ)) + (-p₂ * z₂ * t⁻¹) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hslice₁.deriv, hslice₂.deriv]
  have htpow : t ^ a * t⁻¹ = t ^ (a - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  refine ((Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')).mul hcomp).congr_deriv ?_
  rw [hL, eulerStepOp_def]
  calc a * t ^ (a - 1) * F z₁ z₂ +
        t ^ a * ((-p₁ * z₁ * t⁻¹) * deriv (fun w ↦ F w z₂) z₁ +
          (-p₂ * z₂ * t⁻¹) * deriv (fun w ↦ F z₁ w) z₂)
      = a * t ^ (a - 1) * F z₁ z₂ -
          (t ^ a * t⁻¹) * (p₁ * z₁ * deriv (fun w ↦ F w z₂) z₁ +
            p₂ * z₂ * deriv (fun w ↦ F z₁ w) z₂) := by ring
    _ = t ^ (a - 1) * (a * F z₁ z₂ - p₁ * z₁ * deriv (fun w ↦ F w z₂) z₁ -
          p₂ * z₂ * deriv (fun w ↦ F z₁ w) z₂) := by rw [htpow]; ring

/-- **Single-step Euler chain rule**: for $t > 0$ and $F$ Fréchet differentiable at
$(x t^{-p}, y t^{-p})$, differentiating $s \mapsto s^a F(x s^{-p}, y s^{-p})$ at $t$ produces
$t^{a - 1} (L_a^{p, p} F)(x t^{-p}, y t^{-p})$. -/
theorem hasDerivAt_rpow_mul_similarity {a p x y t : ℝ} {F : ℝ → ℝ → ℝ} (ht : 0 < t)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x * t ^ (-p), y * t ^ (-p))) :
    HasDerivAt (fun s ↦ s ^ a * F (x * s ^ (-p)) (y * s ^ (-p)))
      (t ^ (a - 1) * eulerStepOp a p p F (x * t ^ (-p)) (y * t ^ (-p))) t :=
  hasDerivAt_rpow_mul_similarity₂ ht hF

/-- **Iterated anisotropic Euler chain rule**: for $n \in \mathbb{N}$, $t > 0$, and $F$ of class
$C^n$ at $(x t^{-p_1}, y t^{-p_2})$,
$\frac{\mathrm{d}^n}{\mathrm{d}s^n}\big|_{s = t}\bigl[s^{n - \alpha}
F(x s^{-p_1}, y s^{-p_2})\bigr] =
t^{-\alpha} (P_{n, 1 - \alpha}^{p_1, p_2} F)(x t^{-p_1}, y t^{-p_2})$. -/
theorem iteratedDeriv_rpow_mul_similarity₂ {n : ℕ} {α p₁ p₂ x y t : ℝ} {F : ℝ → ℝ → ℝ}
    (ht : 0 < t)
    (hF : ContDiffAt ℝ n (Function.uncurry F) (x * t ^ (-p₁), y * t ^ (-p₂))) :
    iteratedDeriv n (fun s ↦ s ^ ((n : ℝ) - α) * F (x * s ^ (-p₁)) (y * s ^ (-p₂))) t =
      t ^ (-α) * eulerProdOp n (1 - α) p₁ p₂ F (x * t ^ (-p₁)) (y * t ^ (-p₂)) := by
  induction n generalizing F with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hγ_cont : ContinuousAt (fun s : ℝ ↦ (x * s ^ (-p₁), y * s ^ (-p₂))) t :=
      (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl ht.ne'))).prodMk
        (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl ht.ne')))
    have hev :
        deriv (fun s ↦ s ^ (((k + 1 : ℕ) : ℝ) - α) * F (x * s ^ (-p₁)) (y * s ^ (-p₂))) =ᶠ[𝓝 t]
          fun s ↦ s ^ ((k : ℝ) - α) *
            eulerStepOp (1 - α + (k : ℝ)) p₁ p₂ F (x * s ^ (-p₁)) (y * s ^ (-p₂)) := by
      filter_upwards [Ioi_mem_nhds ht, hγ_cont.eventually (hF.eventually (by simp))] with s hs hsF
      have hdiff : DifferentiableAt ℝ (Function.uncurry F) (x * s ^ (-p₁), y * s ^ (-p₂)) :=
        (hsF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableAt
          one_ne_zero
      rw [(hasDerivAt_rpow_mul_similarity₂ hs hdiff).deriv,
        show ((k + 1 : ℕ) : ℝ) - α - 1 = (k : ℝ) - α by push_cast; ring,
        show ((k + 1 : ℕ) : ℝ) - α = 1 - α + (k : ℝ) by push_cast; ring]
    rw [hev.iteratedDeriv_eq k, ih (contDiffAt_eulerStepOp hF),
      ← eulerStepOp_eulerProdOp_comm hF, ← eulerProdOp_succ]

/-- **Iterated Euler chain rule**: for $n \in \mathbb{N}$, $t > 0$, and $F$ of class $C^n$ at
$(x t^{-p}, y t^{-p})$,
$\frac{\mathrm{d}^n}{\mathrm{d}s^n}\big|_{s = t}\bigl[s^{n - \alpha}
F(x s^{-p}, y s^{-p})\bigr] = t^{-\alpha} (P_{n, 1 - \alpha}^{p, p} F)(x t^{-p}, y t^{-p})$. -/
theorem iteratedDeriv_rpow_mul_similarity {n : ℕ} {α p x y t : ℝ} {F : ℝ → ℝ → ℝ}
    (ht : 0 < t)
    (hF : ContDiffAt ℝ n (Function.uncurry F) (x * t ^ (-p), y * t ^ (-p))) :
    iteratedDeriv n (fun s ↦ s ^ ((n : ℝ) - α) * F (x * s ^ (-p)) (y * s ^ (-p))) t =
      t ^ (-α) * eulerProdOp n (1 - α) p p F (x * t ^ (-p)) (y * t ^ (-p)) :=
  iteratedDeriv_rpow_mul_similarity₂ ht hF

end EulerChainRule

/-! ### Time-Variable Erdélyi–Kober Similarity Reduction -/

section TimeSimilarityReduction

/-- **Anisotropic time-variable Erdélyi–Kober similarity reduction**: for $\alpha < n$, $t > 0$,
and $I_{1, n - \alpha}^{p_1, p_2} \omega$ of class $C^n$ at $(x t^{-p_1}, y t^{-p_2})$,
$(D_{0^+}^{n, \alpha} (s \mapsto \omega(x s^{-p_1}, y s^{-p_2})))(t) =
t^{-\alpha} (D_{1 - \alpha, \alpha}^{n; p_1, p_2} \omega)(x t^{-p_1}, y t^{-p_2})$. -/
theorem riemannLiouvilleDerivOrder_comp_similarity_rpow₂ {n : ℕ} {α p₁ p₂ x y t : ℝ}
    {ω : ℝ → ℝ → ℝ} (hα : α < (n : ℝ)) (ht : 0 < t)
    (hcd : ContDiffAt ℝ n (Function.uncurry (ekIntegralExp 1 ((n : ℝ) - α) p₁ p₂ ω))
      (x * t ^ (-p₁), y * t ^ (-p₂))) :
    riemannLiouvilleDerivOrder n α 0 (fun s ↦ ω (x * s ^ (-p₁)) (y * s ^ (-p₂))) t =
      t ^ (-α) * ekDerivExp n (1 - α) α p₁ p₂ ω (x * t ^ (-p₁)) (y * t ^ (-p₂)) := by
  rw [riemannLiouvilleDerivOrder_def]
  have hev :
      riemannLiouvilleIntegral ((n : ℝ) - α) 0 (fun s ↦ ω (x * s ^ (-p₁)) (y * s ^ (-p₂))) =ᶠ[𝓝 t]
        fun s ↦ s ^ ((n : ℝ) - α) *
          ekIntegralExp 1 ((n : ℝ) - α) p₁ p₂ ω (x * s ^ (-p₁)) (y * s ^ (-p₂)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact riemannLiouvilleIntegral_comp_similarity_rpow₂ (sub_pos.mpr hα) hs
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_rpow_mul_similarity₂ ht hcd, ekDerivExp_def,
    sub_add_cancel]

/-- **Time-variable Erdélyi–Kober similarity reduction**: for $\alpha < n$, $t > 0$, and
$I_{1, n - \alpha}^{p, p} \omega$ of class $C^n$ at $(x t^{-p}, y t^{-p})$,
$(D_{0^+}^{n, \alpha} (s \mapsto \omega(x s^{-p}, y s^{-p})))(t) =
t^{-\alpha} (D_{1 - \alpha, \alpha}^{n; p, p} \omega)(x t^{-p}, y t^{-p})$. -/
theorem riemannLiouvilleDerivOrder_comp_similarity_rpow {n : ℕ} {α p x y t : ℝ}
    {ω : ℝ → ℝ → ℝ} (hα : α < (n : ℝ)) (ht : 0 < t)
    (hcd : ContDiffAt ℝ n (Function.uncurry (ekIntegralExp 1 ((n : ℝ) - α) p p ω))
      (x * t ^ (-p), y * t ^ (-p))) :
    riemannLiouvilleDerivOrder n α 0 (fun s ↦ ω (x * s ^ (-p)) (y * s ^ (-p))) t =
      t ^ (-α) * ekDerivExp n (1 - α) α p p ω (x * t ^ (-p)) (y * t ^ (-p)) :=
  riemannLiouvilleDerivOrder_comp_similarity_rpow₂ hα ht hcd

/-- **Unconditional similarity reduction on bivariate power monomials**: for $x, y, t > 0$,
$\alpha < n$, and $1 - (a + b) p > 0$, the fractional time derivative of
$s \mapsto (x s^{-p})^a (y s^{-p})^b$ reduces to
$t^{-\alpha} (D_{1 - \alpha, \alpha}^{n; p, p}(z_1^a z_2^b))(x t^{-p}, y t^{-p})$ without any
external smoothness hypothesis. -/
theorem riemannLiouvilleDerivOrder_comp_similarity_rpow_mul_rpow {n : ℕ}
    {α p a b x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (hα : α < (n : ℝ))
    (hσ : 0 < 1 - (a + b) * p) :
    riemannLiouvilleDerivOrder n α 0
        (fun s ↦ (x * s ^ (-p)) ^ a * (y * s ^ (-p)) ^ b) t =
      t ^ (-α) * ekDerivExp n (1 - α) α p p (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b)
        (x * t ^ (-p)) (y * t ^ (-p)) := by
  have hz₁ : 0 < x * t ^ (-p) := mul_pos hx (Real.rpow_pos_of_pos ht _)
  have hz₂ : 0 < y * t ^ (-p) := mul_pos hy (Real.rpow_pos_of_pos ht _)
  have hσ' : 0 < 1 - (a * p + b * p) := by linarith [show a * p + b * p = (a + b) * p by ring]
  have hev : Function.uncurry
        (ekIntegralExp 1 ((n : ℝ) - α) p p (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b)) =ᶠ[
          𝓝 (x * t ^ (-p), y * t ^ (-p))]
      fun q : ℝ × ℝ ↦
        (Real.Gamma (1 - (a * p + b * p)) /
          Real.Gamma (1 - (a * p + b * p) + ((n : ℝ) - α))) * (q.1 ^ a * q.2 ^ b) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hz₁),
      continuousAt_snd.eventually (Ioi_mem_nhds hz₂)] with ⟨w₁, w₂⟩ hw₁ hw₂
    exact ekIntegralExp_rpow_mul_rpow (sub_pos.mpr hα) hw₁ hw₂ hσ'
  have hcd : ContDiffAt ℝ n
      (Function.uncurry (ekIntegralExp 1 ((n : ℝ) - α) p p (fun z₁ z₂ ↦ z₁ ^ a * z₂ ^ b)))
      (x * t ^ (-p), y * t ^ (-p)) :=
    (contDiffAt_const.mul ((contDiffAt_fst.rpow_const_of_ne hz₁.ne').mul
      (contDiffAt_snd.rpow_const_of_ne hz₂.ne'))).congr_of_eventuallyEq hev
  exact riemannLiouvilleDerivOrder_comp_similarity_rpow hα ht hcd

/-- **Closed-form Gamma-ratio evaluation of the similarity time derivative on power monomials**:
when additionally $1 - \alpha - (a + b) p > 0$, the similarity time derivative evaluates to
$t^{-\alpha} \frac{\Gamma(1 - (a + b) p)}{\Gamma(1 - \alpha - (a + b) p)}
(x t^{-p})^a (y t^{-p})^b$. -/
theorem riemannLiouvilleDerivOrder_comp_similarity_rpow_mul_rpow_eq_gamma {n : ℕ}
    {α p a b x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (hα : α < (n : ℝ))
    (hσ : 0 < 1 - (a + b) * p) (hσα : 0 < 1 - α - (a + b) * p) :
    riemannLiouvilleDerivOrder n α 0
        (fun s ↦ (x * s ^ (-p)) ^ a * (y * s ^ (-p)) ^ b) t =
      t ^ (-α) * (Real.Gamma (1 - (a + b) * p) / Real.Gamma (1 - α - (a + b) * p) *
        ((x * t ^ (-p)) ^ a * (y * t ^ (-p)) ^ b)) := by
  have hz₁ : 0 < x * t ^ (-p) := mul_pos hx (Real.rpow_pos_of_pos ht _)
  have hz₂ : 0 < y * t ^ (-p) := mul_pos hy (Real.rpow_pos_of_pos ht _)
  have h1 : 0 < 1 - α - (a * p + b * p) := by linarith [show a * p + b * p = (a + b) * p by ring]
  have h2 : 0 < 1 - α + α - (a * p + b * p) := by
    linarith [show a * p + b * p = (a + b) * p by ring]
  rw [riemannLiouvilleDerivOrder_comp_similarity_rpow_mul_rpow hx hy ht hα hσ,
    ekDerivExp_rpow_mul_rpow hα.le hz₁ hz₂ h1 h2,
    show 1 - α + α - (a * p + b * p) = 1 - (a + b) * p by ring,
    show 1 - α - (a * p + b * p) = 1 - α - (a + b) * p by ring]

end TimeSimilarityReduction

/-! ### Coordinate-Swap Symmetries, Linear Spatial Scaling, and Spatial Erdélyi–Kober Bridges -/

section SpatialScalingAndBridge

/-- Coordinate-swap symmetry for `PaperLib.MeasureTheory.EKIntegrableExp`. -/
theorem ekIntegrableExp_swap_iff {τ α p₁ p₂ z₁ z₂ : ℝ} {ω : ℝ → ℝ → ℝ} :
    EKIntegrableExp τ α p₁ p₂ (Function.swap ω) z₂ z₁ ↔ EKIntegrableExp τ α p₂ p₁ ω z₁ z₂ := by
  simp only [ekIntegrableExp_iff, Function.swap]

/-- Coordinate-swap symmetry for `PaperLib.MeasureTheory.ekIntegralExp`. -/
theorem ekIntegralExp_swap (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekIntegralExp τ α p₁ p₂ (Function.swap ω) z₂ z₁ = ekIntegralExp τ α p₂ p₁ ω z₁ z₂ := by
  by_cases hα : α = 0
  · subst hα; simp [Function.swap]
  · rw [ekIntegralExp_of_ne_zero hα, ekIntegralExp_of_ne_zero hα]

/-- Coordinate-swap symmetry for `PaperLib.MeasureTheory.eulerStepOp`. -/
theorem eulerStepOp_swap (c p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerStepOp c p₁ p₂ (Function.swap F) z₂ z₁ = eulerStepOp c p₂ p₁ F z₁ z₂ := by
  simp only [eulerStepOp_def, Function.swap]; ring

/-- Coordinate-swap symmetry for `PaperLib.MeasureTheory.eulerProdOp`. -/
theorem eulerProdOp_swap (n : ℕ) (τ p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerProdOp n τ p₁ p₂ (Function.swap F) z₂ z₁ = eulerProdOp n τ p₂ p₁ F z₁ z₂ := by
  induction n generalizing z₁ z₂ with
  | zero => simp
  | succ k ih =>
    have hfn : eulerProdOp k τ p₁ p₂ (Function.swap F) =
        Function.swap (eulerProdOp k τ p₂ p₁ F) := by
      ext u₂ u₁; exact ih u₁ u₂
    rw [eulerProdOp_succ, hfn, eulerStepOp_swap, eulerProdOp_succ]

/-- Coordinate-swap symmetry for `PaperLib.MeasureTheory.ekDerivExp`. -/
theorem ekDerivExp_swap (n : ℕ) (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekDerivExp n τ α p₁ p₂ (Function.swap ω) z₂ z₁ = ekDerivExp n τ α p₂ p₁ ω z₁ z₂ := by
  have hfn : ekIntegralExp (τ + α) ((n : ℝ) - α) p₁ p₂ (Function.swap ω) =
      Function.swap (ekIntegralExp (τ + α) ((n : ℝ) - α) p₂ p₁ ω) := by
    ext u₂ u₁; exact ekIntegralExp_swap _ _ _ _ _ u₁ u₂
  rw [ekDerivExp_def, hfn, eulerProdOp_swap, ekDerivExp_def]

private lemma mul_left_pullback_kernel {μ c x s : ℝ} (φ : ℝ → ℝ) (hc : 0 < c)
    (hs : s ∈ Ioo (0 : ℝ) x) :
    c • (((c * x - c * s) ^ (μ - 1) / Real.Gamma μ) • φ (c * s)) =
      c ^ μ * (((x - s) ^ (μ - 1) / Real.Gamma μ) • φ (c * s)) := by
  have hxs : 0 < x - s := sub_pos.mpr hs.2
  have hcpow : c * c ^ (μ - 1) = c ^ μ := by
    calc c * c ^ (μ - 1) = c ^ (1 : ℝ) * c ^ (μ - 1) := by rw [Real.rpow_one]
      _ = c ^ μ := by rw [← Real.rpow_add hc, add_sub_cancel]
  simp only [smul_eq_mul]
  rw [show c * x - c * s = c * (x - s) by ring, Real.mul_rpow hc.le hxs.le]
  calc c * (c ^ (μ - 1) * (x - s) ^ (μ - 1) / Real.Gamma μ * φ (c * s))
      = (c * c ^ (μ - 1)) * ((x - s) ^ (μ - 1) / Real.Gamma μ * φ (c * s)) := by ring
    _ = c ^ μ * ((x - s) ^ (μ - 1) / Real.Gamma μ * φ (c * s)) := by rw [hcpow]

/-- **Linear spatial scaling for Riemann–Liouville integrability**: for $c > 0$,
$s \mapsto \varphi(c s)$ is Riemann–Liouville integrable of order $\mu$ at $(0, x)$ if and only if
$\varphi$ is Riemann–Liouville integrable of order $\mu$ at $(0, c x)$. -/
theorem riemannLiouvilleIntegrable_comp_mul_left_iff {μ c x : ℝ} {φ : ℝ → ℝ} (hc : 0 < c) :
    RiemannLiouvilleIntegrable μ 0 (fun s ↦ φ (c * s)) x ↔
      RiemannLiouvilleIntegrable μ 0 φ (c * x) := by
  rcases le_or_gt x 0 with hx | _
  · exact ⟨fun _ ↦ riemannLiouvilleIntegrable_of_le (mul_nonpos_of_nonneg_of_nonpos hc.le hx) φ,
      fun _ ↦ riemannLiouvilleIntegrable_of_le hx _⟩
  · rw [riemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff]
    have hcov := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun s _ ↦ hasDerivWithinAt_mul_left_Ioo c s (Ioo 0 x)) (monotoneOn_mul_left_Ioo hc (Ioo 0 x))
      (fun u : ℝ ↦ ((c * x - u) ^ (μ - 1) / Real.Gamma μ) • φ u)
    rw [mul_left_image_Ioo_zero hc x] at hcov
    rw [hcov, integrableOn_congr_fun
      (fun s hs ↦ mul_left_pullback_kernel φ hc hs) measurableSet_Ioo,
      integrableOn_const_mul_iff_of_ne_zero measurableSet_Ioo (Real.rpow_pos_of_pos hc μ).ne']

/-- **Linear spatial scaling for `MeasureTheory.riemannLiouvilleIntegral`**: for $c > 0$,
$(I_{0^+}^\mu (s \mapsto \varphi(c s)))(x) = c^{-\mu} (I_{0^+}^\mu \varphi)(c x)$. -/
theorem riemannLiouvilleIntegral_comp_mul_left {μ c x : ℝ} {φ : ℝ → ℝ} (hc : 0 < c) :
    riemannLiouvilleIntegral μ 0 (fun s ↦ φ (c * s)) x =
      c ^ (-μ) * riemannLiouvilleIntegral μ 0 φ (c * x) := by
  rcases le_or_gt x 0 with hx | _
  · rw [riemannLiouvilleIntegral_of_le hx,
      riemannLiouvilleIntegral_of_le (mul_nonpos_of_nonneg_of_nonpos hc.le hx), mul_zero]
  · rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun s _ ↦ hasDerivWithinAt_mul_left_Ioo c s (Ioo 0 x)) (monotoneOn_mul_left_Ioo hc (Ioo 0 x))
      (fun u : ℝ ↦ ((c * x - u) ^ (μ - 1) / Real.Gamma μ) • φ u)
    rw [mul_left_image_Ioo_zero hc x] at hcov
    rw [hcov, setIntegral_congr_fun measurableSet_Ioo
      (fun s hs ↦ mul_left_pullback_kernel φ hc hs), integral_const_mul, ← mul_assoc,
      ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma iteratedDeriv_comp_mul_left_eq (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun y ↦ f (c * y)) x = c ^ n * iteratedDeriv n f (c * x) := by
  induction n generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun y ↦ f (c * y)) = fun y ↦ c * deriv f (c * y) from
        funext fun y ↦ deriv_comp_mul_left c f y,
      iteratedDeriv_const_mul_field, ih (deriv f) x, ← iteratedDeriv_succ', pow_succ']
    ring

/-- **Linear spatial scaling for `MeasureTheory.riemannLiouvilleDerivOrder`**: for $c > 0$,
$(D_{0^+}^{n, \beta} (s \mapsto \varphi(c s)))(x) =
c^\beta (D_{0^+}^{n, \beta} \varphi)(c x)$. -/
theorem riemannLiouvilleDerivOrder_comp_mul_left {n : ℕ} {β c x : ℝ} {φ : ℝ → ℝ}
    (hc : 0 < c) :
    riemannLiouvilleDerivOrder n β 0 (fun s ↦ φ (c * s)) x =
      c ^ β * riemannLiouvilleDerivOrder n β 0 φ (c * x) := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def,
    show riemannLiouvilleIntegral ((n : ℝ) - β) 0 (fun s ↦ φ (c * s)) =
      fun y ↦ c ^ (-((n : ℝ) - β)) * riemannLiouvilleIntegral ((n : ℝ) - β) 0 φ (c * y) from
      funext fun _ ↦ riemannLiouvilleIntegral_comp_mul_left hc,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_mul_left_eq, ← mul_assoc,
    ← Real.rpow_natCast c n, ← Real.rpow_add hc, show -((n : ℝ) - β) + (n : ℝ) = β by ring]

/-- **First-coordinate spatial similarity scaling**: for $t > 0$,
$(D_{0^+}^{n, \beta} (s \mapsto \omega(s t^{-p}, y t^{-p})))(x) =
t^{-p \beta} (D_{0^+}^{n, \beta} (z_1 \mapsto \omega(z_1, y t^{-p})))(x t^{-p})$. -/
theorem riemannLiouvilleDerivOrder_fst_similarity {n : ℕ} {β p x y t : ℝ} {ω : ℝ → ℝ → ℝ}
    (ht : 0 < t) :
    riemannLiouvilleDerivOrder n β 0 (fun s ↦ ω (s * t ^ (-p)) (y * t ^ (-p))) x =
      t ^ (-p * β) *
        riemannLiouvilleDerivOrder n β 0 (fun z₁ ↦ ω z₁ (y * t ^ (-p))) (x * t ^ (-p)) := by
  have hc : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht (-p)
  have h := riemannLiouvilleDerivOrder_comp_mul_left (n := n) (β := β) (x := x)
    (φ := fun z₁ ↦ ω z₁ (y * t ^ (-p))) hc
  simpa only [mul_comm (t ^ (-p)), ← Real.rpow_mul ht.le] using h

/-- **Second-coordinate spatial similarity scaling**: for $t > 0$,
$(D_{0^+}^{n, \beta} (s \mapsto \omega(x t^{-p}, s t^{-p})))(y) =
t^{-p \beta} (D_{0^+}^{n, \beta} (z_2 \mapsto \omega(x t^{-p}, z_2)))(y t^{-p})$. -/
theorem riemannLiouvilleDerivOrder_snd_similarity {n : ℕ} {β p x y t : ℝ} {ω : ℝ → ℝ → ℝ}
    (ht : 0 < t) :
    riemannLiouvilleDerivOrder n β 0 (fun s ↦ ω (x * t ^ (-p)) (s * t ^ (-p))) y =
      t ^ (-p * β) *
        riemannLiouvilleDerivOrder n β 0 (fun z₂ ↦ ω (x * t ^ (-p)) z₂) (y * t ^ (-p)) :=
  riemannLiouvilleDerivOrder_fst_similarity (ω := Function.swap ω) ht

/-- **First-coordinate spatial Erdélyi–Kober integrability bridge**: for $\mu > 0$ and $z_1 > 0$,
left-sided Riemann–Liouville integrability of $s \mapsto \omega(s, z_2)$ at $(0, z_1)$ is
equivalent to `EKIntegrableExp 1 μ (-1) 0 ω z₁ z₂`. -/
theorem riemannLiouvilleIntegrable_iff_ekIntegrableExp_neg_fst {μ z₁ z₂ : ℝ} {ω : ℝ → ℝ → ℝ}
    (hμ : 0 < μ) (hz₁ : 0 < z₁) :
    RiemannLiouvilleIntegrable μ 0 (fun s ↦ ω s z₂) z₁ ↔
      EKIntegrableExp 1 μ (-1) 0 ω z₁ z₂ := by
  have h := riemannLiouvilleIntegrable_comp_similarity_rpow₂_iff
    (p₁ := -1) (p₂ := 0) (x := 1) (y := z₂) (ω := ω) hμ hz₁
  simpa only [neg_neg, Real.rpow_one, one_mul, neg_zero, Real.rpow_zero, mul_one] using h

/-- **First-coordinate spatial Erdélyi–Kober integral bridge**: for $\mu > 0$ and $z_1 > 0$,
$(I_{0^+}^\mu (s \mapsto \omega(s, z_2)))(z_1) =
z_1^\mu (I_{1, \mu}^{-1, 0} \omega)(z_1, z_2)$. -/
theorem riemannLiouvilleIntegral_eq_ekIntegralExp_neg_fst {μ z₁ z₂ : ℝ} {ω : ℝ → ℝ → ℝ}
    (hμ : 0 < μ) (hz₁ : 0 < z₁) :
    riemannLiouvilleIntegral μ 0 (fun s ↦ ω s z₂) z₁ =
      z₁ ^ μ * ekIntegralExp 1 μ (-1) 0 ω z₁ z₂ := by
  have h := riemannLiouvilleIntegral_comp_similarity_rpow₂
    (p₁ := -1) (p₂ := 0) (x := 1) (y := z₂) (ω := ω) hμ hz₁
  simpa only [neg_neg, Real.rpow_one, one_mul, neg_zero, Real.rpow_zero, mul_one] using h

/-- **Second-coordinate spatial Erdélyi–Kober integrability bridge**: for $\mu > 0$ and $z_2 > 0$,
left-sided Riemann–Liouville integrability of $s \mapsto \omega(z_1, s)$ at $(0, z_2)$ is
equivalent to `EKIntegrableExp 1 μ 0 (-1) ω z₁ z₂`. -/
theorem riemannLiouvilleIntegrable_iff_ekIntegrableExp_neg_snd {μ z₁ z₂ : ℝ} {ω : ℝ → ℝ → ℝ}
    (hμ : 0 < μ) (hz₂ : 0 < z₂) :
    RiemannLiouvilleIntegrable μ 0 (fun s ↦ ω z₁ s) z₂ ↔
      EKIntegrableExp 1 μ 0 (-1) ω z₁ z₂ :=
  (riemannLiouvilleIntegrable_iff_ekIntegrableExp_neg_fst (ω := Function.swap ω) hμ hz₂).trans
    ekIntegrableExp_swap_iff

/-- **Second-coordinate spatial Erdélyi–Kober integral bridge**: for $\mu > 0$ and $z_2 > 0$,
$(I_{0^+}^\mu (s \mapsto \omega(z_1, s)))(z_2) =
z_2^\mu (I_{1, \mu}^{0, -1} \omega)(z_1, z_2)$. -/
theorem riemannLiouvilleIntegral_eq_ekIntegralExp_neg_snd {μ z₁ z₂ : ℝ} {ω : ℝ → ℝ → ℝ}
    (hμ : 0 < μ) (hz₂ : 0 < z₂) :
    riemannLiouvilleIntegral μ 0 (fun s ↦ ω z₁ s) z₂ =
      z₂ ^ μ * ekIntegralExp 1 μ 0 (-1) ω z₁ z₂ := by
  rw [riemannLiouvilleIntegral_eq_ekIntegralExp_neg_fst (ω := Function.swap ω) hμ hz₂,
    ekIntegralExp_swap]

private lemma eulerProdOp_zero_snd_congr (n : ℕ) (τ p₁ z₂ : ℝ) {F₁ F₂ : ℝ → ℝ → ℝ}
    (h : ∀ w₁, F₁ w₁ z₂ = F₂ w₁ z₂) (w₁ : ℝ) :
    eulerProdOp n τ p₁ 0 F₁ w₁ z₂ = eulerProdOp n τ p₁ 0 F₂ w₁ z₂ := by
  induction n generalizing w₁ with
  | zero => simpa using h w₁
  | succ k ih =>
    simp only [eulerProdOp_succ, eulerStepOp_def, zero_mul, sub_zero, ih w₁,
      show (fun w ↦ eulerProdOp k τ p₁ 0 F₁ w z₂) = fun w ↦ eulerProdOp k τ p₁ 0 F₂ w z₂ from
        funext ih]

/-- **First-coordinate spatial Erdélyi–Kober derivative bridge**: for $\beta < n$, $z_1 > 0$, and
$w_1 \mapsto (I_{1, n - \beta}^{-1, 0} \omega)(w_1, z_2)$ of class $C^n$ at $z_1$,
$(D_{0^+}^{n, \beta} (s \mapsto \omega(s, z_2)))(z_1) =
z_1^{-\beta} (D_{1 - \beta, \beta}^{n; -1, 0} \omega)(z_1, z_2)$. -/
theorem riemannLiouvilleDerivOrder_eq_ekDerivExp_neg_fst {n : ℕ} {β z₁ z₂ : ℝ}
    {ω : ℝ → ℝ → ℝ} (hβ : β < (n : ℝ)) (hz₁ : 0 < z₁)
    (hcd : ContDiffAt ℝ n (fun w₁ ↦ ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 ω w₁ z₂) z₁) :
    riemannLiouvilleDerivOrder n β 0 (fun s ↦ ω s z₂) z₁ =
      z₁ ^ (-β) * ekDerivExp n (1 - β) β (-1) 0 ω z₁ z₂ := by
  let ω₁ : ℝ → ℝ → ℝ := fun u₁ _ ↦ ω u₁ z₂
  have hek_eq : ∀ w₁ w₂,
      ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 ω₁ w₁ w₂ =
        ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 ω w₁ z₂ := fun w₁ w₂ ↦ by
    rw [ekIntegralExp_of_pos (sub_pos.mpr hβ), ekIntegralExp_of_pos (sub_pos.mpr hβ)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
    simp only [ω₁, Real.rpow_zero, mul_one]
  have hcd₁ : ContDiffAt ℝ n
      (Function.uncurry (ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 ω₁))
      (1 * z₁ ^ (-(-1 : ℝ)), z₂ * z₁ ^ (-(0 : ℝ))) := by
    have hpt : (1 * z₁ ^ (-(-1 : ℝ)), z₂ * z₁ ^ (-(0 : ℝ))) = (z₁, z₂) := by simp
    rw [hpt, show Function.uncurry (ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 ω₁) =
      (fun w₁ ↦ ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 ω w₁ z₂) ∘ Prod.fst from
      funext fun ⟨w₁, w₂⟩ ↦ hek_eq w₁ w₂]
    exact hcd.comp (z₁, z₂) contDiffAt_fst
  have hsim := riemannLiouvilleDerivOrder_comp_similarity_rpow₂
    (p₁ := -1) (p₂ := 0) (x := 1) (y := z₂) (ω := ω₁) hβ hz₁ hcd₁
  simp only [neg_neg, Real.rpow_one, one_mul, neg_zero, Real.rpow_zero, mul_one] at hsim
  have hlhs : riemannLiouvilleDerivOrder n β 0 (fun s ↦ ω s z₂) z₁ =
      riemannLiouvilleDerivOrder n β 0 (fun s ↦ ω₁ s z₂) z₁ := rfl
  rw [hlhs, hsim]; congr 1
  rw [ekDerivExp_def, ekDerivExp_def, sub_add_cancel]
  exact eulerProdOp_zero_snd_congr n (1 - β) (-1) z₂ (fun w₁ ↦ hek_eq w₁ z₂) z₁

/-- **Second-coordinate spatial Erdélyi–Kober derivative bridge**: for $\beta < n$, $z_2 > 0$, and
$w_2 \mapsto (I_{1, n - \beta}^{0, -1} \omega)(z_1, w_2)$ of class $C^n$ at $z_2$,
$(D_{0^+}^{n, \beta} (s \mapsto \omega(z_1, s)))(z_2) =
z_2^{-\beta} (D_{1 - \beta, \beta}^{n; 0, -1} \omega)(z_1, z_2)$. -/
theorem riemannLiouvilleDerivOrder_eq_ekDerivExp_neg_snd {n : ℕ} {β z₁ z₂ : ℝ}
    {ω : ℝ → ℝ → ℝ} (hβ : β < (n : ℝ)) (hz₂ : 0 < z₂)
    (hcd : ContDiffAt ℝ n (fun w₂ ↦ ekIntegralExp 1 ((n : ℝ) - β) 0 (-1) ω z₁ w₂) z₂) :
    riemannLiouvilleDerivOrder n β 0 (fun s ↦ ω z₁ s) z₂ =
      z₂ ^ (-β) * ekDerivExp n (1 - β) β 0 (-1) ω z₁ z₂ := by
  have hcd' : ContDiffAt ℝ n
      (fun w₂ ↦ ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 (Function.swap ω) w₂ z₁) z₂ := by
    simpa only [ekIntegralExp_swap] using hcd
  rw [show (fun s ↦ ω z₁ s) = fun s ↦ Function.swap ω s z₁ from rfl,
    riemannLiouvilleDerivOrder_eq_ekDerivExp_neg_fst hβ hz₂ hcd', ekDerivExp_swap]

/-- **Combined first-coordinate spatial similarity Erdélyi–Kober reduction**: for $\beta < n$,
$x > 0$, $t > 0$, and $w_1 \mapsto (I_{1, n - \beta}^{-1, 0} \omega)(w_1, y t^{-p})$ of class
$C^n$ at $x t^{-p}$,
$(D_{0^+}^{n, \beta} (s \mapsto \omega(s t^{-p}, y t^{-p})))(x) =
t^{-p \beta} (x t^{-p})^{-\beta} (D_{1 - \beta, \beta}^{n; -1, 0} \omega)(x t^{-p}, y t^{-p})$. -/
theorem riemannLiouvilleDerivOrder_fst_similarity_eq_ekDerivExp {n : ℕ} {β p x y t : ℝ}
    {ω : ℝ → ℝ → ℝ} (hβ : β < (n : ℝ)) (hx : 0 < x) (ht : 0 < t)
    (hcd : ContDiffAt ℝ n
      (fun w₁ ↦ ekIntegralExp 1 ((n : ℝ) - β) (-1) 0 ω w₁ (y * t ^ (-p)))
      (x * t ^ (-p))) :
    riemannLiouvilleDerivOrder n β 0 (fun s ↦ ω (s * t ^ (-p)) (y * t ^ (-p))) x =
      t ^ (-p * β) * ((x * t ^ (-p)) ^ (-β) *
        ekDerivExp n (1 - β) β (-1) 0 ω (x * t ^ (-p)) (y * t ^ (-p))) := by
  rw [riemannLiouvilleDerivOrder_fst_similarity ht,
    riemannLiouvilleDerivOrder_eq_ekDerivExp_neg_fst hβ
      (mul_pos hx (Real.rpow_pos_of_pos ht _)) hcd]

/-- **Combined second-coordinate spatial similarity Erdélyi–Kober reduction**: for $\beta < n$,
$y > 0$, $t > 0$, and $w_2 \mapsto (I_{1, n - \beta}^{0, -1} \omega)(x t^{-p}, w_2)$ of class
$C^n$ at $y t^{-p}$,
$(D_{0^+}^{n, \beta} (s \mapsto \omega(x t^{-p}, s t^{-p})))(y) =
t^{-p \beta} (y t^{-p})^{-\beta} (D_{1 - \beta, \beta}^{n; 0, -1} \omega)(x t^{-p}, y t^{-p})$. -/
theorem riemannLiouvilleDerivOrder_snd_similarity_eq_ekDerivExp {n : ℕ} {β p x y t : ℝ}
    {ω : ℝ → ℝ → ℝ} (hβ : β < (n : ℝ)) (hy : 0 < y) (ht : 0 < t)
    (hcd : ContDiffAt ℝ n
      (fun w₂ ↦ ekIntegralExp 1 ((n : ℝ) - β) 0 (-1) ω (x * t ^ (-p)) w₂)
      (y * t ^ (-p))) :
    riemannLiouvilleDerivOrder n β 0 (fun s ↦ ω (x * t ^ (-p)) (s * t ^ (-p))) y =
      t ^ (-p * β) * ((y * t ^ (-p)) ^ (-β) *
        ekDerivExp n (1 - β) β 0 (-1) ω (x * t ^ (-p)) (y * t ^ (-p))) := by
  rw [riemannLiouvilleDerivOrder_snd_similarity ht,
    riemannLiouvilleDerivOrder_eq_ekDerivExp_neg_snd hβ
      (mul_pos hy (Real.rpow_pos_of_pos ht _)) hcd]

end SpatialScalingAndBridge

end PaperLib.MeasureTheory
