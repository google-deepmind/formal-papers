module

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.WeightedSpace
public import PaperLib.Analysis.ODE.BihariOsgood
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Caputo Fractional Asymptotics, Regularity Bootstrap, and Bihari Inverse

Develops foundational fractional calculus and nonlinear comparison infrastructure on top
of `PaperLib.Analysis.SpecialFunctions.HilferFractional.WeightedSpace` and
`PaperLib.Analysis.ODE.BihariOsgood`:

1. **Interval-integrable semigroup & Caputo right-inversion**: Tonelli/Fubini semigroup
   composition $I_{a^+}^\alpha I_{a^+}^\beta f = I_{a^+}^{\alpha + \beta} f$ for
   interval-integrable functions when $\alpha, \beta > 0$ and $\alpha + \beta \ge 1$, together
   with the Caputo–Volterra right-inverse identity
   $I_{a^+}^\alpha ({}^C D_{a^+}^\alpha f)(x) = f(x) - f(a)$ for absolutely continuous
   functions on $[a, x]$.
2. **Lower-order Caputo integrability, semigroup reduction, and $C_{1 - \alpha}^1$ bootstrap**:
   monotone integrability of the Caputo kernel across $0 < \beta < \alpha < 1$, the lower-order
   representation ${}^C D_{a^+}^\beta f = I_{a^+}^{\alpha - \beta} ({}^C D_{a^+}^\alpha f)$,
   order-$(\alpha + 1)$ primitive representations, and the full regularity bootstrap when
   ${}^C D_{a^+}^\alpha f$ agrees a.e. (or pointwise on $(a, b]$) with a function in
   $C_{1 - \alpha}^1([a, b])$.
3. **Large-time fractional integral asymptotics & Caputo L'Hôpital rule**: dominated-convergence
   asymptotics of $\tau^{-\alpha} (I_{0^+}^{\alpha + 1} f)(\tau)$ for $f \in L^1((0, \infty))$ and
   the Caputo L'Hôpital limit
   $\lim_{\tau \to \infty} x(\tau) / \tau^\alpha = L / \Gamma(1 + \alpha)$ from
   $\lim_{\tau \to \infty} ({}^C D_{0^+}^\alpha x)(\tau) = L$, with positive power-law and
   negative non-integrable kernel sharpness witnesses.
4. **Bihari primitive inverse & global surjectivity**: the left/right inverse `ODE.bihariInv` of
   `ODE.bihariPrimitive` on $(0, \infty)$, nonnegativity, strict monotonicity, order-preservation
   equivalences, and surjectivity onto $[0, \infty)$ under divergence at $\infty$ or linear
   growth bounds $\omega(\sigma) \le C \sigma$.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegral_comp_of_intervalIntegrable`,
  `MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_absolutelyContinuousOnInterval`:
  semigroup law for interval-integrable functions ($\alpha + \beta \ge 1$) and Caputo–Volterra
  right-inversion for absolutely continuous functions.
- `MeasureTheory.riemannLiouvilleIntegrable_caputoDeriv_of_lt`,
  `MeasureTheory.caputoDeriv_eq_riemannLiouvilleIntegral_caputoDeriv`,
  `MeasureTheory.caputoDeriv_eq_riemannLiouvilleIntegral_caputoDeriv_of_memWeightedContinuousOn`:
  lower-order Caputo integrability and fractional integral reduction for
  $0 < \beta < \alpha < 1$.
- `MeasureTheory.riemannLiouvilleIntegral_add_one_eq_primitive`,
  `MeasureTheory.riemannLiouvilleIntegral_primitive_eq_add_one`,
  `MeasureTheory.riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn`,
  `MeasureTheory.riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn_of_eqOn`:
  order-$(\alpha + 1)$ primitive identities and Caputo $C_{1 - \alpha}^1$ regularity bootstrap.
- `MeasureTheory.tendsto_rpow_neg_mul_riemannLiouvilleIntegral_add_one`,
  `MeasureTheory.tendsto_riemannLiouvilleIntegral_add_one_div_rpow`,
  `MeasureTheory.tendsto_div_rpow_of_tendsto_caputoDeriv`,
  `MeasureTheory.tendsto_div_rpow_of_tendsto_caputoDeriv_of_memWeightedContDiffOn`:
  large-time Riemann–Liouville asymptotics and Caputo L'Hôpital rule, plus sharpness witnesses.
- `ODE.bihariInv`, `ODE.bihariInv_def`, `ODE.bihariInv_nonneg`, `ODE.bihariInv_pos`,
  `ODE.bihariInv_pos_iff`, `ODE.bihariInv_bihariPrimitive`, `ODE.bihariPrimitive_bihariInv`,
  `ODE.le_bihariInv_of_bihariPrimitive_le`, `ODE.bihariInv_le_of_le_bihariPrimitive`,
  `ODE.strictMonoOn_bihariInv`, `ODE.bihariInv_monoOn`,
  `ODE.Ici_subset_image_bihariPrimitive_of_tendsto`,
  `ODE.tendsto_bihariPrimitive_atTop_of_le_mul`: inverse of the Bihari reciprocal primitive and
  global surjectivity criteria.

## References

* Mohammed Dahan Kassim, Nasser Eddine Tatar, *Convergence of solutions of fractional
  differential equations to power-type functions*, arXiv:2011.09562 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology Interval

namespace MeasureTheory

private lemma integrableOn_beta_kernel_Ioo {p q s x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hsx : s < x) :
    IntegrableOn
      (fun t : ℝ ↦ ((x - t) ^ (p - 1) / Real.Gamma p) * ((t - s) ^ (q - 1) / Real.Gamma q))
      (Ioo s x) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (t - s) ^ (q - 1) * (x - t) ^ (p - 1)) (Ioo s x) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hsx.le).mp
      (intervalIntegrable_sub_rpow_mul_sub_rpow hq hp hsx.le)
  exact IntegrableOn.congr_fun (hint.div_const (Real.Gamma p * Real.Gamma q))
    (fun t _ ↦ by ring) measurableSet_Ioo

private lemma integral_beta_kernel_Ioo {p q s x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hsx : s < x) :
    (∫ t in Ioo s x, ((x - t) ^ (p - 1) / Real.Gamma p) * ((t - s) ^ (q - 1) / Real.Gamma q)) =
      (x - s) ^ (p + q - 1) / Real.Gamma (p + q) := by
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hpull : (∫ t in Ioo s x,
      ((x - t) ^ (p - 1) / Real.Gamma p) * ((t - s) ^ (q - 1) / Real.Gamma q)) =
      (Real.Gamma q)⁻¹ * riemannLiouvilleIntegral p s (fun t ↦ (t - s) ^ (q - 1)) x := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hpull, riemannLiouvilleIntegral_sub_rpow hp (by linarith) hsx,
    show q - 1 + 1 = q by ring, show p + (q - 1) + 1 = p + q by ring,
    show p + (q - 1) = p + q - 1 by ring]
  field_simp [hGq.ne']

private lemma riemannLiouvilleIntegral_comp_of_integrable_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p q a x : ℝ} {g : ℝ → E}
    (hp : 0 < p) (hq : 0 < q)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a x)))
    (hg_pq : IntegrableOn
      (fun s : ℝ ↦ ((x - s) ^ (p + q - 1) / Real.Gamma (p + q)) * ‖g s‖) (Ioo a x)) :
    riemannLiouvilleIntegral p a (riemannLiouvilleIntegral q a g) x =
      riemannLiouvilleIntegral (p + q) a g x := by
  let μ : Measure ℝ := volume.restrict (Ioo a x)
  let S : Set (ℝ × ℝ) := {u : ℝ × ℝ | u.2 < u.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → E := S.indicator fun u ↦
    (((x - u.1) ^ (p - 1) / Real.Gamma p) * ((u.1 - u.2) ^ (q - 1) / Real.Gamma q)) • g u.2
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm1 : Measurable fun u : ℝ × ℝ ↦ (x - u.1) ^ (p - 1) / Real.Gamma p :=
      ((measurable_const.sub measurable_fst).pow_const _).div_const _
    have hm2 : Measurable fun u : ℝ × ℝ ↦ (u.1 - u.2) ^ (q - 1) / Real.Gamma q :=
      ((measurable_fst.sub measurable_snd).pow_const _).div_const _
    exact (hm1.mul hm2).aestronglyMeasurable.smul
      (hg_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hK_slice_s : ∀ s ∈ Ioo a x, ∀ t ∈ Ioo a x, K (t, s) = (Ioo s x).indicator
      (fun t ↦ (((x - t) ^ (p - 1) / Real.Gamma p) *
        ((t - s) ^ (q - 1) / Real.Gamma q)) • g s) t := by
    intro s _ t ht
    dsimp only [K]
    by_cases hst : s < t
    · rw [indicator_of_mem (s := S) hst, indicator_of_mem (s := Ioo s x) ⟨hst, ht.2⟩]
    · rw [indicator_of_notMem (s := S) hst,
        indicator_of_notMem (s := Ioo s x) fun h ↦ hst h.1]
  have hK_slice_t : ∀ t ∈ Ioo a x, ∀ s ∈ Ioo a x, K (t, s) = (Ioo a t).indicator
      (fun s ↦ ((x - t) ^ (p - 1) / Real.Gamma p) •
        (((t - s) ^ (q - 1) / Real.Gamma q) • g s)) s := by
    intro t _ s hs
    dsimp only [K]
    by_cases hst : s < t
    · rw [indicator_of_mem (s := S) hst,
        indicator_of_mem (s := Ioo a t) ⟨hs.1, hst⟩, smul_smul]
    · rw [indicator_of_notMem (s := S) hst,
        indicator_of_notMem (s := Ioo a t) fun h ↦ hst h.2]
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s x ⊆ Ioo a x := Ioo_subset_Ioo_left hs.1.le
      have hint : Integrable
          ((Ioo s x).indicator fun t ↦ (((x - t) ^ (p - 1) / Real.Gamma p) *
            ((t - s) ^ (q - 1) / Real.Gamma q)) • g s) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (integrableOn_beta_kernel_Ioo hp hq hs.2).smul_const (g s)
      exact hint.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hK_slice_s s hs t ht).symm)
    · refine hg_pq.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s x ⊆ Ioo a x := Ioo_subset_Ioo_left hs.1.le
      symm
      calc ∫ t, ‖K (t, s)‖ ∂μ
          = ∫ t, (Ioo s x).indicator (fun t ↦ (((x - t) ^ (p - 1) / Real.Gamma p) *
              ((t - s) ^ (q - 1) / Real.Gamma q)) * ‖g s‖) t ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [hK_slice_s s hs t ht, norm_indicator_eq_indicator_norm]
            by_cases hst : t ∈ Ioo s x
            · have hxt : 0 < x - t := sub_pos.mpr hst.2
              have hts : 0 < t - s := sub_pos.mpr hst.1
              simp [indicator_of_mem hst, norm_smul,
                abs_of_pos (Real.rpow_pos_of_pos hxt _),
                abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGp, abs_of_pos hGq]
            · simp [indicator_of_notMem hst]
        _ = ∫ t in Ioo s x, (((x - t) ^ (p - 1) / Real.Gamma p) *
              ((t - s) ^ (q - 1) / Real.Gamma q)) * ‖g s‖ := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
        _ = (∫ t in Ioo s x, ((x - t) ^ (p - 1) / Real.Gamma p) *
              ((t - s) ^ (q - 1) / Real.Gamma q)) * ‖g s‖ :=
            integral_mul_const _ _
        _ = ((x - s) ^ (p + q - 1) / Real.Gamma (p + q)) * ‖g s‖ := by
            rw [integral_beta_kernel_Ioo hp hq hs.2]
  have hlhs : riemannLiouvilleIntegral p a (riemannLiouvilleIntegral q a g) x =
      ∫ u, K u ∂(μ.prod μ) := by
    rw [integral_prod K hK_int, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsub : Ioo a t ⊆ Ioo a x := Ioo_subset_Ioo_right ht.2.le
    have hslice : (∫ s, K (t, s) ∂μ) = ∫ s, (Ioo a t).indicator
        (fun s ↦ ((x - t) ^ (p - 1) / Real.Gamma p) •
          (((t - s) ^ (q - 1) / Real.Gamma q) • g s)) s ∂μ :=
      integral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hK_slice_t t ht s hs)
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_smul, riemannLiouvilleIntegral_def]
  have hrhs : (∫ u, K u ∂(μ.prod μ)) = riemannLiouvilleIntegral (p + q) a g x := by
    rw [integral_prod_symm K hK_int, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Ioo s x ⊆ Ioo a x := Ioo_subset_Ioo_left hs.1.le
    have hslice : (∫ t, K (t, s) ∂μ) = ∫ t, (Ioo s x).indicator
        (fun t ↦ (((x - t) ^ (p - 1) / Real.Gamma p) *
          ((t - s) ^ (q - 1) / Real.Gamma q)) • g s) t ∂μ :=
      integral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hK_slice_s s hs t ht)
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_smul_const, integral_beta_kernel_Ioo hp hq hs.2]
  exact hlhs.trans hrhs

/-! ### Semigroup Composition for Interval-Integrable Functions and Caputo Right-Inverse -/

section SemigroupAndCaputoFTC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Riemann–Liouville semigroup theorem for interval-integrable functions**: on a real Banach
space $E$, for $\alpha > 0$, $\beta > 0$ with $1 \le \alpha + \beta$, $a \le x$, and
$f \in L^1([a, x]; E)$,
$(I_{a^+}^\alpha (I_{a^+}^\beta f))(x) = (I_{a^+}^{\alpha + \beta} f)(x)$. -/
theorem riemannLiouvilleIntegral_comp_of_intervalIntegrable [CompleteSpace E]
    {α β a x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α + β) (hax : a ≤ x)
    (hf : IntervalIntegrable f volume a x) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x := by
  rcases hax.eq_or_lt with rfl | _
  · simp
  · have hf_int : IntegrableOn f (Ioo a x) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp hf
    have hGαβ : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (add_pos hα hβ)
    have hdom : IntegrableOn
        (fun s : ℝ ↦ ((x - a) ^ (α + β - 1) / Real.Gamma (α + β)) * ‖f s‖) (Ioo a x) :=
      hf_int.norm.const_mul _
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ ((x - s) ^ (α + β - 1) / Real.Gamma (α + β)) * ‖f s‖)
        (volume.restrict (Ioo a x)) :=
      (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.mul
        hf_int.norm.aestronglyMeasurable
    have hf_pq : IntegrableOn
        (fun s : ℝ ↦ ((x - s) ^ (α + β - 1) / Real.Gamma (α + β)) * ‖f s‖) (Ioo a x) := by
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hxs : 0 ≤ x - s := (sub_pos.mpr hs.2).le
      have hle_pow : (x - s) ^ (α + β - 1) ≤ (x - a) ^ (α + β - 1) :=
        Real.rpow_le_rpow hxs (sub_le_sub_left hs.1.le x) (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hxs _) hGαβ.le)
        (norm_nonneg _))]
      gcongr
    exact riemannLiouvilleIntegral_comp_of_integrable_norm hα hβ
      hf_int.aestronglyMeasurable hf_pq

/-- **Caputo–Volterra right-inverse theorem for absolutely continuous functions**: for
$0 < \alpha < 1$, $a \le x$, and $f : \mathbb{R} \to \mathbb{R}$ absolutely continuous on
$[a, x]$, $(I_{a^+}^\alpha ({}^C D_{a^+}^\alpha f))(x) = f(x) - f(a)$. -/
theorem riemannLiouvilleIntegral_caputoDeriv_of_absolutelyContinuousOnInterval
    {α a x : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a ≤ x)
    (hf : AbsolutelyContinuousOnInterval f a x) :
    riemannLiouvilleIntegral α a (caputoDeriv α a f) x = f x - f a := by
  have hcomp := riemannLiouvilleIntegral_comp_of_intervalIntegrable
    hα0 (sub_pos.mpr hα1) (by linarith) hax hf.intervalIntegrable_deriv
  have hcap : caputoDeriv α a f = riemannLiouvilleIntegral (1 - α) a (deriv f) :=
    funext (caputoDeriv_def α a f)
  rw [hcap, hcomp, add_sub_cancel, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hax, hf.integral_deriv_eq_sub]

end SemigroupAndCaputoFTC

/-! ### Lower-Order Caputo Integrability, Order Reduction, and $C_{1 - \alpha}^1$ Bootstrap -/

section CaputoOrderReductionAndBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of Caputo kernel integrability with respect to the differentiation order: for
$0 < \beta < \alpha < 1$ and $a < x$, `RiemannLiouvilleIntegrable (1 - α) a g x` implies
`RiemannLiouvilleIntegrable (1 - β) a g x`. -/
theorem riemannLiouvilleIntegrable_caputoDeriv_of_lt
    {α β a x : ℝ} {g : ℝ → E}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1) (hax : a < x)
    (hg : RiemannLiouvilleIntegrable (1 - α) a g x) :
    RiemannLiouvilleIntegrable (1 - β) a g x := by
  rw [riemannLiouvilleIntegrable_iff] at hg ⊢
  have h1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h1β_mem : (1 - β) ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (hβα.trans hα), sub_lt_self 1 hβ⟩
  have h1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β_mem.1
  have hxa_pos : 0 < x - a := sub_pos.mpr hax
  let C : ℝ := (Real.Gamma (1 - α) / Real.Gamma (1 - β)) * (x - a) ^ (α - β)
  have hheq : ∀ t ∈ Ioo a x,
      ((x - t) ^ (1 - β - 1) / Real.Gamma (1 - β)) • g t =
        ((Real.Gamma (1 - α) / Real.Gamma (1 - β)) * (x - t) ^ (α - β)) •
          (((x - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • g t) := by
    intro t ht
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    rw [smul_smul]
    congr 1
    calc (x - t) ^ (1 - β - 1) / Real.Gamma (1 - β)
        = (Real.Gamma (1 - α) / Real.Gamma (1 - β)) *
            ((x - t) ^ ((α - β) + (1 - α - 1)) / Real.Gamma (1 - α)) := by
          rw [show (α - β) + (1 - α - 1) = 1 - β - 1 by ring]
          field_simp [h1α.ne', h1β.ne']
      _ = ((Real.Gamma (1 - α) / Real.Gamma (1 - β)) * (x - t) ^ (α - β)) *
            ((x - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) := by
          rw [Real.rpow_add hxt]; ring
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ((x - t) ^ (1 - β - 1) / Real.Gamma (1 - β)) • g t)
      (volume.restrict (Ioo a x)) := by
    have hsm : AEStronglyMeasurable
        (fun t ↦ ((Real.Gamma (1 - α) / Real.Gamma (1 - β)) * (x - t) ^ (α - β)) •
          (((x - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • g t))
        (volume.restrict (Ioo a x)) :=
      ((measurable_const.mul
        ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable).smul
        hg.aestronglyMeasurable
    exact hsm.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hheq t ht).symm)
  refine (hg.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hxt : 0 < x - t := sub_pos.mpr ht.2
  have hle_pow : (x - t) ^ (α - β) ≤ (x - a) ^ (α - β) :=
    Real.rpow_le_rpow hxt.le (sub_le_sub_left ht.1.le x) (by linarith)
  have hC_pos : 0 < Real.Gamma (1 - α) / Real.Gamma (1 - β) * (x - a) ^ (α - β) :=
    mul_pos (div_pos h1α h1β) (Real.rpow_pos_of_pos hxa_pos _)
  rw [hheq t ht, norm_smul, Real.norm_of_nonneg (mul_nonneg (div_nonneg h1α.le h1β.le)
    (Real.rpow_nonneg hxt.le _))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle_pow (div_nonneg h1α.le h1β.le)) (norm_nonneg _)

/-- **Lower-order Caputo fractional derivative via fractional integration**: on a real Banach space
$E$, for $0 < \beta < \alpha < 1$, $a \le x$, and $f : \mathbb{R} \to E$, if $x \le a$ or
`RiemannLiouvilleIntegrable (1 - α) a (deriv f) x`, then
$({}^C D_{a^+}^\beta f)(x) = (I_{a^+}^{\alpha - \beta} ({}^C D_{a^+}^\alpha f))(x)$. -/
theorem caputoDeriv_eq_riemannLiouvilleIntegral_caputoDeriv [CompleteSpace E]
    {α β a x : ℝ} {f : ℝ → E}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1) (hax : a ≤ x)
    (hf : x ≤ a ∨ RiemannLiouvilleIntegrable (1 - α) a (deriv f) x) :
    caputoDeriv β a f x = riemannLiouvilleIntegral (α - β) a (caputoDeriv α a f) x := by
  rcases hax.eq_or_lt with rfl | hax_lt
  · simp [caputoDeriv_def]
  · have hg : RiemannLiouvilleIntegrable (1 - α) a (deriv f) x :=
      hf.resolve_left (not_le_of_gt hax_lt)
    have hg_beta : RiemannLiouvilleIntegrable (1 - β) a (deriv f) x :=
      riemannLiouvilleIntegrable_caputoDeriv_of_lt hβ hβα hα hax_lt hg
    let g : ℝ → E := deriv f
    let p : ℝ := α - β
    let q : ℝ := 1 - α
    have hp : 0 < p := sub_pos.mpr hβα
    have hq : 0 < q := sub_pos.mpr hα
    have hpq : p + q = 1 - β := by dsimp [p, q]; ring
    have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
    have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a x)) := by
      have h1 : AEStronglyMeasurable
          (fun t ↦ ((x - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • g t)
          (volume.restrict (Ioo a x)) :=
        (riemannLiouvilleIntegrable_iff.mp hg).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun t ↦ ((x - t) ^ (1 - (1 - α)) * Real.Gamma (1 - α)) •
            (((x - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • g t))
          (volume.restrict (Ioo a x)) :=
        (((measurable_const.sub measurable_id).pow_const _).mul
          measurable_const).aestronglyMeasurable.smul h1
      refine h2.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
      have hxt : 0 < x - t := sub_pos.mpr ht.2
      dsimp only
      rw [smul_smul, show (x - t) ^ (1 - (1 - α)) * Real.Gamma (1 - α) *
          ((x - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) =
          ((x - t) ^ (1 - (1 - α)) * (x - t) ^ (1 - α - 1)) *
            (Real.Gamma (1 - α) / Real.Gamma (1 - α)) by ring,
        ← Real.rpow_add hxt, show (1 - (1 - α)) + (1 - α - 1) = 0 by ring, Real.rpow_zero,
        div_self hGq.ne', mul_one, one_smul]
    have hg_pq : IntegrableOn
        (fun s : ℝ ↦ ((x - s) ^ (p + q - 1) / Real.Gamma (p + q)) * ‖g s‖) (Ioo a x) := by
      refine IntegrableOn.congr_fun ((riemannLiouvilleIntegrable_iff.mp hg_beta).norm)
        (fun s hs ↦ ?_) measurableSet_Ioo
      have hxs : 0 < x - s := sub_pos.mpr hs.2
      rw [hpq, norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hxs.le _) hG1β.le)]
    have hcomp := riemannLiouvilleIntegral_comp_of_integrable_norm hp hq hg_meas hg_pq
    rw [hpq] at hcomp
    exact hcomp.symm

/-- Lower-order Caputo fractional derivative representation when $f' \in C_\mu([a, b]; E)$ for
some $\mu < 1$. -/
theorem caputoDeriv_eq_riemannLiouvilleIntegral_caputoDeriv_of_memWeightedContinuousOn
    [CompleteSpace E] {α β μ a b x : ℝ} {f : ℝ → E}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1) (hμ : μ < 1)
    (hf : MemWeightedContinuousOn μ a b (deriv f)) (hx : x ∈ Icc a b) :
    caputoDeriv β a f x = riemannLiouvilleIntegral (α - β) a (caputoDeriv α a f) x :=
  caputoDeriv_eq_riemannLiouvilleIntegral_caputoDeriv hβ hβα hα hx.1
    (Or.inr (riemannLiouvilleIntegrable_of_memWeightedContinuousOn (sub_pos.mpr hα) hμ hf hx))

/-- Order-$(\alpha + 1)$ Riemann–Liouville fractional integral as the interval primitive of
$I_{a^+}^\alpha g$: for $\alpha > 0$, $a \le x$, and $g \in L^1([a, x])$,
$(I_{a^+}^{\alpha + 1} g)(x) = \int_a^x (I_{a^+}^\alpha g)(s)\,\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_add_one_eq_primitive
    {α a x : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hax : a ≤ x) (hg : IntervalIntegrable g volume a x) :
    riemannLiouvilleIntegral (α + 1) a g x =
      ∫ s in a..x, riemannLiouvilleIntegral α a g s := by
  have hcomp := riemannLiouvilleIntegral_comp_of_intervalIntegrable
    zero_lt_one hα (by linarith) hax hg
  rw [add_comm 1 α] at hcomp
  rw [← hcomp, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hax]

/-- Applying $I_{a^+}^\alpha$ to the interval primitive $s \mapsto \int_a^s g(t)\,\mathrm{d}t$
yields $(I_{a^+}^{\alpha + 1} g)(x)$ for $\alpha > 0$, $a \le x$, and $g \in L^1([a, x])$. -/
theorem riemannLiouvilleIntegral_primitive_eq_add_one
    {α a x : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hax : a ≤ x) (hg : IntervalIntegrable g volume a x) :
    riemannLiouvilleIntegral α a (fun s ↦ ∫ t in a..s, g t) x =
      riemannLiouvilleIntegral (α + 1) a g x := by
  have hcomp := riemannLiouvilleIntegral_comp_of_intervalIntegrable
    hα zero_lt_one (by linarith) hax hg
  rw [← hcomp]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.1.le]

private lemma memWeightedContinuousOn_sub_rpow_div_gamma_mul (α a b c : ℝ) :
    MemWeightedContinuousOn (1 - α) a b (fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) * c) :=
  (memWeightedContinuousOn_sub_rpow_smul (δ := α) (by linarith) (c / Real.Gamma α)).congr
    fun _ _ ↦ by dsimp only; rw [smul_eq_mul]; ring

private lemma riemannLiouvilleIntegral_sub_rpow_div_gamma_mul
    {α a s : ℝ} (hα0 : 0 < α) (h1α : 0 < 1 - α) (has : a < s) (c : ℝ) :
    riemannLiouvilleIntegral (1 - α) a
      (fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) * c) s = c := by
  have hcongr : (fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) * c) =
      (c / Real.Gamma α) • fun t ↦ (t - a) ^ (α - 1) := by
    ext t; simp [smul_eq_mul]; ring
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow h1α (by linarith) has,
    show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
    show 1 - α + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
    div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hα0).ne']

/-- **Caputo $C_{1 - \alpha}^1([a, b])$ regularity bootstrap (a.e. form)**: let $0 < \alpha < 1$
and $a < b$. If $f : \mathbb{R} \to \mathbb{R}$ is absolutely continuous on $[a, b]$,
$g \in C_{1 - \alpha}^1([a, b])$, and $({}^C D_{a^+}^\alpha f)(t) = g(t)$ for a.e.
$t \in (a, b)$, then:
1. $f(x) = f(a) + \frac{(x - a)^\alpha}{\Gamma(\alpha + 1)} g(a) + (I_{a^+}^{\alpha + 1} g')(x)$
   for all $x \in [a, b]$;
2. `RiemannLiouvilleIntegrable (1 - α) a (deriv f) x` for all $x \in [a, b]$;
3. $({}^C D_{a^+}^\alpha f)(x) = g(x)$ for all $x \in (a, b]$;
4. for every $\beta \in (0, \alpha)$ and $x \in [a, b]$,
   `RiemannLiouvilleIntegrable (1 - β) a (deriv f) x` and
   $({}^C D_{a^+}^\beta f)(x) = (I_{a^+}^{\alpha - \beta} g)(x)$. -/
theorem riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn
    {α a b : ℝ} {f g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hab : a < b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : MemWeightedContDiffOn 1 (1 - α) a b g)
    (hfg : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      riemannLiouvilleIntegral (1 - α) a (deriv f) t = g t) :
    (∀ x ∈ Icc a b, f x = f a + ((x - a) ^ α / Real.Gamma (α + 1)) * g a +
      riemannLiouvilleIntegral (α + 1) a (deriv g) x) ∧
    (∀ x ∈ Icc a b, RiemannLiouvilleIntegrable (1 - α) a (deriv f) x) ∧
    (∀ x ∈ Ioc a b, caputoDeriv α a f x = g x) ∧
    (∀ β ∈ Ioo 0 α, ∀ x ∈ Icc a b,
      RiemannLiouvilleIntegrable (1 - β) a (deriv f) x ∧
        caputoDeriv β a f x = riemannLiouvilleIntegral (α - β) a g x) := by
  rw [memWeightedContDiffOn_one_iff] at hg
  rcases hg with ⟨hg_cont, hg_diff, hg'_mem⟩
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_lt : 1 - α < 1 := by linarith
  have hg'_int : IntervalIntegrable (deriv g) volume a b :=
    hg'_mem.intervalIntegrable h1α_lt (right_mem_Icc.mpr hab.le)
  have hg_ftc : ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, deriv g s := by
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc_right ht.2
    have hint : IntervalIntegrable (deriv g) volume a t := hg'_int.mono_set hsub
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hg_diff s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt) hint
    linarith
  have ha_repr : ∀ x ∈ Icc a b, f x = f a + ((x - a) ^ α / Real.Gamma (α + 1)) * g a +
      riemannLiouvilleIntegral (α + 1) a (deriv g) x := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hax
    · simp [Real.zero_rpow hα0.ne']
    · have hsub : uIcc a x ⊆ uIcc a b := by
        rw [uIcc_of_le hax.le, uIcc_of_le hab.le]
        exact Icc_subset_Icc_right hx.2
      have hf_x : AbsolutelyContinuousOnInterval f a x := hf.mono hsub
      have hcap_x := riemannLiouvilleIntegral_caputoDeriv_of_absolutelyContinuousOnInterval
        hα0 hα1 hax.le hf_x
      have hfg_x : ∀ᵐ t ∂(volume.restrict (Ioo a x)),
          caputoDeriv α a f t = g t :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) hfg
      have hfx : f x = f a + riemannLiouvilleIntegral α a g x := by
        have hIg : riemannLiouvilleIntegral α a (caputoDeriv α a f) x =
            riemannLiouvilleIntegral α a g x := by
          rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hfg_x] with t ht htx
          rw [ht htx]
        linarith
      let P : ℝ → ℝ := fun t ↦ ∫ s in a..t, deriv g s
      have hg_split : EqOn g ((fun _ ↦ g a) + P) (Ioo a x) := fun t ht ↦ by
        dsimp only [Pi.add_apply, P]
        exact hg_ftc t ⟨ht.1.le, ht.2.le.trans hx.2⟩
      have hP_cont : ContinuousOn P (Icc a x) := by
        simpa only [P, uIcc_of_le hax.le] using
          intervalIntegral.continuousOn_primitive_interval' (hg'_int.mono_set hsub) left_mem_uIcc
      have hint1 : RiemannLiouvilleIntegrable α a (fun _ : ℝ ↦ g a) x :=
        ContinuousOn.riemannLiouvilleIntegrable hα0 continuousOn_const
      have hint2 : RiemannLiouvilleIntegrable α a P x :=
        ContinuousOn.riemannLiouvilleIntegrable hα0 hP_cont
      rw [hfx, riemannLiouvilleIntegral_congr hg_split, riemannLiouvilleIntegral_add hint1 hint2,
        riemannLiouvilleIntegral_const hα0 hax.le (g a), smul_eq_mul,
        riemannLiouvilleIntegral_primitive_eq_add_one hα0 hax.le (hg'_int.mono_set hsub),
        add_assoc]
  let h : ℝ → ℝ := riemannLiouvilleIntegral α a (deriv g)
  have hh_mem : MemWeightedContinuousOn (1 - α) a b h :=
    memWeightedContinuousOn_riemannLiouvilleIntegral hα0 h1α_lt hg'_mem
  let d : ℝ → ℝ := fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) * g a + h t
  have hd_mem : MemWeightedContinuousOn (1 - α) a b d :=
    (memWeightedContinuousOn_sub_rpow_div_gamma_mul α a b (g a)).add hh_mem
  have hd_eq : EqOn (deriv f) d (Ioo a b) := by
    intro x hx
    let F : ℝ → ℝ := fun y ↦
      f a + ((y - a) ^ α / Real.Gamma (α + 1)) * g a + ∫ s in a..y, h s
    have hF_eq : f =ᶠ[𝓝 x] F := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hy_cc : y ∈ Icc a b := Ioo_subset_Icc_self hy
      rw [ha_repr y hy_cc, riemannLiouvilleIntegral_add_one_eq_primitive hα0 hy_cc.1
        (hg'_int.mono_set (by
          rw [uIcc_of_le hy_cc.1, uIcc_of_le hab.le]
          exact Icc_subset_Icc_right hy_cc.2))]
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hd_pow : HasDerivAt (fun y : ℝ ↦ (y - a) ^ α) (1 * α * (x - a) ^ (α - 1)) x :=
      ((hasDerivAt_id' x).sub_const a).rpow_const (p := α) (Or.inl hxa.ne')
    have hd_term2 : HasDerivAt (fun y : ℝ ↦ ((y - a) ^ α / Real.Gamma (α + 1)) * g a)
        (((x - a) ^ (α - 1) / Real.Gamma α) * g a) x := by
      refine ((hd_pow.div_const (Real.Gamma (α + 1))).mul_const (g a)).congr_deriv ?_
      rw [Real.Gamma_add_one hα0.ne']
      field_simp [hα0.ne', hGα.ne']
    have hd_term3 : HasDerivAt (fun y : ℝ ↦ ∫ s in a..y, h s) (h x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hh_mem.intervalIntegrable h1α_lt (Ioo_subset_Icc_self hx))
        ((hh_mem.continuousOn_Ioc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter
          isOpen_Ioo x hx)
        ((hh_mem.continuousOn_Ioc.mono Ioo_subset_Ioc_self).continuousAt
          (isOpen_Ioo.mem_nhds hx))
    have hd_F : HasDerivAt F (d x) x :=
      (((hasDerivAt_const x (f a)).add hd_term2).add hd_term3).congr_deriv
        (by dsimp [d]; ring)
    rw [hF_eq.deriv_eq, hd_F.deriv]
  have hb_int : ∀ x ∈ Icc a b, RiemannLiouvilleIntegrable (1 - α) a (deriv f) x := by
    intro x hx
    refine IntegrableOn.congr_fun
      (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1α_pos h1α_lt hd_mem hx)
      (fun t ht ↦ ?_) measurableSet_Ioo
    rw [hd_eq ⟨ht.1, ht.2.trans_le hx.2⟩]
  have hc_eq : ∀ x ∈ Ioc a b, caputoDeriv α a f x = g x := by
    intro x hx
    have hx_cc : x ∈ Icc a b := Ioc_subset_Icc_self hx
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr
      (fun t ht ↦ hd_eq ⟨ht.1, ht.2.trans_le hx.2⟩)]
    have hint1 : RiemannLiouvilleIntegrable (1 - α) a
        (fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) * g a) x :=
      riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1α_pos h1α_lt
        (memWeightedContinuousOn_sub_rpow_div_gamma_mul α a b (g a)) hx_cc
    have hint2 : RiemannLiouvilleIntegrable (1 - α) a h x :=
      riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1α_pos h1α_lt hh_mem hx_cc
    change riemannLiouvilleIntegral (1 - α) a
      ((fun t ↦ ((t - a) ^ (α - 1) / Real.Gamma α) * g a) + h) x = g x
    rw [riemannLiouvilleIntegral_add hint1 hint2,
      riemannLiouvilleIntegral_sub_rpow_div_gamma_mul hα0 h1α_pos hx.1 (g a),
      riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h1α_pos hα0 h1α_lt hg'_mem hx_cc,
      sub_add_cancel, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le]
    linarith [hg_ftc x hx_cc]
  refine ⟨ha_repr, hb_int, hc_eq, fun β hβ x hx ↦ ?_⟩
  have hβ_int : RiemannLiouvilleIntegrable (1 - β) a (deriv f) x := by
    rcases hx.1.eq_or_lt with rfl | hax
    · exact riemannLiouvilleIntegrable_of_le le_rfl _
    · exact riemannLiouvilleIntegrable_caputoDeriv_of_lt hβ.1 hβ.2 hα1 hax (hb_int x hx)
  refine ⟨hβ_int, ?_⟩
  rw [caputoDeriv_eq_riemannLiouvilleIntegral_caputoDeriv hβ.1 hβ.2 hα1 hx.1 (Or.inr (hb_int x hx))]
  exact riemannLiouvilleIntegral_congr fun t ht ↦ hc_eq t ⟨ht.1, ht.2.le.trans hx.2⟩

/-- Pointwise-on-$(a, b]$ specialization of
`MeasureTheory.riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn`. -/
theorem riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn_of_eqOn
    {α a b : ℝ} {f g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hab : a < b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : MemWeightedContDiffOn 1 (1 - α) a b g)
    (hfg : ∀ t ∈ Ioc a b, caputoDeriv α a f t = g t) :
    (∀ x ∈ Icc a b, f x = f a + ((x - a) ^ α / Real.Gamma (α + 1)) * g a +
      riemannLiouvilleIntegral (α + 1) a (deriv g) x) ∧
    (∀ x ∈ Icc a b, RiemannLiouvilleIntegrable (1 - α) a (deriv f) x) ∧
    (∀ x ∈ Ioc a b, caputoDeriv α a f x = g x) ∧
    (∀ β ∈ Ioo 0 α, ∀ x ∈ Icc a b,
      RiemannLiouvilleIntegrable (1 - β) a (deriv f) x ∧
        caputoDeriv β a f x = riemannLiouvilleIntegral (α - β) a g x) :=
  riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn hα0 hα1 hab hf hg
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hfg t (Ioo_subset_Ioc_self ht))

end CaputoOrderReductionAndBootstrap

/-! ### Large-Time Asymptotics and Caputo L'Hôpital Rule -/

section CaputoAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Large-time fractional integral scaling limit**: on a real normed space $E$, for $\alpha > 0$
and $f \in L^1((0, \infty); E)$,
$\lim_{\tau \to \infty} \tau^{-\alpha} \bullet (I_{0^+}^{\alpha + 1} f)(\tau) =
\Gamma(\alpha + 1)^{-1} \bullet \int_{(0, \infty)} f(s)\,\mathrm{d}s$. -/
theorem tendsto_rpow_neg_mul_riemannLiouvilleIntegral_add_one
    {α : ℝ} {f : ℝ → E} (hα : 0 < α) (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun τ : ℝ ↦ τ ^ (-α) • riemannLiouvilleIntegral (α + 1) 0 f τ)
      atTop (𝓝 ((Real.Gamma (α + 1))⁻¹ • ∫ s in Ioi 0, f s)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ → ℝ → E := fun τ s ↦
    (Ioo 0 τ).indicator (fun s ↦ ((1 - s / τ) ^ α / Real.Gamma (α + 1)) • f s) s
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hbound : Integrable (fun s : ℝ ↦ (Real.Gamma (α + 1))⁻¹ * ‖f s‖) μ :=
    hf.norm.const_mul (Real.Gamma (α + 1))⁻¹
  have hlim_int : Tendsto (fun τ : ℝ ↦ ∫ s, G τ s ∂μ) atTop
      (𝓝 (∫ s, (Real.Gamma (α + 1))⁻¹ • f s ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ (Real.Gamma (α + 1))⁻¹ * ‖f s‖) ?_ ?_ hbound ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ _
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
      have hm : Measurable fun s : ℝ ↦ (1 - s / τ) ^ α / Real.Gamma (α + 1) :=
        ((measurable_const.sub (measurable_id.div_const τ)).pow_const α).div_const _
      exact hm.aestronglyMeasurable.smul hf.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      dsimp only [G]
      rw [norm_indicator_eq_indicator_norm]
      by_cases hst : s ∈ Ioo 0 τ
      · have h1 : 0 ≤ 1 - s / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hst.2.le)
        have h2 : 1 - s / τ ≤ 1 := sub_le_self 1 (div_nonneg hst.1.le hτ.le)
        have hrpow : (1 - s / τ) ^ α ≤ 1 := Real.rpow_le_one h1 h2 hα.le
        rw [indicator_of_mem hst, norm_smul, Real.norm_of_nonneg (by positivity),
          div_eq_inv_mul]
        calc (Real.Gamma (α + 1))⁻¹ * (1 - s / τ) ^ α * ‖f s‖
            ≤ (Real.Gamma (α + 1))⁻¹ * 1 * ‖f s‖ := by gcongr
          _ = (Real.Gamma (α + 1))⁻¹ * ‖f s‖ := by rw [mul_one]
      · rw [indicator_of_notMem hst]
        exact mul_nonneg (inv_nonneg.mpr hGα1.le) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hsub : Tendsto (fun τ : ℝ ↦ 1 - s / τ) atTop (𝓝 1) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_id)
      have hrpow : Tendsto (fun τ : ℝ ↦ (1 - s / τ) ^ α) atTop (𝓝 1) := by
        simpa [Function.comp_def, Real.one_rpow] using
          ((Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)).tendsto).comp hsub
      have hpt : Tendsto (fun τ : ℝ ↦ ((1 - s / τ) ^ α / Real.Gamma (α + 1)) • f s) atTop
          (𝓝 ((Real.Gamma (α + 1))⁻¹ • f s)) := by
        simpa [one_div] using (hrpow.div_const (Real.Gamma (α + 1))).smul_const (f s)
      refine hpt.congr' ?_
      filter_upwards [eventually_gt_atTop s] with τ hτs
      dsimp only [G]
      rw [indicator_of_mem (⟨hs, hτs⟩ : s ∈ Ioo 0 τ)]
  rw [integral_smul] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hsub : Ioo 0 τ ⊆ Ioi 0 := Ioo_subset_Ioi_self
  dsimp only [G]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
    riemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have h1st : 0 < 1 - s / τ := sub_pos.mpr ((div_lt_one hτ).mpr hs.2)
  rw [smul_smul]
  congr 1
  have hmul_sub : τ * (1 - s / τ) = τ - s := by field_simp [hτ.ne']
  calc (1 - s / τ) ^ α / Real.Gamma (α + 1)
      = (τ ^ (-α) * τ ^ α) * ((1 - s / τ) ^ α / Real.Gamma (α + 1)) := by
        rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, one_mul]
    _ = τ ^ (-α) * ((τ * (1 - s / τ)) ^ α / Real.Gamma (α + 1)) := by
        rw [Real.mul_rpow hτ.le h1st.le]; ring
    _ = τ ^ (-α) * ((τ - s) ^ (α + 1 - 1) / Real.Gamma (α + 1)) := by
        rw [add_sub_cancel_right, hmul_sub]

/-- Real-valued quotient form of
`MeasureTheory.tendsto_rpow_neg_mul_riemannLiouvilleIntegral_add_one`: for $\alpha > 0$ and
$f \in L^1((0, \infty))$,
$\lim_{\tau \to \infty} (I_{0^+}^{\alpha + 1} f)(\tau) / \tau^\alpha =
\bigl(\int_{(0, \infty)} f(s)\,\mathrm{d}s\bigr) / \Gamma(\alpha + 1)$. -/
theorem tendsto_riemannLiouvilleIntegral_add_one_div_rpow
    {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun τ : ℝ ↦ riemannLiouvilleIntegral (α + 1) 0 f τ / τ ^ α)
      atTop (𝓝 ((∫ s in Ioi 0, f s) / Real.Gamma (α + 1))) := by
  have h := tendsto_rpow_neg_mul_riemannLiouvilleIntegral_add_one hα hf
  rw [smul_eq_mul, mul_comm, ← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [smul_eq_mul, Real.rpow_neg hτ.le, mul_comm, ← div_eq_mul_inv]

/-- **Caputo L'Hôpital rule**: let $0 < \alpha < 1$, $0 \le \eta < 1$,
$x : \mathbb{R} \to \mathbb{R}$, and $L \in \mathbb{R}$. Suppose $x$ is absolutely continuous on
$[0, b]$ for every $b > 0$, ${}^C D_{0^+}^\alpha x \in C_\eta([0, b])$ for every $b > 0$, and
$\lim_{\tau \to \infty} ({}^C D_{0^+}^\alpha x)(\tau) = L$. Then
$\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} = \frac{L}{\Gamma(1 + \alpha)}$. -/
theorem tendsto_div_rpow_of_tendsto_caputoDeriv
    {α η L : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hx : ∀ b > 0, AbsolutelyContinuousOnInterval x 0 b)
    (hcap : ∀ b > 0, MemWeightedContinuousOn η 0 b (caputoDeriv α 0 x))
    (hlim : Tendsto (caputoDeriv α 0 x) atTop (𝓝 L)) :
    Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 (L / Real.Gamma (1 + α))) := by
  let g : ℝ → ℝ := caputoDeriv α 0 x
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_ge1 : 1 ≤ R := le_max_right R₀ 1
  have hgR : MemWeightedContinuousOn η 0 R g := hcap R hR_pos
  let M : ℝ := weightedContinuousNorm η 0 R g
  let K : ℝ := max (|L| + 1) M
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left (|L| + 1) M)
  have hdom : IntegrableOn (fun u : ℝ ↦ K * (u ^ ((1 - η) - 1) * (1 - u) ^ (α - 1)))
      (Ioo (0 : ℝ) 1) := by
    have h0 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_sub_rpow_mul_sub_rpow (p := 1 - η)
        (by linarith) hα0 zero_le_one)).const_mul K
    exact IntegrableOn.congr_fun h0 (fun u _ ↦ by rw [sub_zero]) measurableSet_Ioo
  have hint_eq : ∀ τ > 0, (∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) * g (τ * u)) =
      Real.Gamma α * (riemannLiouvilleIntegral α 0 g τ / τ ^ α) := by
    intro τ hτ
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hτ_pow : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
    rw [riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral g hτ.le, smul_eq_mul]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun s ↦ (τ - s) ^ (α - 1) * g s) (a := (0 : ℝ)) (b := 1) hτ.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hmul' : (∫ s in (0 : ℝ)..τ, (τ - s) ^ (α - 1) * g s) =
        τ * ∫ u in (0 : ℝ)..1, (τ - τ * u) ^ (α - 1) * g (τ * u) := by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    simp_rw [smul_eq_mul]
    rw [hmul', intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ u in Ioo (0 : ℝ) 1, (τ - τ * u) ^ (α - 1) * g (τ * u)) =
        τ ^ (α - 1) * ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) * g (τ * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      rw [show τ - τ * u = τ * (1 - u) by ring, Real.mul_rpow hτ.le hu1.le]; ring
    rw [hcongr]
    have hpow_eq : τ * τ ^ (α - 1) = τ ^ α := by
      calc τ * τ ^ (α - 1) = τ ^ (1 : ℝ) * τ ^ (α - 1) := by rw [Real.rpow_one]
        _ = τ ^ α := by rw [← Real.rpow_add hτ, add_sub_cancel]
    rw [← mul_assoc τ, hpow_eq, mul_div_assoc, mul_div_cancel_left₀ _ hτ_pow.ne',
      mul_inv_cancel_left₀ hGα.ne']
  have hlim_int : Tendsto (fun τ : ℝ ↦ ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) * g (τ * u))
      atTop (𝓝 (∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ K * (u ^ ((1 - η) - 1) * (1 - u) ^ (α - 1))) ?_ ?_ hdom ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hg_cont : ContinuousOn g (Ioo 0 τ) :=
        (hcap τ hτ).continuousOn_Ioc.mono Ioo_subset_Ioc_self
      have hcomp_cont : ContinuousOn (fun u : ℝ ↦ g (τ * u)) (Ioo 0 1) :=
        hg_cont.comp (continuous_const.mul continuous_id).continuousOn fun u hu ↦
          ⟨mul_pos hτ hu.1, (mul_lt_iff_lt_one_right hτ).mpr hu.2⟩
      exact ((((continuousOn_const (s := Ioo 0 1)).sub continuousOn_id).rpow_const
        fun u hu ↦ Or.inl (sub_pos.mpr hu.2).ne').mul hcomp_cont).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [eventually_ge_atTop R] with τ hτ
      have hτ_pos : 0 < τ := lt_of_lt_of_le hR_pos hτ
      have hτ_ge1 : 1 ≤ τ := le_trans hR_ge1 hτ
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      have hu_neg : 1 ≤ u ^ (-η) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu.2.le (neg_nonpos.mpr hη0)
      have hg_le : |g (τ * u)| ≤ K * u ^ (-η) := by
        rcases le_or_gt R (τ * u) with hge | hlt
        · have hdist := hR₀ (τ * u) (le_trans (le_max_left R₀ 1) hge)
          rw [Real.dist_eq] at hdist
          have h1 : |g (τ * u)| ≤ |L| + 1 := by
            calc |g (τ * u)| = |(g (τ * u) - L) + L| := by ring_nf
              _ ≤ |g (τ * u) - L| + |L| := abs_add_le _ _
              _ ≤ 1 + |L| := by linarith
              _ = |L| + 1 := by ring
          calc |g (τ * u)| ≤ |L| + 1 := h1
            _ ≤ K := le_max_left (|L| + 1) M
            _ = K * 1 := (mul_one K).symm
            _ ≤ K * u ^ (-η) := mul_le_mul_of_nonneg_left hu_neg hK_nn
        · have hmem : τ * u ∈ Ioc 0 R := ⟨mul_pos hτ_pos hu0, hlt.le⟩
          have hnorm := norm_rpow_smul_le_weightedContinuousNorm hgR hmem
          rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg
            (Real.rpow_nonneg (sub_pos.mpr hmem.1).le _), sub_zero] at hnorm
          have htu_pos : 0 < τ * u := mul_pos hτ_pos hu0
          have hτ_neg : τ ^ (-η) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hτ_ge1 (neg_nonpos.mpr hη0)
          calc |g (τ * u)| = (τ * u) ^ (-η) * ((τ * u) ^ η * |g (τ * u)|) := by
                rw [← mul_assoc, ← Real.rpow_add htu_pos, neg_add_cancel, Real.rpow_zero, one_mul]
            _ ≤ (τ * u) ^ (-η) * M :=
                mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg htu_pos.le _)
            _ = M * (τ ^ (-η) * u ^ (-η)) := by
                rw [Real.mul_rpow hτ_pos.le hu0.le]; ring
            _ ≤ M * (1 * u ^ (-η)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ_neg
                  (Real.rpow_nonneg hu0.le _)) (weightedContinuousNorm_nonneg η 0 R g)
            _ = M * u ^ (-η) := by rw [one_mul]
            _ ≤ K * u ^ (-η) :=
                mul_le_mul_of_nonneg_right (le_max_right (|L| + 1) M)
                  (Real.rpow_nonneg hu0.le _)
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _), Real.norm_eq_abs]
      calc (1 - u) ^ (α - 1) * |g (τ * u)|
          ≤ (1 - u) ^ (α - 1) * (K * u ^ (-η)) :=
            mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg hu1.le _)
        _ = K * (u ^ ((1 - η) - 1) * (1 - u) ^ (α - 1)) := by
            rw [show (1 : ℝ) - η - 1 = -η by ring]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact tendsto_const_nhds.mul (hlim.comp (tendsto_id.atTop_mul_const hu.1))
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hint_one : (∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1)) = α⁻¹ := by
    have hc := riemannLiouvilleIntegral_const hα0 zero_le_one (1 : ℝ)
    rw [riemannLiouvilleIntegral_def, sub_zero, Real.one_rpow, smul_eq_mul, mul_one,
      Real.Gamma_add_one hα0.ne'] at hc
    have hcongr : (∫ t in Ioo (0 : ℝ) 1, ((1 - t) ^ (α - 1) / Real.Gamma α) • (1 : ℝ)) =
        (∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1)) * (Real.Gamma α)⁻¹ := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [smul_eq_mul, mul_one, div_eq_mul_inv]
    rw [hcongr, div_eq_mul_inv, one_mul, mul_inv] at hc
    exact mul_right_cancel₀ (inv_ne_zero hGα.ne') hc
  have hlim_val : (∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) * L) = L / α := by
    rw [integral_mul_const, hint_one, div_eq_mul_inv, mul_comm]
  rw [hlim_val] at hlim_int
  have hlim_frac : Tendsto (fun τ : ℝ ↦ riemannLiouvilleIntegral α 0 g τ / τ ^ α)
      atTop (𝓝 (L / Real.Gamma (1 + α))) := by
    have h1 : Tendsto (fun τ : ℝ ↦ (Real.Gamma α)⁻¹ *
        ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) * g (τ * u))
        atTop (𝓝 ((Real.Gamma α)⁻¹ * (L / α))) :=
      hlim_int.const_mul (Real.Gamma α)⁻¹
    have hlim_eq : (Real.Gamma α)⁻¹ * (L / α) = L / Real.Gamma (1 + α) := by
      rw [add_comm 1 α, Real.Gamma_add_one hα0.ne']
      field_simp [hα0.ne', hGα.ne']
    rw [hlim_eq] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [hint_eq τ hτ]
    field_simp [hGα.ne']
  have hlim_init : Tendsto (fun τ : ℝ ↦ x 0 / τ ^ α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα0)
  have hsum : Tendsto (fun τ : ℝ ↦ x 0 / τ ^ α + riemannLiouvilleIntegral α 0 g τ / τ ^ α)
      atTop (𝓝 (0 + L / Real.Gamma (1 + α))) :=
    hlim_init.add hlim_frac
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hftc : riemannLiouvilleIntegral α 0 g τ = x τ - x 0 :=
    riemannLiouvilleIntegral_caputoDeriv_of_absolutelyContinuousOnInterval
      hα0 hα1 hτ.le (hx τ hτ)
  rw [hftc, ← add_div, add_sub_cancel]

/-- **Caputo L'Hôpital rule** on weighted $C^1$ spaces $C_\eta^1([0, b])$: specialization of
`MeasureTheory.tendsto_div_rpow_of_tendsto_caputoDeriv` when
`MemWeightedContDiffOn 1 η 0 b (caputoDeriv α 0 x)` for every $b > 0$. -/
theorem tendsto_div_rpow_of_tendsto_caputoDeriv_of_memWeightedContDiffOn
    {α η L : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hx : ∀ b > 0, AbsolutelyContinuousOnInterval x 0 b)
    (hcap : ∀ b > 0, MemWeightedContDiffOn 1 η 0 b (caputoDeriv α 0 x))
    (hlim : Tendsto (caputoDeriv α 0 x) atTop (𝓝 L)) :
    Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 (L / Real.Gamma (1 + α))) :=
  tendsto_div_rpow_of_tendsto_caputoDeriv hα0 hα1 hη0 hη1 hx
    (fun b hb ↦ MemWeightedContinuousOn.of_continuousOn hη0
      (memWeightedContDiffOn_one_iff.mp (hcap b hb)).1)
    hlim

end CaputoAsymptotics

/-! ### Positive and Negative Fractional Calculus Sharpness Witnesses -/

section CaputoWitnesses

/-- **Positive power-law witness**: for $0 < \alpha < 1$ and $\tau > 0$,
$({}^C D_{0^+}^\alpha (t \mapsto t^\alpha))(\tau) = \Gamma(\alpha + 1)$. -/
theorem caputoDeriv_rpow_self {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) :
    caputoDeriv α 0 (fun t : ℝ ↦ t ^ α) τ = Real.Gamma (α + 1) := by
  have h := caputoDeriv_sub_rpow (a := 0) (x := τ) hα1 hα0 hτ
  simpa [sub_zero, sub_self, Real.rpow_zero, Real.Gamma_one] using h

/-- **Positive half-order witness**: for every $\tau > 0$,
$({}^C D_{0^+}^{1/2} (t \mapsto t^{1/2}))(\tau) = \Gamma(3/2)$. -/
theorem caputoDeriv_half_rpow_half {τ : ℝ} (hτ : 0 < τ) :
    caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) τ = Real.Gamma (3 / 2) := by
  have h := caputoDeriv_rpow_self (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hτ
  norm_num at h ⊢
  exact h

/-- **Negative kernel sharpness witness (singular derivative)**: for $0 < \alpha < 1$ and $x > 0$,
the function $f(t) = t^{\alpha - 1}$ fails `RiemannLiouvilleIntegrable (1 - α) 0 (deriv f) x`. -/
theorem not_riemannLiouvilleIntegrable_deriv_rpow_sub_one
    {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    ¬ RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun t : ℝ ↦ t ^ (α - 1)) x := by
  intro h
  rw [riemannLiouvilleIntegrable_iff] at h
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := (1 - α) / (Real.Gamma (1 - α) * x ^ α)
  have hc : 0 < c := div_pos (by linarith) (mul_pos hG (Real.rpow_pos_of_pos hx α))
  let m : ℝ := min x 1
  have hm : 0 < m := lt_min hx zero_lt_one
  have hsub : Ioo 0 m ⊆ Ioo 0 x := Ioo_subset_Ioo_right (min_le_left x 1)
  have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo 0 m) := by
    have hle : IntegrableOn (fun t : ℝ ↦ c * t⁻¹) (Ioo 0 m) := by
      refine (IntegrableOn.mono_set h.norm hsub).mono'
        ((measurable_id.inv.const_mul c).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2.le.trans (min_le_right x 1)
      have hxt : 0 < x - t := sub_pos.mpr (ht.2.trans_le (min_le_left x 1))
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ (α - 1)) (1 * (α - 1) * t ^ (α - 1 - 1)) t :=
        (hasDerivAt_id' t).rpow_const (p := α - 1) (Or.inl ht0.ne')
      rw [hd.deriv, Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr ht0.le)),
        smul_eq_mul, norm_mul, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hxt.le _),
        Real.norm_of_nonneg hG.le, norm_mul, norm_mul, norm_one, one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
        Real.norm_of_nonpos (by linarith : α - 1 ≤ 0), neg_sub]
      have hpow_xt : x ^ (-α) ≤ (x - t) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hxt (sub_le_self x ht0.le) (by linarith)
      have hpow_t : t⁻¹ ≤ t ^ (α - 2) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      calc c * t⁻¹
          ≤ c * t ^ (α - 2) := mul_le_mul_of_nonneg_left hpow_t hc.le
        _ = (x ^ (-α) / Real.Gamma (1 - α)) * ((1 - α) * t ^ (α - 2)) := by
            dsimp [c]; rw [Real.rpow_neg hx.le]; ring
        _ ≤ ((x - t) ^ (-α) / Real.Gamma (1 - α)) * ((1 - α) * t ^ (α - 2)) := by
            gcongr
        _ = (x - t) ^ (1 - α - 1) / Real.Gamma (1 - α) * ((1 - α) * t ^ (α - 1 - 1)) := by
            rw [show (1 : ℝ) - α - 1 = -α by ring, show α - 1 - 1 = α - 2 by ring]
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp hle
  have hI : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 m :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hm.le).mpr hinv
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h0 | hmem
  · linarith
  · exact hmem (by rw [uIcc_of_le hm.le]; exact ⟨le_rfl, hm.le⟩)

/-- **Negative semigroup sharpness witness**: for $\alpha > 0$, $\beta > 0$ with
$\alpha + \beta < 1$, the function $f(t) = (1 - t)^{-(\alpha + \beta)}$ is interval integrable on
$[0, 1]$, yet fails `RiemannLiouvilleIntegrable (α + β) 0 f 1`. -/
theorem not_riemannLiouvilleIntegrable_of_intervalIntegrable_of_add_lt_one
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(α + β))) volume 0 1 ∧
      ¬ RiemannLiouvilleIntegrable (α + β) 0 (fun t : ℝ ↦ (1 - t) ^ (-(α + β))) 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · simpa [sub_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < -(α + β))).comp_sub_left 1 |>.symm
  · rw [riemannLiouvilleIntegrable_iff] at h
    have hG : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (add_pos hα hβ)
    have hinv : IntegrableOn (fun t : ℝ ↦ (1 - t)⁻¹) (Ioo 0 1) := by
      have hcongr : IntegrableOn (fun t : ℝ ↦ (Real.Gamma (α + β))⁻¹ * (1 - t)⁻¹) (Ioo 0 1) := by
        refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        dsimp only
        rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.rpow_add h1t,
          show α + β - 1 + -(α + β) = -1 by ring, Real.rpow_neg_one, inv_mul_eq_div]
      exact (integrable_const_mul_iff
        (isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne')) _).mp hcongr
    have hI : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv
      simpa [sub_zero] using (h1.comp_sub_left 1).symm
    rw [intervalIntegrable_inv_iff] at hI
    rcases hI with h0 | h1
    · norm_num at h0
    · exact h1 (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)

end CaputoWitnesses

end MeasureTheory

/-! ### Bihari Reciprocal Primitive Inverse and Global Surjectivity -/

namespace ODE

open MeasureTheory

section BihariInverse

/-- Left/right inverse of `ODE.bihariPrimitive ω r₀` on `(0, ∞)` defined via `Function.invFunOn`
on `(bihariPrimitive ω r₀) '' Ioi 0` and returning `0` outside the image. -/
noncomputable def bihariInv (ω : ℝ → ℝ) (r₀ y : ℝ) : ℝ :=
  @ite ℝ (y ∈ (bihariPrimitive ω r₀) '' Ioi 0) (Classical.propDecidable _)
    (Function.invFunOn (bihariPrimitive ω r₀) (Ioi 0) y) 0

/-- Explicit defining formula for `ODE.bihariInv`. -/
theorem bihariInv_def (ω : ℝ → ℝ) (r₀ y : ℝ) :
    bihariInv ω r₀ y =
      @ite ℝ (y ∈ (bihariPrimitive ω r₀) '' Ioi 0) (Classical.propDecidable _)
        (Function.invFunOn (bihariPrimitive ω r₀) (Ioi 0) y) 0 := rfl

/-- On `(bihariPrimitive ω r₀) '' Ioi 0`, `ODE.bihariInv ω r₀ y` agrees with
`Function.invFunOn (bihariPrimitive ω r₀) (Ioi 0) y`. -/
theorem bihariInv_eq_invFunOn {ω : ℝ → ℝ} {r₀ y : ℝ}
    (hy : y ∈ (bihariPrimitive ω r₀) '' Ioi 0) :
    bihariInv ω r₀ y = Function.invFunOn (bihariPrimitive ω r₀) (Ioi 0) y := by
  classical
  dsimp only [bihariInv_def]
  exact ite_eq_left hy

/-- Outside `(bihariPrimitive ω r₀) '' Ioi 0`, `ODE.bihariInv ω r₀ y = 0`. -/
theorem bihariInv_eq_zero_of_notMem {ω : ℝ → ℝ} {r₀ y : ℝ}
    (hy : y ∉ (bihariPrimitive ω r₀) '' Ioi 0) :
    bihariInv ω r₀ y = 0 := by
  classical
  dsimp only [bihariInv_def]
  exact ite_eq_right hy

/-- `ODE.bihariInv ω r₀ y` is unconditionally nonnegative for all `ω`, `r₀`, and `y`. -/
theorem bihariInv_nonneg (ω : ℝ → ℝ) (r₀ y : ℝ) : 0 ≤ bihariInv ω r₀ y := by
  classical
  by_cases hy : y ∈ (bihariPrimitive ω r₀) '' Ioi 0
  · rw [bihariInv_eq_invFunOn hy]
    exact (Function.invFunOn_mem hy).le
  · rw [bihariInv_eq_zero_of_notMem hy]

/-- For every `y` in the image `(bihariPrimitive ω r₀) '' Ioi 0`, `0 < bihariInv ω r₀ y`. -/
theorem bihariInv_pos {ω : ℝ → ℝ} {r₀ y : ℝ}
    (hy : y ∈ (bihariPrimitive ω r₀) '' Ioi 0) : 0 < bihariInv ω r₀ y := by
  rw [bihariInv_eq_invFunOn hy]
  exact Function.invFunOn_mem hy

/-- Positivity characterization: `0 < bihariInv ω r₀ y` if and only if
`y ∈ (bihariPrimitive ω r₀) '' Ioi 0`. -/
@[simp, grind =]
theorem bihariInv_pos_iff {ω : ℝ → ℝ} {r₀ y : ℝ} :
    0 < bihariInv ω r₀ y ↔ y ∈ (bihariPrimitive ω r₀) '' Ioi 0 := by
  refine ⟨fun hpos ↦ ?_, bihariInv_pos⟩
  by_contra hy
  rw [bihariInv_eq_zero_of_notMem hy] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- Left-inverse identity on `(0, ∞)`: when `r₀ > 0`, `ω` is continuous and strictly positive on
`(0, ∞)`, and `r > 0`, `bihariInv ω r₀ (bihariPrimitive ω r₀ r) = r`. -/
theorem bihariInv_bihariPrimitive {ω : ℝ → ℝ} {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ)
    (hr : 0 < r) :
    bihariInv ω r₀ (bihariPrimitive ω r₀ r) = r := by
  rw [bihariInv_eq_invFunOn ⟨r, hr, rfl⟩]
  exact (strictMonoOn_bihariPrimitive hr₀ hω hpos).injOn.leftInvOn_invFunOn hr

/-- Right-inverse identity on the image `(bihariPrimitive ω r₀) '' Ioi 0`:
`bihariPrimitive ω r₀ (bihariInv ω r₀ y) = y`. -/
theorem bihariPrimitive_bihariInv {ω : ℝ → ℝ} {r₀ y : ℝ}
    (hy : y ∈ (bihariPrimitive ω r₀) '' Ioi 0) :
    bihariPrimitive ω r₀ (bihariInv ω r₀ y) = y := by
  rw [bihariInv_eq_invFunOn hy]
  exact Function.invFunOn_eq hy

/-- Lower-bound inversion: if `r₀ > 0`, `ω` is continuous and strictly positive on `(0, ∞)`,
`r > 0`, `y ∈ (bihariPrimitive ω r₀) '' Ioi 0`, and `bihariPrimitive ω r₀ r ≤ y`, then
`r ≤ bihariInv ω r₀ y`. -/
theorem le_bihariInv_of_bihariPrimitive_le {ω : ℝ → ℝ} {r₀ r y : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ)
    (hr : 0 < r) (hy : y ∈ (bihariPrimitive ω r₀) '' Ioi 0)
    (hle : bihariPrimitive ω r₀ r ≤ y) :
    r ≤ bihariInv ω r₀ y := by
  rw [← bihariPrimitive_bihariInv hy] at hle
  exact ((strictMonoOn_bihariPrimitive hr₀ hω hpos).le_iff_le hr (bihariInv_pos hy)).mp hle

/-- Upper-bound inversion: if `r₀ > 0`, `ω` is continuous and strictly positive on `(0, ∞)`,
`r > 0`, `y ∈ (bihariPrimitive ω r₀) '' Ioi 0`, and `y ≤ bihariPrimitive ω r₀ r`, then
`bihariInv ω r₀ y ≤ r`. -/
theorem bihariInv_le_of_le_bihariPrimitive {ω : ℝ → ℝ} {r₀ r y : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ)
    (hr : 0 < r) (hy : y ∈ (bihariPrimitive ω r₀) '' Ioi 0)
    (hle : y ≤ bihariPrimitive ω r₀ r) :
    bihariInv ω r₀ y ≤ r := by
  rw [← bihariPrimitive_bihariInv hy] at hle
  exact ((strictMonoOn_bihariPrimitive hr₀ hω hpos).le_iff_le (bihariInv_pos hy) hr).mp hle

/-- Strict monotonicity of `ODE.bihariInv ω r₀` on `(bihariPrimitive ω r₀) '' Ioi 0`. -/
theorem strictMonoOn_bihariInv {ω : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ) :
    StrictMonoOn (bihariInv ω r₀) ((bihariPrimitive ω r₀) '' Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ h12
  rw [← bihariPrimitive_bihariInv hy₁, ← bihariPrimitive_bihariInv hy₂] at h12
  exact ((strictMonoOn_bihariPrimitive hr₀ hω hpos).lt_iff_lt
    (bihariInv_pos hy₁) (bihariInv_pos hy₂)).mp h12

/-- Monotonicity of `ODE.bihariInv ω r₀` on `(bihariPrimitive ω r₀) '' Ioi 0`. -/
theorem bihariInv_monoOn {ω : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ) :
    MonotoneOn (bihariInv ω r₀) ((bihariPrimitive ω r₀) '' Ioi 0) :=
  (strictMonoOn_bihariInv hr₀ hω hpos).monotoneOn

/-- **Surjectivity of `ODE.bihariPrimitive` onto `[0, ∞)` under divergence at `+∞`**: if
`r₀ > 0`, `ω` is continuous and strictly positive on `(0, ∞)`, and
`Tendsto (bihariPrimitive ω r₀) atTop atTop`, then `[0, ∞) ⊆ (bihariPrimitive ω r₀) '' Ioi 0`. -/
theorem Ici_subset_image_bihariPrimitive_of_tendsto {ω : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ)
    (htend : Tendsto (bihariPrimitive ω r₀) atTop atTop) :
    Ici (0 : ℝ) ⊆ (bihariPrimitive ω r₀) '' Ioi 0 := by
  intro y (hy : 0 ≤ y)
  rcases hy.eq_or_lt with rfl | hy_pos
  · exact ⟨r₀, hr₀, bihariPrimitive_self ω r₀⟩
  · obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp htend y)
    let b : ℝ := max r₀ R
    have hr₀b : r₀ ≤ b := le_max_left r₀ R
    have hcont : ContinuousOn (bihariPrimitive ω r₀) (Icc r₀ b) := fun r hr ↦
      (hasDerivAt_bihariPrimitive hr₀ (hr₀.trans_le hr.1) hω hpos).continuousAt.continuousWithinAt
    have hy_mem : y ∈ Icc (bihariPrimitive ω r₀ r₀) (bihariPrimitive ω r₀ b) := by
      rw [bihariPrimitive_self]
      exact ⟨hy_pos.le, hR b (le_max_right r₀ R)⟩
    obtain ⟨r, hr_mem, rfl⟩ := intermediate_value_Icc hr₀b hcont hy_mem
    exact ⟨r, hr₀.trans_le hr_mem.1, rfl⟩

/-- **Linear-growth divergence and global surjectivity criterion for `ODE.bihariPrimitive`**:
if `r₀ > 0`, `ω` is continuous and strictly positive on `(0, ∞)`, and there exists `C > 0` such
that `ω σ ≤ C * σ` for all `σ ≥ 1`, then `Tendsto (bihariPrimitive ω r₀) atTop atTop` and
`[0, ∞) ⊆ (bihariPrimitive ω r₀) '' Ioi 0`. -/
theorem tendsto_bihariPrimitive_atTop_of_le_mul {ω : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ)
    (hle : ∃ C > 0, ∀ σ ≥ 1, ω σ ≤ C * σ) :
    Tendsto (bihariPrimitive ω r₀) atTop atTop ∧
      Ici (0 : ℝ) ⊆ (bihariPrimitive ω r₀) '' Ioi 0 := by
  obtain ⟨C, hC, hω_le⟩ := hle
  let r₁ : ℝ := max r₀ 1
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
  have hr₁_ge1 : 1 ≤ r₁ := le_max_right r₀ 1
  have htend : Tendsto (bihariPrimitive ω r₀) atTop atTop := by
    have hsub_lim : Tendsto (fun r : ℝ ↦ Real.log r - Real.log r₁) atTop atTop := by
      simpa only [sub_eq_add_neg] using Real.tendsto_log_atTop.atTop_add tendsto_const_nhds
    have hlog_lim : Tendsto
        (fun r : ℝ ↦ bihariPrimitive ω r₀ r₁ + C⁻¹ * (Real.log r - Real.log r₁))
        atTop atTop :=
      tendsto_const_nhds.add_atTop (hsub_lim.const_mul_atTop (inv_pos.mpr hC))
    refine tendsto_atTop_mono' atTop ?_ hlog_lim
    filter_upwards [eventually_ge_atTop r₁] with r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁_pos hr
    have hadj := bihariPrimitive_add_adjacent hω hpos hr₀ hr₁_pos hr_pos
    rw [bihariPrimitive_def ω r₁ r] at hadj
    have hint1 : IntervalIntegrable (fun σ : ℝ ↦ C⁻¹ * σ⁻¹) volume r₁ r := by
      refine IntervalIntegrable.const_mul ?_ C⁻¹
      rw [intervalIntegrable_inv_iff, uIcc_of_le hr]
      exact Or.inr fun h0 ↦ not_lt_of_ge h0.1 hr₁_pos
    have hint2 : IntervalIntegrable (fun σ : ℝ ↦ (ω σ)⁻¹) volume r₁ r := by
      have hsub : uIcc r₁ r ⊆ Ioi 0 := by
        rw [uIcc_of_le hr]
        exact fun σ hσ ↦ hr₁_pos.trans_le hσ.1
      exact ((hω.mono hsub).inv₀ fun σ hσ ↦ (hpos σ (hsub hσ)).ne').intervalIntegrable
    have hmono_int : (∫ σ in r₁..r, C⁻¹ * σ⁻¹) ≤ ∫ σ in r₁..r, (ω σ)⁻¹ := by
      refine intervalIntegral.integral_mono_on hr hint1 hint2 fun σ hσ ↦ ?_
      have hσ_pos : 0 < σ := hr₁_pos.trans_le hσ.1
      have hσ_ge1 : 1 ≤ σ := hr₁_ge1.trans hσ.1
      rw [← mul_inv]
      exact inv_anti₀ (hpos σ hσ_pos) (hω_le σ hσ_ge1)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr₁_pos hr_pos,
      Real.log_div hr_pos.ne' hr₁_pos.ne'] at hmono_int
    linarith
  exact ⟨htend, Ici_subset_image_bihariPrimitive_of_tendsto hr₀ hω hpos htend⟩

/-- **Positive witness for `ODE.bihariInv`**: for the linear modulus `ω = id` and `r₀ = 1`,
`bihariInv id 1 y = Real.exp y` for every `y : ℝ`. -/
theorem bihariInv_id_one (y : ℝ) : bihariInv id 1 y = Real.exp y := by
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hprim : bihariPrimitive id 1 (Real.exp y) = y := by
    rw [bihariPrimitive_def]
    dsimp only [id]
    rw [integral_inv_of_pos zero_lt_one hexp_pos, div_one, Real.log_exp]
  calc bihariInv id 1 y
      = bihariInv id 1 (bihariPrimitive id 1 (Real.exp y)) := by rw [hprim]
    _ = Real.exp y :=
        bihariInv_bihariPrimitive zero_lt_one continuousOn_id (fun _ hσ ↦ hσ) hexp_pos

/-- **Negative superlinear-growth witness**: for `ω(σ) = σ ^ 2` and `r₀ = 1`,
`bihariPrimitive (fun σ ↦ σ ^ 2) 1 r` converges to `1` as `r → +∞` and never reaches `1` on
`(0, ∞)`. -/
theorem not_tendsto_bihariPrimitive_sq_atTop :
    Tendsto (bihariPrimitive (fun σ : ℝ ↦ σ ^ 2) 1) atTop (𝓝 1) ∧
      (1 : ℝ) ∉ (bihariPrimitive (fun σ : ℝ ↦ σ ^ 2) 1) '' Ioi 0 := by
  have hformula : ∀ r ≥ 1, bihariPrimitive (fun σ : ℝ ↦ σ ^ 2) 1 r = 1 - r⁻¹ := by
    intro r hr
    rw [bihariPrimitive_def]
    have hcongr : (∫ σ in (1 : ℝ)..r, (σ ^ 2)⁻¹) = ∫ σ in (1 : ℝ)..r, σ ^ (-2 : ℝ) :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [uIcc_of_le hr] at hσ
        have hσ_nn : 0 ≤ σ := by linarith [hσ.1]
        rw [← Real.rpow_natCast σ 2, ← Real.rpow_neg hσ_nn]
        norm_num
    have hnot : (0 : ℝ) ∉ uIcc (1 : ℝ) r := by
      rw [uIcc_of_le hr]
      rintro ⟨h0, _⟩
      linarith
    have hint_rpow : (∫ σ in (1 : ℝ)..r, σ ^ (-2 : ℝ)) =
        (r ^ ((-2 : ℝ) + 1) - 1 ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1) :=
      integral_rpow (Or.inr ⟨by norm_num, hnot⟩)
    rw [hcongr, hint_rpow]
    norm_num
    rw [Real.rpow_neg_one]
    ring
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun r : ℝ ↦ 1 - r⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact (hformula r hr).symm
  · rintro ⟨r, hr, hreq⟩
    rcases le_or_gt 1 r with h1r | hr1
    · rw [hformula r h1r] at hreq
      have hinv : r⁻¹ = 0 := by linarith
      exact inv_ne_zero hr.ne' hinv
    · have hmono : bihariPrimitive (fun σ : ℝ ↦ σ ^ 2) 1 r <
          bihariPrimitive (fun σ : ℝ ↦ σ ^ 2) 1 1 :=
        strictMonoOn_bihariPrimitive zero_lt_one (by fun_prop) (fun _ hσ ↦ sq_pos_of_pos hσ)
          hr zero_lt_one hr1
      rw [bihariPrimitive_self, hreq] at hmono
      linarith

end BihariInverse

end ODE
