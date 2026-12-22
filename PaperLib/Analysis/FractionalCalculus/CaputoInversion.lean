module

public import PaperLib.Analysis.FractionalCalculus.CaputoCeil

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Higher-Order Fractional Semigroup Law, Caputo–Volterra Inversion, and Order-Shift Defect

Develops the $L^1$ Riemann–Liouville fractional semigroup theorem in the non-singular sum regime
$\alpha + \beta \ge 1$, higher-order Caputo–Volterra right-inversion (both for general
Taylor-remainder / $AC^n$ representations and for $C^{\lceil \gamma \rceil_+}$ functions on
$[a, b]$ and $\mathbb{R}$), first-derivative recovery for $1 < \alpha \le 2$, the order-shift
differentiation defect formula for $1 < \alpha < 2$ with its homogeneous boundary corollary, and
an explicit order-$3/2$ sharpness witness on $t \mapsto t^2$.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn`:
  $L^1$ Riemann–Liouville fractional semigroup identity for $\alpha, \beta > 0$ with
  $\alpha + \beta \ge 1$.
- `MeasureTheory.riemannLiouvilleIntegral_caputoDerivCeil_of_taylor_remainder`,
  `MeasureTheory.riemannLiouvilleIntegral_caputoDerivCeil_within`,
  `MeasureTheory.riemannLiouvilleIntegral_caputoDerivCeil`,
  `MeasureTheory.riemannLiouvilleIntegral_sub_one_caputoDerivCeil_within`:
  higher-order Caputo–Volterra right-inversion theorems.
- `MeasureTheory.hasDerivAt_caputoDerivCeil_of_contDiffOn`,
  `MeasureTheory.deriv_caputoDerivCeil_eq_of_iteratedDerivWithin_two_eq_zero`,
  `MeasureTheory.caputoDerivCeil_sq_three_halves_witness`:
  order-shift differentiation defect formula for $1 < \alpha < 2$, homogeneous boundary corollary,
  and explicit order-$3/2$ witness on $t \mapsto t^2$.

## References

* Narendra Kumar, Lok Nath Kannaujiya, Amit K. Verma, *Uniform Haar Wavelet Solutions for
  Fractional Regular $\beta$-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge
  Effects*, arXiv:2408.10212 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

/-! ### $L^1$ Semigroup Law and Higher-Order Caputo–Volterra Right-Inverse -/

section SemigroupAndInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integrableOn_rpow_mul_rpow_Ioo {α β s x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsx : s < x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1) * (t - s) ^ (β - 1)) (Ioo s x) := by
  let m : ℝ := (s + x) / 2
  have hsm : s ≤ m := by dsimp only [m]; linarith
  have hmx : m ≤ x := by dsimp only [m]; linarith
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hsx.le).mp
    (IntervalIntegrable.trans (b := m)
      ((show IntervalIntegrable (fun t : ℝ ↦ (t - s) ^ (β - 1)) volume s m by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m - s)
          (by linarith)).comp_sub_right s).continuousOn_mul (uIcc_of_le hsm ▸
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun _ ht ↦
            Or.inl (sub_ne_zero.mpr (by dsimp only [m] at ht; linarith [ht.2]))))
      ((show IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume m x by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - m)
          (by linarith)).comp_sub_left x).symm).mul_continuousOn (uIcc_of_le hmx ▸
          ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun _ ht ↦
            Or.inl (sub_ne_zero.mpr (by dsimp only [m] at ht; linarith [ht.1])))))

/-- **$L^1$ Riemann–Liouville fractional semigroup law** in the non-singular sum regime
$\alpha + \beta \ge 1$: on a real Banach space $E$, for $\alpha > 0$, $\beta > 0$,
$\alpha + \beta \ge 1$, $a \le x$, and $f$ Lebesgue integrable on $(a, x)$,
$(I_{a^+}^\alpha (I_{a^+}^\beta f))(x) = (I_{a^+}^{\alpha + \beta} f)(x)$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn {α β a x : ℝ}
    {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β) (h1 : 1 ≤ α + β) (hax : a ≤ x)
    (hf : IntegrableOn f (Ioo a x)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp
  · let μ : Measure ℝ := volume.restrict (Ioo a x)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    let Φ (t s : ℝ) : ℝ :=
      ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β)
    let K : ℝ × ℝ → E := S.indicator fun p ↦ Φ p.1 p.2 • f p.2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hGαβ : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (by linarith)
    have hres_left {s : ℝ} (hs : s ∈ Ioo a x) :
        μ.restrict (Ioo s x) = volume.restrict (Ioo s x) :=
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := AEStronglyMeasurable.indicator
      (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const _)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable.comp_snd)
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hinner : ∀ s ∈ Ioo a x,
        ∫ t in Ioo s x, Φ t s = (x - s) ^ (α + β - 1) / Real.Gamma (α + β) := fun s hs ↦ by
      have hpull : ∫ t in Ioo s x, Φ t s =
          (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (β - 1)) x := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [Φ]
        rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.2,
        show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
        show α + (β - 1) = α + β - 1 by ring]
      field_simp [hGβ.ne']
    have hK_s : ∀ s ∈ Ioo a x, ∀ t ∈ Ioo a x,
        K (t, s) = (Ioo s x).indicator (fun t ↦ Φ t s • f s) t := fun s _ t ht ↦ by
      by_cases hst : s < t <;> simp [K, S, hst, indicator_of_mem, ht.2]
    have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
      rw [integrable_prod_iff hK_meas.prod_swap]
      refine ⟨?_, (hf.norm.const_mul
          ((x - a) ^ (α + β - 1) / Real.Gamma (α + β))).mono'
        hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine Integrable.congr (by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres_left hs]
          exact ((integrableOn_rpow_mul_rpow_Ioo hα hβ hs.2).div_const
            (Real.Gamma α * Real.Gamma β)).smul_const (f s)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [Prod.swap]
        rw [hK_s s hs t ht]
        by_cases hmem : t ∈ Ioo s x
        · simp only [indicator_of_mem hmem, Φ]
          congr 1; ring
        · simp [hmem]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hae : ∫ t, ‖K (t, s)‖ ∂μ =
            ∫ t, (Ioo s x).indicator (fun t ↦ Φ t s * ‖f s‖) t ∂μ :=
          integral_congr_ae <| by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [hK_s s hs t ht]
            by_cases hmem : t ∈ Ioo s x
            · rw [indicator_of_mem hmem, indicator_of_mem hmem, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (by
                  have h1' : 0 ≤ x - t := sub_nonneg.mpr hmem.2.le
                  have h2' : 0 ≤ t - s := sub_nonneg.mpr hmem.1.le
                  dsimp only [Φ]; positivity)]
            · simp [hmem]
        dsimp only [Prod.swap]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hae,
          integral_indicator measurableSet_Ioo, hres_left hs, integral_mul_const, hinner s hs]
        have hxs : 0 ≤ x - s := sub_nonneg.mpr hs.2.le
        have hrpow_le : (x - s) ^ (α + β - 1) ≤ (x - a) ^ (α + β - 1) :=
          Real.rpow_le_rpow hxs (by linarith [hs.1]) (by linarith)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hrpow_le hGαβ.le) (norm_nonneg _)
    have hlhs : riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
        ∫ t, (∫ s, K (t, s) ∂μ) ∂μ := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ show K (t, s) = (Ioo a t).indicator
          (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
            (((t - s) ^ (β - 1) / Real.Gamma β) • f s)) s by
            by_cases hst : s < t <;> simp [K, S, Φ, hst, hs.1, smul_smul]),
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le),
        integral_smul, riemannLiouvilleIntegral_def]
    rw [hlhs, integral_integral_swap (f := fun t s ↦ K (t, s)) hK_swap.swap,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioo (hK_s s hs), integral_indicator measurableSet_Ioo,
      hres_left hs, integral_smul_const, hinner s hs]

/-- **General $AC^n$-style Caputo–Volterra right-inversion theorem**: for $\gamma > 0$,
$a \le x$, $g$ Lebesgue integrable on $(a, x)$ agreeing almost everywhere on $(a, x)$ with
$f^{(\lceil \gamma \rceil_+)}$, and $f(x)$ represented by its Taylor polynomial plus
$(I_{a^+}^{\lceil \gamma \rceil_+} g)(x)$, we have
$(I_{a^+}^\gamma ({}^C D_{a^+}^\gamma f))(x) =
f(x) - \sum_{k = 0}^{\lceil \gamma \rceil_+ - 1} \frac{(x - a)^k}{k!} c_k$. -/
theorem riemannLiouvilleIntegral_caputoDerivCeil_of_taylor_remainder {γ a x : ℝ}
    {f g : ℝ → E} {c : ℕ → E} (hγ : 0 < γ) (hax : a ≤ x)
    (hg : IntegrableOn g (Ioo a x))
    (hfg : ∀ᵐ t ∂(volume.restrict (Ioo a x)), iteratedDeriv (Nat.ceil γ) f t = g t)
    (htaylor : f x =
      (∑ k ∈ Finset.range (Nat.ceil γ), ((x - a) ^ k / (k.factorial : ℝ)) • c k) +
        riemannLiouvilleIntegral (Nat.ceil γ : ℝ) a g x) :
    riemannLiouvilleIntegral γ a (caputoDerivCeil γ a f) x =
      f x - ∑ k ∈ Finset.range (Nat.ceil γ), ((x - a) ^ k / (k.factorial : ℝ)) • c k := by
  have hm_pos : 1 ≤ Nat.ceil γ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ).ne'
  rw [htaylor, add_sub_cancel_left]
  by_cases h_eq : γ = (Nat.ceil γ : ℝ)
  · set m : ℕ := Nat.ceil γ
    have hcongr : riemannLiouvilleIntegral γ a (caputoDerivCeil γ a f) x =
        riemannLiouvilleIntegral (m : ℝ) a g x := by
      rw [h_eq, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine integral_congr_ae ?_
      filter_upwards [hfg] with t ht
      rw [caputoDerivCeil_natCast, ht]
    exact hcongr
  · have hsub_pos : 0 < (Nat.ceil γ : ℝ) - γ :=
      sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil γ) h_eq)
    have hcongr : riemannLiouvilleIntegral γ a (caputoDerivCeil γ a f) x =
        riemannLiouvilleIntegral γ a
          (riemannLiouvilleIntegral ((Nat.ceil γ : ℝ) - γ) a g) x := by
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      rw [caputoDerivCeil_def, ite_eq_right h_eq, caputoDerivOrder_def,
        riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      have hsub : Ioo a t ⊆ Ioo a x := Ioo_subset_Ioo_right ht.2.le
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hfg] with s hs
      rw [hs]
    rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hγ hsub_pos
      (by rw [add_sub_cancel]; exact_mod_cast hm_pos) hax hg, add_sub_cancel]

omit [CompleteSpace E] in
private lemma iteratedDerivWithin_congr_set_pt {f : ℝ → E} {s t : Set ℝ} {x : ℝ} {n : ℕ}
    (h : s =ᶠ[𝓝 x] t) : iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h n]

private lemma taylor_eq_sum_add_riemannLiouvilleIntegral_Icc {n : ℕ} {a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f (Icc a b)) (hx : x ∈ Icc a b) :
    f x = (∑ k ∈ Finset.range n,
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a) +
      riemannLiouvilleIntegral (n : ℝ) a (iteratedDerivWithin n f (Icc a b)) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    rw [riemannLiouvilleIntegral_same, add_zero, Finset.sum_range_succ']
    simp [zero_pow (Nat.succ_ne_zero _)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    have htay := taylor_integral_remainder
      (by rw [uIcc_of_le hax.le]; exact hf.mono (Icc_subset_Icc_right hx.2) :
        ContDiffOn ℝ (m + 1 : ℕ) f (uIcc a x))
    rw [uIcc_of_le hax.le, taylor_within_apply] at htay
    have hsum : (∑ k ∈ Finset.range (m + 1),
          ((k.factorial : ℝ)⁻¹ * (x - a) ^ k) • iteratedDerivWithin k f (Icc a x) a) =
        ∑ k ∈ Finset.range (m + 1),
          ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hset : Icc a x =ᶠ[𝓝 a] Icc a b := by
        filter_upwards [Iio_mem_nhds hax] with s hs
        exact ⟨fun h ↦ ⟨h.1, h.2.trans hx.2⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hs).le⟩⟩
      rw [div_eq_inv_mul, iteratedDerivWithin_congr_set_pt hset]
    have hrem : (∫ s in a..x, ((x - s) ^ m / (m.factorial : ℝ)) •
          iteratedDerivWithin (m + 1) f (Icc a x) s) =
        riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a
          (iteratedDerivWithin (m + 1) f (Icc a b)) x := by
      rw [intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hset : Icc a x =ᶠ[𝓝 s] Icc a b := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
        exact ⟨fun h ↦ ⟨h.1, h.2.trans hx.2⟩, fun h ↦ ⟨h.1, hu.2.le⟩⟩
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
        Real.Gamma_nat_eq_factorial, iteratedDerivWithin_congr_set_pt hset]
    rw [hsum, hrem] at htay
    exact eq_add_of_sub_eq' htay

/-- **Higher-order Caputo–Volterra right-inverse theorem on $[a, b]$**: on a real Banach space $E$,
for $\gamma > 0$, $a < b$, $f \in C^{\lceil \gamma \rceil_+}([a, b])$, and $x \in [a, b]$,
$(I_{a^+}^\gamma ({}^C D_{a^+}^\gamma f))(x) =
f(x) - \sum_{k = 0}^{\lceil \gamma \rceil_+ - 1} \frac{(x - a)^k}{k!} f_{[a, b]}^{(k)}(a)$. -/
theorem riemannLiouvilleIntegral_caputoDerivCeil_within {γ a b x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hab : a < b) (hf : ContDiffOn ℝ (Nat.ceil γ) f (Icc a b))
    (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral γ a (caputoDerivCeil γ a f) x =
      f x - ∑ k ∈ Finset.range (Nat.ceil γ),
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a := by
  have hm_pos : 1 ≤ Nat.ceil γ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ).ne'
  let g : ℝ → E := iteratedDerivWithin (Nat.ceil γ) f (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hg_int : IntegrableOn g (Ioo a x) :=
    (hg_cont.mono (Icc_subset_Icc_right hx.2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfg : ∀ᵐ t ∂(volume.restrict (Ioo a x)), iteratedDeriv (Nat.ceil γ) f t = g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
      ⟨ht.1.le, ht.2.le.trans hx.2⟩).symm
  exact riemannLiouvilleIntegral_caputoDerivCeil_of_taylor_remainder hγ hx.1 hg_int hfg
    (taylor_eq_sum_add_riemannLiouvilleIntegral_Icc hm_pos hf hx)

/-- **Global higher-order Caputo–Volterra right-inverse theorem**: on a real Banach space $E$,
for $\gamma > 0$, $a \le x$, and $f \in C^{\lceil \gamma \rceil_+}(\mathbb{R})$,
$(I_{a^+}^\gamma ({}^C D_{a^+}^\gamma f))(x) =
f(x) - \sum_{k = 0}^{\lceil \gamma \rceil_+ - 1} \frac{(x - a)^k}{k!} f^{(k)}(a)$. -/
theorem riemannLiouvilleIntegral_caputoDerivCeil {γ a x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hax : a ≤ x) (hf : ContDiff ℝ (Nat.ceil γ) f) :
    riemannLiouvilleIntegral γ a (caputoDerivCeil γ a f) x =
      f x - ∑ k ∈ Finset.range (Nat.ceil γ),
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDeriv k f a := by
  have hab : a < x + 1 := by linarith
  rw [riemannLiouvilleIntegral_caputoDerivCeil_within hγ hab hf.contDiffOn ⟨hax, by linarith⟩]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hf.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)) ⟨le_rfl, hab.le⟩]

/-- Order-$(\alpha - 1)$ Riemann–Liouville integral of the Caputo derivative for $1 < \alpha \le 2$:
on a real Banach space $E$, for $a < b$, $f \in C^2([a, b])$, and $x \in [a, b]$,
$(I_{a^+}^{\alpha - 1} ({}^C D_{a^+}^\alpha f))(x) = f'_{[a, b]}(x) - f'_{[a, b]}(a)$. -/
theorem riemannLiouvilleIntegral_sub_one_caputoDerivCeil_within {α a b x : ℝ} {f : ℝ → E}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral (α - 1) a (caputoDerivCeil α a f) x =
      derivWithin f (Icc a b) x - derivWithin f (Icc a b) a := by
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hftc : riemannLiouvilleIntegral 1 a (iteratedDerivWithin 2 f (Icc a b)) x =
      derivWithin f (Icc a b) x - derivWithin f (Icc a b) a := by
    have h0 := taylor_eq_sum_add_riemannLiouvilleIntegral_Icc (n := 1) le_rfl h1 hx
    rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      iteratedDerivWithin_zero] at h0
    have hcongr : riemannLiouvilleIntegral 1 a (iteratedDerivWithin 2 f (Icc a b)) x =
        riemannLiouvilleIntegral 1 a (iteratedDerivWithin 1 (derivWithin f (Icc a b)) (Icc a b))
          x :=
      riemannLiouvilleIntegral_congr fun t _ ↦ by
        rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
    rw [hcongr]
    exact eq_sub_of_add_eq' h0.symm
  let g : ℝ → E := iteratedDerivWithin 2 f (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  rcases eq_or_lt_of_le hα2 with rfl | hα_lt
  · rw [show (2 : ℝ) - 1 = 1 by norm_num, ← hftc]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    rw [caputoDerivCeil_two]
    exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
      ⟨ht.1.le, ht.2.le.trans hx.2⟩).symm
  · have hcongr : riemannLiouvilleIntegral (α - 1) a (caputoDerivCeil α a f) x =
        riemannLiouvilleIntegral (α - 1) a (riemannLiouvilleIntegral (2 - α) a g) x := by
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      rw [caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num; linarith)
        (by norm_num; linarith), caputoDerivOrder_def, Nat.cast_ofNat]
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hf.contDiffAt (Icc_mem_nhds hs.1 ((hs.2.trans ht.2).trans_le hx.2)))
        ⟨hs.1.le, (hs.2.le.trans ht.2.le).trans hx.2⟩).symm
    rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hα1)
      (sub_pos.mpr hα_lt) hg_cont hx, show α - 1 + (2 - α) = 1 by ring, hftc]

end SemigroupAndInversion

/-! ### Order-Shift Differentiation Defect for Caputo Derivatives ($1 < \alpha < 2$) -/

section OrderShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Order-shift differentiation defect formula for Caputo derivatives** ($1 < \alpha < 2$): on a
real Banach space $E$, for $f \in C^3([a, b])$ and $x \in (a, b)$,
$\frac{\mathrm{d}}{\mathrm{d}x} ({}^C D_{a^+}^\alpha f)(x) =
\frac{(x - a)^{1 - \alpha}}{\Gamma(2 - \alpha)} f_{[a, b]}''(a) +
({}^C D_{a^+}^{\alpha + 1} f)(x)$. -/
theorem hasDerivAt_caputoDerivCeil_of_contDiffOn {α a b x : ℝ} {f : ℝ → E}
    (hα1 : 1 < α) (hα2 : α < 2) (hf : ContDiffOn ℝ 3 f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (caputoDerivCeil α a f)
      (((x - a) ^ (1 - α) / Real.Gamma (2 - α)) • iteratedDerivWithin 2 f (Icc a b) a +
        caputoDerivCeil (α + 1) a f x) x := by
  have hab : a < b := hx.1.trans hx.2
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  let g : ℝ → E := iteratedDerivWithin 2 f (Icc a b)
  let h : ℝ → E := iteratedDerivWithin 3 f (Icc a b)
  have hg_cd : ContDiffOn ℝ 1 g (Icc a b) := by
    have h1 : ContDiffOn ℝ 2 (derivWithin f (Icc a b)) (Icc a b) :=
      hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
    have h2 : ContDiffOn ℝ 1 (derivWithin (derivWithin f (Icc a b)) (Icc a b)) (Icc a b) :=
      h1.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
    refine h2.congr fun t _ ↦ ?_
    dsimp only [g]
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hh_cont : ContinuousOn h (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hg_eq_int : ∀ y ∈ Icc a b,
      g y = g a + riemannLiouvilleIntegral 1 a h y := fun y hy ↦ by
    have htay := taylor_eq_sum_add_riemannLiouvilleIntegral_Icc (n := 1) le_rfl hg_cd hy
    rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      iteratedDerivWithin_zero] at htay
    rw [htay]
    congr 1
    refine riemannLiouvilleIntegral_congr fun t _ ↦ ?_
    dsimp only [g, h]
    rw [iteratedDerivWithin_one, ← iteratedDerivWithin_succ]
  have hcap_x : caputoDerivCeil (α + 1) a f x = riemannLiouvilleIntegral (2 - α) a h x := by
    rw [caputoDerivCeil_eq_caputoDerivOrder (n := 3) (by norm_num; linarith)
      (by norm_num; linarith), caputoDerivOrder_def, Nat.cast_ofNat,
      show (3 : ℝ) - (α + 1) = 2 - α by ring]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt (Icc_mem_nhds ht.1 (ht.2.trans hx.2)))
      ⟨ht.1.le, ht.2.le.trans hx.2.le⟩).symm
  have hev : caputoDerivCeil α a f =ᶠ[𝓝 x] fun y ↦
      ((y - a) ^ (2 - α) / Real.Gamma (3 - α)) • g a +
        riemannLiouvilleIntegral 1 a (riemannLiouvilleIntegral (2 - α) a h) y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num; linarith)
      (by norm_num; linarith), caputoDerivOrder_def, Nat.cast_ofNat]
    have hsplit : riemannLiouvilleIntegral (2 - α) a (iteratedDeriv 2 f) y =
        riemannLiouvilleIntegral (2 - α) a
          ((fun _ ↦ g a) + riemannLiouvilleIntegral 1 a h) y := by
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      have hgt : iteratedDeriv 2 f t = g t :=
        (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
          ((hf.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 3)).contDiffAt
            (Icc_mem_nhds ht.1 (ht.2.trans hy.2)))
          ⟨ht.1.le, ht.2.le.trans hy.2.le⟩).symm
      rw [hgt, Pi.add_apply, hg_eq_int t ⟨ht.1.le, ht.2.le.trans hy.2.le⟩]
    have hint1 : RiemannLiouvilleIntegrable (2 - α) a (fun _ : ℝ ↦ g a) y :=
      ContinuousOn.riemannLiouvilleIntegrable h2α continuousOn_const
    have hint2 : RiemannLiouvilleIntegrable (2 - α) a (riemannLiouvilleIntegral 1 a h) y :=
      ContinuousOn.riemannLiouvilleIntegrable h2α
        ((continuousOn_riemannLiouvilleIntegral one_pos hab.le hh_cont).mono
          (Icc_subset_Icc_right hy.2.le))
    rw [hsplit, riemannLiouvilleIntegral_add hint1 hint2,
      riemannLiouvilleIntegral_const h2α hy.1.le (g a), show 2 - α + 1 = 3 - α by ring,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral h2α one_pos hh_cont
        (Ioo_subset_Icc_self hy),
      add_comm (2 - α) 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos h2α hh_cont
        (Ioo_subset_Icc_self hy)]
  have hd1 : HasDerivAt (fun y ↦ ((y - a) ^ (2 - α) / Real.Gamma (3 - α)) • g a)
      (((x - a) ^ (1 - α) / Real.Gamma (2 - α)) • g a) x := by
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos h2α
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (2 - α))
        (1 * (2 - α) * (x - a) ^ (1 - α)) x :=
      (((hasDerivAt_id' x).sub_const a).rpow_const (p := 2 - α) (Or.inl hxa.ne')).congr_deriv
        (by rw [show 2 - α - 1 = 1 - α by ring])
    have hdiv : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (2 - α) / Real.Gamma (3 - α))
        ((x - a) ^ (1 - α) / Real.Gamma (2 - α)) x := by
      refine (hpow.div_const (Real.Gamma (3 - α))).congr_deriv ?_
      rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one h2α.ne']
      field_simp [h2α.ne', hG.ne']
    exact hdiv.smul_const (g a)
  have hd2 : HasDerivAt (riemannLiouvilleIntegral 1 a (riemannLiouvilleIntegral (2 - α) a h))
      (caputoDerivCeil (α + 1) a f x) x := by
    have hcont_rl : ContinuousOn (riemannLiouvilleIntegral (2 - α) a h) (Icc a b) :=
      continuousOn_riemannLiouvilleIntegral h2α hab.le hh_cont
    have h1 : HasDerivAt (riemannLiouvilleIntegral 1 a (riemannLiouvilleIntegral (2 - α) a h))
        (riemannLiouvilleIntegral (2 - α) a h x) x := by
      refine (intervalIntegral.integral_hasDerivAt_right
        ((hcont_rl.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
        ((hcont_rl.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hcont_rl.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
        integral_Ioc_eq_integral_Ioo]
    rwa [← hcap_x] at h1
  exact (hd1.add hd2).congr_of_eventuallyEq hev

/-- When $1 < \alpha \le 2$, $f \in C^3([a, b])$, $x \in (a, b)$, and either $\alpha = 2$ or
$f_{[a, b]}''(a) = 0$, differentiation shifts the Caputo order by $1$:
$\frac{\mathrm{d}}{\mathrm{d}x} ({}^C D_{a^+}^\alpha f)(x) =
({}^C D_{a^+}^{\alpha + 1} f)(x)$. -/
theorem deriv_caputoDerivCeil_eq_of_iteratedDerivWithin_two_eq_zero {α a b x : ℝ} {f : ℝ → E}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hf : ContDiffOn ℝ 3 f (Icc a b)) (hx : x ∈ Ioo a b)
    (h2 : α = 2 ∨ iteratedDerivWithin 2 f (Icc a b) a = 0) :
    deriv (caputoDerivCeil α a f) x = caputoDerivCeil (α + 1) a f x := by
  rcases eq_or_lt_of_le hα2 with rfl | hα_lt
  · rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, caputoDerivCeil_natCast,
      show caputoDerivCeil 2 a f = iteratedDeriv 2 f from funext (caputoDerivCeil_two a f),
      ← iteratedDeriv_succ]
  · have hzero : iteratedDerivWithin 2 f (Icc a b) a = 0 :=
      h2.resolve_left hα_lt.ne
    have hd := hasDerivAt_caputoDerivCeil_of_contDiffOn hα1 hα_lt hf hx
    rw [hzero, smul_zero, zero_add] at hd
    exact hd.deriv

/-- Concrete witness of the Caputo order-shift differentiation defect at order $\alpha = 3/2$:
for $f(t) = t^2$, $a = 0$, and $x > 0$,
$({}^C D_{0^+}^{3/2} f)(x) = \frac{4}{\sqrt{\pi}} x^{1/2}$,
$({}^C D_{0^+}^{5/2} f)(x) = 0$, and
$\frac{\mathrm{d}}{\mathrm{d}x}({}^C D_{0^+}^{3/2} f)(x) =
\frac{2}{\sqrt{\pi}} x^{-1/2} \neq ({}^C D_{0^+}^{5/2} f)(x)$. -/
theorem caputoDerivCeil_sq_three_halves_witness {x : ℝ} (hx : 0 < x) :
    caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ t ^ 2) x =
        4 / Real.sqrt Real.pi * x ^ (1 / 2 : ℝ) ∧
      caputoDerivCeil (5 / 2) 0 (fun t : ℝ ↦ t ^ 2) x = 0 ∧
      deriv (caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ t ^ 2)) x =
        2 / Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hval : ∀ y > 0, caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ t ^ 2) y =
      4 / Real.sqrt Real.pi * y ^ (1 / 2 : ℝ) := fun y hy ↦ by
    have hcongr : caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ t ^ 2) y =
        caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) y :=
      caputoDerivCeil_congr (b := y + 1) ⟨hy, by linarith⟩ fun t _ ↦ by
        rw [sub_zero, Real.rpow_two]
    rw [hcongr, caputoDerivCeil_sub_rpow_order_two (by norm_num) (by norm_num) le_rfl hy,
      sub_zero, show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num,
      show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, hG3, hG32]
    field_simp [hpi.ne']
    ring
  have h52 : caputoDerivCeil (5 / 2) 0 (fun t : ℝ ↦ t ^ 2) x = 0 := by
    rw [caputoDerivCeil_eq_caputoDerivOrder (n := 3) (by norm_num) (by norm_num),
      caputoDerivOrder_def]
    have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ t ^ 2) = 0 := funext fun t ↦ by
      rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
    rw [hd3, riemannLiouvilleIntegral_zero]
  have hder : deriv (caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ t ^ 2)) x =
      2 / Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) := by
    have hev : caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ t ^ 2) =ᶠ[𝓝 x]
        fun y : ℝ ↦ 4 / Real.sqrt Real.pi * y ^ (1 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hval y (mem_Ioi.mp hy)
    have hd : HasDerivAt (fun y : ℝ ↦ 4 / Real.sqrt Real.pi * y ^ (1 / 2 : ℝ))
        (4 / Real.sqrt Real.pi * (1 * (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1))) x :=
      ((hasDerivAt_id' x).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).const_mul _
    rw [(hd.congr_of_eventuallyEq hev).deriv, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    ring
  exact ⟨hval x hx, h52, hder⟩

end OrderShift

end MeasureTheory
