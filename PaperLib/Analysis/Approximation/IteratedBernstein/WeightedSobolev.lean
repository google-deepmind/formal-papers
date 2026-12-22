module

public import PaperLib.Analysis.Approximation.DitzianTotikBernstein
public import Mathlib.Algebra.Group.ForwardDiff

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Embeddings, Derivative Bounds, and Remainder Estimates in Ditzian--Totik Spaces

Measure-theoretic and analytic calculus tools on Ditzian--Totik weighted Sobolev spaces
$W_r([0, 1])$: Lebesgue differentiation identification of the $r$-th weak derivative with
`iteratedDeriv r f` almost everywhere on $(0, 1)$, interior higher-derivative bounds via iterated
forward-difference Mean Value Theorem, continuous Sobolev embeddings $W_{s + 1}([0, 1])
\hookrightarrow W_s([0, 1])$ ($s \ge 1$), weighted $(k + 1)$-st derivative bounds
$\varphi(x)^k |f^{(k + 1)}(x)| \le C_k \|f\|_{W_{k + 2}([0, 1])}$ for $k \ge 1$, unit-interval
reflection invariance $t \mapsto 1 - t$, and Ditzian--Totik rational-monotonicity and concavity
estimates for first-order Taylor integral remainders.

## Main declarations
- `Approximation.taylorIntegralRem`, `Approximation.taylorIntegralRem_self`,
  `Approximation.taylorIntegralRem_zero_fun`,
  `Approximation.abs_sub_deriv_le_taylorIntegralRem`: first-order Taylor integral remainder
  $\int_x^y (y - s) \psi(s)\,\mathrm{d}s$ and smooth double-integral majorization.
- `Approximation.iteratedDeriv_ae_eq_of_inDitzianTotikSobolev`,
  `Approximation.abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev`: a.e. weak-derivative
  identification and weighted integral increment bounds on $(0, 1)$.
- `Approximation.abs_iteratedDeriv_half_le_sobolevNorm`,
  `Approximation.inDitzianTotikSobolev_of_pointwise_bound`,
  `Approximation.inDitzianTotikSobolev_mono_pred`,
  `Approximation.inDitzianTotikSobolev_mono`,
  `Approximation.pow_weight_mul_abs_iteratedDeriv_le_seminorm`,
  `Approximation.pow_weight_mul_abs_iteratedDeriv_succ_le`: interior derivative bounds, scale of
  Sobolev embeddings $W_r([0, 1]) \hookrightarrow W_s([0, 1])$, and weighted $(k + 1)$-st
  derivative control.
- `Approximation.ditzianTotikSobolevNorm_unit_one_sub`,
  `Approximation.InDitzianTotikSobolev.unit_one_sub`: reflection symmetry on $W_r([0, 1])$.
- `Approximation.div_abs_sub_mul_one_sub_le`, `Approximation.min_mul_one_sub_le`,
  `Approximation.taylorIntegralRem_inv_weight_sq_le`,
  `Approximation.taylorIntegralRem_inv_weight_pow_succ_le`: Ditzian--Totik Lemma 9.1.4 and
  concavity bounds for Taylor integral remainders.

## References

* Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio, *A product integration rule on
  equispaced nodes for highly oscillating integrals*, arXiv:2207.08881 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Approximation

/-! ### First-Order Taylor Integral Remainder and Smooth Double-Integral Majorization -/

/-- First-order Taylor integral remainder
$\mathcal{T}_1(g, x, y) = \int_x^y (y - s)\,g(s)\,\mathrm{d}s$. -/
noncomputable def taylorIntegralRem (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in x..y, (y - s) * g s

/-- Definitional unfolding of `Approximation.taylorIntegralRem`. -/
lemma taylorIntegralRem_def (g : ℝ → ℝ) (x y : ℝ) :
    taylorIntegralRem g x y = ∫ s in x..y, (y - s) * g s := rfl

/-- Vanishing of `taylorIntegralRem` on the diagonal $y = x$. -/
@[simp]
theorem taylorIntegralRem_self (g : ℝ → ℝ) (x : ℝ) :
    taylorIntegralRem g x x = 0 := by
  rw [taylorIntegralRem_def, intervalIntegral.integral_same]

/-- Vanishing of `taylorIntegralRem` for the zero integrand. -/
@[simp]
theorem taylorIntegralRem_zero_fun (x y : ℝ) :
    taylorIntegralRem (fun _ ↦ 0) x y = 0 := by
  simp [taylorIntegralRem_def]

/-- Smooth 1D double-integral majorization: if $F \in C^1((0, 1))$, $\psi \ge 0$ is continuous on
$(0, 1)$, and $|F'(t) - F'(x)| \le M |\int_x^t \psi(s)\,\mathrm{d}s|$ between $x$ and $y$ in
$(0, 1)$, then $|F(y) - F(x) - F'(x)(y - x)| \le M\,\mathcal{T}_1(\psi, x, y)$. -/
theorem abs_sub_deriv_le_taylorIntegralRem {F ψ : ℝ → ℝ} {M x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hF : ContDiffOn ℝ 1 F (Set.Ioo 0 1)) (hψ : ContinuousOn ψ (Set.Ioo 0 1))
    (hψ_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ψ s)
    (hinc : ∀ t ∈ Set.uIcc x y, |deriv F t - deriv F x| ≤ M * |∫ s in x..t, ψ s|) :
    |F y - F x - deriv F x * (y - x)| ≤ M * taylorIntegralRem ψ x y := by
  have huIcc_sub : Set.uIcc x y ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Icc_subset_Ioo (lt_min hx.1 hy.1) (max_lt hx.2 hy.2)
  have hF_diffOn : DifferentiableOn ℝ F (Set.Ioo 0 1) :=
    hF.differentiableOn one_ne_zero
  have hF_deriv_cont : ContinuousOn (deriv F) (Set.Ioo 0 1) := by
    have h1 := hF.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
    refine h1.congr fun t ht ↦ ?_
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo ht, iteratedDeriv_one]
  have hG_has : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun u ↦ F u - deriv F x * (u - x)) (deriv F t - deriv F x) t := fun t ht ↦ by
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := huIcc_sub ht
    have hdF : HasDerivAt F (deriv F t) t :=
      ((hF_diffOn t ht_oo).differentiableAt (isOpen_Ioo.mem_nhds ht_oo)).hasDerivAt
    have hdL : HasDerivAt (fun u ↦ deriv F x * (u - x)) (deriv F x) t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul (deriv F x)
    exact hdF.sub hdL
  have hG_int : IntervalIntegrable (fun t ↦ deriv F t - deriv F x) volume x y :=
    ((hF_deriv_cont.mono huIcc_sub).sub continuousOn_const).intervalIntegrable
  have hrep : F y - F x - deriv F x * (y - x) = ∫ t in x..y, (deriv F t - deriv F x) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_has hG_int
    linarith [show F x - deriv F x * (x - x) = F x by ring]
  rw [hrep]
  have hψ_contAt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt ψ t := fun t ht ↦
    (hψ.continuousWithinAt ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo 0 1)) :=
    hψ.aestronglyMeasurable measurableSet_Ioo
  rcases le_or_gt x y with hxy | hyx
  · let W : ℝ → ℝ := fun t ↦ ∫ s in x..t, ψ s
    have hW_has : ∀ t ∈ Set.Icc x y, HasDerivAt W (ψ t) t := fun t ht ↦ by
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := huIcc_sub (Set.uIcc_of_le hxy ▸ ht)
      exact intervalIntegral.integral_hasDerivAt_right
        ((hψ.mono (Set.Icc_subset_Ioo hx.1 ht_oo.2)).intervalIntegrable_of_Icc ht.1)
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hψ_meas
          (isOpen_Ioo.mem_nhds ht_oo))
        (hψ_contAt t ht_oo)
    have hW_cont : ContinuousOn W (Set.Icc x y) := fun t ht ↦
      (hW_has t ht).continuousAt.continuousWithinAt
    have hW_nn : ∀ t ∈ Set.Icc x y, 0 ≤ W t := fun t ht ↦
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        hψ_nn s (huIcc_sub (Set.uIcc_of_le hxy ▸ ⟨hs.1, hs.2.trans ht.2⟩))
    have hmaj : ‖∫ t in x..y, (deriv F t - deriv F x)‖ ≤ ∫ t in x..y, M * W t := by
      refine intervalIntegral.norm_integral_le_of_norm_le hxy ?_
        ((continuousOn_const.mul hW_cont).intervalIntegrable_of_Icc hxy)
      filter_upwards with t ht
      have ht_cc : t ∈ Set.Icc x y := ⟨ht.1.le, ht.2⟩
      have ht_u : t ∈ Set.uIcc x y := by rwa [Set.uIcc_of_le hxy]
      rw [Real.norm_eq_abs]
      exact (hinc t ht_u).trans_eq (by rw [abs_of_nonneg (hW_nn t ht_cc)])
    rw [← Real.norm_eq_abs]
    refine hmaj.trans ?_
    rw [intervalIntegral.integral_const_mul]
    let R₁ : ℝ → ℝ := fun t ↦ ∫ s in x..t, (y - s) * ψ s
    have hR₁_has : ∀ t ∈ Set.Icc x y, HasDerivAt R₁ ((y - t) * ψ t) t := fun t ht ↦ by
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := huIcc_sub (Set.uIcc_of_le hxy ▸ ht)
      have hprod_cont : ContinuousOn (fun s ↦ (y - s) * ψ s) (Set.Ioo 0 1) :=
        (continuousOn_const.sub continuousOn_id).mul hψ
      exact intervalIntegral.integral_hasDerivAt_right
        ((hprod_cont.mono (Set.Icc_subset_Ioo hx.1 ht_oo.2)).intervalIntegrable_of_Icc ht.1)
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (hprod_cont.aestronglyMeasurable measurableSet_Ioo) (isOpen_Ioo.mem_nhds ht_oo))
        ((hprod_cont.continuousWithinAt ht_oo).continuousAt (isOpen_Ioo.mem_nhds ht_oo))
    let Ψ : ℝ → ℝ := fun t ↦ (t - y) * W t + R₁ t
    have hΨ_has : ∀ t ∈ Set.uIcc x y, HasDerivAt Ψ (W t) t := fun t ht ↦ by
      have ht_cc : t ∈ Set.Icc x y := by rwa [Set.uIcc_of_le hxy] at ht
      refine (((hasDerivAt_id t).sub_const y).mul (hW_has t ht_cc) |>.add
        (hR₁_has t ht_cc)).congr_deriv ?_
      dsimp only [id]
      ring
    have hftc_W := intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_has
      (hW_cont.intervalIntegrable_of_Icc hxy)
    have hΨy : Ψ y = taylorIntegralRem ψ x y := by simp [Ψ, R₁, taylorIntegralRem_def]
    have hΨx : Ψ x = 0 := by simp [Ψ, W, R₁]
    rw [hftc_W, hΨy, hΨx, sub_zero]
  · have hyx_le : y ≤ x := hyx.le
    let W : ℝ → ℝ := fun t ↦ ∫ s in t..x, ψ s
    have hW_has : ∀ t ∈ Set.Icc y x, HasDerivAt W (-ψ t) t := fun t ht ↦ by
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := huIcc_sub (Set.uIcc_of_ge hyx_le ▸ ht)
      exact intervalIntegral.integral_hasDerivAt_left
        ((hψ.mono (Set.Icc_subset_Ioo ht_oo.1 hx.2)).intervalIntegrable_of_Icc ht.2)
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hψ_meas
          (isOpen_Ioo.mem_nhds ht_oo))
        (hψ_contAt t ht_oo)
    have hW_cont : ContinuousOn W (Set.Icc y x) := fun t ht ↦
      (hW_has t ht).continuousAt.continuousWithinAt
    have hW_nn : ∀ t ∈ Set.Icc y x, 0 ≤ W t := fun t ht ↦
      intervalIntegral.integral_nonneg ht.2 fun s hs ↦
        hψ_nn s (huIcc_sub (Set.uIcc_of_ge hyx_le ▸ ⟨ht.1.trans hs.1, hs.2⟩))
    rw [intervalIntegral.integral_symm y x, abs_neg, ← Real.norm_eq_abs]
    have hmaj : ‖∫ t in y..x, (deriv F t - deriv F x)‖ ≤ ∫ t in y..x, M * W t := by
      refine intervalIntegral.norm_integral_le_of_norm_le hyx_le ?_
        ((continuousOn_const.mul hW_cont).intervalIntegrable_of_Icc hyx_le)
      filter_upwards with t ht
      have ht_cc : t ∈ Set.Icc y x := ⟨ht.1.le, ht.2⟩
      have ht_u : t ∈ Set.uIcc x y := by rwa [Set.uIcc_of_ge hyx_le]
      rw [Real.norm_eq_abs]
      have hsym : ∫ s in x..t, ψ s = -W t := intervalIntegral.integral_symm t x
      exact (hinc t ht_u).trans_eq (by rw [hsym, abs_neg, abs_of_nonneg (hW_nn t ht_cc)])
    refine hmaj.trans ?_
    rw [intervalIntegral.integral_const_mul]
    let R₂ : ℝ → ℝ := fun t ↦ ∫ s in t..x, (s - y) * ψ s
    have hR₂_has : ∀ t ∈ Set.Icc y x, HasDerivAt R₂ (-((t - y) * ψ t)) t := fun t ht ↦ by
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := huIcc_sub (Set.uIcc_of_ge hyx_le ▸ ht)
      have hprod_cont : ContinuousOn (fun s ↦ (s - y) * ψ s) (Set.Ioo 0 1) :=
        (continuousOn_id.sub continuousOn_const).mul hψ
      exact intervalIntegral.integral_hasDerivAt_left
        ((hprod_cont.mono (Set.Icc_subset_Ioo ht_oo.1 hx.2)).intervalIntegrable_of_Icc ht.2)
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (hprod_cont.aestronglyMeasurable measurableSet_Ioo) (isOpen_Ioo.mem_nhds ht_oo))
        ((hprod_cont.continuousWithinAt ht_oo).continuousAt (isOpen_Ioo.mem_nhds ht_oo))
    let Ψ : ℝ → ℝ := fun t ↦ (t - y) * W t - R₂ t
    have hΨ_has : ∀ t ∈ Set.uIcc y x, HasDerivAt Ψ (W t) t := fun t ht ↦ by
      have ht_cc : t ∈ Set.Icc y x := by rwa [Set.uIcc_of_le hyx_le] at ht
      refine (((hasDerivAt_id t).sub_const y).mul (hW_has t ht_cc) |>.sub
        (hR₂_has t ht_cc)).congr_deriv ?_
      dsimp only [id]
      ring
    have hftc_W := intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_has
      (hW_cont.intervalIntegrable_of_Icc hyx_le)
    have hΨx : Ψ x = 0 := by simp [Ψ, W, R₂]
    have hΨy : Ψ y = -R₂ y := by simp [Ψ]
    have hR₂_eq : R₂ y = taylorIntegralRem ψ x y := by
      dsimp only [R₂]
      rw [taylorIntegralRem_def, intervalIntegral.integral_symm y x,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    rw [hftc_W, hΨx, hΨy, zero_sub, neg_neg, hR₂_eq]

/-! ### Lebesgue Differentiation Identification of Weak Derivatives on $(0, 1)$ -/

/-- Almost-everywhere agreement on $(0, 1)$ between `iteratedDeriv r f` and any locally integrable
$r$-th Fundamental-Theorem-of-Calculus witness $g$ ($r \ge 1$). -/
theorem iteratedDeriv_ae_eq_of_inDitzianTotikSobolev {r : ℕ} {f g : ℝ → ℝ} (hr : 1 ≤ r)
    (hg_int : ∀ c d : ℝ, 0 < c → c ≤ d → d < 1 → IntervalIntegrable g volume c d)
    (hg_ftc : ∀ c d : ℝ, 0 < c → c ≤ d → d < 1 → ∀ x ∈ Set.Icc c d,
      iteratedDeriv (r - 1) f x - iteratedDeriv (r - 1) f c = ∫ t in c..x, g t) :
    iteratedDeriv r f =ᵐ[volume.restrict (Set.Ioo 0 1)] g := by
  let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let d : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by
    dsimp only [c]
    positivity
  have hcd_le : ∀ n : ℕ, c n ≤ d n := fun n ↦ by
    dsimp only [c, d]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hn3
    linarith
  have hd_lt : ∀ n : ℕ, d n < 1 := fun n ↦ by
    dsimp only [d]
    have hpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
    linarith
  have hae_n : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Ioo (c n) (d n) → iteratedDeriv r f x = g x := by
    intro n
    have hint := (hg_int (c n) (d n) (hc_pos n) (hcd_le n) (hd_lt n)).ae_hasDerivAt_integral
    filter_upwards [hint] with x hx hx_mem
    have hc_u : c n ∈ Set.uIcc (c n) (d n) := by
      rw [Set.uIcc_of_le (hcd_le n)]
      exact ⟨le_rfl, hcd_le n⟩
    have hx_u : x ∈ Set.uIcc (c n) (d n) := by
      rw [Set.uIcc_of_le (hcd_le n)]
      exact Set.Ioo_subset_Icc_self hx_mem
    have hd_int : HasDerivAt (fun y ↦ ∫ t in c n..y, g t) (g x) x := hx hx_u (c n) hc_u
    have hd_const := hd_int.const_add (iteratedDeriv (r - 1) f (c n))
    have hev : (fun y ↦ iteratedDeriv (r - 1) f (c n) + ∫ t in c n..y, g t) =ᶠ[𝓝 x]
        iteratedDeriv (r - 1) f := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
      have hftc := hg_ftc (c n) (d n) (hc_pos n) (hcd_le n) (hd_lt n) y
        (Set.Ioo_subset_Icc_self hy)
      linarith
    have hd_f : HasDerivAt (iteratedDeriv (r - 1) f) (g x) x :=
      hd_const.congr_of_eventuallyEq hev.symm
    have hsucc : iteratedDeriv r f x = deriv (iteratedDeriv (r - 1) f) x := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, iteratedDeriv_succ]
    rw [hsucc, hd_f.deriv]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr hae_n] with x hx hx_oo
  let δ : ℝ := min x (1 - x)
  have hδ_pos : 0 < δ := lt_min hx_oo.1 (sub_pos.mpr hx_oo.2)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hc_lt_δ : c n < δ := by
    dsimp only [c]
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    nlinarith
  have hx_mem : x ∈ Set.Ioo (c n) (d n) := by
    refine ⟨lt_of_lt_of_le hc_lt_δ (min_le_left x (1 - x)), ?_⟩
    have h2 : c n < 1 - x := lt_of_lt_of_le hc_lt_δ (min_le_right x (1 - x))
    dsimp only [d, c] at h2 ⊢
    linarith
  exact hx n hx_mem

private lemma exists_weakDeriv_ae_bound {r : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 r f) :
    ∃ g : ℝ → ℝ,
      (∀ c d : ℝ, 0 < c → c ≤ d → d < 1 → IntervalIntegrable g volume c d) ∧
      (∀ c d : ℝ, 0 < c → c ≤ d → d < 1 → ∀ x ∈ Set.Icc c d,
        iteratedDeriv (r - 1) f x - iteratedDeriv (r - 1) f c = ∫ t in c..x, g t) ∧
      (∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 →
        |g t| ≤ ditzianTotikSeminorm 0 1 r f / ditzianTotikWeight 0 1 t ^ r) := by
  rw [inDitzianTotikSobolev_def] at hf
  rcases hf with ⟨hr, _, _, g, hg_meas, hg_int, hg_ftc, hg_lp⟩
  have hae_eq := iteratedDeriv_ae_eq_of_inDitzianTotikSobolev hr hg_int hg_ftc
  have hae_wt :
      (fun x ↦ ditzianTotikWeight 0 1 x ^ r * iteratedDeriv r f x) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        (fun x ↦ ditzianTotikWeight 0 1 x ^ r * g x) := by
    filter_upwards [hae_eq] with x hx
    rw [hx]
  have hlp_eq :
      eLpNorm (fun x ↦ ditzianTotikWeight 0 1 x ^ r * iteratedDeriv r f x) ⊤
        (volume.restrict (Set.Ioo 0 1)) =
      eLpNorm (fun x ↦ ditzianTotikWeight 0 1 x ^ r * g x) ⊤
        (volume.restrict (Set.Ioo 0 1)) :=
    eLpNorm_congr_ae hae_wt
  have hsemi_eq : ditzianTotikSeminorm 0 1 r f =
      (eLpNormEssSup (fun x ↦ ditzianTotikWeight 0 1 x ^ r * g x)
        (volume.restrict (Set.Ioo 0 1))).toReal := by
    rw [ditzianTotikSeminorm_def, hlp_eq, eLpNorm_exponent_top hg_meas]
  have hess_ne_top :
      eLpNormEssSup (fun x ↦ ditzianTotikWeight 0 1 x ^ r * g x)
        (volume.restrict (Set.Ioo 0 1)) ≠ ⊤ := by
    rwa [← eLpNorm_exponent_top hg_meas]
  have hae_ess := eNorm_ae_le_eLpNormEssSup
    (fun x ↦ ditzianTotikWeight 0 1 x ^ r * g x) (volume.restrict (Set.Ioo 0 1))
  have hae_real : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)),
      |ditzianTotikWeight 0 1 t ^ r * g t| ≤ ditzianTotikSeminorm 0 1 r f := by
    filter_upwards [hae_ess] with t ht
    rw [hsemi_eq]
    have hto := ENNReal.toReal_mono hess_ne_top ht
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hto
  refine ⟨g, hg_int, hg_ftc, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioo] at hae_real
  filter_upwards [hae_real] with t ht ht_oo
  have hwt_pos : 0 < ditzianTotikWeight 0 1 t ^ r :=
    pow_pos (ditzianTotikWeight_pos_of_mem_Ioo ht_oo) r
  have h1 := ht ht_oo
  rw [abs_mul, abs_of_pos hwt_pos, mul_comm] at h1
  exact (le_div_iff₀ hwt_pos).mpr h1

/-- Weighted integral increment bound on $(0, 1)$ for $f \in W_r([0, 1])$: for all
$x, y \in (0, 1)$,
$|f^{(r - 1)}(y) - f^{(r - 1)}(x)| \le |f|_{W_r([0, 1])}
\left|\int_x^y \varphi(s)^{-r}\,\mathrm{d}s\right|$. -/
theorem abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev {r : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 r f) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |iteratedDeriv (r - 1) f y - iteratedDeriv (r - 1) f x| ≤
      ditzianTotikSeminorm 0 1 r f * |∫ s in x..y, 1 / ditzianTotikWeight 0 1 s ^ r| := by
  obtain ⟨g, hg_int, hg_ftc, hg_bound⟩ := exists_weakDeriv_ae_bound hf
  let c : ℝ := min x y
  let d : ℝ := max x y
  have hc0 : 0 < c := lt_min hx.1 hy.1
  have hcd : c ≤ d := min_le_max
  have hd1 : d < 1 := max_lt hx.2 hy.2
  have hx_cd : x ∈ Set.Icc c d := ⟨min_le_left x y, le_max_left x y⟩
  have hy_cd : y ∈ Set.Icc c d := ⟨min_le_right x y, le_max_right x y⟩
  have hftc_x := hg_ftc c d hc0 hcd hd1 x hx_cd
  have hftc_y := hg_ftc c d hc0 hcd hd1 y hy_cd
  have hdiff : iteratedDeriv (r - 1) f y - iteratedDeriv (r - 1) f x = ∫ s in x..y, g s := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hg_int c d hc0 hcd hd1).mono_set (by
        rw [Set.uIcc_of_le hx_cd.1, Set.uIcc_of_le hcd]
        exact Set.Icc_subset_Icc_right hx_cd.2))
      ((hg_int c d hc0 hcd hd1).mono_set (by
        rw [Set.uIcc_of_le hcd]
        exact Set.uIcc_subset_Icc hx_cd hy_cd))
    linarith
  rw [hdiff]
  have hwt_cont : ContinuousOn (fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ r) (Set.Ioo 0 1) := by
    refine continuousOn_const.div ?_ fun s hs ↦
      pow_ne_zero r (ditzianTotikWeight_pos_of_mem_Ioo hs).ne'
    exact (((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).sqrt.pow r).continuousOn
  rcases le_total x y with hxy | hyx
  · have hnn : 0 ≤ ∫ s in x..y, 1 / ditzianTotikWeight 0 1 s ^ r :=
      intervalIntegral.integral_nonneg hxy fun s _ ↦
        div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 s) r)
    rw [abs_of_nonneg hnn, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hxy ?_
      ((continuousOn_const.mul
        (hwt_cont.mono (Set.Icc_subset_Ioo hx.1 hy.2))).intervalIntegrable_of_Icc hxy)
    filter_upwards [hg_bound] with s hs hs_oc
    rw [Real.norm_eq_abs, mul_one_div]
    exact hs ⟨lt_of_lt_of_le hx.1 hs_oc.1.le, lt_of_le_of_lt hs_oc.2 hy.2⟩
  · rw [intervalIntegral.integral_symm y x, abs_neg,
      intervalIntegral.integral_symm y x (f := fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ r), abs_neg]
    have hnn : 0 ≤ ∫ s in y..x, 1 / ditzianTotikWeight 0 1 s ^ r :=
      intervalIntegral.integral_nonneg hyx fun s _ ↦
        div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 s) r)
    rw [abs_of_nonneg hnn, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hyx ?_
      ((continuousOn_const.mul
        (hwt_cont.mono (Set.Icc_subset_Ioo hy.1 hx.2))).intervalIntegrable_of_Icc hyx)
    filter_upwards [hg_bound] with s hs hs_oc
    rw [Real.norm_eq_abs, mul_one_div]
    exact hs ⟨lt_of_lt_of_le hy.1 hs_oc.1.le, lt_of_le_of_lt hs_oc.2 hx.2⟩

/-! ### Interior Derivative Bounds and Continuous Sobolev Embeddings -/

/-- Iterated forward-difference Mean Value Theorem on $(0, 1)$: if $f \in C^k((0, 1))$, $h > 0$,
and $[a, a + k h] \subseteq (0, 1)$, there exists $\xi \in [a, a + k h]$ with
$(\Delta_h^k f)(a) = h^k f^{(k)}(\xi)$. -/
theorem exists_fwdDiff_iter_eq_iteratedDeriv (k : ℕ) {a h : ℝ} (hh : 0 < h)
    (ha0 : 0 < a) (hak1 : a + (k : ℝ) * h < 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Ioo 0 1)) :
    ∃ ξ ∈ Set.Icc a (a + (k : ℝ) * h),
      ((fwdDiff h)^[k] f) a = h ^ k * iteratedDeriv k f ξ := by
  induction k generalizing a h f with
  | zero => exact ⟨a, ⟨le_rfl, by simp⟩, by simp⟩
  | succ k ih =>
      have hak1' : a + (k : ℝ) * h < 1 := by
        push_cast at hak1
        linarith
      let F : ℝ → ℝ := fwdDiff h f
      let ε : ℝ := min (a / 2) ((1 - (a + ((k + 1 : ℕ) : ℝ) * h)) / 2)
      have hε_pos : 0 < ε := by
        refine lt_min (by linarith) ?_
        linarith
      let U : Set ℝ := Set.Ioo (a - ε) (a + (k : ℝ) * h + ε)
      have hU_sub0 : U ⊆ Set.Ioo 0 1 := by
        intro t ht
        have h1 : ε ≤ a / 2 := min_le_left _ _
        have h2 : ε ≤ (1 - (a + ((k + 1 : ℕ) : ℝ) * h)) / 2 := min_le_right _ _
        push_cast at h2
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hU_sub_shift : ∀ t ∈ U, t + h ∈ Set.Ioo 0 1 := by
        intro t ht
        have h1 : ε ≤ a / 2 := min_le_left _ _
        have h2 : ε ≤ (1 - (a + ((k + 1 : ℕ) : ℝ) * h)) / 2 := min_le_right _ _
        push_cast at h2
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hF_cd_U : ContDiffOn ℝ k F U := by
        have hshift : ContDiffOn ℝ k (fun t ↦ f (t + h)) U :=
          (hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))).comp
            (contDiff_id.add contDiff_const).contDiffOn hU_sub_shift
        exact hshift.sub ((hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))).mono hU_sub0)
      have hsub_cc : Set.Icc a (a + (k : ℝ) * h) ⊆ U := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      let u₀ : ℝ := a - ε
      let L : ℝ := a + (k : ℝ) * h + ε - u₀
      have hL_pos : 0 < L := by
        dsimp only [L, u₀]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      let G : ℝ → ℝ := fun s ↦ F (u₀ + s * L)
      have hG_cd : ContDiffOn ℝ k G (Set.Ioo 0 1) := by
        refine hF_cd_U.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn ?_
        intro s hs
        dsimp only [U, u₀, L]
        exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      let a' : ℝ := (a - u₀) / L
      let h' : ℝ := h / L
      have hh' : 0 < h' := div_pos hh hL_pos
      have ha'0 : 0 < a' := div_pos (by
        dsimp only [u₀]
        linarith) hL_pos
      have ha'k1 : a' + (k : ℝ) * h' < 1 := by
        dsimp only [a', h', L, u₀]
        rw [← mul_div_assoc, ← add_div, div_lt_one hL_pos]
        linarith
      obtain ⟨ξ', hξ'_mem, hξ'_eq⟩ := ih hh' ha'0 ha'k1 hG_cd
      let η : ℝ := u₀ + ξ' * L
      have hη_mem : η ∈ Set.Icc a (a + (k : ℝ) * h) := by
        rcases hξ'_mem with ⟨h1, h2⟩
        dsimp only [η, a', h'] at h1 h2 ⊢
        have hm1 := mul_le_mul_of_nonneg_right h1 hL_pos.le
        have hm2 := mul_le_mul_of_nonneg_right h2 hL_pos.le
        rw [div_mul_cancel₀ _ hL_pos.ne'] at hm1
        rw [add_mul, div_mul_cancel₀ _ hL_pos.ne', mul_assoc, div_mul_cancel₀ _ hL_pos.ne'] at hm2
        exact ⟨by linarith, by linarith⟩
      have hfwd_G : ((fwdDiff h')^[k] G) a' = ((fwdDiff h)^[k] F) a := by
        rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        dsimp only [G, a', h']
        rw [nsmul_eq_mul, nsmul_eq_mul]
        congr 1
        field_simp [hL_pos.ne']
        ring
      have hderiv_G : iteratedDeriv k G ξ' = L ^ k * iteratedDeriv k F η := by
        have hG_eq : G = fun s ↦ (fun y ↦ F (u₀ + y)) (L * s) := by
          ext s
          dsimp only [G]
          congr 1
          ring
        rw [hG_eq]
        have hm := congrFun (TauCeti.iteratedDeriv_comp_mul_left k L (fun y ↦ F (u₀ + y))) ξ'
        simp only [smul_eq_mul] at hm
        rw [hm, iteratedDeriv_comp_const_add]
        dsimp only [η]
        rw [mul_comm L ξ']
      have hη_U : η ∈ U := hsub_cc hη_mem
      have hiter_F : iteratedDeriv k F η = iteratedDeriv k f (η + h) - iteratedDeriv k f η := by
        have hev_F : F =ᶠ[𝓝 η] fun t ↦ f (t + h) - f t := Eventually.of_forall fun _ ↦ rfl
        have hf_at1 : ContDiffAt ℝ k (fun t ↦ f (t + h)) η := by
          have h1 : ContDiffAt ℝ k f (η + h) :=
            ((hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))).contDiffWithinAt
              (hU_sub_shift η hη_U)).contDiffAt (isOpen_Ioo.mem_nhds (hU_sub_shift η hη_U))
          exact h1.comp η (contDiff_id.add contDiff_const).contDiffAt
        have hf_at0 : ContDiffAt ℝ k f η :=
          ((hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))).contDiffWithinAt
            (hU_sub0 hη_U)).contDiffAt (isOpen_Ioo.mem_nhds (hU_sub0 hη_U))
        have hsub_eq : iteratedDeriv k (fun t ↦ f (t + h) - f t) η =
            iteratedDeriv k (fun t ↦ f (t + h)) η - iteratedDeriv k f η := by
          rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
          exact iteratedDerivWithin_sub (hf := hf_at1.contDiffWithinAt)
            (hg := hf_at0.contDiffWithinAt) (Set.mem_univ η) uniqueDiffOn_univ
        rw [Filter.EventuallyEq.iteratedDeriv_eq k hev_F, hsub_eq, iteratedDeriv_comp_add_const]
      have hfk_diff : ∀ t ∈ Set.Icc η (η + h),
          HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
        intro t ht
        have ht_oo : t ∈ Set.Ioo 0 1 := by
          have h1 : ε ≤ a / 2 := min_le_left _ _
          have h2 : ε ≤ (1 - (a + ((k + 1 : ℕ) : ℝ) * h)) / 2 := min_le_right _ _
          push_cast at h2
          exact ⟨by linarith [hη_mem.1, ht.1], by linarith [hη_mem.2, ht.2]⟩
        have hdiff_w : DifferentiableAt ℝ (iteratedDerivWithin k f (Set.Ioo 0 1)) t :=
          ((hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (Nat.lt_succ_self k))
            isOpen_Ioo.uniqueDiffOn) t ht_oo).differentiableAt (isOpen_Ioo.mem_nhds ht_oo)
        have hev_w : iteratedDeriv k f =ᶠ[𝓝 t] iteratedDerivWithin k f (Set.Ioo 0 1) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with y hy
          exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
        have hd := (hdiff_w.congr_of_eventuallyEq hev_w).hasDerivAt
        rwa [← iteratedDeriv_succ] at hd
      have hfk_cont : ContinuousOn (iteratedDeriv k f) (Set.Icc η (η + h)) := fun t ht ↦
        (hfk_diff t ht).continuousAt.continuousWithinAt
      have hfk_d_oo : DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo η (η + h)) := fun t ht ↦
        (hfk_diff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ_oo, hξ_mvt⟩ :=
        exists_deriv_eq_slope (iteratedDeriv k f) (by linarith : η < η + h) hfk_cont hfk_d_oo
      have hξ_deriv : deriv (iteratedDeriv k f) ξ = iteratedDeriv (k + 1) f ξ := by
        rw [← iteratedDeriv_succ]
      rw [hξ_deriv, add_sub_cancel_left, eq_div_iff hh.ne'] at hξ_mvt
      refine ⟨ξ, ⟨by linarith [hη_mem.1, hξ_oo.1], by
        push_cast
        linarith [hη_mem.2, hξ_oo.2]⟩, ?_⟩
      have hstep_fwd : ((fwdDiff h)^[k + 1] f) a = ((fwdDiff h)^[k] F) a :=
        congrFun (Function.iterate_succ_apply (fwdDiff h) k f) a
      rw [hstep_fwd, ← hfwd_G, hξ'_eq, hderiv_G]
      dsimp only [h']
      rw [div_pow, hiter_F, ← hξ_mvt, pow_succ]
      field_simp [pow_ne_zero k hL_pos.ne']

private lemma ditzianTotikWeight_ge_one_third {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (1 / 3 : ℝ) ≤ ditzianTotikWeight 0 1 t := by
  rw [ditzianTotikWeight_def]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [ht.1, ht.2]

/-- Bound on $|f^{(r - 1)}(1 / 2)|$ in terms of $\|f\|_{W_r([0, 1])}$ for every $f \in W_r([0, 1])$:
$|f^{(r - 1)}(1 / 2)| \le ((4 r)^{r - 1} + 3^r) \|f\|_{W_r([0, 1])}$. -/
theorem abs_iteratedDeriv_half_le_sobolevNorm {r : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 r f) :
    |iteratedDeriv (r - 1) f (1 / 2)| ≤
      ((4 * (r : ℝ)) ^ (r - 1) + (3 : ℝ) ^ r) * ditzianTotikSobolevNorm 0 1 r f := by
  have hf_orig := hf
  rw [inDitzianTotikSobolev_def] at hf
  rcases hf with ⟨hr, hf_cont, hf_cd, _⟩
  let h₀ : ℝ := 1 / (2 * (r : ℝ))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hh₀_pos : 0 < h₀ := by positivity
  have ha0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hspan : ((r - 1 : ℕ) : ℝ) * h₀ ≤ 1 / 2 := by
    dsimp only [h₀]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hle : ((r - 1 : ℕ) : ℝ) ≤ r := Nat.cast_le.mpr (Nat.sub_le r 1)
    linarith
  have hak1 : (1 / 4 : ℝ) + ((r - 1 : ℕ) : ℝ) * h₀ < 1 := by linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_fwdDiff_iter_eq_iteratedDeriv (r - 1) hh₀_pos ha0 hak1 hf_cd
  have hξ_cc : ξ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨hξ_mem.1, by linarith [hξ_mem.2]⟩
  have hfwd_le : |((fwdDiff h₀)^[r - 1] f) (1 / 4)| ≤
      (2 : ℝ) ^ (r - 1) * intervalSupNorm 0 1 f := by
    rw [fwdDiff_iter_eq_sum_shift]
    calc |∑ i ∈ Finset.range (r - 1 + 1),
            ((-1 : ℤ) ^ (r - 1 - i) * ((r - 1).choose i : ℤ)) • f (1 / 4 + i • h₀)|
        ≤ ∑ i ∈ Finset.range (r - 1 + 1),
            |((-1 : ℤ) ^ (r - 1 - i) * ((r - 1).choose i : ℤ)) • f (1 / 4 + i • h₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (r - 1 + 1), ((r - 1).choose i : ℝ) * intervalSupNorm 0 1 f := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hir : (i : ℝ) ≤ ((r - 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          have hmem : (1 / 4 : ℝ) + i • h₀ ∈ Set.Icc (0 : ℝ) 1 := by
            rw [nsmul_eq_mul]
            have hle : (i : ℝ) * h₀ ≤ ((r - 1 : ℕ) : ℝ) * h₀ :=
              mul_le_mul_of_nonneg_right hir hh₀_pos.le
            exact ⟨by positivity, by linarith⟩
          rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.cast_natCast, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (abs_le_intervalSupNorm hf_cont hmem)
            (Nat.cast_nonneg _)
      _ = (∑ i ∈ Finset.range (r - 1 + 1), ((r - 1).choose i : ℝ)) * intervalSupNorm 0 1 f :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ (r - 1) * intervalSupNorm 0 1 f := by
          have hch : (∑ i ∈ Finset.range (r - 1 + 1), ((r - 1).choose i : ℝ)) =
              (2 : ℝ) ^ (r - 1) := by
            exact_mod_cast Nat.sum_range_choose (r - 1)
          rw [hch]
  have hξ_val : |iteratedDeriv (r - 1) f ξ| ≤ (4 * (r : ℝ)) ^ (r - 1) * intervalSupNorm 0 1 f := by
    have hpow_pos : 0 < h₀ ^ (r - 1) := pow_pos hh₀_pos (r - 1)
    have habs_eq : h₀ ^ (r - 1) * |iteratedDeriv (r - 1) f ξ| =
        |((fwdDiff h₀)^[r - 1] f) (1 / 4)| := by
      rw [hξ_eq, abs_mul, abs_of_pos hpow_pos]
    have h1 : h₀ ^ (r - 1) * |iteratedDeriv (r - 1) f ξ| ≤
        (2 : ℝ) ^ (r - 1) * intervalSupNorm 0 1 f := habs_eq ▸ hfwd_le
    have hinv : (2 : ℝ) ^ (r - 1) / h₀ ^ (r - 1) = (4 * (r : ℝ)) ^ (r - 1) := by
      dsimp only [h₀]
      rw [← div_pow]
      congr 1
      field_simp [hr_pos.ne']
      ring
    calc |iteratedDeriv (r - 1) f ξ|
        ≤ (2 : ℝ) ^ (r - 1) * intervalSupNorm 0 1 f / h₀ ^ (r - 1) := (le_div_iff₀ hpow_pos).mpr
          (by linarith)
      _ = ((2 : ℝ) ^ (r - 1) / h₀ ^ (r - 1)) * intervalSupNorm 0 1 f := by ring
      _ = (4 * (r : ℝ)) ^ (r - 1) * intervalSupNorm 0 1 f := by rw [hinv]
  have hξ_oo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ_cc.1], by linarith [hξ_cc.2]⟩
  have hhalf_oo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinc := abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev hf_orig hξ_oo hhalf_oo
  have hint_le : |∫ s in ξ..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 s ^ r| ≤ (3 : ℝ) ^ r := by
    have hbd : ∀ s ∈ Set.uIoc ξ (1 / 2 : ℝ), ‖1 / ditzianTotikWeight 0 1 s ^ r‖ ≤ (3 : ℝ) ^ r := by
      intro s hs
      have hs_cc : s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
        have hu : s ∈ Set.uIcc ξ (1 / 2 : ℝ) := Set.uIoc_subset_uIcc hs
        exact Set.uIcc_subset_Icc hξ_cc ⟨by norm_num, by norm_num⟩ hu
      have hw : (1 / 3 : ℝ) ^ r ≤ ditzianTotikWeight 0 1 s ^ r :=
        pow_le_pow_left₀ (by positivity) (ditzianTotikWeight_ge_one_third hs_cc) r
      have hw_pos : 0 < ditzianTotikWeight 0 1 s :=
        lt_of_lt_of_le (by positivity) (ditzianTotikWeight_ge_one_third hs_cc)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 s) r)),
        div_le_iff₀ (pow_pos hw_pos r)]
      calc (1 : ℝ) = (3 : ℝ) ^ r * (1 / 3 : ℝ) ^ r := by
            rw [← mul_pow]
            norm_num
        _ ≤ (3 : ℝ) ^ r * ditzianTotikWeight 0 1 s ^ r :=
            mul_le_mul_of_nonneg_left hw (by positivity)
    rw [← Real.norm_eq_abs]
    calc ‖∫ s in ξ..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 s ^ r‖
        ≤ (3 : ℝ) ^ r * |(1 / 2 : ℝ) - ξ| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ ≤ (3 : ℝ) ^ r * 1 := mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hξ_cc.2], by linarith [hξ_cc.1]⟩) (by positivity)
      _ = (3 : ℝ) ^ r := mul_one _
  have hsemi_nn : 0 ≤ ditzianTotikSeminorm 0 1 r f := ditzianTotikSeminorm_nonneg 0 1 r f
  rw [ditzianTotikSobolevNorm_def]
  calc |iteratedDeriv (r - 1) f (1 / 2)|
      ≤ |iteratedDeriv (r - 1) f ξ| +
          |iteratedDeriv (r - 1) f (1 / 2) - iteratedDeriv (r - 1) f ξ| := by
        have hsum : iteratedDeriv (r - 1) f (1 / 2) =
            iteratedDeriv (r - 1) f ξ +
              (iteratedDeriv (r - 1) f (1 / 2) - iteratedDeriv (r - 1) f ξ) := by ring
        conv_lhs => rw [hsum]
        exact abs_add_le _ _
    _ ≤ (4 * (r : ℝ)) ^ (r - 1) * intervalSupNorm 0 1 f +
          ditzianTotikSeminorm 0 1 r f * (3 : ℝ) ^ r :=
        add_le_add hξ_val (hinc.trans (mul_le_mul_of_nonneg_left hint_le hsemi_nn))
    _ ≤ ((4 * (r : ℝ)) ^ (r - 1) + (3 : ℝ) ^ r) *
          (intervalSupNorm 0 1 f + ditzianTotikSeminorm 0 1 r f) := by
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 4 * r by positivity) (r - 1),
          pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) r, intervalSupNorm_nonneg 0 1 f]

private lemma integral_inv_rpow_from_half_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x)
    (hx_half : x ≤ 1 / 2) :
    ∫ s in x..(1 / 2 : ℝ), s ^ (-(k + 2 : ℝ) / 2) ≤ (2 / (k : ℝ)) * x ^ (-(k : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let F : ℝ → ℝ := fun s ↦ -(2 / (k : ℝ)) * s ^ (-(k : ℝ) / 2)
  have hF_deriv : ∀ s ∈ Set.uIcc x (1 / 2 : ℝ), HasDerivAt F (s ^ (-(k + 2 : ℝ) / 2)) s := by
    intro s hs
    rw [Set.uIcc_of_le hx_half] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hx0 hs.1
    have hd := (Real.hasDerivAt_rpow_const (p := -(k : ℝ) / 2) (Or.inl hs_pos.ne')).const_mul
      (-(2 / (k : ℝ)))
    refine hd.congr_deriv ?_
    have hexp : -(k : ℝ) / 2 - 1 = -(k + 2 : ℝ) / 2 := by ring
    rw [hexp]
    field_simp [hk_pos.ne']
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(k + 2 : ℝ) / 2)) volume x (1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx_half fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_lt_of_le hx0 hs.1
    exact (Real.continuousAt_rpow_const s _ (Or.inl hs_pos.ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp only [F]
  have hhalf_nn : 0 ≤ (2 / (k : ℝ)) * (1 / 2 : ℝ) ^ (-(k : ℝ) / 2) := by positivity
  linarith

/-! ### Reflection Symmetry on $W_r([0, 1])$ -/

/-- Reflection invariance $\varphi_{0, 1}(1 - x) = \varphi_{0, 1}(x)$ on $\mathbb{R}$. -/
theorem ditzianTotikWeight_unit_one_sub (x : ℝ) :
    ditzianTotikWeight 0 1 (1 - x) = ditzianTotikWeight 0 1 x := by
  rw [ditzianTotikWeight_def, ditzianTotikWeight_def]
  congr 1
  ring

private lemma image_one_sub_Icc : (fun u : ℝ ↦ 1 - u) '' Set.Icc 0 1 = Set.Icc 0 1 := by
  ext x
  simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
  exact ⟨by linarith, by linarith⟩

/-- Reflection invariance of `intervalSupNorm 0 1` under $t \mapsto 1 - t$. -/
theorem intervalSupNorm_unit_one_sub (f : ℝ → ℝ) :
    intervalSupNorm 0 1 (fun t ↦ f (1 - t)) = intervalSupNorm 0 1 f := by
  rw [intervalSupNorm_def, intervalSupNorm_def]
  have hcomp : ((fun u ↦ |f (1 - u)|) '' Set.Icc 0 1) =
      ((fun x ↦ |f x|) '' ((fun u : ℝ ↦ 1 - u) '' Set.Icc 0 1)) := by
    rw [Set.image_image]
  rw [hcomp, image_one_sub_Icc]

private lemma iteratedDeriv_one_sub (k : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    iteratedDeriv k (fun t ↦ f (1 - t)) u = (-1 : ℝ) ^ k * iteratedDeriv k f (1 - u) := by
  have hfun : (fun t : ℝ ↦ f (1 - t)) = fun t : ℝ ↦ (fun y ↦ f (1 + y)) ((-1 : ℝ) * t) := by
    ext t
    congr 1
    ring
  rw [hfun]
  have hm := congrFun (TauCeti.iteratedDeriv_comp_mul_left k (-1 : ℝ) (fun y ↦ f (1 + y))) u
  simp only [smul_eq_mul] at hm
  rw [hm, iteratedDeriv_comp_const_add]
  congr 2
  ring

private lemma eLpNorm_top_unit_one_sub (H : ℝ → ℝ) :
    eLpNorm (fun u ↦ H (1 - u)) ⊤ (volume.restrict (Set.Ioo 0 1)) =
      eLpNorm H ⊤ (volume.restrict (Set.Ioo 0 1)) := by
  let Φ : ℝ ≃ₜ ℝ := (Homeomorph.mulRight₀ (-1 : ℝ) (by norm_num)).trans (Homeomorph.addLeft 1)
  have happ : ∀ u : ℝ, Φ u = 1 - u := fun u ↦ by
    change 1 + u * (-1 : ℝ) = 1 - u
    ring
  have hcomp : (fun u ↦ H (1 - u)) = H ∘ Φ := by
    ext u
    simp [happ]
  have hmap_vol : Measure.map Φ volume = volume := by
    calc Measure.map Φ volume
        = Measure.map ((1 + ·) ∘ (· * (-1 : ℝ))) volume := rfl
      _ = Measure.map (1 + ·) (Measure.map (· * (-1 : ℝ)) volume) :=
          (Measure.map_map (measurable_const_add 1) (measurable_mul_const (-1 : ℝ))).symm
      _ = Measure.map (1 + ·) (ENNReal.ofReal |(-1 : ℝ)⁻¹| • volume) := by
          rw [Real.map_volume_mul_right (by norm_num : (-1 : ℝ) ≠ 0)]
      _ = Measure.map (1 + ·) volume := by norm_num
      _ = volume := map_add_left_eq_self _ 1
  have hpre : Φ ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioo, happ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmap_rest : Measure.map Φ (volume.restrict (Set.Ioo 0 1)) =
      volume.restrict (Set.Ioo 0 1) := by
    conv_lhs => rw [← hpre]
    rw [← Φ.measurableEmbedding.restrict_map volume (Set.Ioo 0 1), hmap_vol]
  rw [hcomp, ← Φ.measurableEmbedding.eLpNorm_map_measure, hmap_rest]

/-- Reflection invariance of `ditzianTotikSeminorm 0 1 r` under $t \mapsto 1 - t$. -/
theorem ditzianTotikSeminorm_unit_one_sub (r : ℕ) (f : ℝ → ℝ) :
    ditzianTotikSeminorm 0 1 r (fun t ↦ f (1 - t)) = ditzianTotikSeminorm 0 1 r f := by
  rw [ditzianTotikSeminorm_def, ditzianTotikSeminorm_def]
  let H : ℝ → ℝ := fun x ↦ ditzianTotikWeight 0 1 x ^ r * iteratedDeriv r f x
  have hsmul : (fun u ↦ ditzianTotikWeight 0 1 u ^ r *
        iteratedDeriv r (fun t ↦ f (1 - t)) u) =
      ((-1 : ℝ) ^ r) • (fun u ↦ H (1 - u)) := by
    ext u
    dsimp only [H, Pi.smul_apply, smul_eq_mul]
    rw [iteratedDeriv_one_sub, ditzianTotikWeight_unit_one_sub u]
    ring
  rw [hsmul, eLpNorm_const_smul, eLpNorm_top_unit_one_sub H]
  simp [H]

/-- Reflection invariance of `ditzianTotikSobolevNorm 0 1 r` under $t \mapsto 1 - t$. -/
theorem ditzianTotikSobolevNorm_unit_one_sub (r : ℕ) (f : ℝ → ℝ) :
    ditzianTotikSobolevNorm 0 1 r (fun t ↦ f (1 - t)) = ditzianTotikSobolevNorm 0 1 r f := by
  rw [ditzianTotikSobolevNorm_def, ditzianTotikSobolevNorm_def,
    intervalSupNorm_unit_one_sub, ditzianTotikSeminorm_unit_one_sub]

/-- Reflection closure of $W_r([0, 1])$: if $f \in W_r([0, 1])$, then $t \mapsto f(1 - t)$
belongs to $W_r([0, 1])$. -/
theorem InDitzianTotikSobolev.unit_one_sub {r : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 r f) :
    InDitzianTotikSobolev 0 1 r (fun t ↦ f (1 - t)) := by
  rw [inDitzianTotikSobolev_def] at hf ⊢
  rcases hf with ⟨hr, hf_cont, hf_cd, g, _, hg_int, hg_ftc, hg_lp⟩
  have hcont : ContinuousOn (fun t ↦ f (1 - t)) (Set.Icc 0 1) :=
    hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcd : ContDiffOn ℝ (r - 1) (fun t ↦ f (1 - t)) (Set.Ioo 0 1) :=
    hf_cd.comp (contDiff_const.sub contDiff_id).contDiffOn fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let g₁ : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ r * g (1 - u)
  let H : ℝ → ℝ := fun x ↦ ditzianTotikWeight 0 1 x ^ r * g x
  have hwt_eq : (fun u ↦ ditzianTotikWeight 0 1 u ^ r * g₁ u) =
      ((-1 : ℝ) ^ r) • (fun u ↦ H (1 - u)) := by
    ext u
    dsimp only [g₁, H, Pi.smul_apply, smul_eq_mul]
    rw [← ditzianTotikWeight_unit_one_sub u]
    ring
  have hlp1 : eLpNorm (fun u ↦ ditzianTotikWeight 0 1 u ^ r * g₁ u) ⊤
      (volume.restrict (Set.Ioo 0 1)) ≠ ⊤ := by
    rw [hwt_eq, eLpNorm_const_smul, eLpNorm_top_unit_one_sub H]
    simpa using hg_lp
  have hmeas1 : AEStronglyMeasurable (fun u ↦ ditzianTotikWeight 0 1 u ^ r * g₁ u)
      (volume.restrict (Set.Ioo 0 1)) :=
    aestronglyMeasurable_of_eLpNorm_ne_top hlp1
  refine ⟨hr, hcont, hcd, g₁, hmeas1, ?_, ?_, hlp1⟩
  · intro c d hc0 hcd hd1
    have hint := hg_int (1 - d) (1 - c) (by linarith) (by linarith) (by linarith)
    have hcomp : IntervalIntegrable (fun u ↦ g (1 - u)) volume c d := by
      simpa [sub_sub_cancel] using hint.symm.comp_sub_left 1 eNorm_ne_top
    exact hcomp.const_mul ((-1 : ℝ) ^ r)
  · intro c d hc0 hcd hd1 x hx
    have h1x := hg_ftc (1 - d) (1 - c) (by linarith) (by linarith) (by linarith)
      (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1c := hg_ftc (1 - d) (1 - c) (by linarith) (by linarith) (by linarith)
      (1 - c) ⟨by linarith, le_rfl⟩
    have hsub_int : iteratedDeriv (r - 1) f (1 - x) - iteratedDeriv (r - 1) f (1 - c) =
        ∫ s in (1 - c)..(1 - x), g s := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_int (1 - d) (1 - c) (by linarith) (by linarith) (by linarith))
        ((hg_int (1 - d) (1 - c) (by linarith) (by linarith) (by linarith)).mono_set (by
          rw [Set.uIcc_comm (1 - c) (1 - x), Set.uIcc_of_le (by linarith [hx.1]),
            Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_left (by linarith [hx.2])))
      linarith
    rw [iteratedDeriv_one_sub, iteratedDeriv_one_sub, ← mul_sub, hsub_int]
    dsimp only [g₁]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left g 1,
      intervalIntegral.integral_symm (1 - c) (1 - x)]
    have hpow : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    rw [hpow]
    ring

/-! ### Weighted $(k + 1)$-st Derivative Bounds and Embedding $W_{s + 1} \hookrightarrow W_s$ -/

/-- Weighted $(k + 1)$-st derivative bound for $f \in W_{k + 2}([0, 1])$ ($k \ge 1$): there exists
$C_k > 0$ depending only on $k$ such that
$\varphi_{0, 1}(x)^k |f^{(k + 1)}(x)| \le C_k \|f\|_{W_{k + 2}([0, 1])}$ for all $x \in (0, 1)$. -/
theorem pow_weight_mul_abs_iteratedDeriv_succ_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (k + 2) f →
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x| ≤
          C * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  let C₀ : ℝ := (4 * ((k + 2 : ℕ) : ℝ)) ^ (k + 1) + (3 : ℝ) ^ (k + 2)
  let C : ℝ := C₀ + (2 : ℝ) ^ (k + 2) * (2 / (k : ℝ))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hC_pos : 0 < C := by
    dsimp only [C, C₀]
    positivity
  refine ⟨C, hC_pos, fun {f} hf x hx ↦ ?_⟩
  have hhalf_bound : ∀ {g : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (k + 2) g →
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ≤ 1 / 2 →
        ditzianTotikWeight 0 1 y ^ k * |iteratedDeriv (k + 1) g y| ≤
          C * ditzianTotikSobolevNorm 0 1 (k + 2) g := by
    intro g hg y hy hy_half
    have hmid := abs_iteratedDeriv_half_le_sobolevNorm hg
    have hinc := abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev hg hy
      (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1] at hmid hinc
    have hint_dom : |∫ s in y..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 s ^ (k + 2)| ≤
        (2 : ℝ) ^ (k + 2) * (2 / (k : ℝ)) * y ^ (-(k : ℝ) / 2) := by
      have hnn : 0 ≤ ∫ s in y..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 s ^ (k + 2) :=
        intervalIntegral.integral_nonneg hy_half fun s _ ↦
          div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 s) _)
      rw [abs_of_nonneg hnn]
      have hmono : ∫ s in y..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 s ^ (k + 2) ≤
          ∫ s in y..(1 / 2 : ℝ), (2 : ℝ) ^ (k + 2) * s ^ (-(k + 2 : ℝ) / 2) := by
        have hwt_c : ContinuousOn (fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ (k + 2))
            (Set.Icc y (1 / 2)) := by
          refine continuousOn_const.div ?_ fun s hs ↦
            pow_ne_zero _ (ditzianTotikWeight_pos_of_mem_Ioo
              ⟨lt_of_lt_of_le hy.1 hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩).ne'
          exact (((continuous_id.sub continuous_const).mul
            (continuous_const.sub continuous_id)).sqrt.pow (k + 2)).continuousOn
        have hrhs_c : ContinuousOn (fun s : ℝ ↦ (2 : ℝ) ^ (k + 2) * s ^ (-(k + 2 : ℝ) / 2))
            (Set.Icc y (1 / 2)) := by
          refine continuousOn_const.mul fun s hs ↦ ?_
          have hs_pos : 0 < s := lt_of_lt_of_le hy.1 hs.1
          exact (Real.continuousAt_rpow_const s _ (Or.inl hs_pos.ne')).continuousWithinAt
        refine intervalIntegral.integral_mono_on hy_half
          (hwt_c.intervalIntegrable_of_Icc hy_half)
          (hrhs_c.intervalIntegrable_of_Icc hy_half) fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_of_lt_of_le hy.1 hs.1
        have h1s : 1 / 2 ≤ 1 - s := by linarith [hs.2]
        have hwt_ge : Real.sqrt (s / 2) ≤ ditzianTotikWeight 0 1 s := by
          rw [ditzianTotikWeight_def]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hpow_ge : (Real.sqrt (s / 2)) ^ (k + 2) ≤ ditzianTotikWeight 0 1 s ^ (k + 2) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hwt_ge (k + 2)
        have hpow_pos : 0 < (Real.sqrt (s / 2)) ^ (k + 2) :=
          pow_pos (Real.sqrt_pos.mpr (by positivity)) (k + 2)
        have h1 : 1 / ditzianTotikWeight 0 1 s ^ (k + 2) ≤ 1 / (Real.sqrt (s / 2)) ^ (k + 2) :=
          one_div_le_one_div_of_le hpow_pos hpow_ge
        refine h1.trans ?_
        have hsqrt_rpow : (Real.sqrt (s / 2)) ^ (k + 2) =
            (s ^ ((k + 2 : ℝ) / 2)) / (Real.sqrt 2) ^ (k + 2) := by
          rw [Real.sqrt_div hs_pos.le, div_pow, Real.sqrt_eq_rpow s,
            ← Real.rpow_natCast (s ^ (1 / 2 : ℝ)), ← Real.rpow_mul hs_pos.le]
          congr 2
          push_cast
          ring
        rw [hsqrt_rpow, one_div_div, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, neg_div]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs_pos.le _)
        exact pow_le_pow_left₀ (Real.sqrt_nonneg 2)
          (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩) (k + 2)
      calc ∫ s in y..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 s ^ (k + 2)
          ≤ ∫ s in y..(1 / 2 : ℝ), (2 : ℝ) ^ (k + 2) * s ^ (-(k + 2 : ℝ) / 2) := hmono
        _ = (2 : ℝ) ^ (k + 2) * ∫ s in y..(1 / 2 : ℝ), s ^ (-(k + 2 : ℝ) / 2) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (2 : ℝ) ^ (k + 2) * ((2 / (k : ℝ)) * y ^ (-(k : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (integral_inv_rpow_from_half_le hk hy.1 hy_half)
              (by positivity)
        _ = (2 : ℝ) ^ (k + 2) * (2 / (k : ℝ)) * y ^ (-(k : ℝ) / 2) := by ring
    have hwt_le_y : ditzianTotikWeight 0 1 y ^ k ≤ y ^ ((k : ℝ) / 2) := by
      have hw : ditzianTotikWeight 0 1 y ≤ Real.sqrt y := by
        rw [ditzianTotikWeight_def]
        exact Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
      calc ditzianTotikWeight 0 1 y ^ k ≤ (Real.sqrt y) ^ k :=
            pow_le_pow_left₀ (ditzianTotikWeight_nonneg 0 1 y) hw k
        _ = y ^ ((k : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.1.le]
            congr 1
            ring
    have hwt_le_one : ditzianTotikWeight 0 1 y ^ k ≤ 1 := by
      have hw := ditzianTotikWeight_le_half_length (Set.Ioo_subset_Icc_self hy)
      exact pow_le_one₀ (ditzianTotikWeight_nonneg 0 1 y) (by linarith)
    have hcancel : y ^ ((k : ℝ) / 2) * y ^ (-(k : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hy.1, show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hsemi_le : ditzianTotikSeminorm 0 1 (k + 2) g ≤
        ditzianTotikSobolevNorm 0 1 (k + 2) g := by
      rw [ditzianTotikSobolevNorm_def]
      linarith [intervalSupNorm_nonneg 0 1 g]
    have hsemi_nn : 0 ≤ ditzianTotikSeminorm 0 1 (k + 2) g :=
      ditzianTotikSeminorm_nonneg 0 1 (k + 2) g
    have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) g :=
      ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) g
    have hy_rpow_nn : 0 ≤ (2 : ℝ) ^ (k + 2) * (2 / (k : ℝ)) * y ^ (-(k : ℝ) / 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)
    have hpt : |iteratedDeriv (k + 1) g y| ≤
        |iteratedDeriv (k + 1) g (1 / 2)| +
          ditzianTotikSeminorm 0 1 (k + 2) g *
            ((2 : ℝ) ^ (k + 2) * (2 / (k : ℝ)) * y ^ (-(k : ℝ) / 2)) := by
      have htri : |iteratedDeriv (k + 1) g y| ≤
          |iteratedDeriv (k + 1) g (1 / 2)| +
            |iteratedDeriv (k + 1) g (1 / 2) - iteratedDeriv (k + 1) g y| := by
        have hsum : iteratedDeriv (k + 1) g y =
            iteratedDeriv (k + 1) g (1 / 2) -
              (iteratedDeriv (k + 1) g (1 / 2) - iteratedDeriv (k + 1) g y) := by ring
        conv_lhs => rw [hsum]
        exact abs_sub _ _
      exact htri.trans (add_le_add le_rfl
        (hinc.trans (mul_le_mul_of_nonneg_left hint_dom hsemi_nn)))
    calc ditzianTotikWeight 0 1 y ^ k * |iteratedDeriv (k + 1) g y|
        ≤ ditzianTotikWeight 0 1 y ^ k * |iteratedDeriv (k + 1) g (1 / 2)| +
            ditzianTotikWeight 0 1 y ^ k *
              (ditzianTotikSeminorm 0 1 (k + 2) g *
                ((2 : ℝ) ^ (k + 2) * (2 / (k : ℝ)) * y ^ (-(k : ℝ) / 2))) := by
          linarith [mul_le_mul_of_nonneg_left hpt
            (pow_nonneg (ditzianTotikWeight_nonneg 0 1 y) k)]
      _ ≤ 1 * (C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) g) +
            y ^ ((k : ℝ) / 2) *
              (ditzianTotikSobolevNorm 0 1 (k + 2) g *
                ((2 : ℝ) ^ (k + 2) * (2 / (k : ℝ)) * y ^ (-(k : ℝ) / 2))) := by
          refine add_le_add (mul_le_mul hwt_le_one hmid (abs_nonneg _) zero_le_one) ?_
          exact mul_le_mul hwt_le_y
            (mul_le_mul_of_nonneg_right hsemi_le hy_rpow_nn)
            (mul_nonneg hsemi_nn hy_rpow_nn) (Real.rpow_nonneg hy.1.le _)
      _ = C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) g +
            ((2 : ℝ) ^ (k + 2) * (2 / (k : ℝ))) * ditzianTotikSobolevNorm 0 1 (k + 2) g *
              (y ^ ((k : ℝ) / 2) * y ^ (-(k : ℝ) / 2)) := by ring
      _ = C * ditzianTotikSobolevNorm 0 1 (k + 2) g := by
          rw [hcancel]
          dsimp only [C]
          ring
  rcases le_or_gt x (1 / 2) with hx_half | hx_gt
  · exact hhalf_bound hf x hx hx_half
  · have h1x_oo : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1x_half : 1 - x ≤ 1 / 2 := by linarith
    have hsym := hhalf_bound hf.unit_one_sub (1 - x) h1x_oo h1x_half
    rw [ditzianTotikWeight_unit_one_sub x, ditzianTotikSobolevNorm_unit_one_sub,
      iteratedDeriv_one_sub, sub_sub_cancel, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul] at hsym
    exact hsym

/-- Criterion for membership and seminorm control in $W_s([0, 1])$ ($s \ge 1$) from continuity on
$[0, 1]$, $C^s$ regularity on $(0, 1)$, and a pointwise bound on $\varphi_{0, 1}(x)^s |f^{(s)}(x)|$.
-/
theorem inDitzianTotikSobolev_of_pointwise_bound {s : ℕ} {f : ℝ → ℝ} {B : ℝ} (hs : 1 ≤ s)
    (hB : 0 ≤ B) (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf_cd : ContDiffOn ℝ s f (Set.Ioo 0 1))
    (hpt : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ditzianTotikWeight 0 1 x ^ s * |iteratedDeriv s f x| ≤ B) :
    InDitzianTotikSobolev 0 1 s f ∧ ditzianTotikSeminorm 0 1 s f ≤ B := by
  have hf_s_cont : ContinuousOn (iteratedDeriv s f) (Set.Ioo 0 1) := by
    have hw := hf_cd.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
    exact hw.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ditzianTotikWeight 0 1 x ^ s * iteratedDeriv s f x)
      (volume.restrict (Set.Ioo 0 1)) :=
    ((((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).sqrt.pow s).continuousOn.mul
      hf_s_cont).aestronglyMeasurable measurableSet_Ioo
  have hae_bd : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 1)),
      ‖ditzianTotikWeight 0 1 x ^ s * iteratedDeriv s f x‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (ditzianTotikWeight_nonneg 0 1 x) s)]
    exact hpt x hx
  have hlp_le : eLpNorm (fun x ↦ ditzianTotikWeight 0 1 x ^ s * iteratedDeriv s f x) ⊤
      (volume.restrict (Set.Ioo 0 1)) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae_bd
  refine ⟨?_, ?_⟩
  · rw [inDitzianTotikSobolev_def]
    refine ⟨hs, hf_cont, hf_cd.of_le (Nat.cast_le.mpr (Nat.sub_le s 1)), iteratedDeriv s f,
      hmeas, ?_, ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlp_le⟩
    · intro c d hc0 hcd hd1
      exact (hf_s_cont.mono (Set.Icc_subset_Ioo hc0 hd1)).intervalIntegrable_of_Icc hcd
    · intro c d hc0 hcd hd1 x hx
      have hsub : Set.Icc c x ⊆ Set.Ioo 0 1 := Set.Icc_subset_Ioo hc0 (lt_of_le_of_lt hx.2 hd1)
      have hdiff_w : DifferentiableOn ℝ (iteratedDerivWithin (s - 1) f (Set.Ioo 0 1))
          (Set.Ioo 0 1) :=
        hf_cd.differentiableOn_iteratedDerivWithin
          (Nat.cast_lt.mpr (Nat.sub_lt hs zero_lt_one)) isOpen_Ioo.uniqueDiffOn
      have hhas : ∀ t ∈ Set.uIcc c x,
          HasDerivAt (iteratedDeriv (s - 1) f) (iteratedDeriv s f t) t := by
        intro t ht
        rw [Set.uIcc_of_le hx.1] at ht
        have ht_oo : t ∈ Set.Ioo 0 1 := hsub ht
        have hdw := (hdiff_w t ht_oo).differentiableAt (isOpen_Ioo.mem_nhds ht_oo)
        have hev : iteratedDeriv (s - 1) f =ᶠ[𝓝 t]
            iteratedDerivWithin (s - 1) f (Set.Ioo 0 1) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with y hy
          exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
        have hd := (hdw.congr_of_eventuallyEq hev).hasDerivAt
        have hsucc_eq : deriv (iteratedDeriv (s - 1) f) t = iteratedDeriv s f t := by
          rw [← iteratedDeriv_succ, Nat.sub_add_cancel hs]
        rwa [hsucc_eq] at hd
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
        ((hf_s_cont.mono hsub).intervalIntegrable_of_Icc hx.1)).symm
  · rw [ditzianTotikSeminorm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlp_le).trans_eq (ENNReal.toReal_ofReal hB)

/-- Continuous embedding $W_{s + 1}([0, 1]) \hookrightarrow W_s([0, 1])$ for $s \ge 1$: there
exists $C_s > 0$ such that every $f \in W_{s + 1}([0, 1])$ belongs to $W_s([0, 1])$ with
$\|f\|_{W_s([0, 1])} \le C_s \|f\|_{W_{s + 1}([0, 1])}$. -/
theorem inDitzianTotikSobolev_mono_pred (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (s + 1) f →
      InDitzianTotikSobolev 0 1 s f ∧
        ditzianTotikSobolevNorm 0 1 s f ≤ C * ditzianTotikSobolevNorm 0 1 (s + 1) f := by
  by_cases hs1 : s = 1
  · subst hs1
    let C₀ : ℝ := (4 * ((2 : ℕ) : ℝ)) ^ 1 + (3 : ℝ) ^ 2
    let K : ℝ := C₀ + 8
    have hK_pos : 0 < K := by
      dsimp only [K, C₀]
      positivity
    refine ⟨1 + K, by positivity, fun {f} hf ↦ ?_⟩
    have hpt_half : ∀ {g : ℝ → ℝ}, InDitzianTotikSobolev 0 1 2 g →
        ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ≤ 1 / 2 →
          ditzianTotikWeight 0 1 y ^ 1 * |iteratedDeriv 1 g y| ≤
            K * ditzianTotikSobolevNorm 0 1 2 g := by
      intro g hg y hy hy_half
      have hy_pos : 0 < y := hy.1
      have hmid := abs_iteratedDeriv_half_le_sobolevNorm hg
      have hinc := abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev hg hy
        (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
      have h21 : (2 : ℕ) - 1 = 1 := rfl
      rw [h21] at hmid hinc
      have hint_log : |∫ t in y..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 t ^ 2| ≤
          2 * Real.log (1 / (2 * y)) := by
        have hnn : 0 ≤ ∫ t in y..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 t ^ 2 :=
          intervalIntegral.integral_nonneg hy_half fun t _ ↦
            div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 t) 2)
        rw [abs_of_nonneg hnn]
        have hwt_c : ContinuousOn (fun t ↦ 1 / ditzianTotikWeight 0 1 t ^ 2)
            (Set.Icc y (1 / 2)) := by
          refine continuousOn_const.div ?_ fun t ht ↦
            pow_ne_zero 2 (ditzianTotikWeight_pos_of_mem_Ioo
              ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).ne'
          exact (((continuous_id.sub continuous_const).mul
            (continuous_const.sub continuous_id)).sqrt.pow 2).continuousOn
        have hrhs_c : ContinuousOn (fun t : ℝ ↦ 2 * t⁻¹) (Set.Icc y (1 / 2)) :=
          continuousOn_const.mul (continuousOn_id.inv₀ fun t ht ↦
            (lt_of_lt_of_le hy.1 ht.1).ne')
        have hmono : ∫ t in y..(1 / 2 : ℝ), 1 / ditzianTotikWeight 0 1 t ^ 2 ≤
            ∫ t in y..(1 / 2 : ℝ), 2 * t⁻¹ := by
          refine intervalIntegral.integral_mono_on hy_half
            (hwt_c.intervalIntegrable_of_Icc hy_half)
            (hrhs_c.intervalIntegrable_of_Icc hy_half) fun t ht ↦ ?_
          have ht_pos : 0 < t := lt_of_lt_of_le hy.1 ht.1
          have hsq : ditzianTotikWeight 0 1 t ^ 2 = t * (1 - t) := by
            rw [ditzianTotikWeight_sq_of_mem_Icc ⟨ht_pos.le, by linarith [ht.2]⟩, sub_zero]
          rw [hsq, div_le_iff₀ (mul_pos ht_pos (by linarith [ht.2]))]
          have h1 : 2 * t⁻¹ * (t * (1 - t)) = 2 * (1 - t) := by
            field_simp [ht_pos.ne']
          linarith [ht.2]
        have hftc_log : ∫ t in y..(1 / 2 : ℝ), 2 * t⁻¹ = 2 * Real.log (1 / (2 * y)) := by
          rw [intervalIntegral.integral_const_mul]
          have hlog_deriv : ∀ t ∈ Set.uIcc y (1 / 2 : ℝ), HasDerivAt Real.log t⁻¹ t := by
            intro t ht
            rw [Set.uIcc_of_le hy_half] at ht
            exact Real.hasDerivAt_log (lt_of_lt_of_le hy.1 ht.1).ne'
          have hinv_c : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc y (1 / 2)) :=
            continuousOn_id.inv₀ fun t ht ↦ (lt_of_lt_of_le hy.1 ht.1).ne'
          have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume y (1 / 2) :=
            hinv_c.intervalIntegrable_of_Icc hy_half
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hinv_int,
            ← Real.log_div (by norm_num) hy.1.ne']
          congr 2
          field_simp [hy.1.ne']
        exact hmono.trans_eq hftc_log
      have hy_log_le : ditzianTotikWeight 0 1 y * (2 * Real.log (1 / (2 * y))) ≤ 8 := by
        have hw_le : ditzianTotikWeight 0 1 y ≤ Real.sqrt y := by
          rw [ditzianTotikWeight_def]
          exact Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
        have hu_pos : 0 < 1 / Real.sqrt (2 * y) := by positivity
        have hlog_nn : 0 ≤ Real.log (1 / (2 * y)) :=
          Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
        have hlog_half : Real.log (1 / (2 * y)) ≤ 2 * (1 / Real.sqrt (2 * y)) := by
          have hsq : 1 / (2 * y) = (1 / Real.sqrt (2 * y)) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          rw [hsq, Real.log_pow]
          have hl := Real.log_le_sub_one_of_pos hu_pos
          push_cast
          linarith
        calc ditzianTotikWeight 0 1 y * (2 * Real.log (1 / (2 * y)))
            ≤ Real.sqrt y * (2 * (2 * (1 / Real.sqrt (2 * y)))) :=
              mul_le_mul hw_le (by linarith) (mul_nonneg zero_le_two hlog_nn)
                (Real.sqrt_nonneg y)
          _ = 4 * (Real.sqrt y / (Real.sqrt 2 * Real.sqrt y)) := by
              rw [Real.sqrt_mul zero_le_two y]
              ring
          _ = 4 / Real.sqrt 2 := by
              field_simp [(Real.sqrt_pos.mpr hy.1).ne']
          _ ≤ 8 := by
              have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
              linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) zero_lt_one hs2]
      have hwt_le_one : ditzianTotikWeight 0 1 y ≤ 1 := by
        linarith [ditzianTotikWeight_le_half_length (Set.Ioo_subset_Icc_self hy)]
      have hsemi_le : ditzianTotikSeminorm 0 1 2 g ≤ ditzianTotikSobolevNorm 0 1 2 g := by
        rw [ditzianTotikSobolevNorm_def]
        linarith [intervalSupNorm_nonneg 0 1 g]
      have hsemi_nn : 0 ≤ ditzianTotikSeminorm 0 1 2 g := ditzianTotikSeminorm_nonneg 0 1 2 g
      rw [pow_one]
      have htri : |iteratedDeriv 1 g y| ≤
          |iteratedDeriv 1 g (1 / 2)| +
            ditzianTotikSeminorm 0 1 2 g * (2 * Real.log (1 / (2 * y))) := by
        have h1 : |iteratedDeriv 1 g y| ≤
            |iteratedDeriv 1 g (1 / 2)| + |iteratedDeriv 1 g (1 / 2) - iteratedDeriv 1 g y| := by
          have hsum : iteratedDeriv 1 g y =
              iteratedDeriv 1 g (1 / 2) -
                (iteratedDeriv 1 g (1 / 2) - iteratedDeriv 1 g y) := by ring
          conv_lhs => rw [hsum]
          exact abs_sub _ _
        exact h1.trans (add_le_add le_rfl
          (hinc.trans (mul_le_mul_of_nonneg_left hint_log hsemi_nn)))
      calc ditzianTotikWeight 0 1 y * |iteratedDeriv 1 g y|
          ≤ ditzianTotikWeight 0 1 y * |iteratedDeriv 1 g (1 / 2)| +
              ditzianTotikSeminorm 0 1 2 g *
                (ditzianTotikWeight 0 1 y * (2 * Real.log (1 / (2 * y)))) := by
            nlinarith [ditzianTotikWeight_nonneg 0 1 y]
        _ ≤ 1 * (C₀ * ditzianTotikSobolevNorm 0 1 2 g) +
              ditzianTotikSobolevNorm 0 1 2 g * 8 :=
            add_le_add (mul_le_mul hwt_le_one hmid (abs_nonneg _) zero_le_one)
              (mul_le_mul hsemi_le hy_log_le
                (mul_nonneg (ditzianTotikWeight_nonneg 0 1 y)
                  (mul_nonneg zero_le_two
                    (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith)))))
                (ditzianTotikSobolevNorm_nonneg 0 1 2 g))
        _ = K * ditzianTotikSobolevNorm 0 1 2 g := by
            dsimp only [K]
            ring
    have hpt_all : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ditzianTotikWeight 0 1 x ^ 1 * |iteratedDeriv 1 f x| ≤
          K * ditzianTotikSobolevNorm 0 1 2 f := by
      intro x hx
      rcases le_or_gt x (1 / 2) with hx_half | hx_gt
      · exact hpt_half hf x hx hx_half
      · have hsym := hpt_half hf.unit_one_sub (1 - x)
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
        rw [ditzianTotikWeight_unit_one_sub x, ditzianTotikSobolevNorm_unit_one_sub,
          iteratedDeriv_one_sub, sub_sub_cancel, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul] at hsym
        exact hsym
    rw [inDitzianTotikSobolev_def] at hf
    rcases hf with ⟨_, hf_cont, hf_cd1, _⟩
    have hf_cd1' : ContDiffOn ℝ 1 f (Set.Ioo 0 1) := hf_cd1
    obtain ⟨hf1, hsemi1⟩ := inDitzianTotikSobolev_of_pointwise_bound le_rfl
      (mul_nonneg hK_pos.le (ditzianTotikSobolevNorm_nonneg 0 1 2 f)) hf_cont hf_cd1' hpt_all
    refine ⟨hf1, ?_⟩
    change ditzianTotikSobolevNorm 0 1 1 f ≤ (1 + K) * ditzianTotikSobolevNorm 0 1 2 f
    rw [ditzianTotikSobolevNorm_def] at hsemi1
    rw [ditzianTotikSobolevNorm_def, ditzianTotikSobolevNorm_def]
    nlinarith [ditzianTotikSeminorm_nonneg 0 1 2 f, hK_pos]
  · have hk : 1 ≤ s - 1 := by omega
    obtain ⟨K, hK_pos, hsucc⟩ := pow_weight_mul_abs_iteratedDeriv_succ_le (s - 1) hk
    refine ⟨1 + K, by positivity, fun {f} hf ↦ ?_⟩
    have hidx1 : (s - 1) + 2 = s + 1 := by omega
    have hidx2 : (s - 1) + 1 = s := by omega
    have hf' : InDitzianTotikSobolev 0 1 ((s - 1) + 2) f := hidx1.symm ▸ hf
    have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ditzianTotikWeight 0 1 x ^ s * |iteratedDeriv s f x| ≤
          K * ditzianTotikSobolevNorm 0 1 (s + 1) f := by
      intro x hx
      have hb := hsucc hf' x hx
      rw [hidx1, hidx2] at hb
      have hwt_le : ditzianTotikWeight 0 1 x ^ s ≤ ditzianTotikWeight 0 1 x ^ (s - 1) := by
        have hw1 : ditzianTotikWeight 0 1 x ≤ 1 := by
          linarith [ditzianTotikWeight_le_half_length (Set.Ioo_subset_Icc_self hx)]
        conv_lhs => rw [← hidx2, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg (ditzianTotikWeight_nonneg 0 1 x) _) hw1
      exact (mul_le_mul_of_nonneg_right hwt_le (abs_nonneg _)).trans hb
    rw [inDitzianTotikSobolev_def] at hf
    rcases hf with ⟨_, hf_cont, hf_cds, _⟩
    have hf_cds' : ContDiffOn ℝ s f (Set.Ioo 0 1) := hf_cds
    obtain ⟨hfs, hsemis⟩ := inDitzianTotikSobolev_of_pointwise_bound hs
      (mul_nonneg hK_pos.le (ditzianTotikSobolevNorm_nonneg 0 1 (s + 1) f)) hf_cont hf_cds' hpt
    refine ⟨hfs, ?_⟩
    rw [ditzianTotikSobolevNorm_def] at hsemis
    rw [ditzianTotikSobolevNorm_def, ditzianTotikSobolevNorm_def]
    nlinarith [ditzianTotikSeminorm_nonneg 0 1 (s + 1) f, hK_pos]

/-- General Sobolev scale embedding $W_r([0, 1]) \hookrightarrow W_s([0, 1])$ for
$1 \le s \le r$. -/
theorem inDitzianTotikSobolev_mono {s r : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 r f →
      InDitzianTotikSobolev 0 1 s f ∧
        ditzianTotikSobolevNorm 0 1 s f ≤ C * ditzianTotikSobolevNorm 0 1 r f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsr
  clear hsr
  induction d with
  | zero =>
      refine ⟨1, zero_lt_one, fun {f} hf ↦ ⟨hf, ?_⟩⟩
      simp
  | succ d ih =>
      obtain ⟨C₁, hC₁_pos, h1⟩ := ih
      obtain ⟨C₂, hC₂_pos, h2⟩ := inDitzianTotikSobolev_mono_pred (s + d) (by omega)
      refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun {f} hf ↦ ?_⟩
      have hstep2 := h2 (show InDitzianTotikSobolev 0 1 ((s + d) + 1) f by rwa [Nat.add_assoc])
      have hstep1 := h1 hstep2.1
      refine ⟨hstep1.1, ?_⟩
      calc ditzianTotikSobolevNorm 0 1 s f
          ≤ C₁ * ditzianTotikSobolevNorm 0 1 (s + d) f := hstep1.2
        _ ≤ C₁ * (C₂ * ditzianTotikSobolevNorm 0 1 ((s + d) + 1) f) :=
            mul_le_mul_of_nonneg_left hstep2.2 hC₁_pos.le
        _ = (C₁ * C₂) * ditzianTotikSobolevNorm 0 1 (s + (d + 1)) f := by
            rw [Nat.add_assoc, mul_assoc]

/-- Pointwise everywhere seminorm bound $\varphi_{0, 1}(x)^s |f^{(s)}(x)| \le |f|_{W_s([0, 1])}$ on
$(0, 1)$ whenever $f \in W_s([0, 1])$ and $f \in C^s((0, 1))$. -/
theorem pow_weight_mul_abs_iteratedDeriv_le_seminorm {s : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 s f) (hcd : ContDiffOn ℝ s f (Set.Ioo 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ditzianTotikWeight 0 1 x ^ s * |iteratedDeriv s f x| ≤ ditzianTotikSeminorm 0 1 s f := by
  obtain ⟨g, hg_int, hg_ftc, hg_bd⟩ := exists_weakDeriv_ae_bound hf
  rw [inDitzianTotikSobolev_def] at hf
  rcases hf with ⟨hs, _⟩
  have hae_eq := iteratedDeriv_ae_eq_of_inDitzianTotikSobolev hs hg_int hg_ftc
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae_eq
  let H : ℝ → ℝ := fun t ↦ ditzianTotikWeight 0 1 t ^ s * |iteratedDeriv s f t|
  have hfs_cont : ContinuousOn (iteratedDeriv s f) (Set.Ioo 0 1) := by
    have hw := hcd.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
    exact hw.congr fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo ht).symm
  have hH_contAt : ContinuousAt H x := by
    have hwt : ContinuousAt (fun t ↦ ditzianTotikWeight 0 1 t ^ s) x :=
      (((continuous_id.sub continuous_const).mul
        (continuous_const.sub continuous_id)).sqrt.pow s).continuousAt
    have hder : ContinuousAt (fun t ↦ |iteratedDeriv s f t|) x :=
      continuous_abs.continuousAt.comp
        ((hfs_cont.continuousWithinAt hx).continuousAt (isOpen_Ioo.mem_nhds hx))
    exact hwt.mul hder
  have hae_H : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → H t ≤ ditzianTotikSeminorm 0 1 s f := by
    filter_upwards [hae_eq, hg_bd] with t ht_eq ht_bd ht_oo
    dsimp only [H]
    rw [ht_eq ht_oo]
    have hwt_pos : 0 < ditzianTotikWeight 0 1 t ^ s :=
      pow_pos (ditzianTotikWeight_pos_of_mem_Ioo ht_oo) s
    have hmul := (le_div_iff₀ hwt_pos).mp (ht_bd ht_oo)
    linarith
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ t in 𝓝 x, t ∈ Set.Ioo (0 : ℝ) 1 ∧ ditzianTotikSeminorm 0 1 s f < H t :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hx) (hH_contAt.eventually (lt_mem_nhds hlt))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hball⟩ := hev
  have hsub_null : Set.Ioo (x - ε) (x + ε) ⊆
      {t | ¬ (t ∈ Set.Ioo (0 : ℝ) 1 → H t ≤ ditzianTotikSeminorm 0 1 s f)} := by
    intro t ht hok
    have hd : dist t x < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases hball hd with ⟨ht_oo, ht_gt⟩
    linarith [hok ht_oo]
  have hnull : volume {t | ¬ (t ∈ Set.Ioo (0 : ℝ) 1 → H t ≤ ditzianTotikSeminorm 0 1 s f)} = 0 :=
    ae_iff.mp hae_H
  have hvol_zero : volume (Set.Ioo (x - ε) (x + ε)) = 0 := measure_mono_null hsub_null hnull
  rw [Real.volume_Ioo] at hvol_zero
  have hpos : 0 < (x + ε) - (x - ε) := by linarith
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hvol_zero

/-! ### Ditzian--Totik Lemma 9.1.4 and Concavity Remainder Bounds -/

/-- Ditzian--Totik rational monotonicity (Lemma 9.1.4): for $x \in (0, 1)$, $y \in [0, 1]$, and
$s \in (0, 1)$ between $x$ and $y$,
$\frac{|y - s|}{s(1 - s)} \le \frac{|y - x|}{x(1 - x)}$. -/
theorem div_abs_sub_mul_one_sub_le {x y s : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hs_oo : s ∈ Set.Ioo (0 : ℝ) 1) (hs_u : s ∈ Set.uIcc x y) :
    |y - s| / (s * (1 - s)) ≤ |y - x| / (x * (1 - x)) := by
  have hs_den : 0 < s * (1 - s) := mul_pos hs_oo.1 (sub_pos.mpr hs_oo.2)
  have hx_den : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  rw [div_le_div_iff₀ hs_den hx_den]
  rcases le_total x y with hxy | hyx
  · rw [Set.uIcc_of_le hxy] at hs_u
    rw [abs_of_nonneg (sub_nonneg.mpr hs_u.2), abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hident : (y - x) * (s * (1 - s)) - (y - s) * (x * (1 - x)) =
        (s - x) * ((y - x) * (1 - s) + x * (1 - y)) := by ring
    have hnn : 0 ≤ (s - x) * ((y - x) * (1 - s) + x * (1 - y)) :=
      mul_nonneg (sub_nonneg.mpr hs_u.1)
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hs_oo.2.le))
          (mul_nonneg hx.1.le (sub_nonneg.mpr hy.2)))
    linarith
  · rw [Set.uIcc_of_ge hyx] at hs_u
    rw [abs_sub_comm y s, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hs_u.1),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hident : (x - y) * (s * (1 - s)) - (s - y) * (x * (1 - x)) =
        (x - s) * ((x - y) * s + (1 - x) * y) := by ring
    have hnn : 0 ≤ (x - s) * ((x - y) * s + (1 - x) * y) :=
      mul_nonneg (sub_nonneg.mpr hs_u.2)
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hyx) hs_oo.1.le)
          (mul_nonneg (sub_nonneg.mpr hx.2.le) hy.1))
    linarith

/-- Concavity lower bound $\min(x(1 - x), y(1 - y)) \le s(1 - s)$ whenever $s$ lies between $x$
and $y$. -/
theorem min_mul_one_sub_le {x y s : ℝ} (hs : s ∈ Set.uIcc x y) :
    min (x * (1 - x)) (y * (1 - y)) ≤ s * (1 - s) := by
  have haux : ∀ a b t : ℝ, a ≤ t → t ≤ b → min (a * (1 - a)) (b * (1 - b)) ≤ t * (1 - t) := by
    intro a b t hat htb
    have h1 : t * (1 - t) - a * (1 - a) = (t - a) * (1 - t - a) := by ring
    have h2 : t * (1 - t) - b * (1 - b) = (b - t) * (t + b - 1) := by ring
    by_cases hsign : 0 ≤ 1 - t - a
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · have hsign2 : 0 ≤ t + b - 1 := by linarith
      exact le_trans (min_le_right _ _) (by nlinarith)
  rcases le_total x y with hxy | hyx
  · rw [Set.uIcc_of_le hxy] at hs
    exact haux x y s hs.1 hs.2
  · rw [Set.uIcc_of_ge hyx] at hs
    rw [min_comm]
    exact haux y x s hs.1 hs.2

/-- Quadratic weighted Taylor remainder bound ($k = 0$): for $x, y \in (0, 1)$,
$\mathcal{T}_1(\varphi_{0, 1}^{-2}, x, y) \le \frac{(y - x)^2}{x(1 - x)}$. -/
theorem taylorIntegralRem_inv_weight_sq_le {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    taylorIntegralRem (fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ 2) x y ≤
      (y - x) ^ 2 / (x * (1 - x)) := by
  rw [taylorIntegralRem_def]
  have hbd : ∀ s ∈ Set.uIoc x y,
      ‖(y - s) * (1 / ditzianTotikWeight 0 1 s ^ 2)‖ ≤ |y - x| / (x * (1 - x)) := by
    intro s hs
    have hs_u : s ∈ Set.uIcc x y := Set.uIoc_subset_uIcc hs
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 :=
      Set.Icc_subset_Ioo (lt_min hx.1 hy.1) (max_lt hx.2 hy.2) hs_u
    rw [Real.norm_eq_abs, abs_mul,
      ditzianTotikWeight_sq_of_mem_Icc (Set.Ioo_subset_Icc_self hs_oo), sub_zero,
      abs_of_pos (one_div_pos.mpr (mul_pos hs_oo.1 (sub_pos.mpr hs_oo.2))), mul_one_div]
    exact div_abs_sub_mul_one_sub_le hx (Set.Ioo_subset_Icc_self hy) hs_oo hs_u
  calc ∫ s in x..y, (y - s) * (1 / ditzianTotikWeight 0 1 s ^ 2)
      ≤ ‖∫ s in x..y, (y - s) * (1 / ditzianTotikWeight 0 1 s ^ 2)‖ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self _
    _ ≤ (|y - x| / (x * (1 - x))) * |y - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = (y - x) ^ 2 / (x * (1 - x)) := by
        rw [div_mul_eq_mul_div, ← sq, sq_abs]

/-- Higher-order weighted Taylor remainder bound ($k \ge 0$): for $x, y \in (0, 1)$,
$\mathcal{T}_1(\varphi_{0, 1}^{-(k + 2)}, x, y) \le
\frac{(y - x)^2}{x(1 - x)}\bigl(\varphi_{0, 1}(x)^{-k} + \varphi_{0, 1}(y)^{-k}\bigr)$. -/
theorem taylorIntegralRem_inv_weight_pow_succ_le (k : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    taylorIntegralRem (fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ (k + 2)) x y ≤
      (y - x) ^ 2 / (x * (1 - x)) *
        (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 y ^ k) := by
  rw [taylorIntegralRem_def]
  have hbd : ∀ s ∈ Set.uIoc x y,
      ‖(y - s) * (1 / ditzianTotikWeight 0 1 s ^ (k + 2))‖ ≤
        (|y - x| / (x * (1 - x))) *
          (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 y ^ k) := by
    intro s hs
    have hs_u : s ∈ Set.uIcc x y := Set.uIoc_subset_uIcc hs
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 :=
      Set.Icc_subset_Ioo (lt_min hx.1 hy.1) (max_lt hx.2 hy.2) hs_u
    have hconc := min_mul_one_sub_le hs_u
    have hwt_min : min (ditzianTotikWeight 0 1 x) (ditzianTotikWeight 0 1 y) ≤
        ditzianTotikWeight 0 1 s := by
      rcases min_cases (x * (1 - x)) (y * (1 - y)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · refine le_trans (min_le_left _ _) ?_
        rw [ditzianTotikWeight_def, ditzianTotikWeight_def, sub_zero, sub_zero]
        exact Real.sqrt_le_sqrt (hmin ▸ hconc)
      · refine le_trans (min_le_right _ _) ?_
        rw [ditzianTotikWeight_def, ditzianTotikWeight_def, sub_zero, sub_zero]
        exact Real.sqrt_le_sqrt (hmin ▸ hconc)
    have hinv_k : 1 / ditzianTotikWeight 0 1 s ^ k ≤
        1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 y ^ k := by
      rcases le_total (ditzianTotikWeight 0 1 x) (ditzianTotikWeight 0 1 y) with hle | hle
      · rw [min_eq_left hle] at hwt_min
        exact (one_div_le_one_div_of_le (pow_pos (ditzianTotikWeight_pos_of_mem_Ioo hx) k)
          (pow_le_pow_left₀ (ditzianTotikWeight_nonneg 0 1 x) hwt_min k)).trans
          (le_add_of_nonneg_right
            (div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 y) k)))
      · rw [min_eq_right hle] at hwt_min
        exact (one_div_le_one_div_of_le (pow_pos (ditzianTotikWeight_pos_of_mem_Ioo hy) k)
          (pow_le_pow_left₀ (ditzianTotikWeight_nonneg 0 1 y) hwt_min k)).trans
          (le_add_of_nonneg_left
            (div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 x) k)))
    have hrat := div_abs_sub_mul_one_sub_le hx (Set.Ioo_subset_Icc_self hy) hs_oo hs_u
    have hsplit : ‖(y - s) * (1 / ditzianTotikWeight 0 1 s ^ (k + 2))‖ =
        (|y - s| / (s * (1 - s))) * (1 / ditzianTotikWeight 0 1 s ^ k) := by
      have hs_ne : s * (1 - s) ≠ 0 := (mul_pos hs_oo.1 (sub_pos.mpr hs_oo.2)).ne'
      have hwt_ne : ditzianTotikWeight 0 1 s ^ k ≠ 0 :=
        pow_ne_zero k (ditzianTotikWeight_pos_of_mem_Ioo hs_oo).ne'
      rw [Real.norm_eq_abs, abs_mul, pow_add,
        ditzianTotikWeight_sq_of_mem_Icc (Set.Ioo_subset_Icc_self hs_oo), sub_zero,
        abs_of_pos (one_div_pos.mpr (mul_pos (pow_pos (ditzianTotikWeight_pos_of_mem_Ioo hs_oo) k)
          (mul_pos hs_oo.1 (sub_pos.mpr hs_oo.2))))]
      field_simp [hs_ne, hwt_ne]
    rw [hsplit]
    exact mul_le_mul hrat hinv_k
      (div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 s) k))
      (div_nonneg (abs_nonneg _) (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)))
  calc ∫ s in x..y, (y - s) * (1 / ditzianTotikWeight 0 1 s ^ (k + 2))
      ≤ ‖∫ s in x..y, (y - s) * (1 / ditzianTotikWeight 0 1 s ^ (k + 2))‖ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self _
    _ ≤ ((|y - x| / (x * (1 - x))) *
          (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 y ^ k)) * |y - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = (y - x) ^ 2 / (x * (1 - x)) *
          (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 y ^ k) := by
        rw [← sq_abs]
        ring

end Approximation
