module

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQWeights
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Peano-Kernel Bromwich Error Reduction for Runge–Kutta Convolution Quadrature

This module establishes the Peano-kernel reduction of the Runge–Kutta convolution quadrature
(RKCQ) step-endpoint convergence error to a one-dimensional vertical Bromwich contour integral of
the scalar transfer-symbol error `PaperLib.NumericalAnalysis.rkcqTransferError`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Khaled Hariz, Sina Ober-Blöbaum, Fernando Jimenez, *On Runge-Kutta convolution quadrature
  based fractional variational integrators*, arXiv:2510.11082 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open NumericalAnalysis

namespace PaperLib.NumericalAnalysis

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform Matrix Matrix.Norms.Operator

/-! ### Section 1: Taylor integral remainder, Volterra differentiation, and Bromwich convolution -/

private lemma contDiffOn_iteratedDerivWithin_nat {f : ℝ → ℝ} {s : Set ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f s) (hs : UniqueDiffOn ℝ s) :
    ∀ {m j : ℕ}, m + j ≤ n → ContDiffOn ℝ m (iteratedDerivWithin j f s) s := by
  intro m j hmj; induction j generalizing m with
  | zero => rw [iteratedDerivWithin_zero]; exact hf.of_le (by exact_mod_cast (by omega : m ≤ n))
  | succ j ih =>
    rw [iteratedDerivWithin_succ]
    exact (ih (m := m + 1) (by omega)).derivWithin hs (by simp [Nat.cast_add])

private lemma fubini_triangular_intervalIntegral {u : ℝ} (hu : 0 ≤ u) {h : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Set.Icc 0 u ×ˢ Set.Icc 0 u)) :
    (∫ v in (0 : ℝ)..u, ∫ τ in (0 : ℝ)..v, h v τ) = ∫ τ in (0 : ℝ)..u, ∫ v in τ..u, h v τ := by
  let F : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p ↦ h p.1 p.2)
  have hF_int : IntegrableOn F (Set.Ioc 0 u ×ˢ Set.Ioc 0 u) (volume.prod volume) :=
    ((hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hu]
  trans (∫ v in Set.Ioc 0 u, ∫ τ in Set.Ioc 0 u, F (v, τ))
  · exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
      rw [intervalIntegral.integral_of_le hv.1.le, show Set.Ioc 0 v = Set.Ioc 0 u ∩ Set.Iic v by
          ext τ; exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨a, b.trans hv.2⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩⟩,
        ← MeasureTheory.setIntegral_indicator measurableSet_Iic]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        simp [F, Set.indicator]
  · rw [MeasureTheory.integral_integral_swap (μ := volume.restrict (Set.Ioc 0 u))
      (ν := volume.restrict (Set.Ioc 0 u)) (f :=
        fun v τ ↦ F (v, τ)) (by rwa [Measure.prod_restrict])]
    exact (MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
      rw [intervalIntegral.integral_of_le hτ.2, show Set.Ioc τ u = Set.Ioc 0 u ∩ Set.Ioi τ by
          ext v; exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨hτ.1.trans a, b⟩, a⟩, fun ⟨⟨_, b⟩, a⟩ ↦ ⟨a, b⟩⟩,
        ← MeasureTheory.setIntegral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (by
        rw [show {v : ℝ | ¬ v ≠ τ} = {τ} by ext; simp,
          Measure.restrict_apply_eq_zero' measurableSet_Ioc.nullMeasurableSet]
        exact measure_mono_null Set.inter_subset_left (by simp))] with v hv
      by_cases hlt : τ < v
      · simp [F, Set.indicator, hlt, hlt.le]
      · simp [F, Set.indicator, hlt,
          show ¬ τ ≤ v from fun hle ↦ hlt (lt_of_le_of_ne hle hv.symm)]).symm

private lemma ftc_iteratedDerivWithin {T_end : ℝ} (hT : 0 < T_end) {f : ℝ → ℝ} {n k : ℕ}
    (hf : ContDiffOn ℝ (n : ℕ) f (Set.Icc 0 T_end)) (hk : k + 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc 0 T_end) :
    (∫ v in (0 : ℝ)..x, iteratedDerivWithin (k + 1) f (Set.Icc 0 T_end) v) =
      iteratedDerivWithin k f (Set.Icc 0 T_end) x -
        iteratedDerivWithin k f (Set.Icc 0 T_end) 0 := by
  have hud := uniqueDiffOn_Icc hT; have hsub : Set.Icc 0 x ⊆ Set.Icc 0 T_end :=
    Set.Icc_subset_Icc_right hx.2
  have hcd := contDiffOn_iteratedDerivWithin_nat hf hud (m := 1) (j := k) (by omega)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hcd.continuousOn.mono hsub)
    (fun t ht ↦ by
      rw [iteratedDerivWithin_succ]
      exact (hcd.differentiableOn (by simp) t
        (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hx.2)))
    (((hf.continuousOn_iteratedDerivWithin (m := k + 1) (by exact_mod_cast hk) hud).mono
      (by rw [Set.uIcc_of_le hx.1]; exact hsub)).intervalIntegrable)

/-- Taylor integral remainder on `[0, T_end]` for a `C^{r+1}` function whose derivatives of order
strictly less than `r` vanish at `0`. -/
theorem iteratedDerivWithin_eq_taylor_integral_of_vanish {r m : ℕ} (hmr : m ≤ r) {T_end : ℝ}
    (hT : 0 < T_end) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end))
    (hf0 : ∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T_end) :
    iteratedDerivWithin m f (Set.Icc 0 T_end) u =
      iteratedDerivWithin r f (Set.Icc 0 T_end) 0 * (u ^ (r - m) / ((r - m).factorial : ℝ)) +
        ∫ τ in (0 : ℝ)..u, ((u - τ) ^ (r - m) / ((r - m).factorial : ℝ)) *
          iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ := by
  let c_r := iteratedDerivWithin r f (Set.Icc 0 T_end) 0
  let g := iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end); have hud := uniqueDiffOn_Icc hT
  have hf_nat : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Icc 0 T_end) := by simpa [Nat.cast_add] using hf
  have hg_cont := hf_nat.continuousOn_iteratedDerivWithin (m := r + 1) le_rfl hud
  have haux : ∀ d ≤ r, ∀ x ∈ Set.Icc 0 T_end, iteratedDerivWithin (r - d) f (Set.Icc 0 T_end) x =
        c_r * (x ^ d / (d.factorial : ℝ)) +
          ∫ τ in (0 : ℝ)..x, ((x - τ) ^ d / (d.factorial : ℝ)) * g τ := by
    intro d; induction d with
    | zero =>
      intro _ x hx; have hftc := ftc_iteratedDerivWithin hT hf_nat le_rfl hx
      simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        one_mul]; linarith
    | succ d ih =>
      intro hd x hx
      have hftc := ftc_iteratedDerivWithin hT hf_nat (k := r - (d + 1)) (by omega) hx
      rw [show r - (d + 1) + 1 = r - d by omega, hf0 (r - (d + 1)) (by omega), sub_zero] at hftc
      have hsub : Set.Icc 0 x ⊆ Set.Icc 0 T_end := Set.Icc_subset_Icc_right hx.2
      have hint2 : IntervalIntegrable (fun v : ℝ ↦
          ∫ τ in (0 : ℝ)..v, ((v - τ) ^ d / (d.factorial : ℝ)) * g τ) volume 0 x :=
        ((((hf_nat.continuousOn_iteratedDerivWithin (m := r - d)
            (by exact_mod_cast (by omega : r - d ≤ r + 1)) hud).mono
            (by rw [Set.uIcc_of_le hx.1]; exact hsub)).sub
            (by fun_prop : Continuous fun v : ℝ ↦
              c_r * (v ^ d / (d.factorial : ℝ))).continuousOn).congr fun v hv ↦ by
          rw [Set.uIcc_of_le hx.1] at hv
          simp only [Pi.sub_apply]; linarith [ih (by omega) v (hsub hv)]).intervalIntegrable
      rw [← hftc, intervalIntegral.integral_congr
          (g := fun v ↦ c_r * (v ^ d / (d.factorial : ℝ)) +
            ∫ τ in (0 : ℝ)..v, ((v - τ) ^ d / (d.factorial : ℝ)) * g τ)
          fun v hv ↦ by rw [Set.uIcc_of_le hx.1] at hv; exact ih (by omega) v (hsub hv),
        intervalIntegral.integral_add ((by fun_prop : Continuous fun v : ℝ ↦
          c_r * (v ^ d / (d.factorial : ℝ))).intervalIntegrable _ _) hint2]; congr 1
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow,
          zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]; field_simp
      · rw [fubini_triangular_intervalIntegral hx.1 (h := fun v τ ↦
            ((v - τ) ^ d / (d.factorial : ℝ)) * g τ)
          ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
            (p.1 - p.2) ^ d / (d.factorial : ℝ)).continuousOn.mul
            (hg_cont.comp continuousOn_snd fun p hp ↦ hsub hp.2))]
        exact intervalIntegral.integral_congr fun τ _ ↦ by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
            intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y ^ d) τ, sub_self,
            integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ,
            Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp
  simpa [Nat.sub_sub_self hmr] using haux (r - m) (Nat.sub_le r m) u hu

private lemma hasDerivAt_volterraConv {T_end : ℝ} (hT : 0 < T_end) {k g : ℝ → ℝ}
    (hk : Continuous k) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 T_end)) (hg0 : g 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T_end) :
    HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, k (y - u) * g u)
      (∫ u in (0 : ℝ)..t, k (t - u) * derivWithin g (Set.Icc 0 T_end) u) t := by
  let g' := derivWithin g (Set.Icc 0 T_end); let g'_ext := fun x ↦ g' (max 0 (min x T_end))
  have hg'_cont : ContinuousOn g' (Set.Icc 0 T_end) := by
    simpa [g', iteratedDerivWithin_one] using
      hg.continuousOn_iteratedDerivWithin (m := 1) le_rfl (uniqueDiffOn_Icc hT)
  have hg'_ext_cont : Continuous g'_ext := hg'_cont.comp_continuous (by fun_prop) fun _ ↦
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hg'_ext_eq : ∀ x ∈ Set.Icc 0 T_end, g'_ext x = g' x := fun x hx ↦ by
    simp [g'_ext, min_eq_left hx.2, max_eq_right hx.1]
  let F' : ℝ → ℝ := fun x ↦ ∫ v in (0 : ℝ)..x, k v * g'_ext (x - v)
  have hF'_cont : Continuous F' :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x v ↦ k v * g'_ext (x - v)) (by fun_prop) continuous_id
  have hanti : ∀ y ∈ Set.Icc 0 T_end,
      (∫ x in (0 : ℝ)..y, F' x) = ∫ u in (0 : ℝ)..y, k (y - u) * g u := fun y hy ↦ by
    rw [fubini_triangular_intervalIntegral hy.1 (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        k p.2 * g'_ext (p.1 - p.2)).continuousOn,
      intervalIntegral.integral_congr (g := fun v ↦ k v * g (y - v)) fun v hv ↦ by
        rw [Set.uIcc_of_le hy.1] at hv
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right g'_ext v (a := v) (b := y), sub_self]
        have hftc := ftc_iteratedDerivWithin hT (n := 1) (k := 0) (by simpa using hg) le_rfl
          ⟨sub_nonneg.mpr hv.2, by linarith [hv.1, hy.2]⟩
        rw [iteratedDerivWithin_zero, iteratedDerivWithin_one, hg0, sub_zero] at hftc
        rw [intervalIntegral.integral_congr (g := g') fun w hw ↦ by
          rw [Set.uIcc_of_le (sub_nonneg.mpr hv.2)] at hw
          exact hg'_ext_eq w ⟨hw.1, by linarith [hw.2, hv.1, hy.2]⟩, hftc]]
    simpa only [sub_sub_cancel, sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ k v * g (y - v)) y (a := 0) (b :=
        y)).symm
  have hFt : F' t = ∫ u in (0 : ℝ)..t, k (t - u) * g' u := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ k v * g' (t - v)) t (a :=
      0) (b := t)
    simp only [sub_sub_cancel, sub_self, sub_zero] at h1
    dsimp only [F']; rw [h1]; exact intervalIntegral.integral_congr fun v hv ↦ by
      rw [Set.uIcc_of_le ht.1.le] at hv
      rw [hg'_ext_eq (t - v) ⟨sub_nonneg.mpr hv.2, by linarith [hv.1, ht.2]⟩]
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hF'_cont.intervalIntegrable 0 t)
    (hF'_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hF'_cont.continuousAt
  exact hFt ▸ hderiv.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Icc 0 T_end, Icc_mem_nhds ht.1 ht.2, fun y hy ↦ (hanti y hy).symm⟩)

/-- Repeated differentiation of a Volterra convolution against a continuous kernel `k` when the
initial derivatives of `f` vanish up to order `r - 1`. -/
theorem iteratedDeriv_volterraConv_eq {m r : ℕ} (hmr : m ≤ r) {T_end : ℝ} (hT : 0 < T_end)
    {k : ℝ → ℝ} (hk_cont : Continuous k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end))
    (hf0 : ∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T_end) :
    iteratedDeriv m (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, k (y - u) * f u) t =
      ∫ u in (0 : ℝ)..t, k (t - u) * iteratedDerivWithin m f (Set.Icc 0 T_end) u := by
  have hud := uniqueDiffOn_Icc hT
  have hf_nat : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Icc 0 T_end) := by simpa [Nat.cast_add] using hf
  have haux : ∀ n ≤ r, ∀ y ∈ Set.Ioo 0 T_end,
      iteratedDeriv n (fun z : ℝ ↦ ∫ u in (0 : ℝ)..z, k (z - u) * f u) y =
        ∫ u in (0 : ℝ)..y, k (y - u) * iteratedDerivWithin n f (Set.Icc 0 T_end) u := by
    intro n; induction n with
    | zero => intro _ y _; simp
    | succ n ih =>
      intro hnr y hy; rw [iteratedDeriv_succ, (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo 0 T_end, isOpen_Ioo.mem_nhds hy, fun z hz ↦ ih (by omega) z hz⟩).deriv_eq]
      simpa only [iteratedDerivWithin_succ] using (hasDerivAt_volterraConv hT hk_cont
        (contDiffOn_iteratedDerivWithin_nat hf_nat hud (m := 1) (j := n) (by omega))
        (hf0 n (by omega)) hy).deriv
  exact haux m hmr t ht

private lemma hasHalfPlaneDecay_div_pow {K : ℂ → ℂ} {σ₀ C_K μ : ℝ} {d p : ℕ} (hσ₀ : 0 < σ₀)
    (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re}) (hC_K : 0 ≤ C_K)
    (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ) (hp : μ + (d : ℝ) + 2 ≤ (p : ℝ)) :
    HasHalfPlaneDecay σ₀ d (fun s : ℂ ↦ K s / s ^ p) := by
  refine ⟨hK_diff.div (differentiable_id.pow p).differentiableOn fun z hz ↦
    pow_ne_zero p (fun h ↦ by have := hσ₀.trans hz; simp [h] at this), fun σ₁ hσ₁ ↦ ?_⟩
  have hσ₁_pos : 0 < σ₁ := hσ₀.trans hσ₁
  refine ⟨C_K * (1 + σ₁⁻¹) ^ (d + 2) * σ₁ ^ (μ + (d : ℝ) + 2 - (p : ℝ)), by positivity,
    fun z hz ↦ ?_⟩
  have hz_ge : σ₁ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hz_pos : 0 < ‖z‖ := hσ₁_pos.trans_le hz_ge
  have hpow1z : (1 + ‖z‖) ^ (d + 2) ≤ (1 + σ₁⁻¹) ^ (d + 2) * ‖z‖ ^ (d + 2) := by
    have : 1 ≤ σ₁⁻¹ * ‖z‖ := by rw [inv_mul_eq_div, one_le_div hσ₁_pos]; exact hz_ge
    exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans_eq (mul_pow _ _ _)
  have hK_le := hK_bound z (hσ₁.trans_le hz)
  have hrpow_le := Real.rpow_le_rpow_of_nonpos hσ₁_pos hz_ge (by linarith : μ + (d : ℝ) + 2 - p ≤ 0)
  rw [le_div_iff₀ (by positivity), norm_div, norm_pow]
  calc (‖K z‖ / ‖z‖ ^ p) * (1 + ‖z‖) ^ (d + 2)
      ≤ (C_K * ‖z‖ ^ μ / ‖z‖ ^ p) * ((1 + σ₁⁻¹) ^ (d + 2) * ‖z‖ ^ (d + 2)) := by gcongr
    _ = C_K * (1 + σ₁⁻¹) ^ (d + 2) * ‖z‖ ^ (μ + (d : ℝ) + 2 - (p : ℝ)) := by
        rw [show (C_K * ‖z‖ ^ μ / ‖z‖ ^ p) * ((1 + σ₁⁻¹) ^ (d + 2) * ‖z‖ ^ (d + 2)) =
          C_K * (1 + σ₁⁻¹) ^ (d + 2) * (‖z‖ ^ μ * ‖z‖ ^ (d + 2) / ‖z‖ ^ p) by ring]
        congr 1; rw [← Real.rpow_natCast ‖z‖ (d + 2), ← Real.rpow_natCast ‖z‖ p,
          ← Real.rpow_add hz_pos, ← Real.rpow_sub hz_pos]; congr 1; push_cast; ring
    _ ≤ C_K * (1 + σ₁⁻¹) ^ (d + 2) * σ₁ ^ (μ + (d : ℝ) + 2 - (p : ℝ)) := by gcongr

/-- Volterra convolution of the real Bromwich half-plane kernel for `K(s) / s^m` with the Peano
monomial `w^(r - m) / (r - m)!` yields the real Bromwich kernel for `K(s) / s^(r + 1)`. -/
theorem bromwichHalfPlaneReal_conv_pow_eq {K : ℂ → ℂ} {σ₀ σ σ₁ C_K μ : ℝ} {r m : ℕ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ) (hσ₁ : σ₀ < σ₁)
      (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hC_K : 0 ≤ C_K) (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ)
    (hm : μ + 2 ≤ (m : ℝ)) (hmr : m ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    (∫ w in (0 : ℝ)..x, bromwichHalfPlaneReal σ (fun s : ℂ ↦ K s / s ^ m) (x - w) *
        (w ^ (r - m) / ((r - m).factorial : ℝ))) =
      bromwichHalfPlaneReal σ₁ (fun s : ℂ ↦ K s / s ^ (r + 1)) x := by
  have hdec_top : HasHalfPlaneDecay σ₀ (r - m + 1) (fun s : ℂ ↦ K s / s ^ (r + 1)) :=
    hasHalfPlaneDecay_div_pow hσ₀ hK_diff hC_K hK_bound (by
      have : ((r - m + 1 : ℕ) : ℝ) + (m : ℝ) = ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r - m + 1 + m = r + 1)
      linarith)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [bromwichHalfPlaneReal_eq_zero_of_nonpos (hdec_top.mono_order (Nat.zero_le _)) hσ₁ le_rfl]
  · let G := bromwichHalfPlaneReal σ₁ fun s : ℂ ↦ K s / s ^ (r + 1)
    have hG_cd : ContDiff ℝ (r - m + 1 : ℕ) G := contDiff_bromwichHalfPlaneReal hdec_top hσ₁
    have hG_deriv : ∀ j ≤ r - m + 1, ∀ t ∈ Set.Icc 0 x, iteratedDerivWithin j G (Set.Icc 0 x) t =
          bromwichHalfPlaneReal σ₁ (fun s : ℂ ↦ K s / s ^ (r + 1 - j)) t := fun j hj t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx_pos)
          (hG_cd.of_le (by exact_mod_cast hj)).contDiffAt ht,
        iteratedDeriv_bromwichHalfPlaneReal hdec_top hσ₁ hj t,
        bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
      refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
      set s : ℂ := (σ₁ : ℂ) + (y : ℂ) * Complex.I
      have hs_ne : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
      rw [show s ^ (r + 1) = s ^ j * s ^ (r + 1 - j) by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]]; field_simp [hs_ne]
    have hG0 : ∀ j ≤ r - m, iteratedDerivWithin j G (Set.Icc 0 x) 0 = 0 := fun j hj ↦ by
      rw [hG_deriv j (by omega) 0 ⟨le_rfl, hx_pos.le⟩]
      exact bromwichHalfPlaneReal_eq_zero_of_nonpos
        (hasHalfPlaneDecay_div_pow hσ₀ hK_diff hC_K hK_bound (by
          have : (m : ℝ) ≤ ((r + 1 - j : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ r + 1 - j)
          simp only [Nat.cast_zero, add_zero]; linarith)) hσ₁ le_rfl
    have htaylor := iteratedDerivWithin_eq_taylor_integral_of_vanish (r := r - m) (m := 0)
      (Nat.zero_le _) hx_pos (by simpa [Nat.cast_add] using hG_cd.contDiffOn (s := Set.Icc 0 x))
      (fun j hj ↦ hG0 j hj.le) ⟨hx_pos.le, le_rfl⟩
    rw [iteratedDerivWithin_zero, hG0 (r - m) le_rfl, zero_mul, zero_add, Nat.sub_zero] at htaylor
    have hdec_m := hasHalfPlaneDecay_div_pow hσ₀ hK_diff hC_K hK_bound (d := 0) (by simpa using hm)
    have hflip := intervalIntegral.integral_comp_sub_left
      (fun w : ℝ ↦ bromwichHalfPlaneReal σ (fun s : ℂ ↦ K s / s ^ m) (x - w) *
        (w ^ (r - m) / ((r - m).factorial : ℝ))) x (a := (0 : ℝ)) (b := x)
    simp only [sub_sub_cancel, sub_self, sub_zero] at hflip
    change _ = G x; rw [htaylor, ← hflip]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hx_pos.le] at hτ
      rw [hG_deriv (r - m + 1) le_rfl τ hτ, show r + 1 - (r - m + 1) = m by omega,
        bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def,
        bromwichHalfPlane_abscissa_eq hdec_m hσ₁ hσ τ]; ring

/-! ### Section 2: Exact Bromwich representation of RKCQ step-endpoint on Peano kernels -/

private lemma vertical_ne_zero {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    (σ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith

private lemma integrable_inv_norm_vertical_pow {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ ↦ (‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ (r + 1))⁻¹) := by
  refine ((integrable_inv_one_add_sq).const_mul ((min 1 σ ^ 2)⁻¹ * (σ ^ (r - 1))⁻¹)).mono'
    (Continuous.inv₀ (by fun_prop) fun y ↦
      pow_ne_zero _ (norm_ne_zero_iff.mpr (vertical_ne_zero hσ y))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hsq : σ ^ 2 + y ^ 2 = ‖z‖ ^ 2 := by
    simpa [z, Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq z
  have hlow : min 1 σ ^ 2 * (1 + y ^ 2) ≤ ‖z‖ ^ 2 := by
    rw [← hsq]; have hm0 : 0 ≤ min 1 σ := le_min zero_le_one hσ.le
    have h1 : min 1 σ ^ 2 ≤ 1 := by nlinarith [min_le_left (1 : ℝ) σ]
    have h2 : min 1 σ ^ 2 ≤ σ ^ 2 := by nlinarith [min_le_right (1 : ℝ) σ]
    nlinarith [sq_nonneg y]
  have hpow_ge : min 1 σ ^ 2 * (1 + y ^ 2) * σ ^ (r - 1) ≤ ‖z‖ ^ (r + 1) := by
    rw [show ‖z‖ ^ (r + 1) = ‖z‖ ^ 2 * ‖z‖ ^ (r - 1) by
      rw [← pow_add, show 2 + (r - 1) = r + 1 by omega]]
    exact mul_le_mul hlow (pow_le_pow_left₀ hσ.le (by simpa [z] using Complex.re_le_norm z) _)
      (by positivity) (by positivity)
  have hm_pos : 0 < min 1 σ := lt_min zero_lt_one hσ
  rw [Real.norm_of_nonneg (by positivity)]
  exact (inv_anti₀ (by positivity) hpow_ge).trans_eq (by rw [mul_inv, mul_inv]; ring)

private lemma bromwichHalfPlane_pow_two_inv {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    bromwichHalfPlane σ (fun s : ℂ ↦ (s ^ 2)⁻¹) u = if 0 < u then (u : ℂ) else 0 := by
  let f : ℝ → ℂ := laplaceRieszKernel σ 2
  have h2_pos : ∀ {a x : ℝ}, 0 < x →
      laplaceRieszKernel a 2 x = (x : ℂ) * Complex.exp (-((a : ℂ) * x)) := fun {a x} hx ↦ by
    rw [laplaceRieszKernel_of_pos a 2 hx, show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one,
      show (2 : ℂ) = ((1 : ℕ) + 1 : ℂ) by norm_num, Complex.Gamma_nat_eq_factorial]; simp
  have hFf_eq : ∀ ξ : ℝ, (𝓕 f) ξ = (((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹ :=
    fun ξ ↦ by
      set z : ℂ := (σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
      have hz : 0 < z.re := by simpa [z] using hσ
      have hz_ne : z ≠ 0 := vertical_ne_zero hσ _
      rw [Real.fourier_real_eq_integral_exp_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Set.Ioi 0) fun t ht ↦ by simp [f, laplaceRieszKernel_of_nonpos σ _ (not_lt.mp ht)],
        setIntegral_congr_fun measurableSet_Ioi
          (g := fun t : ℝ ↦ (t : ℂ) * Complex.exp (-z * t)) fun t ht ↦ by
            simp only [f, h2_pos ht, smul_eq_mul]
            rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
            congr 2; dsimp [z]; push_cast; ring]
      have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun x : ℝ ↦ -(z⁻¹ * (x : ℂ) + (z ^ 2)⁻¹) * Complex.exp (-z * x))
            ((t : ℂ) * Complex.exp (-z * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -(z⁻¹ * (x : ℂ) + (z ^ 2)⁻¹)) (-z⁻¹) t := by
          convert (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z⁻¹).add_const
            (z ^ 2)⁻¹).neg using 1
          · funext x; simp
          · simp
        have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
            (-z * Complex.exp (-z * t)) t := by
          simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)).cexp
        convert h1.mul h2 using 1; field_simp [hz_ne]; ring
      have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) :=
        (integrable_laplaceRieszKernel hz (s := 2) (by norm_num)).norm.integrableOn.mono'
          (by fun_prop : Continuous _).aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [h2_pos ht, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
              simp [Complex.mul_re])
      have htend : Tendsto (fun x : ℝ ↦ -(z⁻¹ * (x : ℂ) + (z ^ 2)⁻¹) * Complex.exp (-z * x))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-z * x)) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr ((by simpa using
            ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
              (tendsto_id.const_mul_atTop hz)).const_mul z.re⁻¹ :
            Tendsto (fun x : ℝ ↦ z.re⁻¹ * ((z.re * x) ^ 1 * Real.exp (-(z.re * x))))
              atTop (𝓝 0)).congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
              show (-z * (x : ℂ)).re = -(z.re * x) by simp, pow_one]
            have hzr : z.re ≠ 0 := hz.ne'; field_simp [hzr]))
        have h0 : Tendsto (fun x : ℝ ↦ Complex.exp (-z * x)) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr
            ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)).congr
              fun x ↦ by rw [Function.comp_apply, Complex.norm_exp]; simp)
        simpa [add_mul, mul_assoc, add_comm] using
          (h1.const_mul (-z⁻¹)).add (h0.const_mul (-(z ^ 2)⁻¹))
      simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hFf_int : Integrable (𝓕 f) volume :=
    ((integrable_inv_norm_vertical_pow le_rfl hσ).comp_mul_left' Real.two_pi_pos.ne').mono'
      (Continuous.aestronglyMeasurable (by
        rw [show 𝓕 f = fun ξ ↦ (((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹ from
          funext hFf_eq]
        exact Continuous.inv₀ (by fun_prop) fun ξ ↦ pow_ne_zero _ (vertical_ne_zero hσ _)))
      (Eventually.of_forall fun ξ ↦ by rw [hFf_eq ξ, norm_inv, norm_pow])
  have hrec := congrFun
    ((continuous_laplaceRieszKernel (a := σ) (s := 2) (by norm_num)).fourierInv_fourier_eq
      (integrable_laplaceRieszKernel (a := σ) (s := 2) hσ (by norm_num)) hFf_int) u
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hrec
  let g_y : ℝ → ℂ := fun y ↦
    Complex.exp (↑(y * u) * Complex.I) * (((σ : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹
  have hcomp : (fun ξ : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ξ * (-u)) * Complex.I) • (𝓕 f) ξ) =
      fun ξ : ℝ ↦ g_y (2 * Real.pi * ξ) :=
    funext fun ξ ↦ by rw [hFf_eq ξ, smul_eq_mul]; dsimp [g_y]; congr 2; push_cast; ring
  rw [hcomp, Measure.integral_comp_mul_left g_y (2 * Real.pi),
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), Complex.real_smul] at hrec
  have hmul := congrArg (fun z : ℂ ↦ Complex.exp ((σ : ℂ) * u) * z) hrec
  rw [show Complex.exp ((σ : ℂ) * u) * f u = if 0 < u then (u : ℂ) else 0 by
    by_cases hu : 0 < u
    · simp only [hu, ↓reduceIte, f, h2_pos hu]
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add,
        show (σ : ℂ) * u + -((σ : ℂ) * u) = 0 by ring, Complex.exp_zero, mul_one]
    · simp [hu, f, laplaceRieszKernel_of_nonpos σ _ (not_lt.mp hu)]] at hmul
  rw [← hmul, bromwichHalfPlane_def, verticalLineIntegral_def,
    show (fun y : ℝ ↦ Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * u) *
          (((σ : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹) =
        fun y : ℝ ↦ Complex.exp ((σ : ℂ) * u) * g_y y from funext fun y ↦ by
          dsimp [g_y]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
    integral_const_mul]; push_cast; ring

private lemma bromwichHalfPlane_pow_nat_inv {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    bromwichHalfPlane σ (fun s : ℂ ↦ (s ^ (r + 1))⁻¹) u =
      if 0 < u then (((u ^ r / (r.factorial : ℝ)) : ℝ) : ℂ) else 0 := by
  induction r, hr using Nat.le_induction generalizing u with
  | base => simpa using bromwichHalfPlane_pow_two_inv hσ u
  | succ r hr ih =>
    have hdec : HasHalfPlaneDecay (σ / 2) 1 (fun s : ℂ ↦ (s ^ (r + 2))⁻¹) := by
      simpa only [one_div] using hasHalfPlaneDecay_div_pow (K := fun _ ↦ (1 : ℂ)) (C_K := 1)
        (μ := 0) (d := 1) (p := r + 2) (by positivity) (differentiableOn_const (1 : ℂ))
        zero_le_one (fun _ _ ↦ by simp) (by exact_mod_cast (by omega : 0 + 1 + 2 ≤ r + 2))
    by_cases hu : 0 < u
    · simp only [hu, ↓reduceIte]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
        (f := bromwichHalfPlane σ (fun s : ℂ ↦ (s ^ (r + 2))⁻¹))
        (f' := fun x : ℝ ↦ (((x ^ r / (r.factorial : ℝ) : ℝ) : ℂ))) (fun x hx ↦ by
          rw [Set.uIcc_of_le hu.le] at hx
          have hd := hasDerivAt_bromwichHalfPlane hdec (by linarith : σ / 2 < σ) x
          rw [bromwichHalfPlane_congr (G := fun z : ℂ ↦ (z ^ (r + 1))⁻¹) x fun y ↦ by
            have hz := vertical_ne_zero hσ y; rw [pow_succ, mul_inv]; field_simp [hz], ih x] at hd
          rcases eq_or_lt_of_le hx.1 with rfl | hpos
          · simpa [zero_pow (by omega : r ≠ 0)] using hd
          · simpa [hpos] using hd)
        ((by fun_prop : Continuous fun x : ℝ ↦
          ((x ^ r / (r.factorial : ℝ) : ℝ) : ℂ)).intervalIntegrable _ _)
      rw [bromwichHalfPlane_eq_zero_of_nonpos (hdec.mono_order (Nat.zero_le 1))
        (by linarith) le_rfl, sub_zero] at hftc
      rw [← hftc, intervalIntegral.integral_ofReal, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero r), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]; congr 1; field_simp
    · simp only [hu, ↓reduceIte]
      exact bromwichHalfPlane_eq_zero_of_nonpos (hdec.mono_order (Nat.zero_le 1))
        (by linarith) (le_of_not_gt hu)

/-- The scalar RKCQ transfer-symbol error at frequency `w`:
`K(w) - (e^{-w h} / (1 - R(∞) e^{-w h})) bᵀ A⁻¹ K(γ(e^{-w h})/h) e^{w h c}`. -/
noncomputable def rkcqTransferError {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ)) (h : ℝ) (w : ℂ) : ℂ :=
  K w - (Complex.exp (-w * h) / (1 - (T.stabilityAtInfinity : ℂ) * Complex.exp (-w * h))) *
    dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ
      (rkcqKernelSymbol T K U hU h (Complex.exp (-w * h)) *ᵥ
        fun j : Fin s ↦ Complex.exp (w * (h : ℂ) * (T.nodes j : ℂ))))

/-- Definitional unfolding lemma for `NumericalAnalysis.rkcqTransferError`. -/
lemma rkcqTransferError_def {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ)) (h : ℝ) (w : ℂ) :
    rkcqTransferError T K U hU h w = K w -
      (Complex.exp (-w * h) / (1 - (T.stabilityAtInfinity : ℂ) * Complex.exp (-w * h))) *
        dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ
          (rkcqKernelSymbol T K U hU h (Complex.exp (-w * h)) *ᵥ
            fun j : Fin s ↦ Complex.exp (w * (h : ℂ) * (T.nodes j : ℂ)))) := by
              rw [rkcqTransferError]

private lemma complexMatrix_inv_eq_map {s : ℕ} {T : ButcherTableau s} (hA : IsUnit T.matrix.det) :
    T.complexMatrix⁻¹ = T.matrix⁻¹.map Complex.ofReal := Matrix.inv_eq_right_inv <| by
  rw [show T.complexMatrix = T.matrix.map Complex.ofRealHom by
      ext i j; simp [ButcherTableau.complexMatrix_apply],
    show T.matrix⁻¹.map Complex.ofReal = T.matrix⁻¹.map Complex.ofRealHom from rfl,
    ← Matrix.map_mul, Matrix.mul_nonsing_inv T.matrix hA]; ext i j; simp [Matrix.one_apply]

private lemma dotProduct_mulVec_rkcq {s : ℕ} (T : ButcherTableau s)
    (M : Matrix (Fin s) (Fin s) ℂ) (v : Fin s → ℂ) :
    dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ (M *ᵥ v)) = ∑ l : Fin s,
      (∑ j : Fin s, (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) * M j l) * v l := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def rkcqRowCLM {s : ℕ} (T : ButcherTableau s) (l : Fin s) :
    Matrix (Fin s) (Fin s) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ∑ j : Fin s,
        (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) * M j l
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private lemma rkcq_row_power_series {s : ℕ} {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {K : ℂ → ℂ} {σ₀ σ₂ σ₁ R h : ℝ} (hσ₀ : 0 < σ₀)
    (hσ₂ : σ₀ < σ₂) (hσ₁ : σ₂ < σ₁) (hR0 : 0 < R) (hh : 0 < h) (hR_lt : R < Real.exp (-σ₂ * h))
    (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hspec : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.exp (-σ₂ * h)),
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ {w : ℂ | σ₀ < w.re}) (l : Fin s) :
    let U : TopologicalSpace.Opens ℂ :=
      ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
    let c : ℕ → ℂ := fun n ↦ ∑ j : Fin s,
      (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) * rkcqWeight T K U hK_diff R h n j l
    let d : ℕ → ℂ := fun p ↦
      ∑ n ∈ Finset.range (p + 1), (T.stabilityAtInfinity : ℂ) ^ (p - n) * c n
    Summable (fun p : ℕ ↦ ‖d p‖ * Real.exp (-σ₁ * h) ^ p) ∧
    ∀ ζ : ℂ, ‖ζ‖ = Real.exp (-σ₁ * h) → (1 - (T.stabilityAtInfinity : ℂ) * ζ)⁻¹ * (∑ j : Fin s,
      (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) *
        rkcqKernelSymbol T K U hK_diff h ζ j l) = ∑' p : ℕ, d p * ζ ^ p := by
  intro U c d
  let r₁ := Real.exp (-σ₁ * h); let r₂ := Real.exp (-σ₂ * h); let r_mid := (r₁ + r₂) / 2
  have hr₁_lt_r₂ : r₁ < r₂ := Real.exp_lt_exp.mpr (by nlinarith)
  have hr₂_lt_one : r₂ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hrm_pos : 0 < r_mid := by dsimp [r_mid]; linarith [Real.exp_pos (-σ₁ * h)]
  have hr₁_lt_rm : r₁ < r_mid := by dsimp [r_mid]; linarith
  have hrm_lt_r₂ : r_mid < r₂ := by dsimp [r_mid]; linarith
  have hF_diff_cl : DifferentiableOn ℂ (rkcqKernelSymbol T K U hK_diff h)
      (Metric.closedBall 0 r_mid) :=
    (differentiableOn_rkcqKernelSymbol (U := U) (h := h) hA hinf hK_diff Metric.isOpen_ball
      (Metric.ball_subset_ball hr₂_lt_one.le) fun z hz ↦
        hspec z (Metric.ball_subset_closedBall hz)).mono (Metric.closedBall_subset_ball hrm_lt_r₂)
  let L := rkcqRowCLM T l; let ψ : ℂ → ℂ := fun ζ ↦ L (rkcqKernelSymbol T K U hK_diff h ζ)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.closedBall 0 r_mid) :=
    L.differentiable.comp_differentiableOn hF_diff_cl
  have hc_eq_circle : ∀ n : ℕ, c n =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(0, r_mid), (1 / (z - 0) ^ (n + 1)) * ψ z := by
    intro n
    have hrad := rkcqWeight_eq_of_radius (U := U) hA hinf hK_diff hR0 hrm_pos hR_lt hrm_lt_r₂
      hr₂_lt_one.le (fun z hz ↦ hspec z (Metric.ball_subset_closedBall hz)) n
    rw [show c n = L (rkcqWeight T K U hK_diff r_mid h n) by simp [c, L, rkcqRowCLM, hrad],
      rkcqWeight_def, L.map_smul, smul_eq_mul]; congr 1
    have hci : CircleIntegrable (fun z ↦ (1 / (z - 0) ^ (n + 1)) •
        rkcqKernelSymbol T K U hK_diff h z) 0 r_mid :=
      ((continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow _) fun z hz ↦
        pow_ne_zero _ (by
          rw [Metric.mem_sphere, dist_zero_right] at hz
          simpa using norm_ne_zero_iff.mp (hz.symm ▸ hrm_pos.ne'))).smul
        (hF_diff_cl.continuousOn.mono Metric.sphere_subset_closedBall)).circleIntegrable hrm_pos.le
    rw [circleIntegral, circleIntegral]
    exact (L.intervalIntegral_comp_comm hci.out).symm.trans
      (intervalIntegral.integral_congr fun θ _ ↦ by
        simp only [deriv_circleMap, sub_zero, one_div]
        change (∑ j : Fin s, (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) *
            ((circleMap 0 r_mid θ * Complex.I) • (circleMap 0 r_mid θ ^ (n + 1))⁻¹ •
              rkcqKernelSymbol T K U hK_diff h (circleMap 0 r_mid θ)) j l) =
          (circleMap 0 r_mid θ * Complex.I) * ((circleMap 0 r_mid θ ^ (n + 1))⁻¹ *
            ∑ j : Fin s, (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) *
              rkcqKernelSymbol T K U hK_diff h (circleMap 0 r_mid θ) j l)
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) r_mid).exists_bound_of_continuousOn
    (hψ_diff.continuousOn.mono Metric.sphere_subset_closedBall)
  let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  have hc_bd : ∀ n : ℕ, ‖c n‖ ≤ M / r_mid ^ n := fun n ↦ by
    rw [hc_eq_circle n, norm_mul, norm_inv, show ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]]
    have hci := circleIntegral.norm_integral_le_of_norm_le_const
      (f := fun z : ℂ ↦ (1 / (z - 0) ^ (n + 1)) * ψ z) (c := 0) (R := r_mid)
      (C := M / r_mid ^ (n + 1)) hrm_pos.le fun z hz ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hz
        rw [norm_mul, norm_div, norm_one, sub_zero, norm_pow, hz, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right ((hM₀ z (by simp [hz])).trans (le_max_left _ _))
          (by positivity)
    exact (mul_le_mul_of_nonneg_left hci (by positivity)).trans_eq (by
      rw [pow_succ]; field_simp [Real.pi_ne_zero, hrm_pos.ne'])
  let ρ : ℝ := max (‖T.stabilityAtInfinity‖ * r₁) (r₁ / r_mid)
  have hρ_nn : 0 ≤ ρ := le_trans (by positivity) (le_max_left _ _)
  have hρ_lt : ρ < 1 := max_lt
    (by nlinarith [norm_nonneg T.stabilityAtInfinity, hr₁_lt_r₂.trans hr₂_lt_one])
    ((div_lt_one hrm_pos).mpr hr₁_lt_rm)
  have hd_bd : ∀ p : ℕ, ‖d p‖ * r₁ ^ p ≤ M * ((p : ℝ) + 1) * ρ ^ p := fun p ↦ by
    calc ‖d p‖ * r₁ ^ p
        ≤ (∑ n ∈ Finset.range (p + 1), ‖T.stabilityAtInfinity‖ ^ (p - n) * (M / r_mid ^ n)) *
            r₁ ^ p := mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun n _ ↦ by
              rw [norm_mul, norm_pow, Complex.norm_real]
              exact mul_le_mul_of_nonneg_left (hc_bd n) (by positivity))) (by positivity)
      _ = ∑ n ∈ Finset.range (p + 1),
            M * ((‖T.stabilityAtInfinity‖ * r₁) ^ (p - n) * (r₁ / r_mid) ^ n) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          rw [mul_pow, div_pow r₁ r_mid, show r₁ ^ p = r₁ ^ (p - n) * r₁ ^ n by
            rw [← pow_add, Nat.sub_add_cancel hnp]]; ring
      _ ≤ ∑ _n ∈ Finset.range (p + 1), M * ρ ^ p :=
          Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (by
            have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            calc (‖T.stabilityAtInfinity‖ * r₁) ^ (p - n) * (r₁ / r_mid) ^ n
                ≤ ρ ^ (p - n) * ρ ^ n := mul_le_mul
                  (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
                  (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity)
                  (by positivity)
              _ = ρ ^ p := by rw [← pow_add, Nat.sub_add_cancel hnp]) hM_nn
      _ = M * ((p : ℝ) + 1) * ρ ^ p := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ by positivity) hd_bd (by
    have hs1 : Summable (fun p : ℕ ↦ (p : ℝ) * ρ ^ p) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (r := ρ) (by rwa [Real.norm_of_nonneg hρ_nn])
    convert (hs1.add (summable_geometric_of_lt_one hρ_nn hρ_lt)).mul_left M using 1
    ext p; ring), fun ζ hζ ↦ ?_⟩
  let r_nn : NNReal := ⟨r_mid, hrm_pos.le⟩
  have hsum_ψ : HasSum (fun n : ℕ ↦ c n * ζ ^ n) (ψ ζ) := by
    have hs := (hψ_diff.hasFPowerSeriesOnBall (R := r_nn) hrm_pos).hasSum (by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
      exact_mod_cast (show ‖ζ‖ < r_mid by rw [hζ]; exact hr₁_lt_rm))
    simp only [zero_add] at hs; refine hs.congr_fun fun n ↦ ?_
    rw [cauchyPowerSeries_apply, hc_eq_circle n, show (r_nn : ℝ) = r_mid from rfl,
      show (∮ z in C(0, r_mid), (ζ / (z - 0)) ^ n • (z - 0)⁻¹ • ψ z) =
        ζ ^ n • ∮ z in C(0, r_mid), (1 / (z - 0) ^ (n + 1)) * ψ z by
        rw [← circleIntegral.integral_smul]
        exact circleIntegral.integral_congr hrm_pos.le fun _ _ ↦ by
          simp only [smul_eq_mul, div_pow, pow_succ]; ring]
    simp only [smul_eq_mul]; ring
  have hnorm_rz : ‖(T.stabilityAtInfinity : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, hζ]
    nlinarith [norm_nonneg T.stabilityAtInfinity, hr₁_lt_r₂.trans hr₂_lt_one]
  change (1 - (T.stabilityAtInfinity : ℂ) * ζ)⁻¹ * ψ ζ = _
  rw [← (hasSum_geometric_of_norm_lt_one hnorm_rz).tsum_eq, ← hsum_ψ.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (by simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hnorm_rz)
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_pow, hζ, div_pow r₁ r_mid]
        exact (mul_le_mul_of_nonneg_right (hc_bd n) (by positivity)).trans_eq (by ring))
        ((summable_geometric_of_lt_one (by positivity)
          ((div_lt_one hrm_pos).mpr hr₁_lt_rm)).mul_left M))]
  congr 1; ext p; dsimp [d]; rw [Finset.sum_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [mul_pow, show p + 1 - 1 - n = p - n by omega, show p - (p - n) = n by omega,
    show ζ ^ p = ζ ^ (p - n) * ζ ^ n by rw [← pow_add, Nat.sub_add_cancel hnp]]; ring

private lemma sum_range_double_reindex {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → ℕ → ℕ → α) :
    (∑ p ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (p + 1), f (p - n) n (k - p)) =
      ∑ m' ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (m' + 1), f (k - m') n (m' - n) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨k - x.1 + x.2, x.2⟩)
    (fun ⟨_, _⟩ hx ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
    (fun ⟨_, _⟩ hx₁ ⟨_, _⟩ hx₂ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext (by dsimp only; omega) (by dsimp only; rw [h.2]))
    (fun ⟨m', n⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hy
      exact ⟨⟨k - m' + n, n⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
        Sigma.ext (by dsimp only; omega) (by simp)⟩)
    (fun ⟨_, _⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hx; dsimp only; congr 1 <;> omega)

private lemma verticalLineIntegral_sum_finset {ι : Type*} (S : Finset ι) {a : ℝ} {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ S, Complex.VerticalIntegrable (F i) a) :
    verticalLineIntegral a (fun w ↦ ∑ i ∈ S, F i w) = ∑ i ∈ S, verticalLineIntegral a (F i) := by
  simp only [verticalLineIntegral_def, MeasureTheory.integral_finsetSum S hF, Finset.mul_sum]

/-- Exact vertical Bromwich contour representation of the discrete RKCQ step-endpoint operator
applied to the truncated Peano kernel `t ↦ max(t - τ, 0)^r / r!`. -/
theorem rkcqStepEndpoint_peano_eq_bromwich {s r : ℕ} (hr : 1 ≤ r) {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1) {K : ℂ → ℂ} {σ₀ σ₂ σ₁ R h : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₂ : σ₀ < σ₂) (hσ₁ : σ₂ < σ₁) (hR0 : 0 < R) (hh : 0 < h)
    (hR_lt : R < Real.exp (-σ₂ * h)) (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hK_conj : ∀ w : ℂ, σ₀ < w.re → K (star w) = star (K w))
    (hspec : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.exp (-σ₂ * h)),
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ {w : ℂ | σ₀ < w.re})
    (k : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ m' ∈ Finset.range (k + 1), T.stabilityAtInfinity ^ (k - m') *
      ∑ j : Fin s, (T.matrix⁻¹.transpose.mulVec T.weights) j *
        ∑ n ∈ Finset.range (m' + 1), ∑ l : Fin s, rkcqWeightReal T K
            ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
            hK_diff R h n j l *
            (if τ ≤ ((m' - n : ℕ) : ℝ) * h + T.nodes l * h then
              ((((m' - n : ℕ) : ℝ) * h + T.nodes l * h - τ) ^ r / (r.factorial : ℝ)) else 0)) =
      (bromwichHalfPlane σ₁ (fun w : ℂ ↦
          (Complex.exp (-w * h) / (1 - (T.stabilityAtInfinity : ℂ) * Complex.exp (-w * h))) *
            dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ (rkcqKernelSymbol T K
              ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
              hK_diff h (Complex.exp (-w * h)) *ᵥ
              fun l : Fin s ↦ Complex.exp (w * (h : ℂ) * (T.nodes l : ℂ)))) / w ^ (r + 1))
        (((k : ℝ) + 1) * h - τ)).re := by
  let U : TopologicalSpace.Opens ℂ :=
    ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  let H : ℂ → ℂ := fun w ↦
    (Complex.exp (-w * h) / (1 - (T.stabilityAtInfinity : ℂ) * Complex.exp (-w * h))) *
      dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ
        (rkcqKernelSymbol T K U hK_diff h (Complex.exp (-w * h)) *ᵥ
          fun l : Fin s ↦ Complex.exp (w * (h : ℂ) * (T.nodes l : ℂ))))
  have hσ₁_pos : 0 < σ₁ := hσ₀.trans (hσ₂.trans hσ₁)
  have hr₂_lt_one : Real.exp (-σ₂ * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hreal_W : ∀ n j l, ((rkcqWeightReal T K U hK_diff R h n j l : ℝ) : ℂ) =
      rkcqWeight T K U hK_diff R h n j l := fun n j l ↦ by
    have hof := ofReal_rkcqWeightReal_eq (U := U) hA hinf hK_diff
      (fun w hw ↦ by
        have hw' : σ₀ < w.re := hw; change σ₀ < (star w).re; simpa [Complex.star_def] using hw')
      hK_conj hR0 hR_lt hr₂_lt_one.le (fun z hz ↦ hspec z (Metric.ball_subset_closedBall hz)) n
    simpa [Matrix.map_apply] using congrFun (congrFun hof j) l
  have hreal_vec : ∀ j : Fin s, (((T.matrix⁻¹.transpose.mulVec T.weights) j : ℝ) : ℂ) =
      ∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j := fun j ↦ by
    rw [complexMatrix_inv_eq_map hA]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      ButcherTableau.complexWeights_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let c : Fin s → ℕ → ℂ := fun l n ↦
    ∑ j : Fin s, (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) *
      rkcqWeight T K U hK_diff R h n j l
  let d : Fin s → ℕ → ℂ := fun l p ↦
    ∑ n ∈ Finset.range (p + 1), (T.stabilityAtInfinity : ℂ) ^ (p - n) * c l n
  let term : Fin s → ℕ → ℂ → ℂ := fun l p w ↦ d l p *
    (Complex.exp (w * ((((k : ℝ) - (p : ℝ)) * h + T.nodes l * h - τ : ℝ) : ℂ)) * (w ^ (r + 1))⁻¹)
  let P : ℕ → Fin s → ℝ := fun q l ↦ if τ ≤ (q : ℝ) * h + T.nodes l * h then
    (((q : ℝ) * h + T.nodes l * h - τ) ^ r / (r.factorial : ℝ)) else 0
  have hps := fun l ↦ rkcq_row_power_series hA hinf hσ₀ hσ₂ hσ₁ hR0 hh hR_lt hK_diff hspec l
  have hterm_norm : ∀ l p (y : ℝ), ‖term l p ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ =
      (Real.exp (σ₁ * ((k : ℝ) * h + T.nodes l * h - τ)) * (‖d l p‖ * Real.exp (-σ₁ * h) ^ p)) *
        (‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ (r + 1))⁻¹ := fun l p y ↦ by
    simp only [term, norm_mul, norm_inv, norm_pow, Complex.norm_exp]
    rw [show (((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
          ((((k : ℝ) - (p : ℝ)) * h + T.nodes l * h - τ : ℝ) : ℂ)).re =
        σ₁ * ((k : ℝ) * h + T.nodes l * h - τ) + (p : ℝ) * (-σ₁ * h) by simp; ring,
      Real.exp_add, ← Real.exp_natCast_mul]; ring
  have hterm_int : ∀ l p, Complex.VerticalIntegrable (term l p) σ₁ := fun l p ↦
    ((integrable_inv_norm_vertical_pow hr hσ₁_pos).const_mul
      (Real.exp (σ₁ * ((k : ℝ) * h + T.nodes l * h - τ)) *
        (‖d l p‖ * Real.exp (-σ₁ * h) ^ p))).mono'
      ((continuous_const.mul ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (((σ₁ : ℂ) +
        (y : ℂ) * Complex.I) * ((((k : ℝ) - (p : ℝ)) * h + T.nodes l * h - τ : ℝ) : ℂ))).mul
        (Continuous.inv₀ (by fun_prop) fun y ↦
          pow_ne_zero _ (vertical_ne_zero hσ₁_pos y)))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ (hterm_norm l p y).le)
  have hterm_eval : ∀ l p, verticalLineIntegral σ₁ (term l p) =
      if p ≤ k then d l p * ((P (k - p) l : ℝ) : ℂ) else 0 := fun l p ↦ by
    rw [show verticalLineIntegral σ₁ (term l p) =
        d l p * bromwichHalfPlane σ₁ (fun w ↦ (w ^ (r + 1))⁻¹)
          (((k : ℝ) - (p : ℝ)) * h + T.nodes l * h - τ) by
        dsimp only [term]; rw [verticalLineIntegral_const_mul, bromwichHalfPlane_def],
      bromwichHalfPlane_pow_nat_inv hr hσ₁_pos]
    by_cases hpk : p ≤ k
    · simp only [hpk, ↓reduceIte, ← Nat.cast_sub hpk, P]
      set a : ℝ := ((k - p : ℕ) : ℝ) * h + T.nodes l * h; congr 1
      by_cases hlt : 0 < a - τ
      · simp [hlt, show τ ≤ a by linarith]
      · by_cases hle : τ ≤ a
        · simp [hle, show a - τ = 0 by linarith, zero_pow (by omega : r ≠ 0)]
        · simp [hlt, hle]
    · have : (k : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ p)
      simp [hpk, not_lt.mpr (by nlinarith [(hnodes l).2] :
        ((k : ℝ) - (p : ℝ)) * h + T.nodes l * h - τ ≤ 0)]
  have hbrom_eq : bromwichHalfPlane σ₁ (fun w : ℂ ↦ H w / w ^ (r + 1)) (((k : ℝ) + 1) * h - τ) =
      ∑ l : Fin s, ∑ p ∈ Finset.range (k + 1), d l p * ((P (k - p) l : ℝ) : ℂ) := by
    rw [bromwichHalfPlane_def,
      verticalLineIntegral_congr (g := fun w : ℂ ↦ ∑' p : ℕ, ∑ l : Fin s, term l p w) fun y ↦ by
        set w : ℂ := (σ₁ : ℂ) + (y : ℂ) * Complex.I; set ζ : ℂ := Complex.exp (-w * h)
        have hζ_norm : ‖ζ‖ = Real.exp (-σ₁ * h) := by rw [Complex.norm_exp]; simp [w]
        rw [Summable.tsum_finsetSum fun l _ ↦ Summable.of_norm (by
            simp_rw [show ∀ p, ‖term l p w‖ =
              (Real.exp (σ₁ * ((k : ℝ) * h + T.nodes l * h - τ)) * (‖w‖ ^ (r + 1))⁻¹) *
                (‖d l p‖ * Real.exp (-σ₁ * h) ^ p) from fun p ↦ by rw [hterm_norm]; ring]
            exact (hps l).1.mul_left _)]
        dsimp only [H]; rw [dotProduct_mulVec_rkcq, div_eq_mul_inv (Complex.exp (-w * h)),
          Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show Complex.exp (w * ((((k : ℝ) + 1) * h - τ : ℝ) : ℂ)) * (Complex.exp (-w * h) *
              (1 - (T.stabilityAtInfinity : ℂ) * ζ)⁻¹ * ((∑ j : Fin s,
                (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) *
                  rkcqKernelSymbol T K U hK_diff h ζ j l) * Complex.exp (w * h * T.nodes l)) /
              w ^ (r + 1)) = ((1 - (T.stabilityAtInfinity : ℂ) * ζ)⁻¹ * (∑ j : Fin s,
                (∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) *
                  rkcqKernelSymbol T K U hK_diff h ζ j l)) *
              (Complex.exp (w * ((((k : ℝ) + 1) * h - τ : ℝ) : ℂ)) * Complex.exp (-w * h) *
                Complex.exp (w * h * T.nodes l) * (w ^ (r + 1))⁻¹) by ring,
          (hps l).2 ζ hζ_norm, ← tsum_mul_right]
        congr 1; ext p; dsimp [term]
        rw [show ζ ^ p = Complex.exp (-(p : ℂ) * (w * h)) by
            dsimp [ζ]; rw [← exp_natCast_mul]; congr 1; ring,
          mul_assoc, ← mul_assoc (Complex.exp _), ← mul_assoc (Complex.exp _),
          ← mul_assoc (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 3; push_cast; ring,
      verticalLineIntegral_tsum (F := fun p w ↦ ∑ l : Fin s, term l p w)
        (fun p ↦ MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ hterm_int l p)
        (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦
          (integral_mono (MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
              hterm_int l p).norm
            (MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ (hterm_int l p).norm)
            (fun y ↦ norm_sum_le _ _)).trans_eq
            (MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ (hterm_int l p).norm))
          (summable_sum (s := Finset.univ) fun l _ ↦ by
            simp_rw [hterm_norm, integral_const_mul, mul_right_comm _ _ (∫ y : ℝ, _),
              mul_assoc (Real.exp _)]; exact ((hps l).1.mul_left _).mul_left _))]
    simp_rw [verticalLineIntegral_sum_finset Finset.univ fun l _ ↦ hterm_int l _, hterm_eval]
    rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun p hp ↦ by
      simp [show ¬ p ≤ k by simpa [Finset.mem_range] using hp]), Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hp ↦ by
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)]
  change (∑ m' ∈ Finset.range (k + 1), T.stabilityAtInfinity ^ (k - m') * ∑ j : Fin s,
      (T.matrix⁻¹.transpose.mulVec T.weights) j * ∑ n ∈ Finset.range (m' + 1), ∑ l : Fin s,
        rkcqWeightReal T K U hK_diff R h n j l * P (m' - n) l) =
    (bromwichHalfPlane σ₁ (fun w : ℂ ↦ H w / w ^ (r + 1)) (((k : ℝ) + 1) * h - τ)).re
  rw [hbrom_eq, ← Complex.ofReal_re (∑ m' ∈ Finset.range (k + 1), _)]
  congr 1; push_cast; simp_rw [hreal_vec, hreal_W]
  simp_rw [show ∀ l : Fin s, (∑ p ∈ Finset.range (k + 1), d l p * ((P (k - p) l : ℝ) : ℂ)) =
      ∑ m' ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (m' + 1),
        (T.stabilityAtInfinity : ℂ) ^ (k - m') * c l n * ((P (m' - n) l : ℝ) : ℂ) from fun l ↦ by
    simp_rw [d, Finset.sum_mul]
    exact sum_range_double_reindex k fun a n b ↦
      (T.stabilityAtInfinity : ℂ) ^ a * c l n * ((P b l : ℝ) : ℂ)]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m' _ ↦ ?_; rw [Finset.sum_comm]
  simp_rw [show ∀ n l, (T.stabilityAtInfinity : ℂ) ^ (k - m') * c l n * ((P (m' - n) l : ℝ) : ℂ) =
      ∑ j : Fin s, (T.stabilityAtInfinity : ℂ) ^ (k - m') *
        ((∑ i : Fin s, T.complexWeights i * T.complexMatrix⁻¹ i j) *
          (rkcqWeight T K U hK_diff R h n j l * ((P (m' - n) l : ℝ) : ℂ))) from fun n l ↦ by
    dsimp only [c]; rw [Finset.mul_sum,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  conv_rhs => arg 2; ext n; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; symm; simp_rw [Finset.mul_sum]

/-! ### Section 3: Combined Peano-kernel error reduction theorem -/

private lemma continuous_truncPeano {r : ℕ} (hr : 1 ≤ r) (a : ℝ) :
    Continuous (fun τ : ℝ ↦ if τ ≤ a then (a - τ) ^ r / (r.factorial : ℝ) else 0) := by
  rw [show (fun τ : ℝ ↦ if τ ≤ a then (a - τ) ^ r / (r.factorial : ℝ) else 0) =
      fun τ ↦ (max (a - τ) 0) ^ r / (r.factorial : ℝ) from funext fun τ ↦ by
    by_cases hle : τ ≤ a
    · simp [hle]
    · simp [hle, max_eq_right (sub_nonpos.mpr (le_of_not_ge hle)), zero_pow (by omega : r ≠ 0)]]
  fun_prop

/-- Reduction of the continuous-versus-discrete RKCQ step-endpoint error for `C^{r+1}` inputs
with vanishing derivatives of order `< r` at `0` to the weighted `L^1` vertical Bromwich integral
of `NumericalAnalysis.rkcqTransferError`. -/
theorem abs_opConv_sub_stepEndpoint_le_integral_transferError {s r m : ℕ} (hr : 1 ≤ r)
    (hmr : m ≤ r) {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {K : ℂ → ℂ} {σ₀ σ σ₂ σ₁ R C_K μ T_end h : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ) (hσ₂ : σ₀ < σ₂)
    (hσ₁ : σ₂ < σ₁) (hR0 : 0 < R) (hT_end : 0 < T_end) (hh : 0 < h)
    (hR_lt : R < Real.exp (-σ₂ * h)) (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hK_conj : ∀ w : ℂ, σ₀ < w.re → K (star w) = star (K w)) (hC_K : 0 ≤ C_K)
    (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ) (hm : μ + 2 ≤ (m : ℝ))
    (hspec : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.exp (-σ₂ * h)),
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ {w : ℂ | σ₀ < w.re})
    (hint : Integrable (fun y : ℝ ↦ ‖rkcqTransferError T K
        ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
        hK_diff h ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ /
      ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ (r + 1)))
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end))
    (hf0 : ∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0)
    {k : ℕ} (hk : ((k : ℝ) + 1) * h < T_end) :
    |iteratedDeriv m (fun y : ℝ ↦
        ∫ τ in (0 : ℝ)..y, bromwichHalfPlaneReal σ (fun s : ℂ ↦ K s / s ^ m) (y - τ) * f τ)
        (((k : ℝ) + 1) * h) -
      ∑ m' ∈ Finset.range (k + 1), T.stabilityAtInfinity ^ (k - m') *
        ∑ j : Fin s, (T.matrix⁻¹.transpose.mulVec T.weights) j *
          ∑ n ∈ Finset.range (m' + 1), ∑ l : Fin s, rkcqWeightReal T K
              ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
              hK_diff R h n j l * f (((m' - n : ℕ) : ℝ) * h + T.nodes l * h)| ≤
      (Real.exp (σ₁ * T_end) / (2 * Real.pi)) * (∫ y : ℝ, ‖rkcqTransferError T K
            ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
            hK_diff h ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ /
          ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ (r + 1)) *
        (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| + ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
            |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  let U : TopologicalSpace.Opens ℂ :=
    ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  let t : ℝ := ((k : ℝ) + 1) * h; have ht_pos : 0 < t := by positivity
  have hσ₁_gt : σ₀ < σ₁ := hσ₂.trans hσ₁; have hσ₁_pos : 0 < σ₁ := hσ₀.trans hσ₁_gt
  let z : ℝ → ℂ := fun y ↦ (σ₁ : ℂ) + (y : ℂ) * Complex.I
  let k_ker := bromwichHalfPlaneReal σ fun s : ℂ ↦ K s / s ^ m
  let c_r := iteratedDerivWithin r f (Set.Icc 0 T_end) 0
  let g := iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end)
  let Φ_cont := bromwichHalfPlaneReal σ₁ fun s : ℂ ↦ K s / s ^ (r + 1)
  let E := rkcqTransferError T K U hK_diff h
  let H : ℂ → ℂ := fun w ↦
    (Complex.exp (-w * h) / (1 - (T.stabilityAtInfinity : ℂ) * Complex.exp (-w * h))) *
      dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ
        (rkcqKernelSymbol T K U hK_diff h (Complex.exp (-w * h)) *ᵥ
          fun l : Fin s ↦ Complex.exp (w * (h : ℂ) * (T.nodes l : ℂ))))
  let Φ_disc : ℝ → ℝ := fun x ↦ (bromwichHalfPlane σ₁ (fun w : ℂ ↦ H w / w ^ (r + 1)) x).re
  let stepSum : (ℝ → ℝ) → ℝ := fun φ ↦
    ∑ m' ∈ Finset.range (k + 1), T.stabilityAtInfinity ^ (k - m') *
      ∑ j : Fin s, (T.matrix⁻¹.transpose.mulVec T.weights) j *
        ∑ n ∈ Finset.range (m' + 1), ∑ l : Fin s,
          rkcqWeightReal T K U hK_diff R h n j l * φ (((m' - n : ℕ) : ℝ) * h + T.nodes l * h)
  have hdec_m := hasHalfPlaneDecay_div_pow hσ₀ hK_diff hC_K hK_bound (d := 0) (by simpa using hm)
  have hdec_r : HasHalfPlaneDecay σ₀ 0 (fun s : ℂ ↦ K s / s ^ (r + 1)) :=
    hasHalfPlaneDecay_div_pow hσ₀ hK_diff hC_K hK_bound (by
      have : (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ r + 1)
      simp only [Nat.cast_zero, add_zero]; linarith)
  have hk_cont := continuous_bromwichHalfPlaneReal hdec_m hσ
  have hΦ_cont := continuous_bromwichHalfPlaneReal hdec_r hσ₁_gt
  have hud := uniqueDiffOn_Icc hT_end
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T_end := Set.Icc_subset_Icc_right hk.le
  have hf_nat : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Icc 0 T_end) := by simpa [Nat.cast_add] using hf
  have hg_cont := hf_nat.continuousOn_iteratedDerivWithin (m := r + 1) le_rfl hud
  have hcont_eq : iteratedDeriv m (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y, k_ker (y - τ) * f τ) t =
      c_r * Φ_cont t + ∫ τ in (0 : ℝ)..t, Φ_cont (t - τ) * g τ := by
    let q : ℝ → ℝ := fun x ↦ x ^ (r - m) / ((r - m).factorial : ℝ)
    rw [iteratedDeriv_volterraConv_eq hmr hT_end hk_cont hf hf0 ⟨ht_pos, hk⟩]
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u,
        k_ker (t - u) * (q (u - τ) * g τ)) volume 0 t := by
      have hcont_sub : ContinuousOn (fun u : ℝ ↦
          k_ker (t - u) * iteratedDerivWithin m f (Set.Icc 0 T_end) u -
            c_r * (k_ker (t - u) * q u)) (Set.uIcc 0 t) :=
        ((hk_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
          ((hf_nat.continuousOn_iteratedDerivWithin (m := m)
            (by exact_mod_cast (by omega : m ≤ r + 1)) hud).mono
            (by rw [Set.uIcc_of_le ht_pos.le]; exact hsub_t))).sub
          (by fun_prop : Continuous _).continuousOn
      exact (hcont_sub.congr fun u hu ↦ by
        rw [Set.uIcc_of_le ht_pos.le] at hu; dsimp only [q]
        rw [iteratedDerivWithin_eq_taylor_integral_of_vanish hmr hT_end hf hf0 (hsub_t hu),
          mul_add, ← intervalIntegral.integral_const_mul]; ring).intervalIntegrable
    rw [intervalIntegral.integral_congr (g := fun u ↦ c_r * (k_ker (t - u) * q u) +
          ∫ τ in (0 : ℝ)..u, k_ker (t - u) * (q (u - τ) * g τ)) fun u hu ↦ by
          rw [Set.uIcc_of_le ht_pos.le] at hu; dsimp only [q]
          rw [iteratedDerivWithin_eq_taylor_integral_of_vanish hmr hT_end hf hf0 (hsub_t hu),
            mul_add, ← intervalIntegral.integral_const_mul]; ring,
      intervalIntegral.integral_add ((by fun_prop : Continuous fun u : ℝ ↦
        c_r * (k_ker (t - u) * q u)).intervalIntegrable _ _) hint2]; congr 1
    · rw [intervalIntegral.integral_const_mul]
      exact congrArg (c_r * ·)
        (bromwichHalfPlaneReal_conv_pow_eq hσ₀ hσ hσ₁_gt hK_diff hC_K hK_bound hm hmr ht_pos.le)
    · rw [fubini_triangular_intervalIntegral ht_pos.le (h := fun u τ ↦
          k_ker (t - u) * (q (u - τ) * g τ))
        ((hk_cont.comp (continuous_const.sub continuous_fst)).continuousOn.mul
          ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ q (p.1 - p.2)).continuousOn.mul
            (hg_cont.comp continuousOn_snd fun p hp ↦ hsub_t hp.2)))]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht_pos.le] at hτ
      rw [show (∫ u in τ..t, k_ker (t - u) * (q (u - τ) * g τ)) =
          (∫ u in τ..t, k_ker (t - u) * q (u - τ)) * g τ by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
      congr 1
      have hshift := intervalIntegral.integral_comp_sub_right (fun w ↦ k_ker ((t - τ) - w) * q w)
        τ (a := τ) (b := t)
      simp only [sub_sub_sub_cancel_right, sub_self] at hshift; rw [hshift]
      exact bromwichHalfPlaneReal_conv_pow_eq hσ₀ hσ hσ₁_gt hK_diff hC_K hK_bound hm hmr
        (sub_nonneg.mpr hτ.2)
  let Pτ : ℝ → ℝ → ℝ := fun τ a ↦ if τ ≤ a then (a - τ) ^ r / (r.factorial : ℝ) else 0
  have hpeano_trunc : ∀ {a : ℝ}, 0 ≤ a → a ≤ t →
      (∫ τ in (0 : ℝ)..a, ((a - τ) ^ r / (r.factorial : ℝ)) * g τ) =
        ∫ τ in (0 : ℝ)..t, Pτ τ a * g τ := by
    intro a ha hat
    have hi : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ t →
        IntervalIntegrable (fun τ ↦ Pτ τ a * g τ) volume u v := fun hu huv hvt ↦
      ((continuous_truncPeano hr a).continuousOn.mul (hg_cont.mono (by
        rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hu (hvt.trans hk.le)))).intervalIntegrable
    symm; rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ha hat)
        (hi ha hat le_rfl),
      intervalIntegral.integral_congr (g := fun τ ↦ ((a - τ) ^ r / (r.factorial : ℝ)) * g τ)
        (fun τ hτ ↦ by rw [Set.uIcc_of_le ha] at hτ; simp [Pτ, hτ.2]),
      intervalIntegral.integral_of_le hat,
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [Pτ, not_le.mpr hτ.1],
      add_zero]
  let idx := (Finset.range (k + 1)).sigma fun m' ↦
    (Finset.univ : Finset (Fin s)) ×ˢ (Finset.range (m' + 1) ×ˢ (Finset.univ : Finset (Fin s)))
  let w_idx : (Σ _ : ℕ, Fin s × ℕ × Fin s) → ℝ := fun p ↦
    T.stabilityAtInfinity ^ (k - p.1) * (T.matrix⁻¹.transpose.mulVec T.weights) p.2.1 *
      rkcqWeightReal T K U hK_diff R h p.2.2.1 p.2.1 p.2.2.2
  let a_idx : (Σ _ : ℕ, Fin s × ℕ × Fin s) → ℝ := fun p ↦
    ((p.1 - p.2.2.1 : ℕ) : ℝ) * h + T.nodes p.2.2.2 * h
  have hstep_flat : ∀ φ : ℝ → ℝ, stepSum φ = ∑ p ∈ idx, w_idx p * φ (a_idx p) := fun φ ↦ by
    dsimp only [stepSum, idx, w_idx, a_idx]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_product, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdisc_eq : stepSum f = c_r * Φ_disc t + ∫ τ in (0 : ℝ)..t, Φ_disc (t - τ) * g τ := by
    have hf_step : stepSum f = ∑ p ∈ idx, w_idx p *
        (c_r * Pτ 0 (a_idx p) + ∫ τ in (0 : ℝ)..t, Pτ τ (a_idx p) * g τ) := by
      rw [hstep_flat]; refine Finset.sum_congr rfl fun p hp ↦ congrArg _ ?_
      simp only [idx, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hp
      have hmn_le : ((p.1 - p.2.2.1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Nat.sub_le p.1 p.2.2.1).trans (Nat.lt_succ_iff.mp hp.1)
      have ha0 : 0 ≤ a_idx p := by dsimp [a_idx]; nlinarith [(hnodes p.2.2.2).1]
      have hat : a_idx p ≤ t := by dsimp [a_idx, t]; nlinarith [(hnodes p.2.2.2).2]
      have htay := iteratedDerivWithin_eq_taylor_integral_of_vanish (Nat.zero_le r) hT_end hf hf0
        ⟨ha0, hat.trans hk.le⟩
      rw [iteratedDerivWithin_zero, Nat.sub_zero] at htay; dsimp only [Pτ]
      rw [htay, hpeano_trunc ha0 hat, ite_eq_left_iff.mpr (fun h ↦ (h ha0).elim), sub_zero]
    have hsplit : (∑ p ∈ idx, w_idx p *
          (c_r * Pτ 0 (a_idx p) + ∫ τ in (0 : ℝ)..t, Pτ τ (a_idx p) * g τ)) =
        c_r * stepSum (Pτ 0) + ∫ τ in (0 : ℝ)..t, stepSum (Pτ τ) * g τ := by
      simp_rw [mul_add, Finset.sum_add_distrib, hstep_flat, mul_left_comm _ c_r, ← Finset.mul_sum,
        ← intervalIntegral.integral_const_mul]
      have hint_p : ∀ p ∈ idx, IntervalIntegrable (fun τ ↦ w_idx p * (Pτ τ (a_idx p) * g τ))
          volume 0 t := fun p _ ↦ (((continuous_truncPeano hr (a_idx p)).continuousOn.mul
            (hg_cont.mono (by rw [Set.uIcc_of_le ht_pos.le]; exact hsub_t))).intervalIntegrable
            ).const_mul (w_idx p)
      rw [← intervalIntegral.integral_finsetSum hint_p]
      congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hf_step, hsplit, show stepSum (Pτ 0) = Φ_disc t by
      simpa only [sub_zero, Pτ] using rkcqStepEndpoint_peano_eq_bromwich hr hA hinf hnodes hσ₀
        hσ₂ hσ₁ hR0 hh hR_lt hK_diff hK_conj hspec k (le_refl (0 : ℝ))]
    congr 1; exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht_pos.le] at hτ
      exact congrArg (· * g τ) (rkcqStepEndpoint_peano_eq_bromwich hr hA hinf hnodes hσ₀ hσ₂ hσ₁
        hR0 hh hR_lt hK_diff hK_conj hspec k hτ.1)
  have hE_cont : Continuous (fun y : ℝ ↦ E (z y)) := by
    let r₁ := Real.exp (-σ₁ * h); let r₂ := Real.exp (-σ₂ * h)
    have hr₁_lt_r₂ : r₁ < r₂ := Real.exp_lt_exp.mpr (by nlinarith)
    have hr₂_lt_one : r₂ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hF_line : Continuous (fun y : ℝ ↦
        rkcqKernelSymbol T K U hK_diff h (Complex.exp (-z y * h))) :=
      ((differentiableOn_rkcqKernelSymbol (U := U) (h := h) hA hinf hK_diff Metric.isOpen_ball
        (Metric.ball_subset_ball hr₂_lt_one.le) fun w hw ↦
          hspec w (Metric.ball_subset_closedBall hw)).continuousOn.mono
        (Metric.sphere_subset_closedBall.trans
          (Metric.closedBall_subset_ball hr₁_lt_r₂))).comp_continuous (by fun_prop) fun y ↦ by
        rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp]; simp [r₁, z]
    rw [show (fun y : ℝ ↦ E (z y)) = fun y : ℝ ↦ K (z y) - H (z y) from
      funext fun y ↦ rkcqTransferError_def T K U hK_diff h _]
    refine (hK_diff.continuousOn.comp_continuous (by fun_prop)
      fun y ↦ by simpa [z] using hσ₁_gt).sub
      (((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-z y * h)).div (by fun_prop)
          fun y h0 ↦ ?_).mul
        (by simp_rw [dotProduct_mulVec_rkcq]; exact continuous_finsetSum Finset.univ fun l _ ↦
          ((rkcqRowCLM T l).continuous.comp hF_line).mul (by fun_prop)))
    have hnorm : ‖(T.stabilityAtInfinity : ℂ) * Complex.exp (-z y * h)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_exp,
        show (-z y * (h : ℂ)).re = -σ₁ * h by simp [z]]
      nlinarith [norm_nonneg T.stabilityAtInfinity, hr₁_lt_r₂.trans hr₂_lt_one]
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  let B : ℝ := (Real.exp (σ₁ * T_end) / (2 * Real.pi)) * ∫ y : ℝ, ‖E (z y)‖ / ‖z y‖ ^ (r + 1)
  have hdiff_brom : ∀ x ∈ Set.Icc 0 T_end, |Φ_cont x - Φ_disc x| ≤ B := fun x hx ↦ by
    have hv1 := hdec_r.verticalIntegrable_cexp_mul hσ₁_gt x
    have hvE : Complex.VerticalIntegrable
        (fun w : ℂ ↦ Complex.exp (w * (x : ℂ)) * (E w / w ^ (r + 1))) σ₁ :=
      (hint.const_mul (Real.exp (σ₁ * x))).mono'
        (((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (z y * (x : ℂ))).mul (hE_cont.div
          (by fun_prop) fun y ↦ pow_ne_zero _ (vertical_ne_zero hσ₁_pos y))).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_mul, norm_div, norm_pow, Complex.norm_exp]; dsimp only [E, U]; simp)
    have hv2 : Complex.VerticalIntegrable
        (fun w : ℂ ↦ Complex.exp (w * (x : ℂ)) * (H w / w ^ (r + 1))) σ₁ :=
      (hv1.sub hvE).congr (Eventually.of_forall fun y ↦ by
        dsimp only [Pi.sub_apply, E, H]; rw [rkcqTransferError_def]; ring)
    rw [show Φ_cont x - Φ_disc x = (bromwichHalfPlane σ₁ (fun w ↦ E w / w ^ (r + 1)) x).re by
      dsimp only [Φ_cont, Φ_disc]
      rw [bromwichHalfPlaneReal_def, ← Complex.sub_re, bromwichHalfPlane_def, bromwichHalfPlane_def,
        bromwichHalfPlane_def, ← verticalLineIntegral_sub hv1 hv2]
      exact congrArg Complex.re (verticalLineIntegral_congr fun y ↦ by
        dsimp only [E, H]; rw [rkcqTransferError_def]; ring)]
    calc |(bromwichHalfPlane σ₁ (fun w ↦ E w / w ^ (r + 1)) x).re|
        ≤ ‖bromwichHalfPlane σ₁ (fun w ↦ E w / w ^ (r + 1)) x‖ := Complex.abs_re_le_norm _
      _ ≤ (1 / (2 * Real.pi)) *
            ∫ y : ℝ, ‖Complex.exp (z y * (x : ℂ)) * (E (z y) / z y ^ (r + 1))‖ := by
          rw [bromwichHalfPlane_def, verticalLineIntegral_def, norm_mul, norm_div, norm_one,
            norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          gcongr; exact norm_integral_le_integral_norm _
      _ = (Real.exp (σ₁ * x) / (2 * Real.pi)) * ∫ y : ℝ, ‖E (z y)‖ / ‖z y‖ ^ (r + 1) := by
          simp_rw [norm_mul, norm_div, norm_pow, Complex.norm_exp,
            show ∀ y : ℝ, (z y * (x : ℂ)).re = σ₁ * x by intro y; simp [z], integral_const_mul]
          ring
      _ ≤ B := by
          dsimp only [B]
          have hint_nn : 0 ≤ ∫ y : ℝ, ‖E (z y)‖ / ‖z y‖ ^ (r + 1) :=
            integral_nonneg fun _ ↦ by positivity
          have hexp_le := Real.exp_le_exp.mpr (by nlinarith [hx.2] : σ₁ * x ≤ σ₁ * T_end)
          have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos; gcongr
  have hcont_disc : ContinuousOn (fun τ : ℝ ↦ Φ_disc (t - τ)) (Set.uIcc 0 t) :=
    (continuous_finsetSum idx fun p _ ↦ (continuous_const (y := w_idx p)).mul
      (continuous_truncPeano hr (a_idx p))).continuousOn.congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht_pos.le] at hτ
      change Φ_disc (t - τ) = ∑ p ∈ idx, w_idx p * Pτ τ (a_idx p); rw [← hstep_flat (Pτ τ)]
      exact (rkcqStepEndpoint_peano_eq_bromwich hr hA hinf hnodes hσ₀ hσ₂ hσ₁ hR0 hh hR_lt
        hK_diff hK_conj hspec k hτ.1).symm
  have hcont_Φ : ContinuousOn (fun τ : ℝ ↦ Φ_cont (t - τ)) (Set.uIcc 0 t) :=
    (hΦ_cont.comp (continuous_const.sub continuous_id)).continuousOn
  have hg_sub : ContinuousOn g (Set.uIcc 0 t) :=
    hg_cont.mono (by rw [Set.uIcc_of_le ht_pos.le]; exact hsub_t)
  change |iteratedDeriv m (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y, k_ker (y - τ) * f τ) t - stepSum f| ≤
    B * (|c_r| + ∫ τ in (0 : ℝ)..t, |g τ|)
  rw [show iteratedDeriv m (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y, k_ker (y - τ) * f τ) t - stepSum f =
      c_r * (Φ_cont t - Φ_disc t) + ∫ τ in (0 : ℝ)..t, (Φ_cont (t - τ) - Φ_disc (t - τ)) * g τ by
    rw [hcont_eq, hdisc_eq]
    have hsub_int := (intervalIntegral.integral_sub (μ := volume)
      (hcont_Φ.mul hg_sub).intervalIntegrable
      (hcont_disc.mul hg_sub).intervalIntegrable).symm.trans
      (intervalIntegral.integral_congr (g := fun τ ↦ (Φ_cont (t - τ) - Φ_disc (t - τ)) * g τ)
        fun τ _ ↦ by simp only [Pi.mul_apply]; ring)
    simp only [Pi.mul_apply] at hsub_int; linarith]
  have hterm_int_le : |∫ τ in (0 : ℝ)..t, (Φ_cont (t - τ) - Φ_disc (t - τ)) * g τ| ≤
      B * ∫ τ in (0 : ℝ)..t, |g τ| := by
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht_pos.le).trans
      (intervalIntegral.integral_mono_on ht_pos.le
        (show IntervalIntegrable (fun τ ↦ (Φ_cont (t - τ) - Φ_disc (t - τ)) * g τ) volume 0 t from
          ((hcont_Φ.sub hcont_disc).mul hg_sub).intervalIntegrable).norm
        (hg_sub.abs.intervalIntegrable.const_mul B) fun τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hdiff_brom (t - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1]⟩) (abs_nonneg _))
  calc |c_r * (Φ_cont t - Φ_disc t) + ∫ τ in (0 : ℝ)..t, (Φ_cont (t - τ) - Φ_disc (t - τ)) * g τ|
      ≤ B * |c_r| + B * ∫ τ in (0 : ℝ)..t, |g τ| := (abs_add_le _ _).trans (add_le_add (by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hdiff_brom t ⟨ht_pos.le, hk.le⟩) (abs_nonneg _))
          hterm_int_le)
    _ = B * (|c_r| + ∫ τ in (0 : ℝ)..t, |g τ|) := by ring

end PaperLib.NumericalAnalysis
