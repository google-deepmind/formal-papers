module

public import PaperLib.Analysis.PDE.KimuraDrift.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Smoothness and Classical Eigenvalue Identities for Kimura Eigenmodes

Hadamard division regularity on $[0, 1]$, Volterra bootstrap to $C^\infty([0, 1])$ smoothness up
to the degenerate boundary $\{0, 1\}$ for primal and dual Kimura eigenmodes, and classical
backward and forward eigenvalue identities.

## Main declarations

* `KimuraDrift.hasDerivWithinAt_intervalIntegral_Icc`,
  `KimuraDrift.contDiffOn_intervalIntegral_Icc`, `KimuraDrift.contDiffOn_Icc_of_cover`:
  boundary-aware fundamental theorem of calculus and overlapping-chart $C^k$ gluing on $[0, 1]$.
* `KimuraDrift.contDiffOn_hadamard_pow_Icc`: smoothness and explicit $k$-th derivative formula
  for the weighted Hadamard average $x \mapsto \int_0^1 s^m g(s x)\,ds$ on $[0, r]$.
* `KimuraDrift.eigenFluxConst`, `KimuraDrift.eigenFlux`, `KimuraDrift.eigenAlpha`:
  Sturm–Liouville flux $F_j$ and smooth dual eigenmode $\alpha_j \in C^\infty([0, 1])$ extending
  `eigenAlphaRaw η β j` across $x = 0$ and $x = 1$.
* `KimuraDrift.contDiffOn_eigenAlpha`, `KimuraDrift.contDiffOn_eigenFlux`,
  `KimuraDrift.contDiffOn_eigenEta`: boundary $C^\infty([0, 1])$ regularity of $\alpha_j$, $F_j$,
  and $\eta_j$.
* `KimuraDrift.kimuraBackwardOpWithin`, `KimuraDrift.kimuraBackwardOpWithin_eigenEta`,
  `KimuraDrift.kimuraForwardOp_eigenAlpha`: classical backward and forward eigenvalue identities
  $\mathcal{K}^* \eta_j = -\lambda_j \eta_j$ on $[0, 1]$ and
  $\mathcal{K} \alpha_j = \lambda_j \alpha_j$ on $(0, 1)$.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KimuraDrift

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff InnerProductSpace Interval

/-! ### Volterra bootstrap, Hadamard division, and $C^\infty([0, 1])$ eigenmode regularity -/

/-- Fundamental theorem of calculus for `HasDerivWithinAt` on a closed interval $[a, b]$. -/
theorem hasDerivWithinAt_intervalIntegral_Icc {a b c x : ℝ} (hab : a < b)
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    HasDerivWithinAt (fun u ↦ ∫ t in c..u, f t) (f x) (Icc a b) x := by
  have hii : IntervalIntegrable f volume c x :=
    (hf.mono (Set.uIcc_subset_Icc hc hx)).intervalIntegrable
  rcases eq_or_lt_of_le hx.1 with hxa_eq | hxa
  · rw [← hxa_eq] at hx hii ⊢
    have hmeas : StronglyMeasurableAtFilter f (𝓝[>] a) volume :=
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc a).filter_mono
        (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT hab))
    have hcont : ContinuousWithinAt f (Ioi a) a :=
      (hf a hx).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hii hmeas hcont).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
    · rw [hxb_eq] at hx hii ⊢
      have hmeas : StronglyMeasurableAtFilter f (𝓝[≤] b) volume :=
        (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc b).filter_mono
          (nhdsWithin_le_iff.2 (Icc_mem_nhdsLE hab))
      have hcont : ContinuousWithinAt f (Iic b) b :=
        (hf b hx).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hii hmeas hcont).mono
        Icc_subset_Iic_self
    · have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
        (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
          (by rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hxa hxb)])
      have hcont : ContinuousAt f x := (hf x hx).continuousAt (Icc_mem_nhds hxa hxb)
      exact (intervalIntegral.integral_hasDerivAt_right hii hmeas hcont).hasDerivWithinAt

/-- Gain of one derivative on $[a, b]$ under indefinite integration. -/
theorem contDiffOn_intervalIntegral_Icc {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Icc a b) {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiffOn ℝ n f (Icc a b)) :
    ContDiffOn ℝ (n + 1) (fun x ↦ ∫ t in c..x, f t) (Icc a b) := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hderiv : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun u ↦ ∫ t in c..u, f t) (f x) (Icc a b) x := fun x hx ↦
    hasDerivWithinAt_intervalIntegral_Icc hab hc hx hf.continuousOn
  rw [contDiffOn_succ_iff_derivWithin huniq]
  refine ⟨fun x hx ↦ (hderiv x hx).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  exact hf.congr fun x hx ↦ (hderiv x hx).derivWithin (huniq x hx)

/-- Gluing `ContDiffOn` across the overlapping cover $[0, 3/4] \cup [1/4, 1] = [0, 1]$. -/
theorem contDiffOn_Icc_of_cover {f : ℝ → ℝ} {n : ℕ∞}
    (hL : ContDiffOn ℝ n f (Icc (0 : ℝ) (3 / 4)))
    (hR : ContDiffOn ℝ n f (Icc (1 / 4 : ℝ) 1)) :
    ContDiffOn ℝ n f (Icc (0 : ℝ) 1) := by
  intro x hx
  by_cases h1 : x < 3 / 4
  · refine (hL x ⟨hx.1, h1.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1), self_mem_nhdsWithin] with y hy1 hy2
    exact ⟨hy2.1, hy1.le⟩
  · have h2 : 1 / 4 < x := by linarith
    refine (hR x ⟨h2.le, hx.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h2), self_mem_nhdsWithin] with y hy1 hy2
    exact ⟨hy1.le, hy2.2⟩

private theorem mul_integral_hadamard_eq (g : ℝ → ℝ) (x : ℝ) :
    x * ∫ s in (0 : ℝ)..1, g (s * x) = ∫ t in (0 : ℝ)..x, g t := by
  have := intervalIntegral.smul_integral_comp_mul_right g x (a := (0 : ℝ)) (b := 1)
  simpa only [smul_eq_mul, zero_mul, one_mul] using this

private theorem hasDerivWithinAt_hadamard_pow_Icc {r : ℝ} (hr0 : 0 < r) (m : ℕ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 r)) {x : ℝ} (hx : x ∈ Icc 0 r) :
    HasDerivWithinAt (fun y ↦ ∫ s in (0 : ℝ)..1, s ^ m * g (s * y))
      (∫ s in (0 : ℝ)..1, s ^ (m + 1) * derivWithin g (Icc 0 r) (s * x)) (Icc 0 r) x := by
  set g' := derivWithin g (Icc 0 r)
  have hg'_cont : ContinuousOn g' (Icc 0 r) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hr0)).1 hg |>.2
  have hg_diff : ∀ z ∈ Icc 0 r, HasDerivWithinAt g (g' z) (Icc 0 r) z := fun z hz ↦
    (hg.differentiableOn one_ne_zero z hz).hasDerivWithinAt
  have hmaps : ∀ y ∈ Icc 0 r, ∀ s ∈ Icc (0 : ℝ) 1, s * y ∈ Icc 0 r := fun y hy s hs ↦
    ⟨mul_nonneg hs.1 hy.1, by nlinarith [hs.1, hs.2, hy.1, hy.2]⟩
  have huc : UniformContinuousOn g' (Icc 0 r) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg'_cont
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun y hy_dist ⟨hy, hy_ne⟩ ↦ ?_⟩
  have hint_g : ∀ z ∈ Icc 0 r, IntervalIntegrable (fun s ↦ s ^ m * g (s * z)) volume 0 1 :=
    fun z hz ↦ ((continuousOn_pow m).mul (hg.continuousOn.comp
      (continuous_id.mul continuous_const).continuousOn
      fun s hs ↦ hmaps z hz s hs)).intervalIntegrable_of_Icc zero_le_one
  have hint_d : IntervalIntegrable (fun s ↦ s ^ (m + 1) * g' (s * x)) volume 0 1 :=
    ((continuousOn_pow (m + 1)).mul (hg'_cont.comp (continuous_id.mul continuous_const).continuousOn
      fun s hs ↦ hmaps x hx s hs)).intervalIntegrable_of_Icc zero_le_one
  rw [slope_def_field, Real.dist_eq, ← intervalIntegral.integral_sub (hint_g y hy) (hint_g x hx),
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub
      (((hint_g y hy).sub (hint_g x hx)).div_const _) hint_d]
  have hmvt_ord : ∀ {a b : ℝ}, a < b → Icc a b ⊆ Icc 0 r →
      ∃ c ∈ Icc a b, g b - g a = g' c * (b - a) := fun {a b} hab hsub ↦ by
    have hdiff_Ioo : ∀ z ∈ Ioo a b, HasDerivAt g (g' z) z := fun z hz ↦
      (hg_diff z (hsub (Ioo_subset_Icc_self hz))).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt (hsub (left_mem_Icc.2 hab.le)).1 hz.1)
          (lt_of_lt_of_le hz.2 (hsub (right_mem_Icc.2 hab.le)).2))
    obtain ⟨c, hcI, hc⟩ := exists_deriv_eq_slope g hab (hg.continuousOn.mono hsub)
      (fun z hz ↦ (hdiff_Ioo z hz).differentiableAt.differentiableWithinAt)
    refine ⟨c, Ioo_subset_Icc_self hcI, ?_⟩
    rw [← (hdiff_Ioo c hcI).deriv, (eq_div_iff (sub_ne_zero.2 hab.ne')).1 hc]
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      |(s ^ m * g (s * y) - s ^ m * g (s * x)) / (y - x) - s ^ (m + 1) * g' (s * x)| ≤ ε / 2 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp; linarith
    · have hne : s * y ≠ s * x := fun heq ↦ hy_ne (mul_left_cancel₀ hs_pos.ne' heq)
      have hseg : uIcc (s * x) (s * y) ⊆ Icc 0 r :=
        Set.uIcc_subset_Icc (hmaps x hx s hs) (hmaps y hy s hs)
      have hmvt : ∃ c ∈ uIcc (s * x) (s * y), g (s * y) - g (s * x) = g' c * (s * y - s * x) := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨c, hc, hce⟩ := hmvt_ord hlt (by rwa [uIcc_of_ge hlt.le] at hseg)
          exact ⟨c, by rwa [uIcc_of_ge hlt.le], by linarith⟩
        · obtain ⟨c, hc, hce⟩ := hmvt_ord hlt (by rwa [uIcc_of_le hlt.le] at hseg)
          exact ⟨c, by rwa [uIcc_of_le hlt.le], hce⟩
      obtain ⟨c, hc_seg, hce⟩ := hmvt
      have hcdist : dist c (s * x) < δ := by
        rw [Real.dist_eq] at hy_dist ⊢
        have hc_le : |c - s * x| ≤ |s * y - s * x| := by
          rw [Set.mem_uIcc] at hc_seg
          rcases hc_seg with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (by linarith)]; linarith
        calc |c - s * x| ≤ |s * y - s * x| := hc_le
          _ = s * |y - x| := by rw [← mul_sub, abs_mul, abs_of_pos hs_pos]
          _ ≤ 1 * |y - x| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
          _ = |y - x| := one_mul _
          _ < δ := hy_dist
      have huc_c := hδ_uc c (hseg hc_seg) (s * x) (hmaps x hx s hs) hcdist
      rw [Real.dist_eq] at huc_c
      have hval : (s ^ m * g (s * y) - s ^ m * g (s * x)) / (y - x) - s ^ (m + 1) * g' (s * x) =
          s ^ (m + 1) * (g' c - g' (s * x)) := by
        have hsub_ne : y - x ≠ 0 := sub_ne_zero.2 hy_ne
        have h1 : s ^ m * g (s * y) - s ^ m * g (s * x) = s ^ m * (g' c * (s * y - s * x)) := by
          rw [← mul_sub, hce]
        rw [h1, pow_succ]
        field_simp [hsub_ne]
      rw [hval, abs_mul, abs_of_pos (pow_pos hs_pos _)]
      calc s ^ (m + 1) * |g' c - g' (s * x)| ≤ 1 * (ε / 2) :=
            mul_le_mul (pow_le_one₀ hs.1 hs.2) huc_c.le (abs_nonneg _) zero_le_one
        _ = ε / 2 := one_mul _
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ (s ^ m * g (s * y) - s ^ m * g (s * x)) / (y - x) - s ^ (m + 1) * g' (s * x))
    (C := ε / 2) (fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      simpa only [Real.norm_eq_abs] using hpt s ⟨hs.1.le, hs.2⟩)
  rw [Real.norm_eq_abs] at hnorm_le
  have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h1, mul_one] at hnorm_le
  linarith

private theorem continuousOn_hadamard_pow_Icc {r : ℝ} (m : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 r)) :
    ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..1, s ^ m * g (s * x)) (Icc 0 r) := by
  rcases lt_or_ge r 0 with hr_neg | hr0
  · intro _ hx; exact absurd (hx.1.trans hx.2) (not_le.2 hr_neg)
  have hne : (Icc (0 : ℝ) r).Nonempty := ⟨0, left_mem_Icc.2 hr0⟩
  obtain ⟨zmax, _, hzmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.norm
  set B := ‖g zmax‖
  have hmaps : ∀ y ∈ Icc 0 r, ∀ s ∈ Icc (0 : ℝ) 1, s * y ∈ Icc 0 r := fun y hy s hs ↦
    ⟨mul_nonneg hs.1 hy.1, by nlinarith [hs.1, hs.2, hy.1, hy.2]⟩
  intro x hx
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hcont : ContinuousOn (fun s ↦ s ^ m * g (s * y)) (Icc (0 : ℝ) 1) :=
      (continuousOn_pow m).mul (hg.comp (continuous_id.mul continuous_const).continuousOn
        fun s hs ↦ hmaps y hy s hs)
    rw [uIoc_of_le zero_le_one]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine ae_of_all _ fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs'.1 _)]
    calc s ^ m * ‖g (s * y)‖ ≤ 1 * B :=
          mul_le_mul (pow_le_one₀ hs'.1 hs'.2) (hzmax (hmaps y hy s hs'))
            (norm_nonneg _) zero_le_one
      _ = B := one_mul _
  · refine ae_of_all _ fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    exact continuousWithinAt_const.mul ((hg (s * x) (hmaps x hx s hs')).comp
      (continuous_const.mul continuous_id).continuousWithinAt
      fun y hy ↦ hmaps y hy s hs')

/-- Smoothness and explicit $k$-th derivative formula for the weighted Hadamard average
$x \mapsto \int_0^1 s^m g(s x)\,ds$ on $[0, r]$. -/
theorem contDiffOn_hadamard_pow_Icc {r : ℝ} (hr0 : 0 < r) :
    ∀ (k m : ℕ) {g : ℝ → ℝ}, ContDiffOn ℝ k g (Icc 0 r) →
      ContDiffOn ℝ k (fun x ↦ ∫ s in (0 : ℝ)..1, s ^ m * g (s * x)) (Icc 0 r) ∧
      ∀ x ∈ Icc 0 r,
        iteratedDerivWithin k (fun y ↦ ∫ s in (0 : ℝ)..1, s ^ m * g (s * y)) (Icc 0 r) x =
          ∫ s in (0 : ℝ)..1, s ^ (m + k) * iteratedDerivWithin k g (Icc 0 r) (s * x) := by
  intro k
  induction k with
  | zero =>
    intro m g hg
    refine ⟨contDiffOn_zero.2 (continuousOn_hadamard_pow_Icc m (contDiffOn_zero.1 hg)),
      fun _ _ ↦ by simp [iteratedDerivWithin_zero]⟩
  | succ k ih =>
    intro m g hg
    have huniq : UniqueDiffOn ℝ (Icc 0 r) := uniqueDiffOn_Icc hr0
    have hg1 : ContDiffOn ℝ 1 g (Icc 0 r) := hg.of_le (by exact_mod_cast Nat.succ_pos k)
    have hg'_cd : ContDiffOn ℝ k (derivWithin g (Icc 0 r)) (Icc 0 r) :=
      hg.derivWithin huniq (by norm_cast)
    obtain ⟨hih_cd, hih_eq⟩ := ih (m + 1) hg'_cd
    have hd_eq : ∀ x ∈ Icc 0 r,
        derivWithin (fun y ↦ ∫ s in (0 : ℝ)..1, s ^ m * g (s * y)) (Icc 0 r) x =
          ∫ s in (0 : ℝ)..1, s ^ (m + 1) * derivWithin g (Icc 0 r) (s * x) := fun x hx ↦
      (hasDerivWithinAt_hadamard_pow_Icc hr0 m hg1 hx).derivWithin (huniq x hx)
    refine ⟨?_, ?_⟩
    · rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin huniq]
      refine ⟨fun x hx ↦ (hasDerivWithinAt_hadamard_pow_Icc hr0 m hg1 hx).differentiableWithinAt,
        fun h ↦ by simp at h, hih_cd.congr hd_eq⟩
    · intro x hx
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hd_eq hx, hih_eq x hx]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [show m + 1 + k = m + (k + 1) by omega, iteratedDerivWithin_succ']

/-- Flux constant $c_j = e^{-U(0)} \eta_j'(0)$ from the weak-to-classical Volterra identity. -/
def eigenFluxConst (η β : ℝ) (j : ℕ) : ℝ :=
  (exists_const_ae_eq_exp_neg_potential_mul_gradient_eigenEtaV η β j).choose

/-- Continuous Sturm–Liouville flux $F_j(x) = c_j - \lambda_j \int_0^x \alpha_j^{\mathrm{raw}}$. -/
def eigenFlux (η β : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  eigenFluxConst η β j - kimuraEigenval η β j * ∫ y in (0 : ℝ)..x, eigenAlphaRaw η β j y

lemma eigenFlux_def (η β : ℝ) (j : ℕ) (x : ℝ) :
    eigenFlux η β j x =
      eigenFluxConst η β j - kimuraEigenval η β j * ∫ y in (0 : ℝ)..x, eigenAlphaRaw η β j y :=
  rfl

@[simp]
lemma eigenFlux_zero (η β : ℝ) (j : ℕ) : eigenFlux η β j 0 = eigenFluxConst η β j := by
  simp [eigenFlux]

private theorem ae_eq_eigenFlux (η β : ℝ) (j : ℕ) :
    (fun x ↦ Real.exp (-kimuraPotential η β x) *
      TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12) x)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] eigenFlux η β j :=
  (exists_const_ae_eq_exp_neg_potential_mul_gradient_eigenEtaV η β j).choose_spec

/-- Continuity of `eigenFlux η β j` on $[0, 1]$. -/
theorem continuousOn_eigenFlux (η β : ℝ) (j : ℕ) :
    ContinuousOn (eigenFlux η β j) (Icc (0 : ℝ) 1) := by
  have hα_ii : IntervalIntegrable (eigenAlphaRaw η β j) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrableOn_eigenAlphaRaw η β j)
  have hprim : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, eigenAlphaRaw η β j y) (Icc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hα_ii left_mem_uIcc
  exact continuousOn_const.sub (continuousOn_const.mul hprim)

/-- Integral representation $\eta_j(x) = \int_0^x e^{U(z)} F_j(z)\,dz$ on $[0, 1]$. -/
theorem eigenEta_eq_integral_exp_mul_eigenFlux (η β : ℝ) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    eigenEta η β j x = ∫ z in (0 : ℝ)..x, Real.exp (kimuraPotential η β z) * eigenFlux η β j z := by
  rw [eigenEta_def, kimuraContRep_eq_integral_gradient (eigenEtaV η β j) hx]
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2)
    (ae_eq_eigenFlux η β j)
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [← hz, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private theorem eigenEta_eq_neg_integral_exp_mul_eigenFlux (η β : ℝ) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    eigenEta η β j x =
      -(∫ z in x..(1 : ℝ), Real.exp (kimuraPotential η β z) * eigenFlux η β j z) := by
  have hcont : ContinuousOn (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
      (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn.mul
      (continuousOn_eigenFlux η β j)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1)
    ((hcont.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc (μ := volume) hx.2)
  have h0 : ∫ z in (0 : ℝ)..1, Real.exp (kimuraPotential η β z) * eigenFlux η β j z = 0 := by
    rw [← eigenEta_eq_integral_exp_mul_eigenFlux η β j (right_mem_Icc.2 zero_le_one),
      eigenEta_one η β j]
  rw [eigenEta_eq_integral_exp_mul_eigenFlux η β j hx]; linarith

/-- Boundary derivative formula $\eta_j'(x) = e^{U(x)} F_j(x)$ on $[0, 1]$. -/
theorem hasDerivWithinAt_eigenEta (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (eigenEta η β j)
      (Real.exp (kimuraPotential η β x) * eigenFlux η β j x) (Icc (0 : ℝ) 1) x := by
  have hcont : ContinuousOn (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
      (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn.mul
      (continuousOn_eigenFlux η β j)
  exact (hasDerivWithinAt_intervalIntegral_Icc zero_lt_one (left_mem_Icc.2 zero_le_one) hx
    hcont).congr (fun _ hy ↦ eigenEta_eq_integral_exp_mul_eigenFlux η β j hy)
    (eigenEta_eq_integral_exp_mul_eigenFlux η β j hx)

lemma derivWithin_eigenEta (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1) x =
      Real.exp (kimuraPotential η β x) * eigenFlux η β j x :=
  (hasDerivWithinAt_eigenEta η β j hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Smooth dual eigenmode $\alpha_j \in C^\infty([0, 1])$ extending `eigenAlphaRaw η β j` across
$x = 0$ and $x = 1$ via Hadamard division of $x(1 - x)$. -/
def eigenAlpha (η β : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then
    (Real.exp (kimuraPotential η β x) * (1 - x))⁻¹ *
      ∫ s in (0 : ℝ)..1, Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x)
  else
    -(Real.exp (kimuraPotential η β x) * x)⁻¹ *
      ∫ s in (0 : ℝ)..1,
        Real.exp (kimuraPotential η β (1 - s * (1 - x))) * eigenFlux η β j (1 - s * (1 - x))

private theorem hadamard_left_eigenEta (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x * ∫ s in (0 : ℝ)..1, Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x) =
      eigenEta η β j x := by
  rw [mul_integral_hadamard_eq (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z) x,
    ← eigenEta_eq_integral_exp_mul_eigenFlux η β j hx]

private theorem hadamard_right_eigenEta (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - x) * ∫ s in (0 : ℝ)..1,
      Real.exp (kimuraPotential η β (1 - s * (1 - x))) * eigenFlux η β j (1 - s * (1 - x)) =
      -eigenEta η β j x := by
  have hsub := intervalIntegral.smul_integral_comp_mul_right
    (fun t ↦ Real.exp (kimuraPotential η β (1 - t)) * eigenFlux η β j (1 - t)) (1 - x)
    (a := (0 : ℝ)) (b := 1)
  simp only [smul_eq_mul, zero_mul, one_mul] at hsub
  rw [hsub, intervalIntegral.integral_comp_sub_left
    (fun t ↦ Real.exp (kimuraPotential η β t) * eigenFlux η β j t) 1]
  simp only [sub_zero, sub_sub_cancel]
  rw [eigenEta_eq_neg_integral_exp_mul_eigenFlux η β j hx, neg_neg]

/-- Left Hadamard representation of `eigenAlpha η β j` on $[0, 3/4]$. -/
theorem eigenAlpha_eq_left (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (3 / 4)) :
    eigenAlpha η β j x =
      (Real.exp (kimuraPotential η β x) * (1 - x))⁻¹ *
        ∫ s in (0 : ℝ)..1, Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x) := by
  unfold eigenAlpha
  split_ifs with hle
  · rfl
  · have hx0 : 0 < x := by linarith
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have he : 0 < Real.exp (kimuraPotential η β x) := Real.exp_pos _
    have hLval : ∫ s in (0 : ℝ)..1,
        Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x) =
        eigenEta η β j x / x :=
      eq_div_of_mul_eq hx0.ne' (by linarith [hadamard_left_eigenEta η β j hxI])
    have hRval : ∫ s in (0 : ℝ)..1,
        Real.exp (kimuraPotential η β (1 - s * (1 - x))) * eigenFlux η β j (1 - s * (1 - x)) =
        -eigenEta η β j x / (1 - x) :=
      eq_div_of_mul_eq h1x.ne' (by linarith [hadamard_right_eigenEta η β j hxI])
    rw [hLval, hRval]
    field_simp [hx0.ne', h1x.ne', he.ne']

/-- Right Hadamard representation of `eigenAlpha η β j` on $[1/4, 1]$. -/
theorem eigenAlpha_eq_right (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) 1) :
    eigenAlpha η β j x =
      -(Real.exp (kimuraPotential η β x) * x)⁻¹ *
        ∫ s in (0 : ℝ)..1,
          Real.exp (kimuraPotential η β (1 - s * (1 - x))) * eigenFlux η β j (1 - s * (1 - x)) := by
  unfold eigenAlpha
  split_ifs with hle
  · have hx0 : 0 < x := by linarith [hx.1]
    have h1x : 0 < 1 - x := by linarith
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have he : 0 < Real.exp (kimuraPotential η β x) := Real.exp_pos _
    have hLval : ∫ s in (0 : ℝ)..1,
        Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x) =
        eigenEta η β j x / x :=
      eq_div_of_mul_eq hx0.ne' (by linarith [hadamard_left_eigenEta η β j hxI])
    have hRval : ∫ s in (0 : ℝ)..1,
        Real.exp (kimuraPotential η β (1 - s * (1 - x))) * eigenFlux η β j (1 - s * (1 - x)) =
        -eigenEta η β j x / (1 - x) :=
      eq_div_of_mul_eq h1x.ne' (by linarith [hadamard_right_eigenEta η β j hxI])
    rw [hLval, hRval]
    field_simp [hx0.ne', h1x.ne', he.ne']
  · rfl

/-- Agreement of `eigenAlpha η β j` with `eigenAlphaRaw η β j` on $(0, 1)$. -/
theorem eigenAlpha_eq_raw (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    eigenAlpha η β j x = eigenAlphaRaw η β j x := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have he : 0 < Real.exp (kimuraPotential η β x) := Real.exp_pos _
  rw [eigenAlphaRaw_def, kimuraWeight_def, kimuraDiffCoeff_apply, Real.exp_neg]
  by_cases hle : x ≤ 1 / 2
  · rw [eigenAlpha_eq_left η β j ⟨hx.1.le, by linarith⟩]
    have h2 : ∫ s in (0 : ℝ)..1,
        Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x) =
        eigenEta η β j x / x :=
      eq_div_of_mul_eq hx0.ne' (by linarith [hadamard_left_eigenEta η β j hxI])
    rw [h2]; field_simp [hx0.ne', h1x.ne', he.ne']
  · rw [eigenAlpha_eq_right η β j ⟨by linarith, hx.2.le⟩]
    have h2 : ∫ s in (0 : ℝ)..1,
        Real.exp (kimuraPotential η β (1 - s * (1 - x))) * eigenFlux η β j (1 - s * (1 - x)) =
        -eigenEta η β j x / (1 - x) :=
      eq_div_of_mul_eq h1x.ne' (by linarith [hadamard_right_eigenEta η β j hxI])
    rw [h2]; field_simp [hx0.ne', h1x.ne', he.ne']

/-- Conjugation relation $a(x) \alpha_j(x) = e^{-U(x)} \eta_j(x)$ on $[0, 1]$. -/
theorem kimuraDiffCoeff_mul_eigenAlpha (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraDiffCoeff x * eigenAlpha η β j x =
      Real.exp (-kimuraPotential η β x) * eigenEta η β j x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp
  rw [eigenAlpha_eq_raw η β j ⟨hx0, hx1⟩, eigenAlphaRaw_def, kimuraWeight_def]
  have hθp : kimuraDiffCoeff x ≠ 0 := (kimuraDiffCoeff_pos ⟨hx0, hx1⟩).ne'
  field_simp [hθp]

/-- Integral representation $F_j(x) = c_j - \lambda_j \int_0^x \alpha_j(y)\,dy$ on $[0, 1]$. -/
theorem eigenFlux_eq_integral_eigenAlpha (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    eigenFlux η β j x = eigenFluxConst η β j - kimuraEigenval η β j *
      ∫ y in (0 : ℝ)..x, eigenAlpha η β j y := by
  rw [eigenFlux_def]
  congr 2
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hy ↦
    (eigenAlpha_eq_raw η β j ⟨hy.1, hy.2.trans_le hx.2⟩).symm

private theorem contDiffOn_eigenAlpha_nat (η β : ℝ) (j : ℕ) :
    ∀ k : ℕ, ContDiffOn ℝ k (eigenAlpha η β j) (Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ k (eigenFlux η β j) (Icc (0 : ℝ) 1) := by
  have hexpU : ContDiffOn ℝ ∞ (fun z ↦ Real.exp (kimuraPotential η β z)) (Icc (0 : ℝ) 1) :=
    (contDiff_kimuraPotential η β).exp.contDiffOn
  have hDL_inv : ContDiffOn ℝ ∞ (fun x ↦ (Real.exp (kimuraPotential η β x) * (1 - x))⁻¹)
      (Icc (0 : ℝ) (3 / 4)) :=
    ((hexpU.mono (Icc_subset_Icc_right (by norm_num))).mul
      (contDiffOn_const.sub contDiffOn_id)).inv
      fun x hx ↦ by dsimp only [id]; exact (mul_pos (Real.exp_pos _) (by linarith [hx.2])).ne'
  have hDR_inv : ContDiffOn ℝ ∞ (fun x ↦ -(Real.exp (kimuraPotential η β x) * x)⁻¹)
      (Icc (1 / 4 : ℝ) 1) :=
    (((hexpU.mono (Icc_subset_Icc_left (by norm_num))).mul contDiffOn_id).inv
      fun x hx ↦ by dsimp only [id]; exact (mul_pos (Real.exp_pos _) (by linarith [hx.1])).ne').neg
  have hstep : ∀ (k : ℕ), ContDiffOn ℝ k (eigenFlux η β j) (Icc (0 : ℝ) 1) →
      ContDiffOn ℝ k (eigenAlpha η β j) (Icc (0 : ℝ) 1) := fun k hF ↦ by
    have hg : ContDiffOn ℝ k (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
        (Icc (0 : ℝ) 1) :=
      (hexpU.of_le (by simp)).mul hF
    have hL : ContDiffOn ℝ k (eigenAlpha η β j) (Icc (0 : ℝ) (3 / 4)) := by
      have hH := (contDiffOn_hadamard_pow_Icc (by norm_num : (0 : ℝ) < 3 / 4) k 0
        (hg.mono (Icc_subset_Icc_right (by norm_num)))).1
      exact ((hDL_inv.of_le (by simp)).mul (hH.congr fun _ _ ↦ by simp)).congr
        fun _ hx ↦ eigenAlpha_eq_left η β j hx
    have hR : ContDiffOn ℝ k (eigenAlpha η β j) (Icc (1 / 4 : ℝ) 1) := by
      let gR : ℝ → ℝ := fun t ↦ Real.exp (kimuraPotential η β (1 - t)) * eigenFlux η β j (1 - t)
      have hgR : ContDiffOn ℝ k gR (Icc (0 : ℝ) (3 / 4)) :=
        hg.comp (contDiffOn_const (c := (1 : ℝ)).sub contDiffOn_id) fun _ ht ↦
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hHR : ContDiffOn ℝ k (fun t ↦ ∫ s in (0 : ℝ)..1, gR (s * t)) (Icc (0 : ℝ) (3 / 4)) :=
        (contDiffOn_hadamard_pow_Icc (by norm_num : (0 : ℝ) < 3 / 4) k 0 hgR).1.congr
          fun _ _ ↦ by simp
      have hcomp : ContDiffOn ℝ k (fun x ↦ ∫ s in (0 : ℝ)..1, gR (s * (1 - x)))
          (Icc (1 / 4 : ℝ) 1) :=
        hHR.comp (contDiffOn_const (c := (1 : ℝ)).sub contDiffOn_id) fun _ hx ↦
          ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact ((hDR_inv.of_le (by simp)).mul hcomp).congr fun _ hx ↦ eigenAlpha_eq_right η β j hx
    exact contDiffOn_Icc_of_cover hL hR
  intro k
  induction k with
  | zero =>
    have hF0 : ContDiffOn ℝ (0 : ℕ) (eigenFlux η β j) (Icc (0 : ℝ) 1) :=
      contDiffOn_zero.2 (continuousOn_eigenFlux η β j)
    exact ⟨hstep 0 hF0, hF0⟩
  | succ k ih =>
    have hF_succ : ContDiffOn ℝ (k + 1 : ℕ) (eigenFlux η β j) (Icc (0 : ℝ) 1) := by
      have hint := contDiffOn_intervalIntegral_Icc (n := (k : ℕ)) zero_lt_one
        (left_mem_Icc.2 zero_le_one) ih.1
      have h1 : ContDiffOn ℝ (k + 1 : ℕ)
          (fun x ↦ eigenFluxConst η β j - kimuraEigenval η β j *
            ∫ y in (0 : ℝ)..x, eigenAlpha η β j y) (Icc (0 : ℝ) 1) :=
        contDiffOn_const.sub (contDiffOn_const.mul (by simpa using hint))
      exact h1.congr fun _ hx ↦ eigenFlux_eq_integral_eigenAlpha η β j hx
    exact ⟨hstep (k + 1) hF_succ, hF_succ⟩

/-- Boundary $C^\infty([0, 1])$ smoothness of `eigenAlpha η β j`. -/
theorem contDiffOn_eigenAlpha (η β : ℝ) (j : ℕ) :
    ContDiffOn ℝ ∞ (eigenAlpha η β j) (Icc (0 : ℝ) 1) :=
  contDiffOn_infty.2 fun k ↦ (contDiffOn_eigenAlpha_nat η β j k).1

/-- Boundary $C^\infty([0, 1])$ smoothness of `eigenFlux η β j`. -/
theorem contDiffOn_eigenFlux (η β : ℝ) (j : ℕ) :
    ContDiffOn ℝ ∞ (eigenFlux η β j) (Icc (0 : ℝ) 1) :=
  contDiffOn_infty.2 fun k ↦ (contDiffOn_eigenAlpha_nat η β j k).2

/-- Boundary $C^\infty([0, 1])$ smoothness of `eigenEta η β j`. -/
theorem contDiffOn_eigenEta (η β : ℝ) (j : ℕ) :
    ContDiffOn ℝ ∞ (eigenEta η β j) (Icc (0 : ℝ) 1) := by
  refine contDiffOn_infty.2 fun k ↦ ?_
  have hg : ContDiffOn ℝ (k : ℕ)
      (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z) (Icc (0 : ℝ) 1) :=
    (contDiff_kimuraPotential η β (n := k)).exp.contDiffOn.mul
      ((contDiffOn_eigenFlux η β j).of_le (by simp))
  have hint := contDiffOn_intervalIntegral_Icc (n := (k : ℕ)) zero_lt_one
    (left_mem_Icc.2 zero_le_one) hg
  exact (hint.of_le (by norm_cast; exact Nat.le_succ k)).congr fun _ hx ↦
    eigenEta_eq_integral_exp_mul_eigenFlux η β j hx

/-- Derivative of `eigenFlux η β j` on $[0, 1]$: $F_j'(x) = -\lambda_j \alpha_j(x)$. -/
theorem hasDerivWithinAt_eigenFlux (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (eigenFlux η β j) (-kimuraEigenval η β j * eigenAlpha η β j x)
      (Icc (0 : ℝ) 1) x := by
  have hd := (hasDerivWithinAt_intervalIntegral_Icc zero_lt_one (left_mem_Icc.2 zero_le_one) hx
    (contDiffOn_eigenAlpha η β j).continuousOn).const_mul (kimuraEigenval η β j)
  have hd2 := (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (eigenFluxConst η β j)).sub hd
  rw [zero_sub, ← neg_mul] at hd2
  exact hd2.congr (fun _ hy ↦ eigenFlux_eq_integral_eigenAlpha η β j hy)
    (eigenFlux_eq_integral_eigenAlpha η β j hx)

/-! ### Classical backward and forward eigenvalue identities -/

/-- Boundary-aware backward Kolmogorov operator on $[0, 1]$ using `derivWithin` on $[0, 1]$. -/
def kimuraBackwardOpWithin (η β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  kimuraDiffCoeff x * derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x +
    kimuraSelectionDrift η β x * derivWithin f (Icc (0 : ℝ) 1) x

lemma kimuraBackwardOpWithin_def (η β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    kimuraBackwardOpWithin η β f x =
      kimuraDiffCoeff x * derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x +
        kimuraSelectionDrift η β x * derivWithin f (Icc (0 : ℝ) 1) x := rfl

/-- Agreement of `kimuraBackwardOpWithin η β` with `kimuraBackwardOp (kimuraSelectionDrift η β)`
on the open interval $(0, 1)$. -/
theorem kimuraBackwardOpWithin_eq_on_Ioo (η β : ℝ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    kimuraBackwardOpWithin η β f x = kimuraBackwardOp (kimuraSelectionDrift η β) f x := by
  have h1 : derivWithin f (Icc (0 : ℝ) 1) x = deriv f x :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hev : derivWithin f (Icc (0 : ℝ) 1) =ᶠ[𝓝 x] deriv f :=
    Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo 0 1, Ioo_mem_nhds hx.1 hx.2, fun _ hy ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)⟩
  have h2 : derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x = deriv (deriv f) x := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hev.deriv_eq]
  rw [kimuraBackwardOpWithin_def, kimuraBackwardOp_apply, h1, h2]

/-- Classical backward eigenvalue identity on $[0, 1]$:
$\mathcal{K}^* \eta_j = -\lambda_j \eta_j$. -/
theorem kimuraBackwardOpWithin_eigenEta (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraBackwardOpWithin η β (eigenEta η β j) x = -kimuraEigenval η β j * eigenEta η β j x := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd1_eq : ∀ y ∈ Icc (0 : ℝ) 1,
      derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1) y =
        Real.exp (kimuraPotential η β y) * eigenFlux η β j y :=
    fun _ hy ↦ derivWithin_eigenEta η β j hy
  have hU_d : HasDerivWithinAt (kimuraPotential η β) (-(η * x + β)) (Icc (0 : ℝ) 1) x :=
    (hasDerivAt_kimuraPotential η β x).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1))
      (Real.exp (kimuraPotential η β x) * (-(η * x + β)) * eigenFlux η β j x +
        Real.exp (kimuraPotential η β x) * (-kimuraEigenval η β j * eigenAlpha η β j x))
      (Icc (0 : ℝ) 1) x :=
    ((hU_d.exp).mul (hasDerivWithinAt_eigenFlux η β j hx)).congr hd1_eq (hd1_eq x hx)
  rw [kimuraBackwardOpWithin_def, hd2.derivWithin (huniq x hx), hd1_eq x hx,
    kimuraSelectionDrift_eq_mul]
  have hconj := kimuraDiffCoeff_mul_eigenAlpha η β j hx
  have hexp_mul : Real.exp (kimuraPotential η β x) * Real.exp (-kimuraPotential η β x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc kimuraDiffCoeff x * (Real.exp (kimuraPotential η β x) * -(η * x + β) * eigenFlux η β j x +
          Real.exp (kimuraPotential η β x) * (-kimuraEigenval η β j * eigenAlpha η β j x)) +
        kimuraDiffCoeff x * (η * x + β) * (Real.exp (kimuraPotential η β x) * eigenFlux η β j x)
      = -kimuraEigenval η β j *
          (Real.exp (kimuraPotential η β x) * (kimuraDiffCoeff x * eigenAlpha η β j x)) := by ring
    _ = -kimuraEigenval η β j *
          (Real.exp (kimuraPotential η β x) *
            (Real.exp (-kimuraPotential η β x) * eigenEta η β j x)) := by rw [hconj]
    _ = -kimuraEigenval η β j *
          ((Real.exp (kimuraPotential η β x) * Real.exp (-kimuraPotential η β x)) *
            eigenEta η β j x) := by ring
    _ = -kimuraEigenval η β j * eigenEta η β j x := by rw [hexp_mul, one_mul]

/-- Classical forward eigenvalue identity on $(0, 1)$:
$\mathcal{K} \alpha_j = \lambda_j \alpha_j$. -/
theorem kimuraForwardOp_eigenAlpha (η β : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    kimuraForwardOp (kimuraSelectionDrift η β) (eigenAlpha η β j) x =
      kimuraEigenval η β j * eigenAlpha η β j x := by
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hη_d : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (eigenEta η β j)
      (Real.exp (kimuraPotential η β y) * eigenFlux η β j y) y := fun _ hy ↦
    (hasDerivWithinAt_eigenEta η β j (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hθα_eq : ∀ y ∈ Ioo (0 : ℝ) 1,
      kimuraDiffCoeff y * eigenAlpha η β j y =
        Real.exp (-kimuraPotential η β y) * eigenEta η β j y := fun _ hy ↦
    kimuraDiffCoeff_mul_eigenAlpha η β j (Ioo_subset_Icc_self hy)
  have h1_deriv : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun z ↦ kimuraDiffCoeff z * eigenAlpha η β j z)
        (kimuraSelectionDrift η β y * eigenAlpha η β j y + eigenFlux η β j y) y := fun y hy ↦ by
    have hprod : HasDerivAt (fun z ↦ Real.exp (-kimuraPotential η β z) * eigenEta η β j z)
        (Real.exp (-kimuraPotential η β y) * -(-(η * y + β)) * eigenEta η β j y +
          Real.exp (-kimuraPotential η β y) *
            (Real.exp (kimuraPotential η β y) * eigenFlux η β j y)) y :=
      (hasDerivAt_kimuraPotential η β y).neg.exp.mul (hη_d y hy)
    have hexp : Real.exp (-kimuraPotential η β y) * Real.exp (kimuraPotential η β y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hval : Real.exp (-kimuraPotential η β y) * -(-(η * y + β)) * eigenEta η β j y +
        Real.exp (-kimuraPotential η β y) *
          (Real.exp (kimuraPotential η β y) * eigenFlux η β j y) =
        kimuraSelectionDrift η β y * eigenAlpha η β j y + eigenFlux η β j y := by
      rw [kimuraSelectionDrift_eq_mul]
      linear_combination -(η * y + β) * hθα_eq y hy + eigenFlux η β j y * hexp
    rw [hval] at hprod
    exact hprod.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) hθα_eq)
  have hflux_eq : ∀ y ∈ Ioo (0 : ℝ) 1,
      deriv (fun z ↦ kimuraDiffCoeff z * eigenAlpha η β j z) y -
        kimuraSelectionDrift η β y * eigenAlpha η β j y = eigenFlux η β j y := fun y hy ↦ by
    rw [(h1_deriv y hy).deriv]; ring
  have hF_d : HasDerivAt (eigenFlux η β j)
      (-kimuraEigenval η β j * eigenAlpha η β j x) x :=
    (hasDerivWithinAt_eigenFlux η β j (Ioo_subset_Icc_self hx)).hasDerivAt hnhds
  have hterm1_diff : DifferentiableAt ℝ
      (deriv (fun z ↦ kimuraDiffCoeff z * eigenAlpha η β j z)) x := by
    have hcd2 : ContDiffOn ℝ (2 : ℕ)
        (fun z ↦ kimuraDiffCoeff z * eigenAlpha η β j z) (Icc (0 : ℝ) 1) :=
      (contDiff_kimuraDiffCoeff (n := (2 : ℕ))).contDiffOn.mul
        ((contDiffOn_eigenAlpha η β j).of_le (by simp))
    have hcd1 : ContDiffOn ℝ (1 : ℕ)
        (deriv (fun z ↦ kimuraDiffCoeff z * eigenAlpha η β j z)) (Ioo (0 : ℝ) 1) :=
      (hcd2.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact (hcd1.differentiableOn one_ne_zero x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
  have hterm2_diff : DifferentiableAt ℝ
      (fun y ↦ kimuraSelectionDrift η β y * eigenAlpha η β j y) x :=
    ((contDiff_kimuraSelectionDrift η β (n := (1 : ℕ))).differentiable one_ne_zero x).mul
      (((contDiffOn_eigenAlpha η β j).differentiableOn (by simp) x
        (Ioo_subset_Icc_self hx)).differentiableAt hnhds)
  have hd_sub :=
    ((hterm1_diff.hasDerivAt.fun_sub hterm2_diff.hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ (hflux_eq y hy).symm)).unique
      hF_d
  change deriv (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * eigenAlpha η β j z) y) x -
      deriv (fun z ↦ kimuraSelectionDrift η β z * eigenAlpha η β j z) x =
    -kimuraEigenval η β j * eigenAlpha η β j x at hd_sub
  rw [kimuraForwardOp_apply]
  linarith

end KimuraDrift
