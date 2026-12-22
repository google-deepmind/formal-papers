module

public import PaperLib.Analysis.PDE.NonlocalPropagation.Cauchy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Pointwise Barriers and Antitone Short-Time Bounds

Smooth radial bowl upper and lower viscosity barriers at arbitrary spatial points and levels,
together with uniform short-time two-sided shift bounds for global Barles--Imbert viscosity
solutions with antitone $[0, 1]$-valued initial data for one-dimensional nonlocal
reaction-dispersal equations $\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$.

## Main declarations

* `NonlocalPropagation.smooth_upper_barrier_at`,
  `NonlocalPropagation.smooth_lower_barrier_at`: smooth $C^\infty_b$ radial bowl barriers at any
  spatial point $x_0$ and level $a \in [0, 1]$ with uniform linear growth rate $C > 0$.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.antitone_short_time_bounds`: uniform
  short-time two-sided shift bounds for global viscosity solutions with antitone $[0, 1]$-valued
  initial data.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Private smooth-profile barrier helpers -/

private lemma nonlocalPVOp_add_const (J : ℝ → ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    nonlocalPVOp J (fun z ↦ u z + c) x = nonlocalPVOp J u x := by
  rw [nonlocalPVOp_def, nonlocalPVOp_def, nonlocalInnerOp_def, nonlocalInnerOp_def,
    nonlocalOuterOp_def, nonlocalOuterOp_def]
  congr 1
  · congr 2; ext y; ring
  · congr 1; ext y; ring

private lemma exists_reactionExt_nonneg_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ Mf ≥ 0, ∀ s, |reactionExt f s| ≤ Mf := by
  obtain ⟨Mf_raw, hMf_raw⟩ := exists_bound_reactionExt hf
  exact ⟨max Mf_raw 0, le_max_right _ _, fun s ↦ (hMf_raw s).trans (le_max_left _ _)⟩

private lemma barrier_rate_pos {J : ℝ → ℝ} {M₂ Mf : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hM₂ : 0 ≤ M₂) (hMf : 0 ≤ Mf) :
    0 < (M₂ / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) +
      2 * (∫ y in {y : ℝ | 1 ≤ |y|}, J y) + Mf + 1 := by
  have hI1 : 0 ≤ ∫ y in Set.Icc (-1) 1, y ^ 2 * J y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y)
  have hI2 : 0 ≤ ∫ y in {y : ℝ | 1 ≤ |y|}, J y := integral_nonneg hJ.nonneg
  positivity

private lemma exists_bound_deriv_deriv_of_const_outside {g : ℝ → ℝ} (R : ℝ)
    (hg : ContDiff ℝ 2 g)
    (hleft : ∃ c₁, ∀ z < -R, g z = c₁) (hright : ∃ c₂, ∀ z > R, g z = c₂) :
    ∃ M₂ ≥ 0, ∀ z, |deriv (deriv g) z| ≤ M₂ := by
  have hd2_cont : Continuous (deriv (deriv g)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.continuous_deriv (by simp)
  obtain ⟨M₂_raw, hM₂_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_cont.continuousOn (s := Set.Icc (-R - 1) (R + 1)))
  let M₂ : ℝ := max M₂_raw 0
  refine ⟨M₂, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ Set.Icc (-R - 1) (R + 1)
  · exact (Real.norm_eq_abs _ ▸ hM₂_raw z hz).trans (le_max_left _ _)
  · have hzero : deriv (deriv g) z = 0 := by
      rcases lt_or_ge z (-R - 1) with hlt | hge
      · obtain ⟨c₁, hc₁⟩ := hleft
        have hd_zero : deriv g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds (by linarith : z < -R)] with w hw
          have hev : g =ᶠ[𝓝 w] fun _ ↦ c₁ := by
            filter_upwards [isOpen_Iio.mem_nhds hw] with y hy; exact hc₁ y hy
          rw [hev.deriv_eq, deriv_const]
        rw [hd_zero.deriv_eq, deriv_const]
      · have hgt : R + 1 < z := by
          by_contra hle; push Not at hle; exact hz ⟨hge, hle⟩
        obtain ⟨c₂, hc₂⟩ := hright
        have hd_zero : deriv g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds (by linarith : R < z)] with w hw
          have hev : g =ᶠ[𝓝 w] fun _ ↦ c₂ := by
            filter_upwards [isOpen_Ioi.mem_nhds hw] with y hy; exact hc₂ y hy
          rw [hev.deriv_eq, deriv_const]
        rw [hd_zero.deriv_eq, deriv_const]
    rw [hzero, abs_zero]; exact le_max_right _ _

private lemma exists_radial_bowl_profile {η : ℝ} (hη : 0 < η) :
    ∃ (g : ℝ → ℝ) (M₂ : ℝ),
      ContDiff ℝ 2 g ∧
      (∀ z, g z ∈ Set.Icc 0 1) ∧
      g 0 = 0 ∧
      (∀ z, η ≤ |z| → g z = 1) ∧
      0 ≤ M₂ ∧
      (∀ z, |deriv (deriv g) z| ≤ M₂) := by
  let g : ℝ → ℝ := fun z ↦ Real.smoothTransition ((z / η) ^ 2)
  have hg_c2 : ContDiff ℝ 2 g :=
    (Real.smoothTransition.contDiff (n := 2)).comp ((contDiff_id.div_const η).pow 2)
  have hg_mem : ∀ z, g z ∈ Set.Icc 0 1 := fun z ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hg_zero : g 0 = 0 := by
    dsimp [g]; simp [Real.smoothTransition.zero_of_nonpos le_rfl]
  have hg_out : ∀ z, η ≤ |z| → g z = 1 := fun z hz ↦ by
    have h1 : 1 ≤ |z| / η := (one_le_div hη).mpr hz
    have hsq : 1 ≤ (z / η) ^ 2 := by
      have h2 := pow_le_pow_left₀ zero_le_one h1 2
      simpa [div_pow, sq_abs] using h2
    exact Real.smoothTransition.one_of_one_le hsq
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_deriv_deriv_of_const_outside η hg_c2
    ⟨1, fun z hz ↦ hg_out z (by rw [abs_of_neg (by linarith)]; linarith)⟩
    ⟨1, fun z hz ↦ hg_out z (by rw [abs_of_pos (by linarith)]; linarith)⟩
  exact ⟨g, M₂, hg_c2, hg_mem, hg_zero, hg_out, hM₂_nn, hM₂⟩

private lemma abs_nonlocalPVOp_profile_le {J g : ℝ → ℝ} {M₂ a b x₀ : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hg : ContDiff ℝ 2 g)
    (hg_mem : ∀ z, g z ∈ Set.Icc 0 1) (hM₂ : ∀ z, |deriv (deriv g) z| ≤ M₂)
    (hb : |b| ≤ 1) (x : ℝ) :
    |nonlocalPVOp J (fun z ↦ a + b * g (z - x₀)) x| ≤
      (M₂ / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) + 2 * ∫ y in {y : ℝ | 1 ≤ |y|}, J y := by
  have heq : (fun z ↦ a + b * g (z - x₀)) = fun z ↦ b * g (z - x₀) + a := by ext z; ring
  rw [heq, nonlocalPVOp_add_const]
  let h : ℝ → ℝ := fun z ↦ b * g (z - x₀)
  have hh_c2 : ContDiff ℝ 2 h := contDiff_const.mul (hg.comp (contDiff_id.sub contDiff_const))
  have hh_bd : ∀ z, |h z| ≤ 1 := fun z ↦ by
    dsimp [h]; rw [abs_mul, abs_of_nonneg (hg_mem _).1]
    exact (mul_le_mul hb (hg_mem _).2 (hg_mem _).1 zero_le_one).trans_eq (mul_one 1)
  have hh_d2 : ∀ z, |deriv (deriv h) z| ≤ M₂ := fun z ↦ by
    have hd1 : deriv h = fun w ↦ b * deriv g (w - x₀) := funext fun w ↦ by
      dsimp [h]
      have h1 : HasDerivAt (fun y ↦ g (y - x₀)) (deriv g (w - x₀)) w := by
        simpa [Function.comp_def] using
          (hg.differentiable (by norm_num) (w - x₀)).hasDerivAt.comp w
            ((hasDerivAt_id w).sub_const x₀)
      exact (h1.const_mul b).deriv
    have hd2 : deriv (deriv h) z = b * deriv (deriv g) (z - x₀) := by
      rw [hd1]
      have hdg : DifferentiableAt ℝ (deriv g) (z - x₀) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable (by simp) (z - x₀)
      have h2 : HasDerivAt (fun w ↦ deriv g (w - x₀)) (deriv (deriv g) (z - x₀)) z := by
        simpa [Function.comp_def] using hdg.hasDerivAt.comp z ((hasDerivAt_id z).sub_const x₀)
      exact (h2.const_mul b).deriv
    rw [hd2, abs_mul]
    have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
    exact (mul_le_mul hb (hM₂ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul M₂)
  simpa using hJ.abs_nonlocalPVOp_le (x := x) (M₀ := 1) (M₂ := M₂) hh_c2 hh_bd hh_d2

private lemma isNonlocalViscositySupersol_of_profile {J f g : ℝ → ℝ} {M₂ Mf T x₀ a : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hg : ContDiff ℝ 2 g)
    (hg_mem : ∀ z, g z ∈ Set.Icc 0 1) (hM₂ : ∀ z, |deriv (deriv g) z| ≤ M₂)
    (hMf : ∀ s, |reactionExt f s| ≤ Mf) (ha : a ∈ Set.Icc 0 1) :
    let C : ℝ := (M₂ / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) +
      2 * (∫ y in {y : ℝ | 1 ≤ |y|}, J y) + Mf + 1
    IsNonlocalViscositySupersol J f T (fun t x ↦ a + (1 - a) * g (x - x₀) + C * t) := by
  intro C
  let B : ℝ → ℝ → ℝ := fun t x ↦ a + (1 - a) * g (x - x₀) + C * t
  have hB_cont : Continuous (Function.uncurry B) :=
    ((continuous_const.add (continuous_const.mul
      (hg.continuous.comp (continuous_snd.sub continuous_const)))).add
      (continuous_const.mul continuous_fst))
  have hC_pos : 0 < C :=
    barrier_rate_pos hJ ((abs_nonneg _).trans (hM₂ 0)) ((abs_nonneg _).trans (hMf 0))
  rw [isNonlocalViscositySupersol_iff]
  refine isNonlocalViscositySupersolOn_of_classical hJ subset_rfl
    hB_cont.continuousOn.lowerSemicontinuousOn
    ⟨2 + C * max T 0, fun t ht x ↦ ?_⟩
    (fun t _ ↦ (hB_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t x _ ↦ (((hasDerivAt_id t).const_mul C).const_add _).differentiableAt)
    (fun t x _ ↦ ⟨1, zero_lt_one, ((contDiff_const.add (contDiff_const.mul
      (hg.comp (contDiff_id.sub contDiff_const)))).add contDiff_const).contDiffOn⟩)
    fun t x _ ↦ ?_
  · have h1 : |a + (1 - a) * g (x - x₀)| ≤ 2 := by
      have hg0 : 0 ≤ (1 - a) * g (x - x₀) := mul_nonneg (by linarith [ha.2]) (hg_mem _).1
      have hg1 : (1 - a) * g (x - x₀) ≤ 1 := by nlinarith [ha.1, ha.2, (hg_mem (x - x₀)).2]
      rw [abs_le]; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h2 : |C * t| ≤ C * max T 0 := by
      rw [abs_of_nonneg (mul_nonneg hC_pos.le ht.1)]
      exact mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0)) hC_pos.le
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have hdt : deriv (fun s ↦ B s x) t = C := by
      simp [B]
    have hpv : nonlocalPVOp J (B t) x = nonlocalPVOp J (fun z ↦ a + (1 - a) * g (z - x₀)) x :=
      nonlocalPVOp_add_const J (fun z ↦ a + (1 - a) * g (z - x₀)) (C * t) x
    have h1a : |1 - a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hbd_pv := abs_nonlocalPVOp_profile_le (a := a) (x₀ := x₀) hJ hg hg_mem hM₂ h1a x
    have hbd_f := hMf (B t x)
    rw [hdt, hpv]
    dsimp [C]
    linarith [le_abs_self (nonlocalPVOp J (fun z ↦ a + (1 - a) * g (z - x₀)) x),
      le_abs_self (reactionExt f (B t x))]

private lemma isNonlocalViscositySubsol_of_profile {J f g : ℝ → ℝ} {M₂ Mf T x₀ a : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hg : ContDiff ℝ 2 g)
    (hg_mem : ∀ z, g z ∈ Set.Icc 0 1) (hM₂ : ∀ z, |deriv (deriv g) z| ≤ M₂)
    (hMf : ∀ s, |reactionExt f s| ≤ Mf) (ha : a ∈ Set.Icc 0 1) :
    let C : ℝ := (M₂ / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) +
      2 * (∫ y in {y : ℝ | 1 ≤ |y|}, J y) + Mf + 1
    IsNonlocalViscositySubsol J f T (fun t x ↦ a * (1 - g (x - x₀)) - C * t) := by
  intro C
  let B : ℝ → ℝ → ℝ := fun t x ↦ a * (1 - g (x - x₀)) - C * t
  have hB_cont : Continuous (Function.uncurry B) :=
    ((continuous_const.mul (continuous_const.sub
      (hg.continuous.comp (continuous_snd.sub continuous_const)))).sub
      (continuous_const.mul continuous_fst))
  have hC_pos : 0 < C :=
    barrier_rate_pos hJ ((abs_nonneg _).trans (hM₂ 0)) ((abs_nonneg _).trans (hMf 0))
  rw [isNonlocalViscositySubsol_iff]
  refine isNonlocalViscositySubsolOn_of_classical hJ subset_rfl
    hB_cont.continuousOn.upperSemicontinuousOn
    ⟨2 + C * max T 0, fun t ht x ↦ ?_⟩
    (fun t _ ↦ (hB_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t x _ ↦ (((hasDerivAt_id t).const_mul C).const_sub _).differentiableAt)
    (fun t x _ ↦ ⟨1, zero_lt_one, ((contDiff_const.mul (contDiff_const.sub
      (hg.comp (contDiff_id.sub contDiff_const)))).sub contDiff_const).contDiffOn⟩)
    fun t x _ ↦ ?_
  · have h1 : |a * (1 - g (x - x₀))| ≤ 2 := by
      have hg0 : 0 ≤ a * (1 - g (x - x₀)) := mul_nonneg ha.1 (by linarith [(hg_mem (x - x₀)).2])
      have hg1 : a * (1 - g (x - x₀)) ≤ 1 := by nlinarith [ha.1, ha.2, (hg_mem (x - x₀)).1]
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have h2 : |C * t| ≤ C * max T 0 := by
      rw [abs_of_nonneg (mul_nonneg hC_pos.le ht.1)]
      exact mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0)) hC_pos.le
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · have hdt : deriv (fun s ↦ B s x) t = -C := by
      simp [B]
    have hBeq : B t = fun z ↦ (a + (-a) * g (z - x₀)) + (-C * t) := by ext z; dsimp [B]; ring
    have hpv : nonlocalPVOp J (B t) x = nonlocalPVOp J (fun z ↦ a + (-a) * g (z - x₀)) x := by
      rw [hBeq, nonlocalPVOp_add_const]
    have hna : |-a| ≤ 1 := by rw [abs_neg, abs_of_nonneg ha.1]; exact ha.2
    have hbd_pv := abs_nonlocalPVOp_profile_le (a := a) (x₀ := x₀) hJ hg hg_mem hM₂ hna x
    have hbd_f := hMf (B t x)
    rw [hdt, hpv]
    dsimp [C]
    linarith [neg_le_of_abs_le hbd_pv, neg_le_of_abs_le hbd_f]

/-! ### Smooth pointwise initial barriers and antitone short-time bounds -/

/-- Smooth radial bowl upper barriers at any point $x_0 \in \mathbb{R}$ and level $a \in [0, 1]$:
for any symmetric nonnegative Lévy kernel $J$, continuous reaction $f$ on $[0, 1]$, and width
$\eta > 0$, there exists $C > 0$ depending only on $J$, $f$, and $\eta$ such that on every horizon
$T > 0$ there is a continuous viscosity supersolution $B$ satisfying $B(t, x_0) = a + C t$,
$B(0, x) \ge a$ everywhere, and $B(0, x) \ge 1$ for $|x - x_0| \ge \eta$. -/
theorem smooth_upper_barrier_at {J f : ℝ → ℝ} {η : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1)) (hη : 0 < η) :
    ∃ C > 0, ∀ (T : ℝ), 0 < T → ∀ (x₀ a : ℝ), a ∈ Set.Icc 0 1 →
      ∃ B : ℝ → ℝ → ℝ,
        IsNonlocalViscositySupersol J f T B ∧
        ContinuousOn (Function.uncurry B) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t, B t x₀ = a + C * t) ∧
        (∀ x, a ≤ B 0 x) ∧
        (∀ x, η ≤ |x - x₀| → 1 ≤ B 0 x) := by
  obtain ⟨g, M₂, hg_c2, hg_mem, hg_zero, hg_out, hM₂_nn, hM₂⟩ := exists_radial_bowl_profile hη
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_reactionExt_nonneg_bound hf
  let C : ℝ := (M₂ / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) +
    2 * (∫ y in {y : ℝ | 1 ≤ |y|}, J y) + Mf + 1
  refine ⟨C, barrier_rate_pos hJ hM₂_nn hMf_nn, fun T _ x₀ a ha ↦ ?_⟩
  let B : ℝ → ℝ → ℝ := fun t x ↦ a + (1 - a) * g (x - x₀) + C * t
  have hB_cont : Continuous (Function.uncurry B) :=
    (continuous_const.add (continuous_const.mul
      (hg_c2.continuous.comp (continuous_snd.sub continuous_const)))).add
      (continuous_const.mul continuous_fst)
  refine ⟨B, isNonlocalViscositySupersol_of_profile hJ hg_c2 hg_mem hM₂ hMf ha,
    hB_cont.continuousOn, fun t ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [B]; rw [sub_self, hg_zero, mul_zero, add_zero]
  · dsimp [B]; rw [mul_zero, add_zero]
    linarith [mul_nonneg (sub_nonneg.mpr ha.2) (hg_mem (x - x₀)).1]
  · dsimp [B]; rw [hg_out (x - x₀) hx]; linarith

/-- Smooth radial bowl lower barriers at any point $x_0 \in \mathbb{R}$ and level $a \in [0, 1]$:
for any symmetric nonnegative Lévy kernel $J$, continuous reaction $f$ on $[0, 1]$, and width
$\eta > 0$, there exists $C > 0$ depending only on $J$, $f$, and $\eta$ such that on every horizon
$T > 0$ there is a continuous viscosity subsolution $B$ satisfying $B(t, x_0) = a - C t$,
$B(0, x) \le a$ everywhere, and $B(0, x) \le 0$ for $|x - x_0| \ge \eta$. -/
theorem smooth_lower_barrier_at {J f : ℝ → ℝ} {η : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1)) (hη : 0 < η) :
    ∃ C > 0, ∀ (T : ℝ), 0 < T → ∀ (x₀ a : ℝ), a ∈ Set.Icc 0 1 →
      ∃ B : ℝ → ℝ → ℝ,
        IsNonlocalViscositySubsol J f T B ∧
        ContinuousOn (Function.uncurry B) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t, B t x₀ = a - C * t) ∧
        (∀ x, B 0 x ≤ a) ∧
        (∀ x, η ≤ |x - x₀| → B 0 x ≤ 0) := by
  obtain ⟨g, M₂, hg_c2, hg_mem, hg_zero, hg_out, hM₂_nn, hM₂⟩ := exists_radial_bowl_profile hη
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_reactionExt_nonneg_bound hf
  let C : ℝ := (M₂ / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) +
    2 * (∫ y in {y : ℝ | 1 ≤ |y|}, J y) + Mf + 1
  refine ⟨C, barrier_rate_pos hJ hM₂_nn hMf_nn, fun T _ x₀ a ha ↦ ?_⟩
  let B : ℝ → ℝ → ℝ := fun t x ↦ a * (1 - g (x - x₀)) - C * t
  have hB_cont : Continuous (Function.uncurry B) :=
    (continuous_const.mul (continuous_const.sub
      (hg_c2.continuous.comp (continuous_snd.sub continuous_const)))).sub
      (continuous_const.mul continuous_fst)
  refine ⟨B, isNonlocalViscositySubsol_of_profile hJ hg_c2 hg_mem hM₂ hMf ha,
    hB_cont.continuousOn, fun t ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [B]; rw [sub_self, hg_zero, sub_zero, mul_one]
  · dsimp [B]; rw [mul_zero, sub_zero]
    nlinarith [ha.1, (hg_mem (x - x₀)).1]
  · dsimp [B]; rw [hg_out (x - x₀) hx]; linarith

/-- Uniform short-time two-sided shift bounds for global viscosity solutions with antitone
$[0, 1]$-valued initial data: for any $\eta > 0$, there exists $C > 0$ depending only on $J$, $f$,
and $\eta$ such that every global viscosity solution $u$ with antitone $u_0 \colon \mathbb{R} \to
[0, 1]$ satisfies $u_0(x + \eta) - C t \le u(t, x) \le u_0(x - \eta) + C t$ for all $t \ge 0$ and
$x \in \mathbb{R}$. -/
theorem IsGlobalNonlocalViscositySol.antitone_short_time_bounds
    {J f : ℝ → ℝ} {Lf : ℝ≥0} {η : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hη : 0 < η) :
    ∃ C > 0, ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsGlobalNonlocalViscositySol J f u₀ u → Antitone u₀ → (∀ x, u₀ x ∈ Set.Icc 0 1) →
      ∀ t ≥ 0, ∀ x, u₀ (x + η) - C * t ≤ u t x ∧ u t x ≤ u₀ (x - η) + C * t := by
  let gR : ℝ → ℝ := fun z ↦ Real.smoothTransition (z / η)
  let gL : ℝ → ℝ := fun z ↦ Real.smoothTransition (-z / η)
  have hgR_c2 : ContDiff ℝ 2 gR :=
    (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_id.div_const η)
  have hgL_c2 : ContDiff ℝ 2 gL :=
    (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_id.neg.div_const η)
  have hgR_mem : ∀ z, gR z ∈ Set.Icc 0 1 := fun z ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hgL_mem : ∀ z, gL z ∈ Set.Icc 0 1 := fun z ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨MR, hMR_nn, hMR⟩ := exists_bound_deriv_deriv_of_const_outside η hgR_c2
    ⟨0, fun z hz ↦ Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)⟩
    ⟨1, fun z hz ↦ Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr hz.le)⟩
  obtain ⟨ML, hML_nn, hML⟩ := exists_bound_deriv_deriv_of_const_outside η hgL_c2
    ⟨1, fun z hz ↦ Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith))⟩
    ⟨0, fun z hz ↦ Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)⟩
  let M₂ : ℝ := max MR ML
  have hM₂_R : ∀ z, |deriv (deriv gR) z| ≤ M₂ := fun z ↦ (hMR z).trans (le_max_left _ _)
  have hM₂_L : ∀ z, |deriv (deriv gL) z| ≤ M₂ := fun z ↦ (hML z).trans (le_max_right _ _)
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_reactionExt_nonneg_bound hLf.continuousOn
  let C : ℝ := (M₂ / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) +
    2 * (∫ y in {y : ℝ | 1 ≤ |y|}, J y) + Mf + 1
  refine ⟨C, barrier_rate_pos hJ (hMR_nn.trans (le_max_left _ _)) hMf_nn,
    fun u₀ u hu hanti hmem t ht x₀ ↦ ?_⟩
  obtain ⟨_, _, hu0, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  have hT : 0 < t + 1 := by linarith
  constructor
  · have hsub := isNonlocalViscositySubsol_of_profile (T := t + 1) (x₀ := x₀)
      (a := u₀ (x₀ + η)) hJ hgR_c2 hgR_mem hM₂_R hMf (hmem (x₀ + η))
    have hle := nonlocal_viscosity_comparison hJ hLf hT hsub (hvisc (t + 1) hT).2
      (fun x ↦ by
        rw [hu0 x, mul_zero, sub_zero]
        rcases le_or_gt (x₀ + η) x with hx | hx
        · have h1 : gR (x - x₀) = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith))
          rw [h1]; linarith [(hmem x).1]
        · have hge : u₀ (x₀ + η) ≤ u₀ x := hanti hx.le
          nlinarith [(hmem (x₀ + η)).1, (hgR_mem (x - x₀)).1]) t ⟨ht, by linarith⟩ x₀
    have h0 : gR 0 = 0 := by
      dsimp [gR]; rw [zero_div]; exact Real.smoothTransition.zero_of_nonpos le_rfl
    simpa [h0, C] using hle
  · have hsup := isNonlocalViscositySupersol_of_profile (T := t + 1) (x₀ := x₀)
      (a := u₀ (x₀ - η)) hJ hgL_c2 hgL_mem hM₂_L hMf (hmem (x₀ - η))
    have hle := nonlocal_viscosity_comparison hJ hLf hT (hvisc (t + 1) hT).1 hsup
      (fun x ↦ by
        rw [hu0 x, mul_zero, add_zero]
        rcases le_or_gt x (x₀ - η) with hx | hx
        · have h1 : gL (x - x₀) = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith))
          rw [h1]; linarith [(hmem x).2]
        · have hle0 : u₀ x ≤ u₀ (x₀ - η) := hanti hx.le
          nlinarith [(hmem (x₀ - η)).2, (hgL_mem (x - x₀)).1]) t ⟨ht, by linarith⟩ x₀
    have h0 : gL 0 = 0 := by
      dsimp [gL]; rw [neg_zero, zero_div]
      exact Real.smoothTransition.zero_of_nonpos le_rfl
    simpa [h0, C] using hle

end NonlocalPropagation
