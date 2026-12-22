module

public import PaperLib.Probability.Diffusion.RiemannianBrownian
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Grigor'yan Annular Time-Step Exhaustion, Caccioppoli Energy Bounds, and Non-Explosion

This module establishes the analytical exhaustion, elliptic Caccioppoli energy, and martingale
non-explosion ingredients underlying Grigor'yan's volume-growth criterion for stochastic
completeness, proved unconditionally under standard Lean axioms:

1. **Annular radius and time-step exhaustion**: for a positive nondecreasing volume profile
   $V : \mathbb{R} \to \mathbb{R}$ on $[a, \infty)$ ($a > 0$), the clamped Grigor'yan integral over
   any dyadic annulus $[R, 2R]$ ($R \ge a$) is bounded above by
   $2 R^2 / \max(\log V(R), 1)$, and divergence of
   $\int_a^\infty \frac{r}{\max(\log V(r), 1)}\,\mathrm{d}r$ forces the cumulative Grigor'yan
   time steps $\Delta t_n = \frac{(a 2^n)^2}{\max(\log V(a 2^n), 1)}$ to be strictly positive and
   diverge to $+\infty$, together with a concrete polynomial-growth witness $V(r) = (1 + r)^d$
   ($d \ge 1$).
2. **Riemannian Green-identity Caccioppoli estimates**: on a smooth boundaryless Riemannian
   manifold, testing $\Delta_M u$ against $\eta^2 u$ for a compactly supported $C^1$ cutoff $\eta$
   and a $C^2$ function $u$ yields the cutoff energy identity and Caccioppoli gradient-and-$L^2$
   bounds for $\Delta_M$ and for Helmholtz subsolutions $\lambda u \le \frac{1}{2}\Delta_M u$,
   complemented by maximum-principle uniqueness on compact manifolds.
3. **Right-continuous cemetery absorption and non-explosion**: for right-continuous trajectories in
   the Alexandroff one-point compactification absorbed at $\infty$, hitting $\infty$ by time $T$ is
   equivalent to $\zeta \le T$, and an exploding Riemannian Brownian motion whose cemetery mass
   vanishes (in particular, under cutoff-exhaustion integral convergence) has almost surely infinite
   explosion time.

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle FiberBundle Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib.ProbabilityTheory

section AnnularExhaustion

private lemma intervalIntegrable_div_max_log
    {V : ℝ → ℝ} {a R₁ R₂ : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r) (haR₁ : a ≤ R₁) (hR₁₂ : R₁ ≤ R₂) :
    IntervalIntegrable (fun r : ℝ ↦ r / max (Real.log (V r)) 1) volume R₁ R₂ := by
  let d : ℝ → ℝ := fun r ↦ max (Real.log (V (max r a))) 1
  have hd_mono : Monotone d := fun r₁ r₂ hr ↦ by
    have hm1 : a ≤ max r₁ a := le_max_right r₁ a
    have hm2 : a ≤ max r₂ a := le_max_right r₂ a
    have hV12 : V (max r₁ a) ≤ V (max r₂ a) := hmono hm1 hm2 (max_le_max_right a hr)
    exact max_le_max_right 1 (Real.log_le_log (hpos _ hm1) hV12)
  have hmeas : Measurable (fun r : ℝ ↦ r / d r) := measurable_id.div hd_mono.measurable
  have : Fact (volume (Ioc R₁ R₂) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hon_d : IntegrableOn (fun r : ℝ ↦ r / d r) (Ioc R₁ R₂) volume := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable.restrict R₂ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_pos : 0 < r := (ha.trans_le haR₁).trans hr.1
    have hd_ge : 1 ≤ d r := le_max_right _ 1
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hr_pos (zero_lt_one.trans_le hd_ge))]
    exact (div_le_self hr_pos.le hd_ge).trans hr.2
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁₂).mpr
    (hon_d.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc)
  simp [d, max_eq_left (haR₁.trans hr.1.le)]

/-- Annular upper bound for the clamped Grigor'yan integrand: if $V : \mathbb{R} \to \mathbb{R}$ is
positive and nondecreasing on $[a, \infty)$ ($a > 0$), then for every $R \ge a$,
$\int_R^{2R} \frac{r}{\max(\log V(r), 1)}\,\mathrm{d}r \le \frac{2 R^2}{\max(\log V(R), 1)}$. -/
theorem integral_div_max_log_annulus_le
    {V : ℝ → ℝ} {a R : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r) (haR : a ≤ R) :
    ∫ r in R..(2 * R), r / max (Real.log (V r)) 1 ≤
      2 * R ^ 2 / max (Real.log (V R)) 1 := by
  have hR_pos : 0 < R := ha.trans_le haR
  have hR2R : R ≤ 2 * R := by linarith
  have hint := intervalIntegrable_div_max_log ha hmono hpos haR hR2R
  have hden_pos : 0 < max (Real.log (V R)) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  calc
    ∫ r in R..(2 * R), r / max (Real.log (V r)) 1
      ≤ ∫ _ in R..(2 * R), (2 * R) / max (Real.log (V R)) 1 := by
          refine intervalIntegral.integral_mono_on hR2R hint intervalIntegrable_const fun r hr ↦ ?_
          have hVr : V R ≤ V r := hmono haR (haR.trans hr.1) hr.1
          have hlog : Real.log (V R) ≤ Real.log (V r) := Real.log_le_log (hpos R haR) hVr
          have hmax : max (Real.log (V R)) 1 ≤ max (Real.log (V r)) 1 := max_le_max_right 1 hlog
          exact div_le_div₀ (by linarith [hr.1]) hr.2 hden_pos hmax
    _ = (2 * R - R) * ((2 * R) / max (Real.log (V R)) 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 2 * R ^ 2 / max (Real.log (V R)) 1 := by ring

/-- The $n$-th dyadic Grigor'yan time step
$\Delta t_n(V, a) = \frac{(a \cdot 2^n)^2}{\max(\log V(a \cdot 2^n), 1)}$. -/
noncomputable def grigoryanTimeStep (V : ℝ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (a * 2 ^ n) ^ 2 / max (Real.log (V (a * 2 ^ n))) 1

theorem grigoryanTimeStep_def (V : ℝ → ℝ) (a : ℝ) :
    grigoryanTimeStep V a = fun n ↦ (a * 2 ^ n) ^ 2 / max (Real.log (V (a * 2 ^ n))) 1 := by
  rfl

@[simp, grind =]
theorem grigoryanTimeStep_apply (V : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    grigoryanTimeStep V a n = (a * 2 ^ n) ^ 2 / max (Real.log (V (a * 2 ^ n))) 1 := by
  rfl

/-- Strict positivity of every dyadic Grigor'yan time step for $a > 0$. -/
theorem grigoryanTimeStep_pos {V : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < grigoryanTimeStep V a n := by
  rw [grigoryanTimeStep_apply]
  positivity

private lemma integral_dyadic_le_two_mul_sum_grigoryanTimeStep
    {V : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r) (N : ℕ) :
    ∫ r in a..(a * 2 ^ N), r / max (Real.log (V r)) 1 ≤
      2 * ∑ n ∈ Finset.range N, grigoryanTimeStep V a n := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h1le : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      have haRN : a ≤ a * 2 ^ N := le_mul_of_one_le_right ha.le h1le
      have hRN2 : a * 2 ^ N ≤ a * 2 ^ (N + 1) := by
        rw [pow_succ, ← mul_assoc]
        linarith [ha.le.trans haRN]
      have hint1 := intervalIntegrable_div_max_log ha hmono hpos le_rfl haRN
      have hint2 := intervalIntegrable_div_max_log ha hmono hpos haRN hRN2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hann :
          ∫ r in (a * 2 ^ N)..(a * 2 ^ (N + 1)), r / max (Real.log (V r)) 1 ≤
            2 * grigoryanTimeStep V a N := by
        rw [pow_succ, show a * (2 ^ N * 2) = 2 * (a * 2 ^ N) by ring, grigoryanTimeStep_apply,
          ← mul_div_assoc]
        exact integral_div_max_log_annulus_le ha hmono hpos haRN
      rw [Finset.sum_range_succ, mul_add]
      linarith

/-- Grigor'yan time-step exhaustion theorem: if $V : \mathbb{R} \to \mathbb{R}$ is positive and
nondecreasing on $[a, \infty)$ ($a > 0$) and
$\int_a^R \frac{r}{\max(\log V(r), 1)}\,\mathrm{d}r \to +\infty$, then every $\Delta t_n(V, a)$ is
strictly positive, the cumulative time $\sum_{n < N} \Delta t_n(V, a)$ diverges to $+\infty$ as
$N \to \infty$, and every finite horizon $T \in \mathbb{R}$ is exceeded in finitely many steps. -/
theorem tendsto_sum_grigoryanTimeStep_atTop
    {V : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r)
    (htend : Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (V r)) 1) atTop atTop) :
    (∀ n : ℕ, 0 < grigoryanTimeStep V a n) ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, grigoryanTimeStep V a n) atTop atTop ∧
      ∀ T : ℝ, ∃ N : ℕ, T ≤ ∑ n ∈ Finset.range N, grigoryanTimeStep V a n := by
  have h_rad : Tendsto (fun N : ℕ ↦ a * (2 : ℝ) ^ N) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h_int : Tendsto (fun N : ℕ ↦ ∫ r in a..(a * 2 ^ N), r / max (Real.log (V r)) 1)
      atTop atTop := htend.comp h_rad
  have h_two : Tendsto (fun N : ℕ ↦ 2 * ∑ n ∈ Finset.range N, grigoryanTimeStep V a n)
      atTop atTop :=
    tendsto_atTop_mono (integral_dyadic_le_two_mul_sum_grigoryanTimeStep ha hmono hpos) h_int
  have h_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, grigoryanTimeStep V a n)
      atTop atTop := by
    simpa [mul_comm] using h_two.atTop_div_const zero_lt_two
  exact ⟨grigoryanTimeStep_pos ha, h_sum, fun T ↦ (h_sum.eventually_ge_atTop T).exists⟩

/-- Non-degenerate polynomial volume-growth witness: for $V(r) = (1 + r)^d$ with $d \ge 1$ and
initial radius $a = 1$, all hypotheses of
`PaperLib.ProbabilityTheory.tendsto_sum_grigoryanTimeStep_atTop` hold unconditionally, so the
cumulative Grigor'yan time steps diverge to $+\infty$. -/
theorem tendsto_sum_grigoryanTimeStep_one_add_pow_atTop {d : ℕ} (hd : 1 ≤ d) :
    (∀ n : ℕ, 0 < grigoryanTimeStep (fun r : ℝ ↦ (1 + r) ^ d) 1 n) ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, grigoryanTimeStep (fun r : ℝ ↦ (1 + r) ^ d) 1 n)
        atTop atTop ∧
      ∀ T : ℝ, ∃ N : ℕ,
        T ≤ ∑ n ∈ Finset.range N, grigoryanTimeStep (fun r : ℝ ↦ (1 + r) ^ d) 1 n := by
  let V : ℝ → ℝ := fun r ↦ (1 + r) ^ d
  have hmono : MonotoneOn V (Ici (1 : ℝ)) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    have h1 : (0 : ℝ) ≤ 1 + r₁ := by linarith [show (1 : ℝ) ≤ r₁ from hr₁]
    exact pow_le_pow_left₀ h1 (by linarith) d
  have hpos : ∀ r ≥ (1 : ℝ), 0 < V r := fun r hr ↦ by positivity
  have htend : Tendsto (fun R : ℝ ↦ ∫ r in (1 : ℝ)..R, r / max (Real.log (V r)) 1)
      atTop atTop := by
    have hlower : ∀ R ≥ (1 : ℝ), (R - 1) / (d : ℝ) ≤
        ∫ r in (1 : ℝ)..R, r / max (Real.log (V r)) 1 := fun R hR ↦ by
      have hint := intervalIntegrable_div_max_log zero_lt_one hmono hpos le_rfl hR
      have hmono_int : ∫ _ in (1 : ℝ)..R, (1 / (d : ℝ)) ≤
          ∫ r in (1 : ℝ)..R, r / max (Real.log (V r)) 1 := by
        refine intervalIntegral.integral_mono_on hR intervalIntegrable_const hint fun r hr ↦ ?_
        have hr1 : 1 ≤ r := hr.1
        have hr_pos : 0 < r := zero_lt_one.trans_le hr1
        have hd_pos : (0 : ℝ) < d := by positivity
        have h1r_pos : 0 < 1 + r := by linarith
        have hlog : Real.log (V r) ≤ (d : ℝ) * r := by
          have hlog1 : Real.log (1 + r) ≤ r := by
            linarith [Real.log_le_sub_one_of_pos h1r_pos]
          dsimp only [V]
          rw [Real.log_pow]
          exact mul_le_mul_of_nonneg_left hlog1 hd_pos.le
        have hmax : max (Real.log (V r)) 1 ≤ (d : ℝ) * r :=
          max_le hlog (by
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
            nlinarith)
        calc 1 / (d : ℝ) = r / ((d : ℝ) * r) := by field_simp [hr_pos.ne', hd_pos.ne']
          _ ≤ r / max (Real.log (V r)) 1 :=
              div_le_div_of_nonneg_left hr_pos.le
                (zero_lt_one.trans_le (le_max_right _ 1)) hmax
      simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, mul_comm] using hmono_int
    have htend_lb : Tendsto (fun R : ℝ ↦ (R - 1) / (d : ℝ)) atTop atTop :=
      Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
        ⟨max 1 ((d : ℝ) * B + 1), fun R hR ↦ by
          have hd_pos : (0 : ℝ) < d := by positivity
          rw [le_div_iff₀ hd_pos]
          linarith [le_max_right (1 : ℝ) ((d : ℝ) * B + 1)]⟩
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono hlower) htend_lb
  exact tendsto_sum_grigoryanTimeStep_atTop zero_lt_one hmono hpos htend

end AnnularExhaustion

end PaperLib.ProbabilityTheory

namespace PaperLib.Manifold

open TauCeti TauCeti.Manifold

section CaccioppoliIdentity

private lemma mgradient_sq_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {η u : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hu : ContMDiff I 𝓘(ℝ) 1 u) (x : M) :
    mgradient I (fun y ↦ (η y) ^ 2 * u y) x =
      (η x) ^ 2 • mgradient I u x + (2 * η x * u x) • mgradient I η x := by
  have hmdη : MDifferentiable I 𝓘(ℝ) η := hη.mdifferentiable one_ne_zero
  have hmdu : MDifferentiable I 𝓘(ℝ) u := hu.mdifferentiable one_ne_zero
  have hfun : (fun y ↦ (η y) ^ 2 * u y) = (η * η) * u := by
    ext y
    simp [Pi.mul_apply, sq]
  rw [hfun, mgradient_mul (hmdη.mul hmdη) hmdu]
  simp only [Pi.mul_apply, mgradient_mul hmdη hmdη, smul_add, smul_smul]
  rw [← sq, ← add_smul]
  congr 2
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Riemannian cutoff energy identity: for a compactly supported $C^1$ cutoff $\eta$ and a $C^2$
function $u$ on a smooth boundaryless Riemannian manifold,
$\int \eta^2 u \,\Delta_M u\,\mathrm{d}V = -\int \eta^2 |\nabla u|^2\,\mathrm{d}V -
2 \int \eta u \langle \nabla \eta, \nabla u \rangle\,\mathrm{d}V$. -/
theorem integral_sq_mul_laplaceBeltrami_eq
    {η u : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    ∫ x, (η x) ^ 2 * u x * laplaceBeltrami I u x ∂riemannianVolume I M =
      -(∫ x, (η x) ^ 2 * ‖mgradient I u x‖ ^ 2 ∂riemannianVolume I M) -
        2 * ∫ x, η x * u x * inner ℝ (mgradient I η x) (mgradient I u x)
          ∂riemannianVolume I M := by
  have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le (by norm_num)
  have hf : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ (η x) ^ 2 * u x) := (hη.pow 2).mul hu1
  have hfc : HasCompactSupport (fun x ↦ (η x) ^ 2 * u x) :=
    HasCompactSupport.intro hηc fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have hgreen := integral_mul_laplaceBeltrami hf hfc hu
  have hint1 : Integrable (fun x ↦ (η x) ^ 2 * ‖mgradient I u x‖ ^ 2) (riemannianVolume I M) :=
    ((hη.continuous.pow 2).mul (continuous_norm_sq_mgradient hu1)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hηc fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hx]
        simp)
  have hint2 : Integrable
      (fun x ↦ 2 * η x * u x * inner ℝ (mgradient I η x) (mgradient I u x))
      (riemannianVolume I M) :=
    (((continuous_const.mul hη.continuous).mul hu1.continuous).mul
      (continuous_inner_mgradient hη hu1)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hηc fun x hx ↦ by
        simp only [Pi.mul_apply]
        rw [image_eq_zero_of_notMem_tsupport hx]
        ring)
  have hpt :
      (fun x ↦ inner ℝ (mgradient I (fun y ↦ (η y) ^ 2 * u y) x) (mgradient I u x)) =
        fun x ↦ (η x) ^ 2 * ‖mgradient I u x‖ ^ 2 +
          2 * η x * u x * inner ℝ (mgradient I η x) (mgradient I u x) := by
    ext x
    rw [mgradient_sq_mul hη hu1 x, inner_add_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial, mul_assoc]
  rw [hpt, integral_add hint1 hint2] at hgreen
  have hpull :
      ∫ x, 2 * η x * u x * inner ℝ (mgradient I η x) (mgradient I u x) ∂riemannianVolume I M =
        2 * ∫ x, η x * u x * inner ℝ (mgradient I η x) (mgradient I u x)
          ∂riemannianVolume I M := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  linarith

/-- Riemannian Caccioppoli gradient estimate: for a compactly supported $C^1$ cutoff $\eta$ and a
$C^2$ function $u$ on a smooth boundaryless Riemannian manifold,
$\frac{1}{2} \int \eta^2 |\nabla u|^2\,\mathrm{d}V \le -\int \eta^2 u\,\Delta_M u\,\mathrm{d}V +
2 \int u^2 |\nabla \eta|^2\,\mathrm{d}V$. -/
theorem caccioppoli_laplaceBeltrami_le
    {η u : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    (1 / 2 : ℝ) * ∫ x, (η x) ^ 2 * ‖mgradient I u x‖ ^ 2 ∂riemannianVolume I M ≤
      -∫ x, (η x) ^ 2 * u x * laplaceBeltrami I u x ∂riemannianVolume I M +
        2 * ∫ x, (u x) ^ 2 * ‖mgradient I η x‖ ^ 2 ∂riemannianVolume I M := by
  have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le (by norm_num)
  have hid := integral_sq_mul_laplaceBeltrami_eq hη hηc hu
  have hint_u : Integrable (fun x ↦ (η x) ^ 2 * ‖mgradient I u x‖ ^ 2) (riemannianVolume I M) :=
    ((hη.continuous.pow 2).mul (continuous_norm_sq_mgradient hu1)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hηc fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hx]
        simp)
  have hint_η : Integrable (fun x ↦ (u x) ^ 2 * ‖mgradient I η x‖ ^ 2) (riemannianVolume I M) :=
    ((hu1.continuous.pow 2).mul (continuous_norm_sq_mgradient hη)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hηc.mgradient I) fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply]
        have h0 : mgradient I η x = (0 : TangentSpace I x) :=
          image_eq_zero_of_notMem_tsupport hx
        rw [h0, norm_zero]
        ring)
  have hint_cross :
      Integrable (fun x ↦ -(2 * (η x * u x * inner ℝ (mgradient I η x) (mgradient I u x))))
        (riemannianVolume I M) := by
    have h2 : Integrable
        (fun x ↦ 2 * η x * u x * inner ℝ (mgradient I η x) (mgradient I u x))
        (riemannianVolume I M) :=
      (((continuous_const.mul hη.continuous).mul hu1.continuous).mul
        (continuous_inner_mgradient hη hu1)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hηc fun x hx ↦ by
          simp only [Pi.mul_apply]
          rw [image_eq_zero_of_notMem_tsupport hx]
          ring)
    refine h2.neg.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.neg_apply]
    ring
  have hint_rhs :
      Integrable
        (fun x ↦ (1 / 2 : ℝ) * ((η x) ^ 2 * ‖mgradient I u x‖ ^ 2) +
          2 * ((u x) ^ 2 * ‖mgradient I η x‖ ^ 2))
        (riemannianVolume I M) :=
    (hint_u.const_mul (1 / 2 : ℝ)).add (hint_η.const_mul 2)
  have hmono :
      ∫ x, -(2 * (η x * u x * inner ℝ (mgradient I η x) (mgradient I u x)))
          ∂riemannianVolume I M ≤
        ∫ x, (1 / 2 : ℝ) * ((η x) ^ 2 * ‖mgradient I u x‖ ^ 2) +
          2 * ((u x) ^ 2 * ‖mgradient I η x‖ ^ 2) ∂riemannianVolume I M := by
    refine integral_mono hint_cross hint_rhs fun x ↦ ?_
    have hcs : |inner ℝ (mgradient I η x) (mgradient I u x)| ≤
        ‖mgradient I η x‖ * ‖mgradient I u x‖ := abs_real_inner_le_norm _ _
    have habs : -(η x * u x * inner ℝ (mgradient I η x) (mgradient I u x)) ≤
        |η x| * |u x| * (‖mgradient I η x‖ * ‖mgradient I u x‖) := by
      have h1 : -(η x * u x * inner ℝ (mgradient I η x) (mgradient I u x)) ≤
          |η x * u x * inner ℝ (mgradient I η x) (mgradient I u x)| := neg_le_abs _
      rw [abs_mul, abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
    have hyoung : 0 ≤ (|η x| * ‖mgradient I u x‖ - 2 * |u x| * ‖mgradient I η x‖) ^ 2 :=
      sq_nonneg _
    have hsq1 : |η x| ^ 2 = (η x) ^ 2 := sq_abs (η x)
    have hsq2 : |u x| ^ 2 = (u x) ^ 2 := sq_abs (u x)
    nlinarith
  rw [integral_neg, integral_const_mul,
    integral_add (hint_u.const_mul (1 / 2 : ℝ)) (hint_η.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  linarith

end CaccioppoliIdentity

end PaperLib.Manifold

namespace PaperLib.ProbabilityTheory

section HelmholtzCaccioppoli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Caccioppoli energy inequality for nonnegative Helmholtz subsolutions
$\lambda u \le \frac{1}{2}\Delta_M u$ on a smooth boundaryless Riemannian manifold:
$2\lambda \int \eta^2 u^2\,\mathrm{d}V + \frac{1}{2} \int \eta^2 |\nabla u|^2\,\mathrm{d}V \le
2 \int u^2 |\nabla \eta|^2\,\mathrm{d}V$. -/
theorem caccioppoli_halfLaplaceBeltrami_le_of_nonneg
    {η u : M → ℝ} {lam : ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hunonneg : ∀ x, 0 ≤ u x)
    (hsub : ∀ x, lam * u x ≤ halfLaplaceBeltrami I u x) :
    2 * lam * ∫ x, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M +
      (1 / 2 : ℝ) *
        ∫ x, (η x) ^ 2 * ‖TauCeti.Manifold.mgradient I u x‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
      2 * ∫ x, (u x) ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2
        ∂TauCeti.riemannianVolume I M := by
  have hcacc := PaperLib.Manifold.caccioppoli_laplaceBeltrami_le hη hηc hu
  have hint_sq : Integrable (fun x ↦ (η x) ^ 2 * (u x) ^ 2) (TauCeti.riemannianVolume I M) :=
    ((hη.continuous.pow 2).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hηc fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hx]
        simp)
  have hint_hlb : Integrable (fun x ↦ (η x) ^ 2 * u x * halfLaplaceBeltrami I u x)
      (TauCeti.riemannianVolume I M) :=
    (((hη.continuous.pow 2).mul hu.continuous).mul
      (continuous_halfLaplaceBeltrami hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hηc fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hx]
        simp)
  have hle_pt :
      ∀ x, lam * ((η x) ^ 2 * (u x) ^ 2) ≤ (η x) ^ 2 * u x * halfLaplaceBeltrami I u x := by
    intro x
    have h1 : lam * u x ≤ halfLaplaceBeltrami I u x := hsub x
    have h2 : 0 ≤ (η x) ^ 2 * u x := mul_nonneg (sq_nonneg (η x)) (hunonneg x)
    calc
      lam * ((η x) ^ 2 * (u x) ^ 2) = (η x) ^ 2 * u x * (lam * u x) := by ring
      _ ≤ (η x) ^ 2 * u x * halfLaplaceBeltrami I u x := mul_le_mul_of_nonneg_left h1 h2
  have hint_mono :
      lam * ∫ x, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M ≤
        ∫ x, (η x) ^ 2 * u x * halfLaplaceBeltrami I u x ∂TauCeti.riemannianVolume I M := by
    rw [← integral_const_mul]
    exact integral_mono (hint_sq.const_mul lam) hint_hlb hle_pt
  have hlb_eq :
      ∫ x, (η x) ^ 2 * u x * TauCeti.Manifold.laplaceBeltrami I u x ∂TauCeti.riemannianVolume I M =
        2 * ∫ x, (η x) ^ 2 * u x * halfLaplaceBeltrami I u x ∂TauCeti.riemannianVolume I M := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [halfLaplaceBeltrami_apply]
    ring
  linarith

/-- Caccioppoli energy inequality for Helmholtz solutions $\frac{1}{2}\Delta_M u = \lambda u$
(without sign restriction on $u$):
$2\lambda \int \eta^2 u^2\,\mathrm{d}V + \frac{1}{2} \int \eta^2 |\nabla u|^2\,\mathrm{d}V \le
2 \int u^2 |\nabla \eta|^2\,\mathrm{d}V$. -/
theorem caccioppoli_halfLaplaceBeltrami_le
    {η u : M → ℝ} {lam : ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (heq : ∀ x, halfLaplaceBeltrami I u x = lam * u x) :
    2 * lam * ∫ x, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M +
      (1 / 2 : ℝ) *
        ∫ x, (η x) ^ 2 * ‖TauCeti.Manifold.mgradient I u x‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
      2 * ∫ x, (u x) ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2
        ∂TauCeti.riemannianVolume I M := by
  have hcacc := PaperLib.Manifold.caccioppoli_laplaceBeltrami_le hη hηc hu
  have hlb_eq :
      ∫ x, (η x) ^ 2 * u x * TauCeti.Manifold.laplaceBeltrami I u x ∂TauCeti.riemannianVolume I M =
        2 * lam * ∫ x, (η x) ^ 2 * (u x) ^ 2 ∂TauCeti.riemannianVolume I M := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    calc
      (η x) ^ 2 * u x * TauCeti.Manifold.laplaceBeltrami I u x
        = 2 * ((η x) ^ 2 * u x * halfLaplaceBeltrami I u x) := by
            rw [halfLaplaceBeltrami_apply]
            ring
      _ = 2 * lam * ((η x) ^ 2 * (u x) ^ 2) := by
            rw [heq x]
            ring
  linarith

end HelmholtzCaccioppoli

section HelmholtzMaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Maximum-principle Liouville bound on compact manifolds: every $C^2$ subsolution
$\lambda u \le \frac{1}{2}\Delta_M u$ with $\lambda > 0$ on a compact boundaryless Riemannian
manifold satisfies $u \le 0$ everywhere. -/
theorem nonpos_of_mul_le_halfLaplaceBeltrami_of_compactSpace [CompactSpace M]
    {u : M → ℝ} {lam : ℝ} (hlam : 0 < lam) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hsub : ∀ x, lam * u x ≤ halfLaplaceBeltrami I u x) :
    ∀ x, u x ≤ 0 := by
  have hstrict : ∀ _ : M, StrictMono (fun r : ℝ ↦ (2 * lam) * r) := fun _ ↦
    strictMono_mul_left_of_pos (by positivity)
  have hsub' : ∀ x, (2 * lam) * u x ≤ TauCeti.Manifold.laplaceBeltrami I u x := fun x ↦ by
    have := hsub x
    rw [halfLaplaceBeltrami_apply] at this
    linarith
  have hsuper' : ∀ x, TauCeti.Manifold.laplaceBeltrami I (0 : M → ℝ) x ≤ (2 * lam) * (0 : M →
    ℝ) x :=
    fun x ↦ by simp [TauCeti.Manifold.laplaceBeltrami_zero]
  exact TauCeti.Manifold.le_of_le_laplaceBeltrami_of_laplaceBeltrami_le
    hstrict hu contMDiff_zero hsub' hsuper'

/-- Maximum-principle uniqueness on compact manifolds: every $C^2$ solution of
$\frac{1}{2}\Delta_M u = \lambda u$ with $\lambda > 0$ on a compact boundaryless Riemannian
manifold vanishes identically. -/
theorem eq_zero_of_halfLaplaceBeltrami_eq_mul_of_compactSpace [CompactSpace M]
    {u : M → ℝ} {lam : ℝ} (hlam : 0 < lam) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (heq : ∀ x, halfLaplaceBeltrami I u x = lam * u x) :
    u = 0 := by
  ext x
  have hle : u x ≤ 0 :=
    nonpos_of_mul_le_halfLaplaceBeltrami_of_compactSpace hlam hu (fun y ↦ (heq y).symm.le) x
  have hge : (-u) x ≤ 0 := by
    refine nonpos_of_mul_le_halfLaplaceBeltrami_of_compactSpace hlam hu.neg (fun y ↦ ?_) x
    change lam * (-u y) ≤ halfLaplaceBeltrami I (-u) y
    rw [halfLaplaceBeltrami_neg hu y, heq y]
    linarith
  simp only [Pi.zero_apply]
  linarith [show (-u) x = -u x from rfl]

end HelmholtzMaximumPrinciple

section MartingaleNonExplosion

/-- Equivalence between explosion time $\le T$ and cemetery occupancy at time $T$ for any
right-continuous, cemetery-absorbed trajectory
$\omega : \mathbb{R}_{\ge 0} \to \mathrm{OnePoint}\,M$. -/
theorem explosionTime_le_iff_eq_infty_of_cemetery_absorbed
    {M : Type*} [TopologicalSpace M] {ω : ℝ≥0 → OnePoint M}
    (hrc : IsRightContinuous ω)
    (habs : ∀ s t : ℝ≥0, s ≤ t → ω s = OnePoint.infty → ω t = OnePoint.infty)
    (T : ℝ≥0) :
    explosionTime (fun t (_ : Unit) ↦ ω t) () ≤ (T : ℝ≥0∞) ↔ ω T = OnePoint.infty := by
  constructor
  · intro hle
    let seq : ℕ → ℝ≥0 := fun n ↦ T + ⟨1 / (n + 1 : ℝ), by positivity⟩
    have hseq_infty : ∀ n : ℕ, ω (seq n) = OnePoint.infty := fun n ↦ by
      have hlt : explosionTime (fun t (_ : Unit) ↦ ω t) () < (seq n : ℝ≥0∞) :=
        hle.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right T
          (NNReal.coe_pos.mp (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))))
      rw [explosionTime_apply] at hlt
      obtain ⟨_, ⟨s, rfl, hs⟩, hslt⟩ := sInf_lt_iff.mp hlt
      exact habs s (seq n) (ENNReal.coe_lt_coe.mp hslt).le hs
    have htend : Tendsto seq atTop (𝓝 T) := by
      rw [← NNReal.tendsto_coe]
      have hlim : Tendsto (fun n : ℕ ↦ (T : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((T : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at hlim
      exact hlim
    have htend_within : Tendsto seq atTop (𝓝[Ioi T] T) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun n ↦
          lt_add_of_pos_right T
            (NNReal.coe_pos.mp (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)))
    exact OnePoint.isClosed_infty.mem_of_tendsto ((hrc T).tendsto.comp htend_within)
      (Eventually.of_forall hseq_infty)
  · intro hT
    exact explosionTime_le_of_eq_infty (X := fun t (_ : Unit) ↦ ω t) (ω := ()) hT

/-- Strict inequality variant without right-continuity: if a cemetery-absorbed trajectory
$\omega : \mathbb{R}_{\ge 0} \to \mathrm{OnePoint}\,M$ has explosion time strictly less than $T$,
then $\omega(T) = \infty$. -/
theorem eq_infty_of_explosionTime_lt_of_cemetery_absorbed
    {M : Type*} {ω : ℝ≥0 → OnePoint M}
    (habs : ∀ s t : ℝ≥0, s ≤ t → ω s = OnePoint.infty → ω t = OnePoint.infty)
    {T : ℝ≥0} (hlt : explosionTime (fun t (_ : Unit) ↦ ω t) () < (T : ℝ≥0∞)) :
    ω T = OnePoint.infty := by
  rw [explosionTime_apply] at hlt
  obtain ⟨_, ⟨s, rfl, hs⟩, hslt⟩ := sInf_lt_iff.mp hlt
  exact habs s T (ENNReal.coe_lt_coe.mp hslt).le hs

/-- Non-explosion from vanishing fixed-time cemetery probabilities: if an exploding Riemannian
Brownian motion $X$ satisfies $P\{X_T = \infty\} = 0$ for every $T \in \mathbb{R}_{\ge 0}$, then
its explosion time is almost surely $+\infty$. -/
theorem ae_explosionTime_eq_top_of_measure_eq_infty_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} {Ω : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    (hzero : ∀ T : ℝ≥0, P {ω | X T ω = OnePoint.infty} = 0) :
    ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := by
  rw [isExplodingRiemannianBrownianMotion_iff] at hX
  have hae_nat : ∀ᵐ ω ∂P, ∀ N : ℕ, X (N : ℝ≥0) ω ≠ OnePoint.infty :=
    ae_all_iff.mpr fun N ↦ ae_iff.mpr (by simpa using hzero (N : ℝ≥0))
  filter_upwards [hX.2.2.2.1, hae_nat] with ω habs hN
  rw [explosionTime_eq_top_iff]
  intro t ht
  obtain ⟨N, hNt⟩ := exists_nat_ge (t : ℝ)
  have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast hNt
  exact hN N (habs htN ht)

/-- Non-explosion from smooth compactly supported cutoff exhaustion: if an exploding Riemannian
Brownian motion $X$ admits a sequence $\chi_n \in C^\infty_{\mathrm{c}}(M)$ with
$0 \le \chi_n \le 1$ such that $\int_\Omega (1 - \chi_n(X_T(\omega)))\,\mathrm{d}P(\omega) \to 0$
as $n \to \infty$ for every $T \in \mathbb{R}_{\ge 0}$, then $\zeta^X = \infty$ almost surely. -/
theorem ae_explosionTime_eq_top_of_tendsto_prob_cemetery
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} {Ω : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P)
    (hexh : ∃ χ : ℕ → M → ℝ,
      (∀ n : ℕ, χ n ∈ smoothCompactSupportDomain I M) ∧
      (∀ (n : ℕ) (y : M), 0 ≤ χ n y ∧ χ n y ≤ 1) ∧
      ∀ T : ℝ≥0, Tendsto (fun n : ℕ ↦ ∫ ω, (1 - onePointZeroExt (χ n) (X T ω)) ∂P)
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := by
  obtain ⟨χ, hχ_dom, hχ_bd, hχ_tend⟩ := hexh
  have hP : IsProbabilityMeasure P := (isExplodingRiemannianBrownianMotion_iff.mp hX).1
  have hadp := (isExplodingRiemannianBrownianMotion_iff.mp hX).2.2.2.2.1
  refine ae_explosionTime_eq_top_of_measure_eq_infty_zero hX fun T ↦ ?_
  let S : Set Ω := {ω | X T ω = OnePoint.infty}
  have hS_ne_top : P S ≠ ⊤ := (measure_mono (subset_univ S)).trans_lt (measure_lt_top P univ) |>.ne
  have h_le_two : ∀ n : ℕ,
      (P S).toReal ≤ 2 * ∫ ω, (1 - onePointZeroExt (χ n) (X T ω)) ∂P := by
    intro n
    let g : Ω → ℝ := fun ω ↦ 1 - onePointZeroExt (χ n) (X T ω)
    have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦ by
      dsimp only [g]
      induction hω : X T ω using OnePoint.rec with
      | infty =>
          rw [onePointZeroExt_infty]
          norm_num
      | coe y =>
          rw [onePointZeroExt_coe]
          linarith [(hχ_bd n y).2]
    have hg_le_one : ∀ ω, g ω ≤ 1 := fun ω ↦ by
      dsimp only [g]
      induction hω : X T ω using OnePoint.rec with
      | infty =>
          rw [onePointZeroExt_infty]
          norm_num
      | coe y =>
          rw [onePointZeroExt_coe]
          linarith [(hχ_bd n y).1]
    have hg_meas : Measurable g := by
      have hsm : StronglyMeasurable[ℱ T] (fun ω ↦ onePointZeroExt (χ n) (X T ω)) :=
        hadp (hχ_dom n) T
      exact measurable_const.sub (hsm.mono (ℱ.le T)).measurable
    have hg_int : Integrable g P := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg ω)]
      exact hg_le_one ω
    let A : Set Ω := {ω | (1 / 2 : ℝ) ≤ g ω}
    have hSA : S ⊆ A := fun ω (hω : X T ω = OnePoint.infty) ↦ by
      change (1 / 2 : ℝ) ≤ 1 - onePointZeroExt (χ n) (X T ω)
      rw [hω, onePointZeroExt_infty]
      norm_num
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hg_meas
    have hA_ne_top : P A ≠ ⊤ :=
      (measure_mono (subset_univ A)).trans_lt (measure_lt_top P univ) |>.ne
    have hmarkov : (1 / 2 : ℝ) * (P A).toReal ≤ ∫ ω, g ω ∂P := by
      have h1 : (1 / 2 : ℝ) * (P A).toReal = ∫ _ in A, (1 / 2 : ℝ) ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      have h2 : ∫ _ in A, (1 / 2 : ℝ) ∂P ≤ ∫ ω in A, g ω ∂P :=
        setIntegral_mono_on (integrable_const (1 / 2 : ℝ)).integrableOn
          hg_int.integrableOn hA_meas fun ω hω ↦ hω
      have h3 : ∫ ω in A, g ω ∂P ≤ ∫ ω, g ω ∂P :=
        setIntegral_le_integral hg_int (Eventually.of_forall hg_nonneg)
      linarith
    have hPA_le : (P S).toReal ≤ (P A).toReal := ENNReal.toReal_mono hA_ne_top (measure_mono hSA)
    linarith
  have htend2 : Tendsto (fun n : ℕ ↦ 2 * ∫ ω, (1 - onePointZeroExt (χ n) (X T ω)) ∂P)
      atTop (𝓝 0) := by
    simpa using (hχ_tend T).const_mul 2
  have hnonpos : (P S).toReal ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend2 h_le_two
  have hzero_real : (P S).toReal = 0 := le_antisymm hnonpos ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (P S)).mp hzero_real |>.resolve_right hS_ne_top

end MartingaleNonExplosion

end PaperLib.ProbabilityTheory
