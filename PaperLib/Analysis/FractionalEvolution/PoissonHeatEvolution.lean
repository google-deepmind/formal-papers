module

public import PaperLib.Analysis.FractionalEvolution.HalfLaplacian
public import PaperLib.Probability.JumpDirichletHeatKernel.CauchySubordination

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Fractional Half-Laplacian Heat Evolution and Poisson–Radon Integrals

One-dimensional half-Laplacian heat evolution $\partial_t u + (-\Delta)^{1/2} u = 0$ on the open
strip $S_T = \mathbb{R} \times (0, T)$, Poisson–Radon measure integrals $P_\mu(x, t)$,
principal-value equivalence, and classical PDE verification for the Cauchy–Poisson kernel and
arbitrary Poisson-tail-integrable Borel measures.

## Main declarations

* `FractionalEvolution.IsFracHeatHalfSolutionOn`,
  `FractionalEvolution.IsFracHeatHalfStrongSolutionOn`,
  `FractionalEvolution.IsFracHeatHalfStrongSolutionGlobal`: classical and strong solution predicates
  for $\partial_t u + (-\Delta)^{1/2} u = 0$, together with `zero`, `const`, `add`, `const_smul`,
  and interval-restriction (`mono`) APIs.
* `FractionalEvolution.poissonMeasureIntegral`, `FractionalEvolution.IsPoissonMeasureRep`,
  `FractionalEvolution.integrable_cauchyPoissonHeatKernel_sub`,
  `FractionalEvolution.poissonMeasureIntegral_pos`: Poisson–Radon integral
  $P_\mu(x, t) = \int_{\mathbb{R}} k(x - y, t)\,d\mu(y)$, tail integrability, strict positivity,
  and strip representation predicate.
* `FractionalEvolution.fracLaplacian1D_half_eq_tendsto_pv`: Cauchy principal-value convergence to
  `fracLaplacian1D (1 / 2)`.
* `FractionalEvolution.hasDerivAt_cauchyPoissonHeatKernel_real`,
  `FractionalEvolution.fracLaplacian1D_half_cauchyPoissonHeatKernel`,
  `FractionalEvolution.isFracHeatHalfSolutionOn_cauchyPoissonHeatKernel`,
  `FractionalEvolution.isFracHeatHalfStrongSolutionGlobal_cauchyPoissonHeatKernel_shift`: exact PDE
  verification for the Cauchy–Poisson kernel.
* `FractionalEvolution.isFracHeatHalfSolutionOn_poissonMeasureIntegral`: classical PDE
  verification for arbitrary Poisson-tail-integrable Borel measures.

## References

* Mateusz Dembny, Mikołaj Sierżęga, *Geometric aspects of the Harnack Inequality for a nonlocal
  heat equation*, arXiv:2506.08187 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal NNReal

namespace FractionalEvolution

/-! ### Solution predicates and Poisson–Radon measure integrals -/

/-- A function `u : ℝ → ℝ → ℝ` is a classical solution of `∂_t u + (-Δ)^{1/2} u = 0` on
`S_T = ℝ × (0, T)` (`T > 0`) if `u` and `∂_t u` are jointly continuous on `S_T`, `u (·, t)` is
`C^2` with `∂_x^2 u` jointly continuous on `S_T`, `secondDiffKernel1D (u · t) x` is integrable on
`ℝ`, and `∂_t u x t + fracLaplacian1D (1 / 2) (u · t) x = 0` everywhere on `S_T`. -/
@[expose]
def IsFracHeatHalfSolutionOn (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Ioo 0 T) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (Set.univ ×ˢ Set.Ioo 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Set.univ ×ˢ Set.Ioo 0 T) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, Integrable (secondDiffKernel1D (fun y ↦ u y t) x)) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s ↦ u x s) t + fracLaplacian1D (1 / 2) (fun y ↦ u y t) x = 0)

theorem isFracHeatHalfSolutionOn_def (u : ℝ → ℝ → ℝ) (T : ℝ) :
    IsFracHeatHalfSolutionOn u T =
      (0 < T ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Ioo 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (Set.univ ×ˢ Set.Ioo 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
          (Set.univ ×ˢ Set.Ioo 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, Integrable (secondDiffKernel1D (fun y ↦ u y t) x)) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
          deriv (fun s ↦ u x s) t + fracLaplacian1D (1 / 2) (fun y ↦ u y t) x = 0)) := rfl

theorem isFracHeatHalfSolutionOn_iff {u : ℝ → ℝ → ℝ} {T : ℝ} :
    IsFracHeatHalfSolutionOn u T ↔
      0 < T ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Ioo 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (Set.univ ×ˢ Set.Ioo 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
          (Set.univ ×ˢ Set.Ioo 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, Integrable (secondDiffKernel1D (fun y ↦ u y t) x)) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
          deriv (fun s ↦ u x s) t + fracLaplacian1D (1 / 2) (fun y ↦ u y t) x = 0) :=
  Iff.rfl

/-- A strong solution on `S_T` is a classical solution that extends continuously to `ℝ × [0, T)`. -/
@[expose]
def IsFracHeatHalfStrongSolutionOn (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  IsFracHeatHalfSolutionOn u T ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Ico 0 T)

theorem isFracHeatHalfStrongSolutionOn_def (u : ℝ → ℝ → ℝ) (T : ℝ) :
    IsFracHeatHalfStrongSolutionOn u T =
      (IsFracHeatHalfSolutionOn u T ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Ico 0 T)) := rfl

theorem isFracHeatHalfStrongSolutionOn_iff {u : ℝ → ℝ → ℝ} {T : ℝ} :
    IsFracHeatHalfStrongSolutionOn u T ↔
      IsFracHeatHalfSolutionOn u T ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Ico 0 T) := Iff.rfl

/-- A global strong solution on `ℝ × [0, ∞)` is a strong solution on `S_T` for every `T > 0`. -/
@[expose]
def IsFracHeatHalfStrongSolutionGlobal (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → IsFracHeatHalfStrongSolutionOn u T

theorem isFracHeatHalfStrongSolutionGlobal_def (u : ℝ → ℝ → ℝ) :
    IsFracHeatHalfStrongSolutionGlobal u =
      (∀ T : ℝ, 0 < T → IsFracHeatHalfStrongSolutionOn u T) := rfl

theorem isFracHeatHalfStrongSolutionGlobal_iff {u : ℝ → ℝ → ℝ} :
    IsFracHeatHalfStrongSolutionGlobal u ↔
      ∀ T : ℝ, 0 < T → IsFracHeatHalfStrongSolutionOn u T := Iff.rfl

theorem IsFracHeatHalfSolutionOn.mono {u : ℝ → ℝ → ℝ} {T T' : ℝ}
    (hu : IsFracHeatHalfSolutionOn u T) (hT' : 0 < T') (hle : T' ≤ T) :
    IsFracHeatHalfSolutionOn u T' := by
  have hsub :
      (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) T' ⊆
        (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) T :=
    Set.prod_mono (Subset.rfl : (Set.univ : Set ℝ) ⊆ Set.univ) (Set.Ioo_subset_Ioo_right hle)
  have hmem : ∀ t ∈ Set.Ioo (0 : ℝ) T', t ∈ Set.Ioo (0 : ℝ) T :=
    fun t ht ↦ Set.Ioo_subset_Ioo_right hle ht
  exact ⟨hT', hu.2.1.mono hsub, fun x t ht ↦ hu.2.2.1 x t (hmem t ht),
    hu.2.2.2.1.mono hsub, fun t ht ↦ hu.2.2.2.2.1 t (hmem t ht),
    hu.2.2.2.2.2.1.mono hsub, fun x t ht ↦ hu.2.2.2.2.2.2.1 x t (hmem t ht),
    fun x t ht ↦ hu.2.2.2.2.2.2.2 x t (hmem t ht)⟩

theorem IsFracHeatHalfStrongSolutionOn.mono {u : ℝ → ℝ → ℝ} {T T' : ℝ}
    (hu : IsFracHeatHalfStrongSolutionOn u T) (hT' : 0 < T') (hle : T' ≤ T) :
    IsFracHeatHalfStrongSolutionOn u T' :=
  ⟨hu.1.mono hT' hle,
    hu.2.mono (Set.prod_mono (Subset.rfl : (Set.univ : Set ℝ) ⊆ Set.univ)
      (Set.Ico_subset_Ico_right hle))⟩

theorem isFracHeatHalfSolutionOn_const {T : ℝ} (hT : 0 < T) (c : ℝ) :
    IsFracHeatHalfSolutionOn (fun _ _ ↦ c) T := by
  refine ⟨hT, continuousOn_const, fun _ _ _ ↦ differentiableAt_const c, ?_,
    fun _ _ ↦ contDiff_const, ?_, fun x _ _ ↦ ?_, fun x _ _ ↦ ?_⟩
  · rw [show (fun p : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ c) p.2) = fun _ ↦ 0 from
      funext fun _ ↦ congrFun (deriv_const' c) _]
    exact continuousOn_const
  · rw [show (fun p : ℝ × ℝ ↦ deriv (deriv (fun _ : ℝ ↦ c)) p.1) = fun _ ↦ 0 from
      funext fun _ ↦ by simp only [deriv_const']]
    exact continuousOn_const
  · rw [show secondDiffKernel1D (fun _ ↦ c) x = 0 from
      funext fun h ↦ secondDiffKernel1D_const c x h]
    exact integrable_zero _ _ _
  · simp [deriv_const', fracLaplacian1D_const]

theorem isFracHeatHalfSolutionOn_zero {T : ℝ} (hT : 0 < T) :
    IsFracHeatHalfSolutionOn (fun _ _ ↦ (0 : ℝ)) T :=
  isFracHeatHalfSolutionOn_const hT 0

theorem isFracHeatHalfStrongSolutionOn_const {T : ℝ} (hT : 0 < T) (c : ℝ) :
    IsFracHeatHalfStrongSolutionOn (fun _ _ ↦ c) T :=
  ⟨isFracHeatHalfSolutionOn_const hT c, continuousOn_const⟩

theorem isFracHeatHalfStrongSolutionGlobal_const (c : ℝ) :
    IsFracHeatHalfStrongSolutionGlobal (fun _ _ ↦ c) :=
  fun _ hT ↦ isFracHeatHalfStrongSolutionOn_const hT c

theorem IsFracHeatHalfSolutionOn.const_smul {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsFracHeatHalfSolutionOn u T) (c : ℝ) :
    IsFracHeatHalfSolutionOn (fun x t ↦ c * u x t) T := by
  have hd_t : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun s ↦ c * u x s) t = c * deriv (fun s ↦ u x s) t :=
    fun x t ht ↦ deriv_const_mul c (hu.2.2.1 x t ht)
  have hd_x2 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (deriv (fun y ↦ c * u y t)) x = c * deriv (deriv (fun y ↦ u y t)) x := by
    intro x t ht
    have hcd : ContDiff ℝ 2 (fun y ↦ u y t) := hu.2.2.2.2.1 t ht
    have h1 : deriv (fun y ↦ c * u y t) = fun y ↦ c * deriv (fun z ↦ u z t) y :=
      funext fun y ↦ deriv_const_mul c (hcd.differentiable (by norm_num) y)
    rw [h1, deriv_const_mul]
    have hcd1 : ContDiff ℝ 1 (deriv fun z ↦ u z t) :=
      (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (fun y ↦ u y t) from hcd).deriv'
    exact hcd1.differentiable (by norm_num) x
  refine ⟨hu.1, continuousOn_const.mul hu.2.1,
    fun x t ht ↦ (hu.2.2.1 x t ht).const_mul c, ?_,
    fun t ht ↦ contDiff_const.mul (hu.2.2.2.2.1 t ht), ?_,
    fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
  · refine (hu.2.2.2.1.const_mul c).congr fun p hp ↦ hd_t p.1 p.2 hp.2
  · refine (hu.2.2.2.2.2.1.const_mul c).congr fun p hp ↦ hd_x2 p.1 p.2 hp.2
  · rw [show secondDiffKernel1D (fun y ↦ c * u y t) x =
        fun h ↦ c * secondDiffKernel1D (fun y ↦ u y t) x h from
      funext fun h ↦ secondDiffKernel1D_smul c (fun y ↦ u y t) x h]
    exact (hu.2.2.2.2.2.2.1 x t ht).const_mul c
  · rw [hd_t x t ht, fracLaplacian1D_def]
    have hint_rew :
        (fun h : ℝ ↦ (2 * (c * u x t) - c * u (x + h) t - c * u (x - h) t) /
            |h| ^ (1 + 2 * (1 / 2 : ℝ))) =
          fun h ↦ c * ((2 * u x t - u (x + h) t - u (x - h) t) /
            |h| ^ (1 + 2 * (1 / 2 : ℝ))) :=
      funext fun h ↦ by ring
    rw [hint_rew, integral_const_mul]
    have h0 := hu.2.2.2.2.2.2.2 x t ht
    rw [fracLaplacian1D_def] at h0
    calc c * deriv (fun s ↦ u x s) t +
          fracLaplacianConst1D (1 / 2) / 2 *
            (c * ∫ h : ℝ, (2 * u x t - u (x + h) t - u (x - h) t) /
              |h| ^ (1 + 2 * (1 / 2 : ℝ)))
      _ = c * (deriv (fun s ↦ u x s) t + fracLaplacianConst1D (1 / 2) / 2 *
            ∫ h : ℝ, (2 * u x t - u (x + h) t - u (x - h) t) /
              |h| ^ (1 + 2 * (1 / 2 : ℝ))) := by ring
      _ = 0 := by rw [h0, mul_zero]

theorem IsFracHeatHalfSolutionOn.add {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsFracHeatHalfSolutionOn u T) (hv : IsFracHeatHalfSolutionOn v T) :
    IsFracHeatHalfSolutionOn (fun x t ↦ u x t + v x t) T := by
  have hd_t : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun s ↦ u x s + v x s) t =
        deriv (fun s ↦ u x s) t + deriv (fun s ↦ v x s) t :=
    fun x t ht ↦ deriv_fun_add (hu.2.2.1 x t ht) (hv.2.2.1 x t ht)
  have hd_x2 : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (deriv (fun y ↦ u y t + v y t)) x =
        deriv (deriv (fun y ↦ u y t)) x + deriv (deriv (fun y ↦ v y t)) x := by
    intro x t ht
    have hcdu := hu.2.2.2.2.1 t ht
    have hcdv := hv.2.2.2.2.1 t ht
    have h1 : deriv (fun y ↦ u y t + v y t) =
        fun y ↦ deriv (fun z ↦ u z t) y + deriv (fun z ↦ v z t) y :=
      funext fun y ↦ deriv_fun_add (hcdu.differentiable (by norm_num) y)
        (hcdv.differentiable (by norm_num) y)
    have hcdu1 : ContDiff ℝ 1 (deriv fun z ↦ u z t) :=
      (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (fun z ↦ u z t) from hcdu).deriv'
    have hcdv1 : ContDiff ℝ 1 (deriv fun z ↦ v z t) :=
      (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (fun z ↦ v z t) from hcdv).deriv'
    rw [h1, deriv_fun_add (hcdu1.differentiable (by norm_num) x)
      (hcdv1.differentiable (by norm_num) x)]
  have hk_add : ∀ x t : ℝ, secondDiffKernel1D (fun y ↦ u y t + v y t) x =
      fun h ↦ secondDiffKernel1D (fun y ↦ u y t) x h + secondDiffKernel1D (fun y ↦ v y t) x h :=
    fun x t ↦ funext fun h ↦ secondDiffKernel1D_add (fun y ↦ u y t) (fun y ↦ v y t) x h
  refine ⟨hu.1, hu.2.1.add hv.2.1,
    fun x t ht ↦ (hu.2.2.1 x t ht).add (hv.2.2.1 x t ht),
    (hu.2.2.2.1.add hv.2.2.2.1).congr fun p hp ↦ hd_t p.1 p.2 hp.2,
    fun t ht ↦ (hu.2.2.2.2.1 t ht).add (hv.2.2.2.2.1 t ht),
    (hu.2.2.2.2.2.1.add hv.2.2.2.2.2.1).congr fun p hp ↦ hd_x2 p.1 p.2 hp.2,
    fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
  · rw [hk_add]
    exact (hu.2.2.2.2.2.2.1 x t ht).add (hv.2.2.2.2.2.2.1 x t ht)
  · have hku : Integrable (secondDiffKernel1D (fun y ↦ u y t) x) := hu.2.2.2.2.2.2.1 x t ht
    have hkv : Integrable (secondDiffKernel1D (fun y ↦ v y t) x) := hv.2.2.2.2.2.2.1 x t ht
    have hkuv : Integrable (secondDiffKernel1D (fun y ↦ u y t + v y t) x) := by
      rw [hk_add]; exact hku.add hkv
    have hbr_u := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hku
    have hbr_v := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hkv
    have hbr_uv := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hkuv
    have hhl_add := halfLaplacian1D_add hku.integrableOn hkv.integrableOn
    have hfl_add : fracLaplacian1D (1 / 2) (fun y ↦ u y t + v y t) x =
        fracLaplacian1D (1 / 2) (fun y ↦ u y t) x +
          fracLaplacian1D (1 / 2) (fun y ↦ v y t) x := by
      nlinarith [Real.pi_pos]
    rw [hd_t x t ht, hfl_add]
    linarith [hu.2.2.2.2.2.2.2 x t ht, hv.2.2.2.2.2.2.2 x t ht]

/-- Poisson–Radon integral `P_μ(x, t) = ∫ y, cauchyPoissonHeatKernel t (x - y) ∂μ`. -/
@[expose]
def poissonMeasureIntegral (μ : Measure ℝ) (t x : ℝ) : ℝ :=
  ∫ y : ℝ, cauchyPoissonHeatKernel t (x - y) ∂μ

theorem poissonMeasureIntegral_def (μ : Measure ℝ) (t x : ℝ) :
    poissonMeasureIntegral μ t x = ∫ y : ℝ, cauchyPoissonHeatKernel t (x - y) ∂μ := rfl

@[simp, grind =]
theorem poissonMeasureIntegral_zero (t x : ℝ) :
    poissonMeasureIntegral (0 : Measure ℝ) t x = 0 := by
  simp [poissonMeasureIntegral_def]

@[simp, grind =]
theorem poissonMeasureIntegral_dirac (y₀ t x : ℝ) :
    poissonMeasureIntegral (Measure.dirac y₀) t x = cauchyPoissonHeatKernel t (x - y₀) := by
  simp [poissonMeasureIntegral_def]

@[simp]
theorem poissonMeasureIntegral_of_nonpos (μ : Measure ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    poissonMeasureIntegral μ t x = 0 := by
  simp [poissonMeasureIntegral_def, cauchyPoissonHeatKernel_of_nonpos ht]

theorem poissonMeasureIntegral_nonneg (μ : Measure ℝ) (t x : ℝ) :
    0 ≤ poissonMeasureIntegral μ t x := by
  rw [poissonMeasureIntegral_def]
  exact integral_nonneg fun y ↦ cauchyPoissonHeatKernel_nonneg t (x - y)

theorem poissonMeasureIntegral_const (c : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    poissonMeasureIntegral (volume.withDensity fun _ ↦ ENNReal.ofReal c) t x =
      max c 0 := by
  rw [poissonMeasureIntegral_def]
  have hc : (fun _ : ℝ ↦ ENNReal.ofReal c) = fun _ ↦ (Real.toNNReal c : ℝ≥0∞) :=
    funext fun _ ↦ (ENNReal.ofNNReal_toNNReal c).symm
  rw [hc, integral_withDensity_eq_integral_smul measurable_const]
  simp_rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
  rw [integral_const_mul, integral_sub_left_eq_self (cauchyPoissonHeatKernel t) volume x,
    integral_cauchyPoissonHeatKernel ht, mul_one]

/-- Tail integrability of `(1 + y ^ 2)⁻¹` controls `cauchyPoissonHeatKernel t (x - y)` uniformly on
compact subsets of `ℝ × (0, ∞)`. -/
theorem cauchyPoissonHeatKernel_le_inv_one_add_sq {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    cauchyPoissonHeatKernel t (x - y) ≤
      (2 * (1 + x ^ 2) * max t t⁻¹ / Real.pi) * (1 + y ^ 2)⁻¹ := by
  rw [cauchyPoissonHeatKernel_real_of_pos ht]
  have h1 : 1 + y ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + (x - y) ^ 2) := by
    have hxy : y ^ 2 ≤ 2 * (x ^ 2 + (x - y) ^ 2) := by nlinarith [sq_nonneg (2 * x - y)]
    nlinarith [sq_nonneg x, sq_nonneg (x - y)]
  have h2 : min t t⁻¹ * (1 + (x - y) ^ 2) ≤ (t ^ 2 + (x - y) ^ 2) / t := by
    rw [le_div_iff₀ ht]
    rcases le_or_gt t 1 with ht1 | ht1
    · have hmin : min t t⁻¹ = t :=
        min_eq_left (ht1.trans ((one_le_inv₀ ht).mpr ht1))
      rw [hmin]
      have htsq : t ^ 2 * (x - y) ^ 2 ≤ (x - y) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.le ht1)
      nlinarith
    · have hmin : min t t⁻¹ = t⁻¹ :=
        min_eq_right ((inv_le_one_of_one_le₀ ht1.le).trans ht1.le)
      rw [hmin, mul_assoc, mul_comm (1 + (x - y) ^ 2) t, ← mul_assoc, inv_mul_cancel₀ ht.ne',
        one_mul]
      nlinarith [sq_nonneg t, sq_nonneg (x - y)]
  have hinv_min : (min t t⁻¹)⁻¹ = max t t⁻¹ := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1le : t ≤ t⁻¹ := ht1.trans ((one_le_inv₀ ht).mpr ht1)
      rw [min_eq_left h1le, max_eq_right h1le]
    · have hle1 : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht1.le).trans ht1.le
      rw [min_eq_right hle1, max_eq_left hle1, inv_inv]
  have hmin_pos : 0 < min t t⁻¹ := lt_min ht (inv_pos.mpr ht)
  have hnum : t / (Real.pi * (t ^ 2 + (x - y) ^ 2)) =
      (Real.pi * ((t ^ 2 + (x - y) ^ 2) / t))⁻¹ := by
    field_simp [ht.ne', Real.pi_pos.ne']
  rw [hnum]
  calc (Real.pi * ((t ^ 2 + (x - y) ^ 2) / t))⁻¹
    _ ≤ (Real.pi * (min t t⁻¹ * (1 + (x - y) ^ 2)))⁻¹ := by
        refine inv_anti₀ (mul_pos Real.pi_pos (mul_pos hmin_pos (by positivity))) ?_
        exact mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    _ = max t t⁻¹ / Real.pi * (1 + (x - y) ^ 2)⁻¹ := by
        rw [mul_inv, mul_inv, hinv_min]; ring
    _ ≤ max t t⁻¹ / Real.pi * (2 * (1 + x ^ 2) * (1 + y ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← le_div_iff₀' (by positivity)]
        calc 1 + y ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + (x - y) ^ 2) := h1
        _ = 2 * (1 + x ^ 2) / (1 + (x - y) ^ 2)⁻¹ := by
            rw [div_inv_eq_mul]
    _ = (2 * (1 + x ^ 2) * max t t⁻¹ / Real.pi) * (1 + y ^ 2)⁻¹ := by ring

theorem integrable_cauchyPoissonHeatKernel_sub {μ : Measure ℝ}
    (hμ : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ cauchyPoissonHeatKernel t (x - y)) μ := by
  refine (hμ.const_mul (2 * (1 + x ^ 2) * max t t⁻¹ / Real.pi)).mono'
    ((continuous_cauchyPoissonHeatKernel t).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (cauchyPoissonHeatKernel_nonneg t _)]
  exact cauchyPoissonHeatKernel_le_inv_one_add_sq ht x y

theorem poissonMeasureIntegral_pos {μ : Measure ℝ} (hμ_ne : μ ≠ 0)
    (hμ_int : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < poissonMeasureIntegral μ t x := by
  rw [poissonMeasureIntegral_def]
  have hint := integrable_cauchyPoissonHeatKernel_sub hμ_int ht x
  have hnn : ∀ y : ℝ, 0 ≤ cauchyPoissonHeatKernel t (x - y) := fun y ↦
    cauchyPoissonHeatKernel_nonneg t (x - y)
  have hl_pos : 0 < ∫⁻ y : ℝ, ENNReal.ofReal (cauchyPoissonHeatKernel t (x - y)) ∂μ := by
    rw [lintegral_pos_iff_support]
    · have hsupp : Function.support
          (fun y : ℝ ↦ ENNReal.ofReal (cauchyPoissonHeatKernel t (x - y))) = Set.univ := by
        ext y
        simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, mem_univ, iff_true]
        exact cauchyPoissonHeatKernel_pos ht (x - y)
      rw [hsupp]
      exact Measure.measure_univ_pos.mpr hμ_ne
    · exact ((continuous_cauchyPoissonHeatKernel t).comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  have hl_lt : ∫⁻ y : ℝ, ENNReal.ofReal (cauchyPoissonHeatKernel t (x - y)) ∂μ < ⊤ := by
    rw [← hasFiniteIntegral_iff_ofReal (.of_forall hnn)]
    exact hint.hasFiniteIntegral
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hint.aestronglyMeasurable]
  exact ENNReal.toReal_pos hl_pos.ne' hl_lt.ne

/-- Representation predicate for `u` as a Poisson–Radon integral on `S_T = ℝ × (0, T)` (vacuous
on `u` when `T ≤ 0`). -/
@[expose]
def IsPoissonMeasureRep (u : ℝ → ℝ → ℝ) (T : ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasureOnCompacts μ ∧
    Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ ∧
    ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, u x t = poissonMeasureIntegral μ t x

theorem isPoissonMeasureRep_def (u : ℝ → ℝ → ℝ) (T : ℝ) (μ : Measure ℝ) :
    IsPoissonMeasureRep u T μ =
      (IsFiniteMeasureOnCompacts μ ∧
        Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ ∧
        ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, u x t = poissonMeasureIntegral μ t x) := rfl

theorem isPoissonMeasureRep_iff {u : ℝ → ℝ → ℝ} {T : ℝ} {μ : Measure ℝ} :
    IsPoissonMeasureRep u T μ ↔
      IsFiniteMeasureOnCompacts μ ∧
        Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ ∧
        ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, u x t = poissonMeasureIntegral μ t x := Iff.rfl

theorem IsPoissonMeasureRep.mono {u : ℝ → ℝ → ℝ} {T T' : ℝ} {μ : Measure ℝ}
    (h : IsPoissonMeasureRep u T μ) (hle : T' ≤ T) : IsPoissonMeasureRep u T' μ :=
  ⟨h.1, h.2.1, fun x t ht ↦ h.2.2 x t (Set.Ioo_subset_Ioo_right hle ht)⟩

/-! ### Principal-value equivalence -/

/-- Whenever `secondDiffKernel1D f x` is integrable on `ℝ` and `(f x - f y) / |x - y|^2` is
integrable away from `x`, the symmetric Cauchy principal value converges to
`fracLaplacian1D (1 / 2) f x`. -/
theorem fracLaplacian1D_half_eq_tendsto_pv {f : ℝ → ℝ} {x : ℝ}
    (hf : Integrable (secondDiffKernel1D f x))
    (hf_outer : ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun y : ℝ ↦ (f x - f y) / |x - y| ^ 2) {y : ℝ | ε < |x - y|}) :
    Tendsto
      (fun ε : ℝ ↦ Real.pi⁻¹ * ∫ y in {y : ℝ | ε < |x - y|}, (f x - f y) / |x - y| ^ 2)
      (𝓝[>] 0) (𝓝 (fracLaplacian1D (1 / 2) f x)) := by
  have hrew : ∀ ε : ℝ, 0 < ε →
      Real.pi⁻¹ * (∫ y in {y : ℝ | ε < |x - y|}, (f x - f y) / |x - y| ^ 2) =
        (Real.pi⁻¹ / 2) *
          ∫ h : ℝ, Set.indicator {h : ℝ | ε < |h|}
            (fun h ↦ (2 * f x - f (x + h) - f (x - h)) / h ^ 2) h := by
    intro ε hε
    let g : ℝ → ℝ := fun h ↦ (f x - f (x + h)) / h ^ 2
    have hg_int : IntegrableOn g {h : ℝ | ε < |h|} := by
      have hmp := (measurePreserving_add_left (volume : Measure ℝ) x).integrableOn_comp_preimage
        (Homeomorph.addLeft x).measurableEmbedding (s := {y : ℝ | ε < |x - y|})
        (f := fun y : ℝ ↦ (f x - f y) / |x - y| ^ 2)
      have hpre : (fun h : ℝ ↦ x + h) ⁻¹' {y : ℝ | ε < |x - y|} = {h : ℝ | ε < |h|} := by
        ext h; simp [sub_eq_add_neg, abs_neg]
      rw [hpre] at hmp
      refine (hmp.mpr (hf_outer ε hε)).congr_fun (fun h _ ↦ ?_)
        (measurableSet_lt measurable_const continuous_abs.measurable)
      dsimp only [Function.comp_apply, g]
      rw [show x - (x + h) = -h by ring, abs_neg, sq_abs]
    have htr : ∫ y in {y : ℝ | ε < |x - y|}, (f x - f y) / |x - y| ^ 2 =
        ∫ h in {h : ℝ | ε < |h|}, g h := by
      have hmp := (measurePreserving_add_left (volume : Measure ℝ) x).setIntegral_preimage_emb
        (Homeomorph.addLeft x).measurableEmbedding
        (fun y : ℝ ↦ (f x - f y) / |x - y| ^ 2) {y : ℝ | ε < |x - y|}
      have hpre : (fun h : ℝ ↦ x + h) ⁻¹' {y : ℝ | ε < |x - y|} = {h : ℝ | ε < |h|} := by
        ext h; simp [sub_eq_add_neg, abs_neg]
      rw [hpre] at hmp
      rw [← hmp]
      refine setIntegral_congr_fun
        (measurableSet_lt measurable_const continuous_abs.measurable) fun h _ ↦ ?_
      dsimp only [Function.comp_apply, g]
      rw [show x - (x + h) = -h by ring, abs_neg, sq_abs]
    have hneg : ∫ h in {h : ℝ | ε < |h|}, g h = ∫ h in {h : ℝ | ε < |h|}, g (-h) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding g {h : ℝ | ε < |h|}
      have hpre : Neg.neg ⁻¹' {h : ℝ | ε < |h|} = {h : ℝ | ε < |h|} := by
        ext h; simp [abs_neg]
      rw [hpre] at hmp
      exact hmp.symm
    have hg_neg_int : IntegrableOn (fun h : ℝ ↦ g (-h)) {h : ℝ | ε < |h|} := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := {h : ℝ | ε < |h|}) (f := g)
      have hpre : Neg.neg ⁻¹' {h : ℝ | ε < |h|} = {h : ℝ | ε < |h|} := by
        ext h; simp [abs_neg]
      rw [hpre] at hmp
      exact hmp.mpr hg_int
    have hsum : 2 * ∫ h in {h : ℝ | ε < |h|}, g h =
        ∫ h in {h : ℝ | ε < |h|}, (2 * f x - f (x + h) - f (x - h)) / h ^ 2 := by
      calc 2 * ∫ h in {h : ℝ | ε < |h|}, g h
        _ = (∫ h in {h : ℝ | ε < |h|}, g h) + ∫ h in {h : ℝ | ε < |h|}, g (-h) := by
            rw [hneg]; ring
        _ = ∫ h in {h : ℝ | ε < |h|}, (g h + g (-h)) := (integral_add hg_int hg_neg_int).symm
        _ = ∫ h in {h : ℝ | ε < |h|}, (2 * f x - f (x + h) - f (x - h)) / h ^ 2 := by
            refine setIntegral_congr_fun
              (measurableSet_lt measurable_const continuous_abs.measurable) fun h _ ↦ ?_
            simp only [g, neg_sq]; rw [← sub_eq_add_neg]; ring
    have hs_meas : MeasurableSet {h : ℝ | ε < |h|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [htr, integral_indicator hs_meas, ← hsum]; ring
  have hf_neg : Integrable (fun h : ℝ ↦ (2 * f x - f (x + h) - f (x - h)) / h ^ 2) := by
    have hfun : (fun h : ℝ ↦ (2 * f x - f (x + h) - f (x - h)) / h ^ 2) =
        fun h ↦ -secondDiffKernel1D f x h := by
      ext h; rw [secondDiffKernel1D_def]; ring
    rw [hfun]
    exact hf.neg
  have hlim : Tendsto
      (fun ε : ℝ ↦ (Real.pi⁻¹ / 2) *
        ∫ h : ℝ, Set.indicator {h : ℝ | ε < |h|}
          (fun h ↦ (2 * f x - f (x + h) - f (x - h)) / h ^ 2) h)
      (𝓝[>] 0)
      (𝓝 ((Real.pi⁻¹ / 2) * ∫ h : ℝ, (2 * f x - f (x + h) - f (x - h)) / h ^ 2)) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun h : ℝ ↦ ‖(2 * f x - f (x + h) - f (x - h)) / h ^ 2‖) ?_ ?_ hf_neg.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact hf_neg.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine .of_forall fun h ↦ ?_
      exact norm_indicator_le_norm_self _ _
    · have hae : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hae] with h hh
      have hh_pos : 0 < |h| := abs_pos.mpr hh
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hh_pos] with ε hε
      rw [Set.indicator_of_mem (show h ∈ {h : ℝ | ε < |h|} from hε.2)]
  have htarget : (Real.pi⁻¹ / 2) * ∫ h : ℝ, (2 * f x - f (x + h) - f (x - h)) / h ^ 2 =
      fracLaplacian1D (1 / 2) f x := by
    rw [fracLaplacian1D_def, fracLaplacianConst1D_half]
    congr 1
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    have hexp : (1 + 2 * (1 / 2 : ℝ)) = 2 := by norm_num
    simp only [hexp, Real.rpow_two, sq_abs]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hrew ε hε).symm

/-! ### Exact PDE verification for the Cauchy–Poisson kernel and Poisson integrals -/

/-- Exact time derivative of the 1D Cauchy–Poisson heat kernel for `t > 0`. -/
theorem hasDerivAt_cauchyPoissonHeatKernel_real {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cauchyPoissonHeatKernel s (x - y₀))
      (((x - y₀) ^ 2 - t ^ 2) / (Real.pi * (t ^ 2 + (x - y₀) ^ 2) ^ 2)) t := by
  have hev : (fun s : ℝ ↦ cauchyPoissonHeatKernel s (x - y₀)) =ᶠ[𝓝 t]
      fun s ↦ s / (Real.pi * (s ^ 2 + (x - y₀) ^ 2)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact cauchyPoissonHeatKernel_real_of_pos hs (x - y₀)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd_num : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hd_den : HasDerivAt (fun s : ℝ ↦ Real.pi * (s ^ 2 + (x - y₀) ^ 2))
      (Real.pi * (2 * t)) t := by
    have hp := (hasDerivAt_pow 2 t).add_const ((x - y₀) ^ 2)
    simpa [mul_comm] using hp.const_mul Real.pi
  have hden0 : Real.pi * (t ^ 2 + (x - y₀) ^ 2) ≠ 0 := by positivity
  convert hd_num.div hd_den hden0 using 1
  field_simp [Real.pi_ne_zero]
  ring

/-- Integrability and exact evaluation of `(-Δ)^{1/2} (z ↦ k(z - y₀, t))(x)` for `t > 0`. -/
theorem fracLaplacian1D_half_cauchyPoissonHeatKernel {t : ℝ} (ht : 0 < t) (x y₀ : ℝ) :
    Integrable (secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y₀)) x) ∧
      fracLaplacian1D (1 / 2) (fun z ↦ cauchyPoissonHeatKernel t (z - y₀)) x =
        (t ^ 2 - (x - y₀) ^ 2) / (Real.pi * (t ^ 2 + (x - y₀) ^ 2) ^ 2) := by
  have hfun : (fun z : ℝ ↦ cauchyPoissonHeatKernel t (z - y₀)) =
      fun z ↦ (Real.pi * t)⁻¹ * (t ^ 2 / (t ^ 2 + (z - y₀) ^ 2)) := by
    ext z
    rw [cauchyPoissonHeatKernel_real_of_pos ht]
    field_simp [ht.ne', Real.pi_ne_zero]
  have hint_pos : IntegrableOn
      (secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y₀)) x) (Ioi 0) := by
    have hscale : IntegrableOn
        (secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) ((x - y₀) / t)) (Ioi 0) :=
      integrableOn_secondDiffKernel1D_inv_one_add_sq _
    have hcomp : IntegrableOn
        (fun s ↦ secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) ((x - y₀) / t) (t⁻¹ * s))
        (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) ((x - y₀) / t)) 0 (inv_pos.mpr ht)).mpr
        (by simpa [mul_zero] using hscale)
    have hrew : secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y₀)) x =
        fun s ↦ (Real.pi * t)⁻¹ * (t ^ 2)⁻¹ *
          secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) ((x - y₀) / t) (t⁻¹ * s) := by
      ext s
      rw [hfun, secondDiffKernel1D_smul]
      have h1 : (fun z : ℝ ↦ t ^ 2 / (t ^ 2 + (z - y₀) ^ 2)) =
          fun z ↦ (fun w ↦ (1 + (w / t) ^ 2)⁻¹) (z - y₀) := by
        ext z; field_simp [ht.ne']
      rw [h1, secondDiffKernel1D_sub_const (fun w : ℝ ↦ (1 + (w / t) ^ 2)⁻¹) y₀ x s]
      have hsc : secondDiffKernel1D (fun w : ℝ ↦ (1 + (w / t) ^ 2)⁻¹) (x - y₀) s =
          (t ^ 2)⁻¹ * secondDiffKernel1D (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) ((x - y₀) / t) (t⁻¹ * s) :=
        secondDiffKernel1D_rescale ht.ne' (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) (x - y₀) s
      rw [hsc]; ring
    rw [hrew]
    exact hcomp.const_mul ((Real.pi * t)⁻¹ * (t ^ 2)⁻¹)
  have hint : Integrable (secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y₀)) x) :=
    (integrable_secondDiffKernel1D_iff_integrableOn_Ioi _ x).mpr hint_pos
  refine ⟨hint, ?_⟩
  have hbr := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hint
  have hhl : halfLaplacian1D (fun z ↦ cauchyPoissonHeatKernel t (z - y₀)) x =
      (Real.pi * t)⁻¹ *
        (Real.pi * t * ((x - y₀) ^ 2 - t ^ 2) / (t ^ 2 + (x - y₀) ^ 2) ^ 2) := by
    rw [hfun, halfLaplacian1D_smul,
      halfLaplacian1D_sub_const (fun w : ℝ ↦ t ^ 2 / (t ^ 2 + w ^ 2)) y₀ x,
      halfLaplacian1D_rescaled_inv_sq ht (x - y₀)]
  rw [hhl] at hbr
  have hneg : -Real.pi * fracLaplacian1D (1 / 2) (fun z ↦ cauchyPoissonHeatKernel t (z - y₀)) x =
      ((x - y₀) ^ 2 - t ^ 2) / (t ^ 2 + (x - y₀) ^ 2) ^ 2 := by
    rw [← hbr]
    field_simp [ht.ne', Real.pi_ne_zero]
  have hdiv : fracLaplacian1D (1 / 2) (fun z ↦ cauchyPoissonHeatKernel t (z - y₀)) x =
      -((x - y₀) ^ 2 - t ^ 2) / (Real.pi * (t ^ 2 + (x - y₀) ^ 2) ^ 2) := by
    have := congrArg (fun r ↦ (-Real.pi)⁻¹ * r) hneg
    field_simp [Real.pi_ne_zero] at this ⊢
    linarith
  rw [hdiv]
  ring

theorem isFracHeatHalfSolutionOn_cauchyPoissonHeatKernel (y₀ : ℝ) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (hT : 0 < T) :
    IsFracHeatHalfSolutionOn (fun x t ↦ cauchyPoissonHeatKernel (t + t₀) (x - y₀)) T := by
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) T, 0 < t + t₀ := fun t ht ↦ by linarith [ht.1]
  have heq_on : Set.EqOn (fun p : ℝ × ℝ ↦ cauchyPoissonHeatKernel (p.2 + t₀) (p.1 - y₀))
      (fun p : ℝ × ℝ ↦ (p.2 + t₀) / (Real.pi * ((p.2 + t₀) ^ 2 + (p.1 - y₀) ^ 2)))
      (Set.univ ×ˢ Set.Ioo 0 T) := fun p hp ↦
    cauchyPoissonHeatKernel_real_of_pos (hpos p.2 hp.2) (p.1 - y₀)
  have hd_t : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ cauchyPoissonHeatKernel (s + t₀) (x - y₀))
        (((x - y₀) ^ 2 - (t + t₀) ^ 2) / (Real.pi * ((t + t₀) ^ 2 + (x - y₀) ^ 2) ^ 2)) t := by
    intro x t ht
    simpa [Function.comp_def] using
      (hasDerivAt_cauchyPoissonHeatKernel_real (hpos t ht) x y₀).comp t
        ((hasDerivAt_id t).add_const t₀)
  have hcont_t : ContinuousOn
      (fun p : ℝ × ℝ ↦ ((p.1 - y₀) ^ 2 - (p.2 + t₀) ^ 2) /
        (Real.pi * ((p.2 + t₀) ^ 2 + (p.1 - y₀) ^ 2) ^ 2))
      (Set.univ ×ˢ Set.Ioo 0 T) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
    have hp0 := hpos p.2 hp.2
    positivity
  have hcont_x2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv (fun z ↦ cauchyPoissonHeatKernel (p.2 + t₀) (z - y₀))) p.1)
      (Set.univ ×ˢ Set.Ioo 0 T) := by
    have heq2 : Set.EqOn
        (fun p : ℝ × ℝ ↦ deriv (deriv (fun z ↦ cauchyPoissonHeatKernel (p.2 + t₀) (z - y₀))) p.1)
        (fun p : ℝ × ℝ ↦ (p.2 + t₀) / Real.pi *
          ((6 * (p.1 - y₀) ^ 2 - 2 * (p.2 + t₀) ^ 2) /
            ((p.2 + t₀) ^ 2 + (p.1 - y₀) ^ 2) ^ 3))
        (Set.univ ×ˢ Set.Ioo 0 T) := by
      intro p hp
      have ht := hpos p.2 hp.2
      have hfn : (fun z : ℝ ↦ cauchyPoissonHeatKernel (p.2 + t₀) (z - y₀)) =
          fun z ↦ (p.2 + t₀) / Real.pi * ((p.2 + t₀) ^ 2 + (z - y₀) ^ 2)⁻¹ := by
        ext z; rw [cauchyPoissonHeatKernel_real_of_pos ht]; field_simp
      have hd1 : deriv (fun z ↦ cauchyPoissonHeatKernel (p.2 + t₀) (z - y₀)) =
          fun z ↦ (p.2 + t₀) / Real.pi *
            (-(2 * (z - y₀)) / ((p.2 + t₀) ^ 2 + (z - y₀) ^ 2) ^ 2) := by
        ext z; rw [hfn, deriv_const_mul]
        · have hz : HasDerivAt (fun w : ℝ ↦ (p.2 + t₀) ^ 2 + (w - y₀) ^ 2)
              (2 * (z - y₀)) z := by
            simpa using ((hasDerivAt_id z).sub_const y₀ |>.pow 2).const_add ((p.2 + t₀) ^ 2)
          have hdinv := hz.inv (show (p.2 + t₀) ^ 2 + (z - y₀) ^ 2 ≠ 0 by positivity)
          exact congrArg ((p.2 + t₀) / Real.pi * ·) hdinv.deriv
        · have hden0 : (p.2 + t₀) ^ 2 + (z - y₀) ^ 2 ≠ 0 := by positivity
          exact ((differentiableAt_id.sub_const y₀).pow 2).const_add _ |>.inv hden0
      change deriv (deriv (fun z ↦ cauchyPoissonHeatKernel (p.2 + t₀) (z - y₀))) p.1 = _
      rw [hd1, deriv_const_mul]
      · have hnum : HasDerivAt (fun w : ℝ ↦ -(2 * (w - y₀))) (-2) p.1 := by
          have h1 : HasDerivAt (fun w : ℝ ↦ 2 * (w - y₀)) 2 p.1 := by
            simpa using ((hasDerivAt_id p.1).sub_const y₀).const_mul 2
          exact h1.neg
        have hden : HasDerivAt (fun w : ℝ ↦ ((p.2 + t₀) ^ 2 + (w - y₀) ^ 2) ^ 2)
            (2 * ((p.2 + t₀) ^ 2 + (p.1 - y₀) ^ 2) * (2 * (p.1 - y₀))) p.1 := by
          have hz : HasDerivAt (fun w : ℝ ↦ (p.2 + t₀) ^ 2 + (w - y₀) ^ 2)
              (2 * (p.1 - y₀)) p.1 := by
            simpa using ((hasDerivAt_id p.1).sub_const y₀ |>.pow 2).const_add ((p.2 + t₀) ^ 2)
          convert hz.pow 2 using 1
          ring
        have hddiv : deriv (fun w : ℝ ↦ -(2 * (w - y₀)) / ((p.2 + t₀) ^ 2 + (w - y₀) ^ 2) ^ 2) p.1 =
            ((-2) * ((p.2 + t₀) ^ 2 + (p.1 - y₀) ^ 2) ^ 2 -
              (-(2 * (p.1 - y₀))) *
                (2 * ((p.2 + t₀) ^ 2 + (p.1 - y₀) ^ 2) * (2 * (p.1 - y₀)))) /
              (((p.2 + t₀) ^ 2 + (p.1 - y₀) ^ 2) ^ 2) ^ 2 :=
          (hnum.div hden (by positivity)).deriv
        rw [hddiv]
        field_simp [Real.pi_ne_zero]
        ring
      · refine DifferentiableAt.div (by fun_prop) (by fun_prop) (by positivity)
    refine ContinuousOn.congr ?_ heq2
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro p hp; have := hpos p.2 hp.2; positivity
  refine ⟨hT, ?_, fun x t ht ↦ (hd_t x t ht).differentiableAt, ?_, ?_, hcont_x2, ?_, ?_⟩
  · refine ContinuousOn.congr ?_ heq_on
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
    have := hpos p.2 hp.2; positivity
  · exact hcont_t.congr fun p hp ↦ (hd_t p.1 p.2 hp.2).deriv
  · intro t ht
    have ht' := hpos t ht
    have hfn : (fun z : ℝ ↦ cauchyPoissonHeatKernel (t + t₀) (z - y₀)) =
        fun z ↦ (t + t₀) / (Real.pi * ((t + t₀) ^ 2 + (z - y₀) ^ 2)) :=
      funext fun z ↦ cauchyPoissonHeatKernel_real_of_pos ht' (z - y₀)
    rw [hfn]
    exact contDiff_const.div (contDiff_const.mul (contDiff_const.add
      ((contDiff_id.sub contDiff_const).pow 2))) fun z ↦ by positivity
  · exact fun x t ht ↦ (fracLaplacian1D_half_cauchyPoissonHeatKernel (hpos t ht) x y₀).1
  · intro x t ht
    rw [(hd_t x t ht).deriv, (fracLaplacian1D_half_cauchyPoissonHeatKernel (hpos t ht) x y₀).2]
    ring

theorem isFracHeatHalfStrongSolutionGlobal_cauchyPoissonHeatKernel_shift (y₀ : ℝ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    IsFracHeatHalfStrongSolutionGlobal (fun x t ↦ cauchyPoissonHeatKernel (t + t₀) (x - y₀)) := by
  intro T hT
  refine ⟨isFracHeatHalfSolutionOn_cauchyPoissonHeatKernel y₀ ht₀.le hT, ?_⟩
  have hpos : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ico (0 : ℝ) T, 0 < p.2 + t₀ :=
    fun p hp ↦ by linarith [hp.2.1]
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ cauchyPoissonHeatKernel (p.2 + t₀) (p.1 - y₀))
      (fun p : ℝ × ℝ ↦ (p.2 + t₀) / (Real.pi * ((p.2 + t₀) ^ 2 + (p.1 - y₀) ^ 2)))
      ((Set.univ : Set ℝ) ×ˢ Set.Ico 0 T) := fun p hp ↦
    cauchyPoissonHeatKernel_real_of_pos (hpos p hp) (p.1 - y₀)
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
  have hp0 := hpos p hp; positivity

/-! ### Classical PDE verification for Poisson–Radon integrals -/

/-- Pointwise identity for `secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s` near `s = 0`. -/
private lemma secondDiffKernel1D_inv_one_add_sq_identity {w s : ℝ} (hs : s ≠ 0) :
    secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s =
      2 * (3 * w ^ 2 - 1 - s ^ 2) / ((1 + w ^ 2) * (1 + (w + s) ^ 2) * (1 + (w - s) ^ 2)) := by
  rw [secondDiffKernel1D_def]
  have h1 : (1 + (w + s) ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (1 + (w - s) ^ 2 : ℝ) ≠ 0 := by positivity
  have h3 : (1 + w ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hs, h1, h2, h3]; ring

/-- Uniform $L^1(dh)$ bound for the second-difference kernel of
`cauchyPoissonHeatKernel t (· - y)`. -/
private lemma integral_abs_secondDiffKernel1D_cauchyPoisson_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∫ h : ℝ, |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| ≤
      (2 * (52 + 8 * Real.pi) / (Real.pi * t ^ 2)) * (1 + (x - y) ^ 2 / t ^ 2)⁻¹ := by
  set w : ℝ := (x - y) / t
  have hrew_pos : ∀ s : ℝ,
      secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x (t * s) =
        (Real.pi * t ^ 3)⁻¹ * secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp [mul_zero]
    · simp only [secondDiffKernel1D_def, cauchyPoissonHeatKernel_real_of_pos ht]
      have hx1 : x + t * s - y = t * (w + s) := by dsimp [w]; field_simp [ht.ne']; ring
      have hx2 : x - t * s - y = t * (w - s) := by dsimp [w]; field_simp [ht.ne']; ring
      have hx0 : x - y = t * w := by dsimp [w]; field_simp [ht.ne']
      rw [hx1, hx2, hx0]
      field_simp [ht.ne', hs, Real.pi_ne_zero]
  have hint1 : Integrable (secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w) :=
    (integrable_secondDiffKernel1D_iff_integrableOn_Ioi _ w).mpr
      (integrableOn_secondDiffKernel1D_inv_one_add_sq w)
  have hint_pos : IntegrableOn (fun s ↦ |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s|)
      (Ioi 0) := hint1.norm.integrableOn
  let r : ℝ := Real.sqrt (1 + w ^ 2) / 2
  have hr : 0 < r := by positivity
  have h1w : 1 + w ^ 2 = 4 * r ^ 2 := by
    rw [show r ^ 2 = (1 + w ^ 2) / 4 by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num]; ring
  have hsplit : ∫ s in Ioi (0 : ℝ), |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| =
      (∫ s in Ioc 0 r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s|) +
        ∫ s in Ioi r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| := by
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_pos.mono_set Ioc_subset_Ioi_self) (hint_pos.mono_set (Ioi_subset_Ioi hr.le))
  have hinner : ∫ s in Ioc 0 r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| ≤
      48 / (1 + w ^ 2) := by
    have hbd : ∀ s ∈ Ioc 0 r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| ≤
        96 / (1 + w ^ 2) ^ 2 := by
      intro s hs
      rw [secondDiffKernel1D_inv_one_add_sq_identity hs.1.ne', abs_div,
        abs_of_pos (by positivity : 0 < (1 + w ^ 2) * (1 + (w + s) ^ 2) * (1 + (w - s) ^ 2))]
      have hws_lo_gen : ∀ u : ℝ, |u| = s → (1 + w ^ 2) / 4 ≤ 1 + (w + u) ^ 2 := by
        intro u hu
        rcases le_or_gt r 1 with hr1 | hr1
        · have : r ^ 2 ≤ 1 := by nlinarith [hr.le]
          linarith [h1w, sq_nonneg (w + u)]
        · have hw_lo : r < |w| := by
            have h1 : r ^ 2 < w ^ 2 := by nlinarith [h1w]
            nlinarith [abs_nonneg w, sq_abs w]
          have hw_hi : |w| < 2 * r := by
            have h1 : w ^ 2 < (2 * r) ^ 2 := by linarith [h1w]
            nlinarith [abs_nonneg w, sq_abs w, hr.le]
          have htri : |w| - r ≤ |w + u| := by
            have h1 := abs_sub_abs_le_abs_add w u
            linarith [hu ▸ hs.2]
          have hsq : (|w| - r) ^ 2 ≤ (w + u) ^ 2 := by
            rw [← sq_abs (w + u)]
            exact pow_le_pow_left₀ (by linarith) htri 2
          have hex : 1 + (|w| - r) ^ 2 = r ^ 2 + 2 * r * (2 * r - |w|) := by
            nlinarith [sq_abs w, h1w]
          nlinarith [hr.le]
      have hws_lo : (1 + w ^ 2) / 4 ≤ 1 + (w + s) ^ 2 :=
        hws_lo_gen s (abs_of_pos hs.1)
      have hws_lo2 : (1 + w ^ 2) / 4 ≤ 1 + (w - s) ^ 2 := by
        simpa [sub_eq_add_neg] using hws_lo_gen (-s) (by rw [abs_neg, abs_of_pos hs.1])
      have hnum : |2 * (3 * w ^ 2 - 1 - s ^ 2)| ≤ 6 * (1 + w ^ 2) := by
        have hs2 : s ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hs.1]) hs.2
        have h3 : |3 * w ^ 2 - 1 - s ^ 2| ≤ 3 * (1 + w ^ 2) := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg w, sq_nonneg s, h1w]
        rw [abs_mul, abs_of_pos zero_lt_two]; linarith
      have hden : (1 + w ^ 2) * ((1 + w ^ 2) / 4) * ((1 + w ^ 2) / 4) ≤
          (1 + w ^ 2) * (1 + (w + s) ^ 2) * (1 + (w - s) ^ 2) := by
        have hmul1 := mul_le_mul_of_nonneg_left hws_lo (by positivity : 0 ≤ 1 + w ^ 2)
        exact mul_le_mul hmul1 hws_lo2 (by positivity) (by positivity)
      calc |2 * (3 * w ^ 2 - 1 - s ^ 2)| /
            ((1 + w ^ 2) * (1 + (w + s) ^ 2) * (1 + (w - s) ^ 2))
        _ ≤ 6 * (1 + w ^ 2) / ((1 + w ^ 2) * ((1 + w ^ 2) / 4) * ((1 + w ^ 2) / 4)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 96 / (1 + w ^ 2) ^ 2 := by
            have hw1 : (1 + w ^ 2 : ℝ) ≠ 0 := by positivity
            field_simp [hw1]; ring
    have hint_c : IntegrableOn (fun _ : ℝ ↦ 96 / (1 + w ^ 2) ^ 2) (Ioc 0 r) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hvol : ∫ _ : ℝ in Ioc 0 r, (96 / (1 + w ^ 2) ^ 2) = (96 / (1 + w ^ 2) ^ 2) * r := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.le, sub_zero, smul_eq_mul]; ring
    have hle1 : ∫ s in Ioc 0 r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| ≤
        (96 / (1 + w ^ 2) ^ 2) * r :=
      (setIntegral_mono_on (hint_pos.mono_set Ioc_subset_Ioi_self) hint_c measurableSet_Ioc
        fun s hs ↦ hbd s hs).trans_eq hvol
    have hr_le : r ≤ (1 + w ^ 2) / 2 := by
      have hsq1 : Real.sqrt (1 + w ^ 2) ≤ 1 + w ^ 2 :=
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w])).trans_eq (Real.sqrt_sq (by positivity))
      dsimp [r]; linarith
    calc ∫ s in Ioc 0 r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s|
      _ ≤ (96 / (1 + w ^ 2) ^ 2) * r := hle1
      _ ≤ (96 / (1 + w ^ 2) ^ 2) * ((1 + w ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = 48 / (1 + w ^ 2) := by
          have hw1 : (1 + w ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hw1]; ring
  have houter : ∫ s in Ioi r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| ≤
      (4 + 8 * Real.pi) / (1 + w ^ 2) := by
    have ha : Integrable (fun s : ℝ ↦ (1 + (w + s) ^ 2)⁻¹) := by
      simpa [add_comm] using integrable_inv_one_add_sq.comp_add_right w
    have hb : Integrable (fun s : ℝ ↦ (1 + (w - s) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_sub_left w
    have htail_r : IntegrableOn (fun s : ℝ ↦ 2 * (1 + w ^ 2)⁻¹ * s ^ (-2 : ℝ)) (Ioi r) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).const_mul _)
    have hsum_r : IntegrableOn (fun s : ℝ ↦
        (4 / (1 + w ^ 2)) * ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹) +
          2 * (1 + w ^ 2)⁻¹ * s ^ (-2 : ℝ)) (Ioi r) :=
      ((ha.add hb).const_mul _).integrableOn.add htail_r
    have hpt_bd : ∀ s ∈ Ioi r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| ≤
        (4 / (1 + w ^ 2)) * ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹) +
          2 * (1 + w ^ 2)⁻¹ * s ^ (-2 : ℝ) := by
      intro s hs
      have hspos : 0 < s := hr.trans hs
      have hs2 : (1 + w ^ 2) / 4 ≤ s ^ 2 := by
        have := sq_le_sq' (by linarith) hs.le; linarith [h1w]
      rw [secondDiffKernel1D_def, abs_div, abs_of_pos (sq_pos_of_pos hspos)]
      have htri : |(1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹ - 2 * (1 + w ^ 2)⁻¹| ≤
          ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹) + 2 * (1 + w ^ 2)⁻¹ := by
        have hpos1 : 0 ≤ (1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹ := by positivity
        have hpos2 : 0 ≤ 2 * (1 + w ^ 2)⁻¹ := by positivity
        rw [abs_le]; constructor <;> linarith
      have hdiv_s : (s ^ 2)⁻¹ ≤ 4 / (1 + w ^ 2) := by
        rw [show 4 / (1 + w ^ 2) = ((1 + w ^ 2) / 4)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) hs2
      have hsrpow : (s ^ 2)⁻¹ = s ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hspos.le, Real.rpow_two]
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_right htri (by positivity)).trans ?_
      rw [add_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left hdiv_s (by positivity)).trans_eq (by ring))
        (by rw [hsrpow])
    have hdom_le : ∫ s in Ioi r, |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| ≤
        ∫ s in Ioi r, ((4 / (1 + w ^ 2)) * ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹) +
          2 * (1 + w ^ 2)⁻¹ * s ^ (-2 : ℝ)) :=
      setIntegral_mono_on (hint_pos.mono_set (Ioi_subset_Ioi hr.le)) hsum_r
        measurableSet_Ioi hpt_bd
    have hadd_int :
        ∫ s in Ioi r, ((4 / (1 + w ^ 2)) * ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹) +
          2 * (1 + w ^ 2)⁻¹ * s ^ (-2 : ℝ)) =
        (∫ s in Ioi r, (4 / (1 + w ^ 2)) * ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹)) +
          ∫ s in Ioi r, 2 * (1 + w ^ 2)⁻¹ * s ^ (-2 : ℝ) :=
      integral_add ((ha.add hb).const_mul _).integrableOn htail_r
    rw [hadd_int] at hdom_le
    have hpart1 :
        ∫ s in Ioi r, (4 / (1 + w ^ 2)) * ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹) ≤
          8 * Real.pi / (1 + w ^ 2) := by
      have h1 :
          ∫ s in Ioi r, (4 / (1 + w ^ 2)) * ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹) ≤
            ∫ s : ℝ, (4 / (1 + w ^ 2)) * ((1 + (w + s) ^ 2)⁻¹ + (1 + (w - s) ^ 2)⁻¹) :=
        setIntegral_le_integral ((ha.add hb).const_mul _) (.of_forall fun _ ↦ by positivity)
      have hia : ∫ s : ℝ, (1 + (w + s) ^ 2)⁻¹ = Real.pi := by
        simpa [add_comm] using
          (integral_add_right_eq_self (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) w).trans
            integral_univ_inv_one_add_sq
      have hib : ∫ s : ℝ, (1 + (w - s) ^ 2)⁻¹ = Real.pi :=
        (integral_sub_left_eq_self (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) volume w).trans
          integral_univ_inv_one_add_sq
      refine h1.trans_eq ?_; rw [integral_const_mul, integral_add ha hb, hia, hib]; ring
    have hpart2 : ∫ s in Ioi r, 2 * (1 + w ^ 2)⁻¹ * s ^ (-2 : ℝ) ≤ 4 / (1 + w ^ 2) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr]
      have hinvr : (-r ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1)) = r⁻¹ := by
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
      rw [hinvr]
      have hr1 : 1 / 2 ≤ r := by
        have h1sq : 1 ≤ Real.sqrt (1 + w ^ 2) :=
          Real.one_le_sqrt.mpr (by linarith [sq_nonneg w])
        dsimp [r]; linarith
      have hr_inv : r⁻¹ ≤ 2 := (inv_le_comm₀ hr two_pos).mpr (by linarith)
      calc 2 * (1 + w ^ 2)⁻¹ * r⁻¹ ≤ 2 * (1 + w ^ 2)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left hr_inv (by positivity)
        _ = 4 / (1 + w ^ 2) := by ring
    exact hdom_le.trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
  have hIoi : ∫ s in Ioi (0 : ℝ), |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| ≤
      (52 + 8 * Real.pi) / (1 + w ^ 2) := by
    rw [hsplit]; exact (add_le_add hinner houter).trans_eq (by ring)
  have hscale_univ :
      ∫ h : ℝ, |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| =
        2 * (Real.pi * t ^ 2)⁻¹ *
          ∫ s in Ioi (0 : ℝ), |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| := by
    have hev : ∀ h : ℝ,
        |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x (-h)| =
          |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| := fun h ↦ by
      rw [secondDiffKernel1D_even]
    have hint_k : Integrable
        (fun h ↦ |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h|) :=
      (fracLaplacian1D_half_cauchyPoissonHeatKernel ht x y).1.abs
    have hsplit_k :
        ∫ h : ℝ, |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| =
          2 * ∫ h in Ioi (0 : ℝ),
            |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| := by
      have hneg : ∫ h in Iio (0 : ℝ),
            |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| =
          ∫ h in Ioi (0 : ℝ),
            |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding
          (fun h ↦ |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h|)
          (Ioi (0 : ℝ))
        have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
          ext z; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
        rw [hpre] at hmp
        rw [← hmp]; exact setIntegral_congr_fun measurableSet_Iio fun z _ ↦ (hev z).symm
      have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
        Set.disjoint_left.mpr fun z h1 h2 ↦ not_lt.mpr h1.le h2
      have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
        refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (subset_univ _), measure_empty], ?_⟩
        refine measure_mono_null (t := ({0} : Set ℝ)) (fun z hz ↦ ?_) (by simp)
        simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, true_and, not_or, not_lt,
          mem_singleton_iff] at hz ⊢
        exact le_antisymm hz.2 hz.1
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union hdisj measurableSet_Ioi hint_k.integrableOn hint_k.integrableOn, hneg]
      ring
    rw [hsplit_k]
    have hcomp :
        ∫ s in Ioi (0 : ℝ),
            |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x (t * s)| =
          t⁻¹ * ∫ h in Ioi (0 : ℝ),
            |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| := by
      rw [integral_comp_mul_left_Ioi
        (fun h ↦ |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h|) 0 ht,
        mul_zero, smul_eq_mul]
    have hpt :
        ∫ s in Ioi (0 : ℝ),
            |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x (t * s)| =
          (Real.pi * t ^ 3)⁻¹ *
            ∫ s in Ioi (0 : ℝ), |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [hrew_pos s, abs_mul, abs_of_pos (by positivity)]
    have hsol :
        ∫ h in Ioi (0 : ℝ),
            |secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h| =
          (Real.pi * t ^ 2)⁻¹ *
            ∫ s in Ioi (0 : ℝ), |secondDiffKernel1D (fun z ↦ (1 + z ^ 2)⁻¹) w s| := by
      have := congrArg (t * ·) (hcomp.symm.trans hpt)
      simp only [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
      rw [this]; field_simp [ht.ne', Real.pi_ne_zero]
    rw [hsol]; ring
  rw [hscale_univ]
  have hmul := mul_le_mul_of_nonneg_left hIoi (by positivity : 0 ≤ 2 * (Real.pi * t ^ 2)⁻¹)
  refine hmul.trans_eq ?_; dsimp [w]; ring

/-- Uniform locally constant `(1 + y ^ 2)⁻¹` domination on `Metric.ball x₀ 1 ×ˢ Ioo (t₀/2) (3*t₀/2)`
for the Cauchy–Poisson kernel and its `∂_t`, `∂_x`, `∂_x^2` derivatives. -/
private lemma cauchyPoisson_local_domination (x₀ : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C ≥ 0, ∀ p ∈ Metric.ball x₀ 1 ×ˢ Ioo (t₀ / 2) (3 * t₀ / 2), ∀ y : ℝ,
      cauchyPoissonHeatKernel p.2 (p.1 - y) ≤ C * (1 + y ^ 2)⁻¹ ∧
        |(((p.1 - y) ^ 2 - p.2 ^ 2) / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2))| ≤
          C * (1 + y ^ 2)⁻¹ ∧
        |((p.2 / Real.pi) * (-(2 * (p.1 - y)) / (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2))| ≤
          C * (1 + y ^ 2)⁻¹ ∧
        |((p.2 / Real.pi) *
            ((6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2) / (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3))| ≤
          C * (1 + y ^ 2)⁻¹ := by
  let Cx : ℝ := 2 * (1 + (|x₀| + 1) ^ 2)
  let Mt : ℝ := max (3 * t₀ / 2) (t₀ / 2)⁻¹
  let C₀ : ℝ := Cx * Mt / Real.pi
  let M : ℝ := 1 + (t₀ / 2)⁻¹ + 6 * ((t₀ / 2) ^ 2)⁻¹
  have hC0_nn : 0 ≤ C₀ := by positivity
  refine ⟨M * C₀ + 1, by positivity, fun p hp y ↦ ?_⟩
  have hx_abs : |p.1| ≤ |x₀| + 1 := by
    have hball : |p.1 - x₀| < 1 := by simpa [Real.dist_eq] using hp.1
    have htr := abs_add_le (p.1 - x₀) x₀
    rw [show (p.1 - x₀) + x₀ = p.1 by ring] at htr
    linarith
  have hx_sq : p.1 ^ 2 ≤ (|x₀| + 1) ^ 2 := by
    rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg p.1) hx_abs 2
  have hp2_lo : t₀ / 2 < p.2 := hp.2.1
  have hp2_hi : p.2 < 3 * t₀ / 2 := hp.2.2
  have hp2_pos : 0 < p.2 := (half_pos ht₀).trans hp2_lo
  have hmax_le : max p.2 p.2⁻¹ ≤ Mt :=
    max_le_max hp2_hi.le (inv_anti₀ (half_pos ht₀) hp2_lo.le)
  have hK_le : cauchyPoissonHeatKernel p.2 (p.1 - y) ≤ C₀ * (1 + y ^ 2)⁻¹ := by
    have hle := cauchyPoissonHeatKernel_le_inv_one_add_sq hp2_pos p.1 y
    have hcx : 2 * (1 + p.1 ^ 2) ≤ Cx := by dsimp [Cx]; linarith
    have h1 : 2 * (1 + p.1 ^ 2) * max p.2 p.2⁻¹ / Real.pi ≤ C₀ :=
      div_le_div_of_nonneg_right
        (mul_le_mul hcx hmax_le (by positivity) (by positivity)) Real.pi_pos.le
    exact hle.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hk_eq := cauchyPoissonHeatKernel_real_of_pos hp2_pos (p.1 - y)
  have hden_pos : 0 < p.2 ^ 2 + (p.1 - y) ^ 2 := by positivity
  have hp2_inv : p.2⁻¹ ≤ (t₀ / 2)⁻¹ := inv_anti₀ (half_pos ht₀) hp2_lo.le
  have hM_ge1 : (1 : ℝ) ≤ M :=
    le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by positivity)) (by positivity)
  have hinv_le_M : (t₀ / 2)⁻¹ ≤ M := by
    dsimp [M]; linarith [show 0 ≤ 1 + 6 * ((t₀ / 2) ^ 2)⁻¹ by positivity]
  have hC0_le : C₀ ≤ M * C₀ + 1 :=
    (le_mul_of_one_le_left hC0_nn hM_ge1).trans (le_add_of_nonneg_right zero_le_one)
  have hinv_C0_le : (t₀ / 2)⁻¹ * C₀ ≤ M * C₀ + 1 :=
    (mul_le_mul_of_nonneg_right hinv_le_M hC0_nn).trans (le_add_of_nonneg_right zero_le_one)
  have h0 : cauchyPoissonHeatKernel p.2 (p.1 - y) ≤ (M * C₀ + 1) * (1 + y ^ 2)⁻¹ :=
    hK_le.trans (mul_le_mul_of_nonneg_right hC0_le (by positivity))
  have h_inv_step : ∀ {num : ℝ}, |num| ≤ p.2 ^ 2 + (p.1 - y) ^ 2 →
      |num| / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2) ≤ (M * C₀ + 1) * (1 + y ^ 2)⁻¹ := by
    intro num hnum
    have hdiv : (p.2 ^ 2 + (p.1 - y) ^ 2) / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2) =
        p.2⁻¹ * cauchyPoissonHeatKernel p.2 (p.1 - y) := by
      rw [hk_eq]; field_simp [hp2_pos.ne', Real.pi_ne_zero, hden_pos.ne']
    calc |num| / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2)
      _ ≤ (p.2 ^ 2 + (p.1 - y) ^ 2) / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = p.2⁻¹ * cauchyPoissonHeatKernel p.2 (p.1 - y) := hdiv
      _ ≤ (t₀ / 2)⁻¹ * (C₀ * (1 + y ^ 2)⁻¹) :=
          mul_le_mul hp2_inv hK_le (cauchyPoissonHeatKernel_nonneg _ _) (by positivity)
      _ ≤ (M * C₀ + 1) * (1 + y ^ 2)⁻¹ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hinv_C0_le (by positivity)
  have h1 : |((p.1 - y) ^ 2 - p.2 ^ 2) / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2)| ≤
      (M * C₀ + 1) * (1 + y ^ 2)⁻¹ := by
    rw [abs_div, abs_of_pos (mul_pos Real.pi_pos (pow_pos hden_pos 2))]
    refine h_inv_step ?_
    rw [abs_le]
    exact ⟨by linarith [sq_nonneg (p.1 - y), sq_nonneg p.2],
      by linarith [sq_nonneg (p.1 - y), sq_nonneg p.2]⟩
  have h2 : |((p.2 / Real.pi) * (-(2 * (p.1 - y)) / (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2))| ≤
      (M * C₀ + 1) * (1 + y ^ 2)⁻¹ := by
    have hrew2 : (p.2 / Real.pi) * (-(2 * (p.1 - y)) / (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2) =
        -(2 * p.2 * (p.1 - y)) / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2) := by
      have hden2 : (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hden2]
    rw [hrew2, abs_div, abs_of_pos (mul_pos Real.pi_pos (pow_pos hden_pos 2))]
    refine h_inv_step ?_
    rw [abs_neg, abs_le]
    constructor <;> nlinarith [sq_nonneg (p.2 - (p.1 - y)), sq_nonneg (p.2 + (p.1 - y))]
  have h3 : |((p.2 / Real.pi) *
        ((6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2) / (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3))| ≤
      (M * C₀ + 1) * (1 + y ^ 2)⁻¹ := by
    have hrew_prod : (p.2 / Real.pi) *
          ((6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2) / (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3) =
        (p.2 * (6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2)) /
          (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3) := by
      have hden3 : (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hden3]
    rw [hrew_prod, abs_div, abs_of_pos (mul_pos Real.pi_pos (pow_pos hden_pos 3))]
    have hnum : |p.2 * (6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2)| ≤
        6 * p.2 * (p.2 ^ 2 + (p.1 - y) ^ 2) := by
      rw [abs_mul, abs_of_pos hp2_pos]
      have hpoly : |6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2| ≤ 6 * (p.2 ^ 2 + (p.1 - y) ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p.1 - y), sq_nonneg p.2]
      exact (mul_le_mul_of_nonneg_left hpoly hp2_pos.le).trans_eq (by ring)
    have hdiv : (6 * p.2 * (p.2 ^ 2 + (p.1 - y) ^ 2)) /
          (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3) =
        (6 / (p.2 ^ 2 + (p.1 - y) ^ 2)) * cauchyPoissonHeatKernel p.2 (p.1 - y) := by
      rw [hk_eq]; field_simp [hp2_pos.ne', Real.pi_ne_zero, hden_pos.ne']
    have hinv2 : 6 / (p.2 ^ 2 + (p.1 - y) ^ 2) ≤ 6 * ((t₀ / 2) ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
      have hp2sq : (t₀ / 2) ^ 2 ≤ p.2 ^ 2 :=
        pow_le_pow_left₀ (half_pos ht₀).le hp2_lo.le 2
      linarith [sq_nonneg (p.1 - y)]
    have h6_le : 6 * ((t₀ / 2) ^ 2)⁻¹ * C₀ ≤ M * C₀ + 1 := by
      have hle : 6 * ((t₀ / 2) ^ 2)⁻¹ ≤ M := by
        dsimp [M]; linarith [show 0 ≤ 1 + (t₀ / 2)⁻¹ by positivity]
      exact (mul_le_mul_of_nonneg_right hle hC0_nn).trans (le_add_of_nonneg_right zero_le_one)
    calc |p.2 * (6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2)| / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3)
      _ ≤ (6 * p.2 * (p.2 ^ 2 + (p.1 - y) ^ 2)) / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (6 / (p.2 ^ 2 + (p.1 - y) ^ 2)) * cauchyPoissonHeatKernel p.2 (p.1 - y) := hdiv
      _ ≤ (6 * ((t₀ / 2) ^ 2)⁻¹) * (C₀ * (1 + y ^ 2)⁻¹) :=
          mul_le_mul hinv2 hK_le (cauchyPoissonHeatKernel_nonneg _ _) (by positivity)
      _ = (6 * ((t₀ / 2) ^ 2)⁻¹ * C₀) * (1 + y ^ 2)⁻¹ := by ring
      _ ≤ (M * C₀ + 1) * (1 + y ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right h6_le (by positivity)
  exact ⟨h0, h1, h2, h3⟩

/-- Dominated joint continuity helper for parametric integrals on `ℝ × (0, T)`. -/
private lemma continuousOn_strip_of_dominated {μ : Measure ℝ}
    (hμ : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ) {T : ℝ}
    (F : ℝ × ℝ → ℝ → ℝ)
    (hF_meas : ∀ (x₀ t₀ : ℝ), 0 < t₀ →
      ∀ p ∈ Metric.ball x₀ 1 ×ˢ Ioo (t₀ / 2) (3 * t₀ / 2), AEStronglyMeasurable (F p) μ)
    (hF_dom : ∀ (x₀ t₀ : ℝ), 0 < t₀ →
      ∃ C : ℝ, ∀ p ∈ Metric.ball x₀ 1 ×ˢ Ioo (t₀ / 2) (3 * t₀ / 2),
        ∀ y : ℝ, ‖F p y‖ ≤ C * (1 + y ^ 2)⁻¹)
    (hF_cont : ∀ (x₀ t₀ : ℝ), 0 < t₀ → ∀ y : ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ F p y) (Metric.ball x₀ 1 ×ˢ Ioo (t₀ / 2) (3 * t₀ / 2))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y : ℝ, F p y ∂μ) ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T) := by
  refine fun ⟨x₀, t₀⟩ hp₀ ↦ ?_
  have ht₀ : 0 < t₀ := hp₀.2.1
  obtain ⟨C, hbd⟩ := hF_dom x₀ t₀ ht₀
  have hsub : ((Metric.ball x₀ 1 ×ˢ Ioo (t₀ / 2) (3 * t₀ / 2)) : Set (ℝ × ℝ)) ∈ 𝓝 (x₀, t₀) :=
    (IsOpen.prod Metric.isOpen_ball isOpen_Ioo).mem_nhds
      ⟨Metric.mem_ball_self one_pos, half_lt_self ht₀, by linarith⟩
  have hcont_at : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ y : ℝ, F p y ∂μ) (x₀, t₀) :=
    (continuousOn_of_dominated
      (F := F) (bound := fun y ↦ C * (1 + y ^ 2)⁻¹)
      (s := Metric.ball x₀ 1 ×ˢ Ioo (t₀ / 2) (3 * t₀ / 2))
      (fun p hp ↦ hF_meas x₀ t₀ ht₀ p hp)
      (fun p hp ↦ .of_forall fun y ↦ hbd p hp y)
      (hμ.const_mul C)
      (.of_forall fun y ↦ hF_cont x₀ t₀ ht₀ y)).continuousAt hsub
  exact hcont_at.continuousWithinAt

/-- Any Borel measure on `ℝ` with `Integrable (fun y ↦ (1 + y ^ 2)⁻¹) μ` is `σ`-finite (hence
`SFinite`). -/
theorem sigmaFinite_of_integrable_inv_one_add_sq {μ : Measure ℝ}
    (hμ : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ) : SigmaFinite μ := by
  refine ⟨⟨⟨fun n ↦ Metric.closedBall (0 : ℝ) (n : ℝ), ?_, ?_, ?_⟩⟩⟩
  · exact fun _ ↦ mem_univ _
  · intro n
    have hc_pos : 0 < (1 + (n : ℝ) ^ 2)⁻¹ := by positivity
    have hsub : Metric.closedBall (0 : ℝ) (n : ℝ) ⊆
        {y : ℝ | (1 + (n : ℝ) ^ 2)⁻¹ ≤ (1 + y ^ 2)⁻¹} := by
      intro y hy
      rw [mem_ofPred_eq]
      have hy_abs : |y| ≤ (n : ℝ) := by simpa [Real.dist_eq] using hy
      have hysq : y ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
      exact inv_anti₀ (by positivity) (add_le_add_right hysq 1)
    exact (measure_mono hsub).trans_lt (Integrable.measure_ge_lt_top hμ hc_pos)
  · ext y
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      Set.mem_univ, iff_true]
    exact exists_nat_ge |y|

/-- Every Poisson–Radon integral `P_μ` of a Borel measure satisfying
`Integrable (fun y ↦ (1 + y ^ 2)⁻¹) μ` is a classical solution of `∂_t u + (-Δ)^{1/2} u = 0` on
`S_T` for every `T > 0`. -/
theorem isFracHeatHalfSolutionOn_poissonMeasureIntegral {μ : Measure ℝ}
    (hμ : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ) {T : ℝ} (hT : 0 < T) :
    IsFracHeatHalfSolutionOn (fun x t ↦ poissonMeasureIntegral μ t x) T := by
  have _ : SigmaFinite μ := sigmaFinite_of_integrable_inv_one_add_sq hμ
  have hcont_u : ContinuousOn (fun p : ℝ × ℝ ↦ poissonMeasureIntegral μ p.2 p.1)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T) := by
    refine continuousOn_strip_of_dominated hμ
      (fun (p : ℝ × ℝ) (y : ℝ) ↦ cauchyPoissonHeatKernel p.2 (p.1 - y)) ?_ ?_ ?_
    · intro x₀ t₀ ht₀ p hp
      exact (integrable_cauchyPoissonHeatKernel_sub hμ
        ((half_pos ht₀).trans hp.2.1) p.1).aestronglyMeasurable
    · intro x₀ t₀ ht₀
      obtain ⟨C, _, hbd⟩ := cauchyPoisson_local_domination x₀ ht₀
      exact ⟨C, fun p hp y ↦ by
        rw [Real.norm_of_nonneg (cauchyPoissonHeatKernel_nonneg _ _)]
        exact (hbd p hp y).1⟩
    · intro x₀ t₀ ht₀ y
      refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ p.2 / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2)))
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_) fun p hp ↦ ?_
      · have := (half_pos ht₀).trans hp.2.1; positivity
      · exact cauchyPoissonHeatKernel_real_of_pos ((half_pos ht₀).trans hp.2.1) (p.1 - y)
  have hdt : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ poissonMeasureIntegral μ s x)
        (∫ y : ℝ, (((x - y) ^ 2 - t ^ 2) / (Real.pi * (t ^ 2 + (x - y) ^ 2) ^ 2)) ∂μ) t := by
    intro x t ht
    obtain ⟨C, _, hbd⟩ := cauchyPoisson_local_domination x ht.1
    have hs_nhds : Ioo (t / 2) (3 * t / 2) ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨half_lt_self ht.1, by linarith [ht.1]⟩
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s y ↦ cauchyPoissonHeatKernel s (x - y))
      (F' := fun s y ↦ ((x - y) ^ 2 - s ^ 2) / (Real.pi * (s ^ 2 + (x - y) ^ 2) ^ 2))
      (bound := fun y ↦ C * (1 + y ^ 2)⁻¹)
      hs_nhds ?_ (integrable_cauchyPoissonHeatKernel_sub hμ ht.1 x) ?_ ?_ (hμ.const_mul C) ?_
    · exact hres.2
    · filter_upwards [hs_nhds] with s hs
      exact (integrable_cauchyPoissonHeatKernel_sub hμ
        ((half_pos ht.1).trans hs.1) x).aestronglyMeasurable
    · exact Continuous.aestronglyMeasurable <| Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by
        have := ht.1; positivity
    · refine .of_forall fun y s hs ↦ ?_
      rw [Real.norm_eq_abs]
      exact (hbd (x, s) ⟨Metric.mem_ball_self one_pos, hs⟩ y).2.1
    · refine .of_forall fun y s hs ↦ ?_
      exact hasDerivAt_cauchyPoissonHeatKernel_real ((half_pos ht.1).trans hs.1) x y
  have hcont_dt : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun s ↦ poissonMeasureIntegral μ s p.1) p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T) := by
    have heq_dt : Set.EqOn
        (fun p : ℝ × ℝ ↦ deriv (fun s ↦ poissonMeasureIntegral μ s p.1) p.2)
        (fun p : ℝ × ℝ ↦
          ∫ y : ℝ, (((p.1 - y) ^ 2 - p.2 ^ 2) / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2)) ∂μ)
        ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T) := fun p hp ↦ (hdt p.1 p.2 hp.2).deriv
    refine ContinuousOn.congr ?_ heq_dt
    refine continuousOn_strip_of_dominated hμ (fun (p : ℝ × ℝ) (y : ℝ) ↦
      ((p.1 - y) ^ 2 - p.2 ^ 2) / (Real.pi * (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 2)) ?_ ?_ ?_
    · intro x₀ t₀ ht₀ p hp
      exact (Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by
        have := (half_pos ht₀).trans hp.2.1; positivity).aestronglyMeasurable
    · intro x₀ t₀ ht₀
      obtain ⟨C, _, hbd⟩ := cauchyPoisson_local_domination x₀ ht₀
      exact ⟨C, fun p hp y ↦ by rw [Real.norm_eq_abs]; exact (hbd p hp y).2.1⟩
    · intro x₀ t₀ ht₀ y
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by
        have := (half_pos ht₀).trans hp.2.1; positivity
  have hdx1 : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : ℝ,
      HasDerivAt (fun z ↦ poissonMeasureIntegral μ t z)
        (∫ y : ℝ, ((t / Real.pi) * (-(2 * (x - y)) / (t ^ 2 + (x - y) ^ 2) ^ 2)) ∂μ) x := by
    intro t ht x
    obtain ⟨C, _, hbd⟩ := cauchyPoisson_local_domination x ht.1
    have hx_nhds : Metric.ball x 1 ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun z y ↦ cauchyPoissonHeatKernel t (z - y))
      (F' := fun z y ↦ (t / Real.pi) * (-(2 * (z - y)) / (t ^ 2 + (z - y) ^ 2) ^ 2))
      (bound := fun y ↦ C * (1 + y ^ 2)⁻¹)
      hx_nhds ?_ (integrable_cauchyPoissonHeatKernel_sub hμ ht.1 x) ?_ ?_ (hμ.const_mul C) ?_
    · exact hres.2
    · filter_upwards [hx_nhds] with z _
      exact (integrable_cauchyPoissonHeatKernel_sub hμ ht.1 z).aestronglyMeasurable
    · exact Continuous.aestronglyMeasurable <| Continuous.mul continuous_const <|
        Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by have := ht.1; positivity
    · refine .of_forall fun y z hz ↦ ?_
      rw [Real.norm_eq_abs]
      have ht_mem : t ∈ Ioo (t / 2) (3 * t / 2) := ⟨half_lt_self ht.1, by linarith [ht.1]⟩
      exact (hbd (z, t) ⟨hz, ht_mem⟩ y).2.2.1
    · refine .of_forall fun y z _ ↦ ?_
      have hfn : (fun w : ℝ ↦ cauchyPoissonHeatKernel t (w - y)) =
          fun w ↦ (t / Real.pi) * (t ^ 2 + (w - y) ^ 2)⁻¹ := by
        ext w; rw [cauchyPoissonHeatKernel_real_of_pos ht.1]; field_simp
      rw [hfn]
      have hz : HasDerivAt (fun w : ℝ ↦ t ^ 2 + (w - y) ^ 2) (2 * (z - y)) z := by
        simpa using ((hasDerivAt_id z).sub_const y |>.pow 2).const_add (t ^ 2)
      exact (hz.inv (by have := ht.1; positivity)).const_mul (t / Real.pi)
  have hdx2 : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : ℝ,
      HasDerivAt (fun z ↦ deriv (fun w ↦ poissonMeasureIntegral μ t w) z)
        (∫ y : ℝ, ((t / Real.pi) *
          ((6 * (x - y) ^ 2 - 2 * t ^ 2) / (t ^ 2 + (x - y) ^ 2) ^ 3)) ∂μ) x := by
    intro t ht x
    have hderiv_eq : (fun z ↦ deriv (fun w ↦ poissonMeasureIntegral μ t w) z) =
        fun z ↦ ∫ y : ℝ, ((t / Real.pi) * (-(2 * (z - y)) / (t ^ 2 + (z - y) ^ 2) ^ 2)) ∂μ :=
      funext fun z ↦ (hdx1 t ht z).deriv
    rw [hderiv_eq]
    obtain ⟨C, _, hbd⟩ := cauchyPoisson_local_domination x ht.1
    have hx_nhds : Metric.ball x 1 ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)
    have ht_mem : t ∈ Ioo (t / 2) (3 * t / 2) := ⟨half_lt_self ht.1, by linarith [ht.1]⟩
    have hmeas1 : ∀ z : ℝ, AEStronglyMeasurable
        (fun y : ℝ ↦ (t / Real.pi) * (-(2 * (z - y)) / (t ^ 2 + (z - y) ^ 2) ^ 2)) μ :=
      fun z ↦ Continuous.aestronglyMeasurable <| Continuous.mul continuous_const <|
        Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by have := ht.1; positivity
    have hint_x : Integrable (fun y : ℝ ↦
        (t / Real.pi) * (-(2 * (x - y)) / (t ^ 2 + (x - y) ^ 2) ^ 2)) μ := by
      refine (hμ.const_mul C).mono' (hmeas1 x) (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hbd (x, t) ⟨Metric.mem_ball_self one_pos, ht_mem⟩ y).2.2.1
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun z y ↦ (t / Real.pi) * (-(2 * (z - y)) / (t ^ 2 + (z - y) ^ 2) ^ 2))
      (F' := fun z y ↦ (t / Real.pi) * ((6 * (z - y) ^ 2 - 2 * t ^ 2) / (t ^ 2 + (z - y) ^ 2) ^ 3))
      (bound := fun y ↦ C * (1 + y ^ 2)⁻¹)
      hx_nhds ?_ hint_x ?_ ?_ (hμ.const_mul C) ?_
    · exact hres.2
    · filter_upwards [hx_nhds] with z _
      exact hmeas1 z
    · exact Continuous.aestronglyMeasurable <| Continuous.mul continuous_const <|
        Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by have := ht.1; positivity
    · refine .of_forall fun y z hz ↦ ?_
      rw [Real.norm_eq_abs]
      exact (hbd (z, t) ⟨hz, ht_mem⟩ y).2.2.2
    · refine .of_forall fun y z _ ↦ ?_
      have hnum : HasDerivAt (fun w : ℝ ↦ -(2 * (w - y))) (-2) z := by
        have h1 : HasDerivAt (fun w : ℝ ↦ 2 * (w - y)) 2 z := by
          simpa using ((hasDerivAt_id z).sub_const y).const_mul 2
        exact h1.neg
      have hden : HasDerivAt (fun w : ℝ ↦ (t ^ 2 + (w - y) ^ 2) ^ 2)
          (2 * (t ^ 2 + (z - y) ^ 2) * (2 * (z - y))) z := by
        have hz : HasDerivAt (fun w : ℝ ↦ t ^ 2 + (w - y) ^ 2) (2 * (z - y)) z := by
          simpa using ((hasDerivAt_id z).sub_const y |>.pow 2).const_add (t ^ 2)
        convert hz.pow 2 using 1; ring
      have hd := ((hnum.div hden (by have := ht.1; positivity)).const_mul (t / Real.pi))
      convert hd using 1
      have hpos : t ^ 2 + (z - y) ^ 2 ≠ 0 := by have := ht.1; positivity
      field_simp [Real.pi_ne_zero, hpos]; ring
  have hcont_x2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv (fun z ↦ poissonMeasureIntegral μ p.2 z)) p.1)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T) := by
    have heq_x2 : Set.EqOn
        (fun p : ℝ × ℝ ↦ deriv (deriv (fun z ↦ poissonMeasureIntegral μ p.2 z)) p.1)
        (fun p : ℝ × ℝ ↦ ∫ y : ℝ, ((p.2 / Real.pi) *
          ((6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2) / (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3)) ∂μ)
        ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 T) := fun p hp ↦ (hdx2 p.2 hp.2 p.1).deriv
    refine ContinuousOn.congr ?_ heq_x2
    refine continuousOn_strip_of_dominated hμ (fun (p : ℝ × ℝ) (y : ℝ) ↦
      (p.2 / Real.pi) * ((6 * (p.1 - y) ^ 2 - 2 * p.2 ^ 2) / (p.2 ^ 2 + (p.1 - y) ^ 2) ^ 3))
      ?_ ?_ ?_
    · intro x₀ t₀ ht₀ p hp
      exact (Continuous.mul continuous_const <| Continuous.div (by fun_prop) (by fun_prop)
        fun y ↦ by have := (half_pos ht₀).trans hp.2.1; positivity).aestronglyMeasurable
    · intro x₀ t₀ ht₀
      obtain ⟨C, _, hbd⟩ := cauchyPoisson_local_domination x₀ ht₀
      exact ⟨C, fun p hp y ↦ by rw [Real.norm_eq_abs]; exact (hbd p hp y).2.2.2⟩
    · intro x₀ t₀ ht₀ y
      exact ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp ↦ by have := (half_pos ht₀).trans hp.2.1; positivity)
  have hcontdiff : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContDiff ℝ 2 (fun z ↦ poissonMeasureIntegral μ t z) := by
    intro t ht
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hdx1 t ht x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hdx2 t ht x).differentiableAt, ?_⟩
    have hcont_sub : Continuous (fun x : ℝ ↦
        deriv (deriv (fun z ↦ poissonMeasureIntegral μ t z)) x) := by
      rw [continuousOn_univ.symm]
      exact hcont_x2.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x _ ↦ ⟨mem_univ x, ht⟩
    exact hcont_sub
  have hker_int : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Integrable (secondDiffKernel1D (fun z ↦ poissonMeasureIntegral μ t z) x) ∧
        deriv (fun s ↦ poissonMeasureIntegral μ s x) t +
          fracLaplacian1D (1 / 2) (fun z ↦ poissonMeasureIntegral μ t z) x = 0 := by
    intro x t ht
    let F : ℝ → ℝ → ℝ := fun h y ↦
      secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h
    have hF_meas_strong : StronglyMeasurable (Function.uncurry F) := by
      have heq_ae : Function.uncurry F = fun p : ℝ × ℝ ↦
          ((cauchyPoissonHeatKernel t (x + p.1 - p.2) +
            cauchyPoissonHeatKernel t (x - p.1 - p.2) -
              2 * cauchyPoissonHeatKernel t (x - p.2)) / p.1 ^ 2) :=
        funext fun p ↦ secondDiffKernel1D_def _ x p.1
      rw [heq_ae]
      have hnum : Continuous fun p : ℝ × ℝ ↦
          cauchyPoissonHeatKernel t (x + p.1 - p.2) +
            cauchyPoissonHeatKernel t (x - p.1 - p.2) -
            2 * cauchyPoissonHeatKernel t (x - p.2) :=
        (((continuous_cauchyPoissonHeatKernel t).comp (by fun_prop)).add
          ((continuous_cauchyPoissonHeatKernel t).comp (by fun_prop))).sub
          (continuous_const.mul ((continuous_cauchyPoissonHeatKernel t).comp (by fun_prop)))
      exact (hnum.measurable.div (continuous_fst.pow 2).measurable).stronglyMeasurable
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ) :=
      hF_meas_strong.aestronglyMeasurable
    have hF_int_y : ∀ y : ℝ, Integrable (fun h : ℝ ↦ F h y) volume :=
      fun y ↦ (fracLaplacian1D_half_cauchyPoissonHeatKernel ht.1 x y).1
    let C_t : ℝ := (2 * (52 + 8 * Real.pi) / (Real.pi * t ^ 2)) *
      (max (t ^ 2) 1 * (2 * (1 + x ^ 2)))
    have hbound_y : ∀ y : ℝ, ∫ h : ℝ, ‖F h y‖ ≤ C_t * (1 + y ^ 2)⁻¹ := by
      intro y
      have h1 := integral_abs_secondDiffKernel1D_cauchyPoisson_le ht.1 x y
      have h1y : 1 + y ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + (x - y) ^ 2) := by
        have hxy : y ^ 2 ≤ 2 * (x ^ 2 + (x - y) ^ 2) := by nlinarith [sq_nonneg (2 * x - y)]
        nlinarith [sq_nonneg x, sq_nonneg (x - y)]
      have h2t : 1 + (x - y) ^ 2 ≤ max (t ^ 2) 1 * (1 + (x - y) ^ 2 / t ^ 2) := by
        rcases le_or_gt t 1 with ht1 | ht1
        · have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1]
          rw [max_eq_right ht2, one_mul]
          have : (x - y) ^ 2 ≤ (x - y) ^ 2 / t ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos ht.1)]
            nlinarith [sq_nonneg (x - y)]
          linarith
        · have ht2 : 1 ≤ t ^ 2 := by nlinarith
          rw [max_eq_left ht2, mul_one_add, mul_div_cancel₀ _ (sq_pos_of_pos ht.1).ne']
          linarith [ht2]
      have hinv_le : (1 + (x - y) ^ 2 / t ^ 2)⁻¹ ≤
          (max (t ^ 2) 1 * (2 * (1 + x ^ 2))) * (1 + y ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← le_div_iff₀' (by positivity)]
        calc 1 + y ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + (x - y) ^ 2) := h1y
          _ ≤ 2 * (1 + x ^ 2) * (max (t ^ 2) 1 * (1 + (x - y) ^ 2 / t ^ 2)) :=
              mul_le_mul_of_nonneg_left h2t (by positivity)
          _ = (max (t ^ 2) 1 * (2 * (1 + x ^ 2))) / (1 + (x - y) ^ 2 / t ^ 2)⁻¹ := by
              rw [div_inv_eq_mul]; ring
      calc ∫ h : ℝ, ‖F h y‖
        _ ≤ (2 * (52 + 8 * Real.pi) / (Real.pi * t ^ 2)) * (1 + (x - y) ^ 2 / t ^ 2)⁻¹ := h1
        _ ≤ (2 * (52 + 8 * Real.pi) / (Real.pi * t ^ 2)) *
              ((max (t ^ 2) 1 * (2 * (1 + x ^ 2))) * (1 + y ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = C_t * (1 + y ^ 2)⁻¹ := by dsimp [C_t]; ring
    have hF_prod : Integrable (Function.uncurry F) (volume.prod μ) := by
      refine (integrable_prod_iff' hF_meas).mpr ⟨.of_forall hF_int_y, ?_⟩
      refine (hμ.const_mul C_t).mono' ?_ (.of_forall fun y ↦ ?_)
      · exact hF_meas_strong.norm.integral_prod_left'.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hbound_y y
    have hswap : (∫ h : ℝ, ∫ y : ℝ, F h y ∂μ ∂volume) =
        ∫ y : ℝ, ∫ h : ℝ, F h y ∂volume ∂μ :=
      integral_integral_swap hF_prod
    have heq_f : secondDiffKernel1D (fun z ↦ poissonMeasureIntegral μ t z) x =
        fun h ↦ ∫ y : ℝ, F h y ∂μ := by
      ext h
      rcases eq_or_ne h 0 with rfl | hh
      · simp [F]
      · have hx1 := integrable_cauchyPoissonHeatKernel_sub hμ ht.1 (x + h)
        have hx2 := integrable_cauchyPoissonHeatKernel_sub hμ ht.1 (x - h)
        have hx0 := integrable_cauchyPoissonHeatKernel_sub hμ ht.1 x
        simp only [secondDiffKernel1D_def, F, poissonMeasureIntegral_def]
        have hsub1 : (∫ y : ℝ, (cauchyPoissonHeatKernel t (x + h - y) +
            cauchyPoissonHeatKernel t (x - h - y)) - 2 * cauchyPoissonHeatKernel t (x - y) ∂μ) =
          (∫ y : ℝ, cauchyPoissonHeatKernel t (x + h - y) +
            cauchyPoissonHeatKernel t (x - h - y) ∂μ) -
            ∫ y : ℝ, 2 * cauchyPoissonHeatKernel t (x - y) ∂μ :=
          integral_sub (hx1.add hx2) (hx0.const_mul 2)
        have hadd1 := integral_add hx1 hx2
        have hcm1 : ∫ y : ℝ, 2 * cauchyPoissonHeatKernel t (x - y) ∂μ =
            2 * ∫ y : ℝ, cauchyPoissonHeatKernel t (x - y) ∂μ := integral_const_mul 2 _
        rw [div_eq_mul_inv, ← hadd1, ← hcm1, ← hsub1, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; rw [div_eq_mul_inv]
    have hker_int1 : Integrable (secondDiffKernel1D (fun z ↦ poissonMeasureIntegral μ t z) x) := by
      rw [heq_f]; exact hF_prod.integral_prod_left
    refine ⟨hker_int1, ?_⟩
    have hbr := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hker_int1
    have hsplit_ev : ∀ {g : ℝ → ℝ}, (∀ h : ℝ, g (-h) = g h) → Integrable g →
        ∫ h : ℝ, g h = 2 * ∫ h in Ioi (0 : ℝ), g h := by
      intro g hgev hg
      have hneg : ∫ h in Iio (0 : ℝ), g h = ∫ h in Ioi (0 : ℝ), g h := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding g (Ioi (0 : ℝ))
        have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
          ext z; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
        rw [hpre] at hmp
        rw [← hmp]; exact setIntegral_congr_fun measurableSet_Iio fun z _ ↦ (hgev z).symm
      have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
        Set.disjoint_left.mpr fun z h1 h2 ↦ not_lt.mpr h1.le h2
      have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
        refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (subset_univ _), measure_empty], ?_⟩
        refine measure_mono_null (t := ({0} : Set ℝ)) (fun z hz ↦ ?_) (by simp)
        simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, true_and, not_or, not_lt,
          mem_singleton_iff] at hz ⊢
        exact le_antisymm hz.2 hz.1
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn, hneg]; ring
    have hhl_swap : halfLaplacian1D (fun z ↦ poissonMeasureIntegral μ t z) x =
        ∫ y : ℝ, halfLaplacian1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x ∂μ := by
      have hdiv2 : halfLaplacian1D (fun z ↦ poissonMeasureIntegral μ t z) x =
          (2 : ℝ)⁻¹ * ∫ h : ℝ, ∫ y : ℝ, F h y ∂μ := by
        rw [halfLaplacian1D_def, ← heq_f]
        linarith [hsplit_ev (secondDiffKernel1D_even _ x) hker_int1]
      have hint_right : (2 : ℝ)⁻¹ * ∫ h : ℝ, ∫ y : ℝ, F h y ∂μ =
          ∫ y : ℝ, halfLaplacian1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x ∂μ := by
        rw [hswap]
        have hcm := (integral_const_mul (μ := μ) (2 : ℝ)⁻¹ (fun y : ℝ ↦ ∫ h : ℝ, F h y ∂volume))
        rw [← hcm]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [halfLaplacian1D_def]
        have hs2 := hsplit_ev (secondDiffKernel1D_even
          (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x) (hF_int_y y)
        have hFy : (∫ h : ℝ, F h y) =
            ∫ h : ℝ, secondDiffKernel1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x h := rfl
        linarith
      exact hdiv2.trans hint_right
    have hfl_eq : fracLaplacian1D (1 / 2) (fun z ↦ poissonMeasureIntegral μ t z) x =
        ∫ y : ℝ, ((t ^ 2 - (x - y) ^ 2) / (Real.pi * (t ^ 2 + (x - y) ^ 2) ^ 2)) ∂μ := by
      have heq_y : ∀ y : ℝ,
          halfLaplacian1D (fun z ↦ cauchyPoissonHeatKernel t (z - y)) x =
            -Real.pi * ((t ^ 2 - (x - y) ^ 2) / (Real.pi * (t ^ 2 + (x - y) ^ 2) ^ 2)) := by
        intro y
        have hfr := fracLaplacian1D_half_cauchyPoissonHeatKernel ht.1 x y
        rw [halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hfr.1, hfr.2]
      simp_rw [heq_y, integral_const_mul] at hhl_swap
      rw [hbr] at hhl_swap
      exact mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) hhl_swap
    rw [(hdt x t ht).deriv, hfl_eq]
    have heq_neg :
        ∫ y : ℝ, ((t ^ 2 - (x - y) ^ 2) / (Real.pi * (t ^ 2 + (x - y) ^ 2) ^ 2)) ∂μ =
          -∫ y : ℝ, (((x - y) ^ 2 - t ^ 2) / (Real.pi * (t ^ 2 + (x - y) ^ 2) ^ 2)) ∂μ := by
      rw [← integral_neg]; refine integral_congr_ae (.of_forall fun y ↦ ?_); ring
    rw [heq_neg, add_neg_cancel]
  exact ⟨hT, hcont_u, fun x t ht ↦ (hdt x t ht).differentiableAt, hcont_dt, hcontdiff, hcont_x2,
    fun x t ht ↦ (hker_int x t ht).1, fun x t ht ↦ (hker_int x t ht).2⟩

end FractionalEvolution
