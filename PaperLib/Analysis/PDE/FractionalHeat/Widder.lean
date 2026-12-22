module

public import PaperLib.Analysis.PDE.FractionalHeat.SchwarzReflection

import PaperLib.Analysis.FractionalEvolution.HalfLaplacian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Widder Uniqueness and Poisson Representation for the Half-Heat Equation

This module establishes the Widder representation, uniqueness, and interior smoothness theorems
for nonnegative strong solutions of the one-dimensional fractional heat equation
`∂_t v + (-Δ)^{1/2} v = 0` on `ℝ × [τ, T)`, together with sharpness showing that upper-half-plane
harmonicity alone does not imply uniqueness:

1. **Widder representation and uniqueness on `ℝ × [τ, T)`**: every nonnegative strong solution `v`
   on `ℝ × [τ, T)` satisfies `v(x, t) = cauchyPoissonSemigroup1D τ (fun y ↦ v y τ) x t` on
   `ℝ × [τ, T)` and `v(x, t) = ∫ y, cauchyHeatKernel1D (x - y) (t - τ) * v y τ` for `t ∈ (τ, T)`,
   is uniquely determined by its initial trace `v(·, τ)`, and is jointly `C^∞` on `ℝ × (τ, T)`.
2. **Sharpness of the evolution equation vs. harmonicity alone**: `u(x, t) = t` is nonnegative,
   smooth, and harmonic on `ℝ × (0, ∞)` with `u(·, 0) = 0`, yet is not a strong fractional heat
   solution because `∂_t u + (-Δ)_{PV}^{1/2} u = 1 ≠ 0`.

## Main declarations

* `PaperLib.PDE.eq_cauchyPoissonSemigroup1D_of_isStrongFracHeatSolution1D`,
  `PaperLib.PDE.eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D`,
  `PaperLib.PDE.eqOn_of_isStrongFracHeatSolution1D_of_nonneg`,
  `PaperLib.PDE.contDiffOn_of_isStrongFracHeatSolution1D_of_nonneg`
* `PaperLib.PDE.harmonic_const_time_not_strongFracHeatSolution1D`

## References

* Mateusz Dembny, Mikołaj Sierżęga, *A sharp Harnack bound for a nonlocal heat equation*,
  arXiv:2303.08186 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal ContDiff Interval

namespace PaperLib.PDE

section WidderRepresentationAndSharpness

private lemma hasDerivAt_comp_const_add_sub {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x s : ℝ) :
    HasDerivAt (fun t ↦ g (x + t)) (deriv g (x + s)) s ∧
      HasDerivAt (fun t ↦ g (x - t)) (-deriv g (x - s)) s := by
  have h1 := (hg (x + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x)
  have h2 := (hg (x - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub x)
  exact ⟨by simpa only [Function.comp_def, mul_one] using h1,
    (by simpa only [Function.comp_def] using h2 :
      HasDerivAt (fun t ↦ g (x - t)) (deriv g (x - s) * -1) s).congr_deriv (by ring)⟩

private lemma secondDiff_le_of_iteratedDeriv_two_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x h M : ℝ} (hh : 0 ≤ h) (hM : ∀ z ∈ Icc (x - h) (x + h), iteratedDeriv 2 f z ≤ M) :
    f (x + h) + f (x - h) - 2 * f x ≤ M * h ^ 2 := by
  have hf2 : ContDiff ℝ (1 + 1) f := hf
  have hdf : Differentiable ℝ f := (contDiff_succ_iff_deriv.mp hf2).1
  have hdd : Differentiable ℝ (deriv f) :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hf2).2.2).1
  have hit2 : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  let φ : ℝ → ℝ := fun s ↦ f (x + s) + f (x - s) - 2 * f x - M * s ^ 2
  let ψ : ℝ → ℝ := fun s ↦ deriv f (x + s) - deriv f (x - s) - 2 * M * s
  have hdφ : ∀ s, HasDerivAt φ (ψ s) s := fun s ↦ by
    obtain ⟨h1, h2⟩ := hasDerivAt_comp_const_add_sub hdf x s
    have h3 : HasDerivAt (fun t ↦ M * t ^ 2) (2 * M * s) s :=
      (((hasDerivAt_id' s).pow 2).const_mul M).congr_deriv (by simp; ring)
    exact (((h1.add h2).sub_const (2 * f x)).sub h3).congr_deriv (by ring)
  have hdψ : ∀ s, HasDerivAt ψ (deriv (deriv f) (x + s) + deriv (deriv f) (x - s) - 2 * M) s :=
    fun s ↦ by
      obtain ⟨h1, h2⟩ := hasDerivAt_comp_const_add_sub hdd x s
      have h3 : HasDerivAt (fun t ↦ 2 * M * t) (2 * M) s :=
        ((hasDerivAt_id' s).const_mul (2 * M)).congr_deriv (by ring)
      exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Icc 0 h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s _ ↦ (hdψ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdψ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs' := interior_subset hs; rw [(hdψ s).deriv, ← hit2]
        linarith [hM (x + s) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
          hM (x - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩]
  have hφ_anti : AntitoneOn φ (Icc 0 h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s _ ↦ (hdφ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdφ s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs' := interior_subset hs; rw [(hdφ s).deriv]
        have hle := hψ_anti ⟨le_rfl, hh⟩ hs' hs'.1
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        rwa [hψ0] at hle
  have hle := hφ_anti ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  have hφ0 : φ 0 = 0 := by simp [φ]; ring
  rw [hφ0] at hle; dsimp only [φ] at hle; linarith

private lemma abs_secondDiff_le_of_iteratedDeriv_two_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x h M : ℝ} (hh : 0 ≤ h) (hM : ∀ z ∈ Icc (x - h) (x + h), |iteratedDeriv 2 f z| ≤ M) :
    |f (x + h) + f (x - h) - 2 * f x| ≤ M * h ^ 2 := by
  refine abs_le.mpr ⟨?_, secondDiff_le_of_iteratedDeriv_two_le hf hh fun z hz ↦
    le_of_abs_le (hM z hz)⟩
  have hneg := secondDiff_le_of_iteratedDeriv_two_le (f := -f) hf.neg hh (x := x) (M := M)
    fun z hz ↦ by
      have hdn : deriv (-f) = -deriv f := funext fun _ ↦ deriv.neg
      have hit_eq : iteratedDeriv 2 f z = deriv (deriv f) z := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdn, deriv.neg,
        ← hit_eq]
      exact neg_le.mpr (abs_le.mp (hM z hz)).1
  simp only [Pi.neg_apply] at hneg; linarith

private def bumpUnit1D : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def cauchyCutoff1D (R x : ℝ) : ℝ :=
  (1 + x ^ 2)⁻¹ * bumpUnit1D (x / R)

private lemma contDiff_cauchyCutoff1D (R : ℝ) :
    ContDiff ℝ 2 (cauchyCutoff1D R) := by
  unfold cauchyCutoff1D
  refine (ContDiff.inv (by fun_prop) fun _ ↦ by positivity).mul ?_
  exact bumpUnit1D.contDiff.comp (contDiff_id.div_const R)

private lemma hasCompactSupport_cauchyCutoff1D {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cauchyCutoff1D R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  refine abs_le.mp (not_lt.mp fun (hlt : 2 * R < |x|) ↦ hx ?_)
  have hdist : 2 ≤ dist (x / R) (0 : ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, le_div_iff₀ hR]
    linarith
  simp [cauchyCutoff1D, bumpUnit1D.zero_of_le_dist hdist]

private lemma cauchyCutoff1D_nonneg (R x : ℝ) : 0 ≤ cauchyCutoff1D R x :=
  mul_nonneg (by positivity) bumpUnit1D.nonneg

private lemma cauchyCutoff1D_le_inv (R x : ℝ) : cauchyCutoff1D R x ≤ (1 + x ^ 2)⁻¹ :=
  mul_le_of_le_one_right (by positivity) bumpUnit1D.le_one

private lemma cauchyCutoff1D_eq_inv_of_abs_le {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    cauchyCutoff1D R x = (1 + x ^ 2)⁻¹ := by
  have hmem : x / R ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, div_le_one hR]
    exact hx
  simp [cauchyCutoff1D, bumpUnit1D.one_of_mem_closedBall hmem]

private lemma memCauchyTail1D_cauchyCutoff1D (R : ℝ) :
    MemCauchyTail1D (cauchyCutoff1D R) :=
  MemCauchyTail1D.of_bounded (C := 1) (contDiff_cauchyCutoff1D R).continuous.aestronglyMeasurable
    fun z ↦ by
      rw [abs_of_nonneg (cauchyCutoff1D_nonneg R z)]
      exact (cauchyCutoff1D_le_inv R z).trans
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z]))

private lemma pvHalfLaplacian1D_inv_one_add_sq (x : ℝ) :
    pvHalfLaplacian1D (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) x = (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  let g : ℝ → ℝ := fun z ↦ (1 + z ^ 2)⁻¹
  have hg_cd : ContDiff ℝ 2 g := ContDiff.inv (by fun_prop) fun _ ↦ by positivity
  have hg_tail : MemCauchyTail1D g :=
    MemCauchyTail1D.of_bounded (C := 1) hg_cd.continuous.aestronglyMeasurable fun z ↦ by
      dsimp only [g]; rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg z])
  rw [pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hg_cd.continuous.locallyIntegrable hg_tail
    (ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hg_cd hg_tail x)]
  have hsd_eq : FractionalEvolution.secondDiffKernel1D g x =
      fun h ↦ (g (x + h) + g (x - h) - 2 * g x) / h ^ 2 :=
    funext fun h ↦ FractionalEvolution.secondDiffKernel1D_def g x h
  have hint_g : ∫ h in Ioi 0, (g (x + h) + g (x - h) - 2 * g x) / h ^ 2 =
      Real.pi * (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 := by
    rw [← hsd_eq, ← FractionalEvolution.halfLaplacian1D_def]
    exact FractionalEvolution.halfLaplacian1D_inv_one_add_sq x
  rw [hint_g]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hden]; ring

private lemma deriv_inv_one_add_sq (z : ℝ) :
    deriv (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) z = -2 * z / (1 + z ^ 2) ^ 2 := by
  have hd0 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id' z).pow 2).const_add 1
  refine (hd0.inv (by positivity)).deriv.trans ?_; ring

private lemma iteratedDeriv_two_inv_one_add_sq (z : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) z = (6 * z ^ 2 - 2) / (1 + z ^ 2) ^ 3 := by
  have h1 : deriv (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) = fun y : ℝ ↦ -2 * y / (1 + y ^ 2) ^ 2 :=
    funext deriv_inv_one_add_sq
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1]
  have hd_num : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) z := by
    simpa using (hasDerivAt_id' z).const_mul (-2 : ℝ)
  have hd_den : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2) (2 * (1 + z ^ 2) * (2 * z)) z := by
    have hd0 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * z) z := by
      simpa using ((hasDerivAt_id' z).pow 2).const_add 1
    exact (hd0.pow 2).congr_deriv (by ring)
  refine (hd_num.div hd_den (by positivity)).deriv.trans ?_
  have hden : 1 + z ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

private lemma exists_uniform_bound_pvHalfLaplacian1D_cauchyCutoff1D :
    ∃ C₀ ≥ 0, ∀ R ≥ 1, ∀ x : ℝ, |pvHalfLaplacian1D (cauchyCutoff1D R) x| ≤ C₀ / (1 + x ^ 2) := by
  have hφ_cd : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞ω) bumpUnit1D := bumpUnit1D.contDiff
  have hd1_cont : Continuous (deriv bumpUnit1D) :=
    (contDiff_succ_iff_deriv.mp hφ_cd).2.2.continuous
  have hd2_cont : Continuous (iteratedDeriv 2 bumpUnit1D) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ_cd).2.2).2
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd1_cont.continuousOn (s := Icc (-2) 2))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_cont.continuousOn (s := Icc (-2) 2))
  let B₁ : ℝ := max M₁ 0; let B₂ : ℝ := max M₂ 0
  have hd1_bdd : ∀ u : ℝ, |deriv bumpUnit1D u| ≤ B₁ := fun u ↦ by
    rcases le_or_gt |u| 2 with hu | hu
    · exact (hM₁ u (abs_le.mp hu)).trans (le_max_left _ _)
    · have hev : bumpUnit1D =ᶠ[𝓝 u] 0 := by
        have hopen : IsOpen {v : ℝ | 2 < dist v (0 : ℝ)} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds (show 2 < dist u (0 : ℝ) by rwa [Real.dist_eq, sub_zero])]
          with v hv
        exact bumpUnit1D.zero_of_le_dist hv.le
      rw [hev.deriv_eq]; simp [B₁]
  have hd2_bdd : ∀ u : ℝ, |iteratedDeriv 2 bumpUnit1D u| ≤ B₂ := fun u ↦ by
    rcases le_or_gt |u| 2 with hu | hu
    · exact (hM₂ u (abs_le.mp hu)).trans (le_max_left _ _)
    · have hev : bumpUnit1D =ᶠ[𝓝 u] 0 := by
        have hopen : IsOpen {v : ℝ | 2 < dist v (0 : ℝ)} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds (show 2 < dist u (0 : ℝ) by rwa [Real.dist_eq, sub_zero])]
          with v hv
        exact bumpUnit1D.zero_of_le_dist hv.le
      rw [hev.iteratedDeriv_eq 2]; simp [B₂]
  let C₁ : ℝ := 6 + 8 * B₁ + 5 * B₂
  have hC₁_nn : 0 ≤ C₁ := by
    have : 0 ≤ B₁ := le_max_right _ _; have : 0 ≤ B₂ := le_max_right _ _; positivity
  have hit2_bound : ∀ R ≥ 1, ∀ z : ℝ,
      |iteratedDeriv 2 (cauchyCutoff1D R) z| ≤ C₁ / (1 + z ^ 2) ^ 2 := by
    intro R hR z
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    let ψ : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹
    let χ : ℝ → ℝ := fun y ↦ bumpUnit1D (y / R)
    have hψ_cd : ContDiff ℝ 2 ψ := ContDiff.inv (by fun_prop) fun _ ↦ by positivity
    have hχ_cd : ContDiff ℝ 2 χ := hφ_cd.comp (contDiff_id.div_const R)
    have hdχ : ∀ y : ℝ, deriv χ y = R⁻¹ * deriv bumpUnit1D (y / R) := fun y ↦ by
      have hd_div : HasDerivAt (fun w : ℝ ↦ w / R) R⁻¹ y := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' y).mul_const R⁻¹
      exact ((hφ_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp y
        hd_div).deriv.trans (by ring)
    have hit2χ : iteratedDeriv 2 χ z = (R ^ 2)⁻¹ * iteratedDeriv 2 bumpUnit1D (z / R) := by
      have hit2_φ : iteratedDeriv 2 bumpUnit1D (z / R) = deriv (deriv bumpUnit1D) (z / R) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, funext hdχ,
        hit2_φ]
      have hd1_φ : Differentiable ℝ (deriv bumpUnit1D) :=
        (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ_cd).2.2).1
      have hd_div : HasDerivAt (fun w : ℝ ↦ w / R) R⁻¹ z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' z).mul_const R⁻¹
      have hcomp := (((hd1_φ (z / R)).hasDerivAt.comp z hd_div).const_mul R⁻¹).deriv
      dsimp only [Function.comp_def] at hcomp
      rw [hcomp]
      ring
    have hit2_prod : iteratedDeriv 2 (cauchyCutoff1D R) z =
        iteratedDeriv 2 ψ z * χ z + 2 * (deriv ψ z * deriv χ z) + ψ z * iteratedDeriv 2 χ z := by
      have h1 : deriv (cauchyCutoff1D R) = fun y ↦ deriv ψ y * χ y + ψ y * deriv χ y := by
        ext y
        exact deriv_mul ((hψ_cd.differentiable (by norm_num)).differentiableAt)
          ((hχ_cd.differentiable (by norm_num)).differentiableAt)
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1]
      have hd_a : HasDerivAt (fun y ↦ deriv ψ y * χ y)
          (iteratedDeriv 2 ψ z * χ z + deriv ψ z * deriv χ z) z := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact ((contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hψ_cd).2.2).1 z
          ).hasDerivAt.mul ((hχ_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      have hd_b : HasDerivAt (fun y ↦ ψ y * deriv χ y)
          (deriv ψ z * deriv χ z + ψ z * iteratedDeriv 2 χ z) z := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hψ_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt).mul
          ((contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hχ_cd).2.2).1 z).hasDerivAt
      exact (hd_a.add hd_b).deriv.trans (by ring)
    have ht1 : |iteratedDeriv 2 ψ z * χ z| ≤ 6 / (1 + z ^ 2) ^ 2 := by
      rw [iteratedDeriv_two_inv_one_add_sq, abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ 3), abs_of_nonneg bumpUnit1D.nonneg]
      have hnum : |6 * z ^ 2 - 2| ≤ 6 * (1 + z ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
      calc |6 * z ^ 2 - 2| / (1 + z ^ 2) ^ 3 * bumpUnit1D (z / R)
          ≤ (6 * (1 + z ^ 2)) / (1 + z ^ 2) ^ 3 * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) bumpUnit1D.le_one
              bumpUnit1D.nonneg (by positivity)
        _ = 6 / (1 + z ^ 2) ^ 2 := by
            have hd : 1 + z ^ 2 ≠ 0 := by positivity
            field_simp [hd]
    have ht2 : |2 * (deriv ψ z * deriv χ z)| ≤ 8 * B₁ / (1 + z ^ 2) ^ 2 := by
      rcases lt_or_ge |z| R with hzR | _
      · have hev : bumpUnit1D =ᶠ[𝓝 (z / R)] 1 := by
          have hopen : IsOpen (Metric.ball (0 : ℝ) 1) := Metric.isOpen_ball
          have hmem : z / R ∈ Metric.ball (0 : ℝ) 1 := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos,
              div_lt_one hR_pos]
            exact hzR
          filter_upwards [hopen.mem_nhds hmem] with u hu
          exact bumpUnit1D.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)
        rw [hdχ, hev.deriv_eq]
        have : 0 ≤ 8 * B₁ / (1 + z ^ 2) ^ 2 := by have : 0 ≤ B₁ := le_max_right _ _; positivity
        simp [this]
      · rcases le_or_gt |z| (2 * R) with hz2R | hz2R
        · rw [deriv_inv_one_add_sq, hdχ, abs_mul, abs_mul, abs_div, abs_mul, abs_mul,
            abs_of_pos two_pos, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg,
            abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ 2), abs_of_pos (inv_pos.mpr hR_pos)]
          calc 2 * (2 * |z| / (1 + z ^ 2) ^ 2 * (R⁻¹ * |deriv bumpUnit1D (z / R)|))
              ≤ 2 * (2 * (2 * R) / (1 + z ^ 2) ^ 2 * (R⁻¹ * B₁)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul
                  (div_le_div_of_nonneg_right (by linarith) (by positivity))
                  (mul_le_mul_of_nonneg_left (hd1_bdd _) (inv_nonneg.mpr hR_pos.le))
                  (by positivity) (by positivity)) two_pos.le
            _ = 8 * B₁ / (1 + z ^ 2) ^ 2 := by field_simp [hR_pos.ne']; ring
        · have hev0 : bumpUnit1D =ᶠ[𝓝 (z / R)] 0 := by
            have hopen : IsOpen {v : ℝ | 2 < dist v (0 : ℝ)} :=
              isOpen_lt continuous_const (continuous_id.dist continuous_const)
            have hmem : 2 < dist (z / R) (0 : ℝ) := by
              rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos, lt_div_iff₀ hR_pos]
              exact hz2R
            filter_upwards [hopen.mem_nhds hmem] with u hu
            exact bumpUnit1D.zero_of_le_dist hu.le
          rw [hdχ, hev0.deriv_eq]
          have : 0 ≤ 8 * B₁ / (1 + z ^ 2) ^ 2 := by have : 0 ≤ B₁ := le_max_right _ _; positivity
          simp [this]
    have ht3 : |ψ z * iteratedDeriv 2 χ z| ≤ 5 * B₂ / (1 + z ^ 2) ^ 2 := by
      rcases lt_or_ge |z| R with hzR | hzR
      · have hev : bumpUnit1D =ᶠ[𝓝 (z / R)] 1 := by
          have hopen : IsOpen (Metric.ball (0 : ℝ) 1) := Metric.isOpen_ball
          have hmem : z / R ∈ Metric.ball (0 : ℝ) 1 := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos,
              div_lt_one hR_pos]
            exact hzR
          filter_upwards [hopen.mem_nhds hmem] with u hu
          exact bumpUnit1D.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)
        have h1_eq : (1 : ℝ → ℝ) = fun _ ↦ 1 := rfl
        have hit2_1 : iteratedDeriv 2 (1 : ℝ → ℝ) (z / R) = 0 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
            h1_eq, deriv_const', deriv_const']
        rw [hit2χ, hev.iteratedDeriv_eq 2, hit2_1, mul_zero, mul_zero, abs_zero]
        have : 0 ≤ B₂ := le_max_right _ _; positivity
      · rcases le_or_gt |z| (2 * R) with hz2R | hz2R
        · rw [hit2χ, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ψ z),
            abs_of_pos (by positivity : 0 < (R ^ 2)⁻¹)]
          have hsq_le : 1 + z ^ 2 ≤ 5 * R ^ 2 := by
            have hz_sq : z ^ 2 ≤ 4 * R ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
            have h1R : 1 ≤ R ^ 2 := by nlinarith [hR]
            linarith
          have hR2 : (R ^ 2)⁻¹ ≤ 5 / (1 + z ^ 2) := by
            rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by positivity)]
            linarith
          calc (1 + z ^ 2)⁻¹ * ((R ^ 2)⁻¹ * |iteratedDeriv 2 bumpUnit1D (z / R)|)
              ≤ (1 + z ^ 2)⁻¹ * ((5 / (1 + z ^ 2)) * B₂) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hR2 (hd2_bdd _) (abs_nonneg _) (by positivity)) (by positivity)
            _ = 5 * B₂ / (1 + z ^ 2) ^ 2 := by
                have hd : 1 + z ^ 2 ≠ 0 := by positivity
                field_simp [hd]
        · have hev0 : bumpUnit1D =ᶠ[𝓝 (z / R)] 0 := by
            have hopen : IsOpen {v : ℝ | 2 < dist v (0 : ℝ)} :=
              isOpen_lt continuous_const (continuous_id.dist continuous_const)
            have hmem : 2 < dist (z / R) (0 : ℝ) := by
              rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos, lt_div_iff₀ hR_pos]
              exact hz2R
            filter_upwards [hopen.mem_nhds hmem] with u hu
            exact bumpUnit1D.zero_of_le_dist hu.le
          have h0_eq : (0 : ℝ → ℝ) = fun _ ↦ 0 := rfl
          have hit2_0 : iteratedDeriv 2 (0 : ℝ → ℝ) (z / R) = 0 := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
              h0_eq, deriv_const', deriv_const']
          rw [hit2χ, hev0.iteratedDeriv_eq 2, hit2_0, mul_zero, mul_zero, abs_zero]
          have : 0 ≤ B₂ := le_max_right _ _; positivity
    rw [hit2_prod]
    calc |iteratedDeriv 2 ψ z * χ z + 2 * (deriv ψ z * deriv χ z) + ψ z * iteratedDeriv 2 χ z|
        ≤ |iteratedDeriv 2 ψ z * χ z + 2 * (deriv ψ z * deriv χ z)| +
            |ψ z * iteratedDeriv 2 χ z| := abs_add_le _ _
      _ ≤ |iteratedDeriv 2 ψ z * χ z| + |2 * (deriv ψ z * deriv χ z)| +
            |ψ z * iteratedDeriv 2 χ z| := by
          linarith [abs_add_le (iteratedDeriv 2 ψ z * χ z) (2 * (deriv ψ z * deriv χ z))]
      _ ≤ 6 / (1 + z ^ 2) ^ 2 + 8 * B₁ / (1 + z ^ 2) ^ 2 + 5 * B₂ / (1 + z ^ 2) ^ 2 := by
          linarith
      _ = C₁ / (1 + z ^ 2) ^ 2 := by dsimp only [C₁]; ring
  let C₀ : ℝ := Real.pi⁻¹ * (32 * C₁ + 16 * Real.pi + 4)
  refine ⟨C₀, by positivity, fun R hR x ↦ ?_⟩
  have hη_cd := contDiff_cauchyCutoff1D R
  have hη_tail : MemCauchyTail1D (cauchyCutoff1D R) :=
    MemCauchyTail1D.of_bounded (C := 1) hη_cd.continuous.aestronglyMeasurable fun z ↦ by
      rw [abs_of_nonneg (cauchyCutoff1D_nonneg R z)]
      exact (cauchyCutoff1D_le_inv R z).trans (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z]))
  have hsd_int := ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hη_cd hη_tail x
  rw [pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hη_cd.continuous.locallyIntegrable hη_tail
    hsd_int, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  let δ : ℝ := max (1 / 2) (|x| / 2)
  have hδ_pos : 0 < δ := lt_max_of_lt_left (by norm_num)
  have hsplit : ∫ h in Ioi (0 : ℝ),
      (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2 =
      (∫ h in Ioc 0 δ,
        (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2) +
      ∫ h in Ioi δ,
        (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi hδ_pos.le]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hsd_int.mono_set Ioc_subset_Ioi_self) (hsd_int.mono_set (Ioi_subset_Ioi hδ_pos.le))
  have hnear : |∫ h in Ioc 0 δ,
      (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2| ≤
      32 * C₁ / (1 + x ^ 2) := by
    have hbound : ∀ h ∈ Ioc 0 δ,
        ‖(cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2‖ ≤
          16 * C₁ / (1 + x ^ 2) ^ 2 := by
      intro h hh
      rw [Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hh.1)]
      refine abs_secondDiff_le_of_iteratedDeriv_two_le hη_cd hh.1.le fun z hz ↦ ?_
      have hx_le_z : 1 + x ^ 2 ≤ 4 * (1 + z ^ 2) := by
        rcases le_or_gt |x| 1 with hx1 | hx1
        · have hx_sq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
          linarith [sq_nonneg z]
        · have hδ_eq : δ = |x| / 2 := max_eq_right (by linarith)
          have hneg_half : -(|x| / 2) = -|x| / 2 := by ring
          have hz_ge : |x| / 2 ≤ |z| := by
            have habs_zx : |z - x| ≤ |x| / 2 :=
              abs_le.mpr ⟨by linarith [hz.1, hh.2, hδ_eq, hneg_half],
                by linarith [hz.2, hh.2, hδ_eq]⟩
            linarith [abs_sub_abs_le_abs_sub x z, abs_sub_comm z x]
          nlinarith [sq_abs x, sq_abs z, abs_nonneg x]
      calc |iteratedDeriv 2 (cauchyCutoff1D R) z|
          ≤ C₁ / (1 + z ^ 2) ^ 2 := hit2_bound R hR z
        _ ≤ C₁ / ((1 + x ^ 2) / 4) ^ 2 :=
            div_le_div_of_nonneg_left hC₁_nn (by positivity) (by nlinarith [sq_nonneg x])
        _ = 16 * C₁ / (1 + x ^ 2) ^ 2 := by field_simp; ring
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hbound
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hδ_pos.le] at hnorm
    have hδ_le : δ ≤ 2 * (1 + x ^ 2) := by
      dsimp only [δ]; apply max_le <;> nlinarith [sq_abs x, abs_nonneg x]
    calc |∫ h in Ioc 0 δ,
          (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2|
        ≤ 16 * C₁ / (1 + x ^ 2) ^ 2 * δ := hnorm
      _ ≤ 16 * C₁ / (1 + x ^ 2) ^ 2 * (2 * (1 + x ^ 2)) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = 32 * C₁ / (1 + x ^ 2) := by
          have hd : 1 + x ^ 2 ≠ 0 := by positivity
          field_simp [hd]; ring
  have hfar : |∫ h in Ioi δ,
      (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2| ≤
      (16 * Real.pi + 4) / (1 + x ^ 2) := by
    have hδ_sq : (1 + x ^ 2) / 8 ≤ δ ^ 2 := by
      dsimp only [δ]
      rcases le_or_gt |x| 1 with hx1 | hx1
      · have hx_sq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
        have hhalf : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) (|x| / 2) := le_max_left _ _
        nlinarith
      · have : |x| / 2 ≤ max (1 / 2 : ℝ) (|x| / 2) := le_max_right _ _
        nlinarith [sq_abs x, abs_nonneg x]
    have hmaj_int : IntegrableOn (fun h : ℝ ↦
        (8 / (1 + x ^ 2)) * ((1 + (x + h) ^ 2)⁻¹ + (1 + (x - h) ^ 2)⁻¹) +
          (2 / (1 + x ^ 2)) * (h ^ 2)⁻¹) (Ioi δ) volume := by
      have hp : IntegrableOn (fun h : ℝ ↦ (1 + (x + h) ^ 2)⁻¹) (Ioi δ) volume :=
        (integrable_inv_one_add_sq.comp_add_left x).integrableOn
      have hm : IntegrableOn (fun h : ℝ ↦ (1 + (x - h) ^ 2)⁻¹) (Ioi δ) volume :=
        (integrable_inv_one_add_sq.comp_sub_left x).integrableOn
      have hi : IntegrableOn (fun h : ℝ ↦ (h ^ 2)⁻¹) (Ioi δ) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ_pos).congr_fun
          (fun h hh ↦ by
            dsimp only
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg (hδ_pos.trans hh).le, Real.rpow_natCast]) measurableSet_Ioi
      exact ((hp.add hm).const_mul _).add (hi.const_mul _)
    have hmono : |∫ h in Ioi δ,
        (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2| ≤
        ∫ h in Ioi δ, ((8 / (1 + x ^ 2)) * ((1 + (x + h) ^ 2)⁻¹ + (1 + (x - h) ^ 2)⁻¹) +
          (2 / (1 + x ^ 2)) * (h ^ 2)⁻¹) := by
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hsd_int.mono_set (Ioi_subset_Ioi hδ_pos.le)).norm
          hmaj_int measurableSet_Ioi fun h hh ↦ ?_)
      have hh_pos : 0 < h := hδ_pos.trans hh
      have hh_sq : (1 + x ^ 2) / 8 ≤ h ^ 2 :=
        hδ_sq.trans (by nlinarith [show δ < h from hh, hδ_pos])
      rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
      have hnum_le :
          |cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x| ≤
            (1 + (x + h) ^ 2)⁻¹ + (1 + (x - h) ^ 2)⁻¹ + 2 * (1 + x ^ 2)⁻¹ := by
        rw [abs_le]; constructor
        · linarith [cauchyCutoff1D_nonneg R (x + h), cauchyCutoff1D_nonneg R (x - h),
            cauchyCutoff1D_le_inv R x, show (0 : ℝ) < (1 + (x + h) ^ 2)⁻¹ by positivity,
            show (0 : ℝ) < (1 + (x - h) ^ 2)⁻¹ by positivity]
        · linarith [cauchyCutoff1D_le_inv R (x + h), cauchyCutoff1D_le_inv R (x - h),
            cauchyCutoff1D_nonneg R x, show (0 : ℝ) < (1 + x ^ 2)⁻¹ by positivity]
      have hinv_le : (h ^ 2)⁻¹ ≤ 8 / (1 + x ^ 2) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hh_pos) (by positivity)]; linarith
      calc |cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x| *
            (h ^ 2)⁻¹
          ≤ ((1 + (x + h) ^ 2)⁻¹ + (1 + (x - h) ^ 2)⁻¹) * (h ^ 2)⁻¹ +
              (2 * (1 + x ^ 2)⁻¹) * (h ^ 2)⁻¹ := by
            nlinarith [inv_nonneg.mpr (sq_nonneg h)]
        _ ≤ ((1 + (x + h) ^ 2)⁻¹ + (1 + (x - h) ^ 2)⁻¹) * (8 / (1 + x ^ 2)) +
              (2 * (1 + x ^ 2)⁻¹) * (h ^ 2)⁻¹ := by
            gcongr
        _ = (8 / (1 + x ^ 2)) * ((1 + (x + h) ^ 2)⁻¹ + (1 + (x - h) ^ 2)⁻¹) +
              (2 / (1 + x ^ 2)) * (h ^ 2)⁻¹ := by ring
    have hp_le : ∫ h in Ioi δ, (1 + (x + h) ^ 2)⁻¹ ≤ Real.pi := by
      calc ∫ h in Ioi δ, (1 + (x + h) ^ 2)⁻¹
          ≤ ∫ h : ℝ, (1 + (x + h) ^ 2)⁻¹ :=
            setIntegral_le_integral (integrable_inv_one_add_sq.comp_add_left x)
              (Eventually.of_forall fun _ ↦ by positivity)
        _ = Real.pi := by
            rw [integral_add_left_eq_self (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) x,
              integral_univ_inv_one_add_sq]
    have hm_le : ∫ h in Ioi δ, (1 + (x - h) ^ 2)⁻¹ ≤ Real.pi := by
      calc ∫ h in Ioi δ, (1 + (x - h) ^ 2)⁻¹
          ≤ ∫ h : ℝ, (1 + (x - h) ^ 2)⁻¹ :=
            setIntegral_le_integral (integrable_inv_one_add_sq.comp_sub_left x)
              (Eventually.of_forall fun _ ↦ by positivity)
        _ = Real.pi := by
            rw [integral_sub_left_eq_self (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) volume x,
              integral_univ_inv_one_add_sq]
    have hinv_δ : ∫ h in Ioi δ, (h ^ 2)⁻¹ ≤ 2 := by
      have hc : ∫ h in Ioi δ, (h ^ 2)⁻¹ = ∫ h in Ioi δ, h ^ (-2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun h hh ↦ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (hδ_pos.trans hh).le, Real.rpow_natCast]
      rw [hc, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ_pos]
      have h12 : (1 / 2 : ℝ) ≤ δ := le_max_left _ _
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv, inv_neg, inv_one,
        mul_neg_one, neg_neg]
      have : δ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hδ_pos two_pos]; linarith
      linarith
    have hp : IntegrableOn (fun h : ℝ ↦ (1 + (x + h) ^ 2)⁻¹) (Ioi δ) volume :=
      (integrable_inv_one_add_sq.comp_add_left x).integrableOn
    have hm : IntegrableOn (fun h : ℝ ↦ (1 + (x - h) ^ 2)⁻¹) (Ioi δ) volume :=
      (integrable_inv_one_add_sq.comp_sub_left x).integrableOn
    have hi : IntegrableOn (fun h : ℝ ↦ (h ^ 2)⁻¹) (Ioi δ) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ_pos).congr_fun
        (fun h hh ↦ by
          dsimp only
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (hδ_pos.trans hh).le, Real.rpow_natCast]) measurableSet_Ioi
    refine hmono.trans ?_
    rw [MeasureTheory.integral_add
      (f := fun h ↦ (8 / (1 + x ^ 2)) * ((1 + (x + h) ^ 2)⁻¹ + (1 + (x - h) ^ 2)⁻¹))
      (g := fun h ↦ (2 / (1 + x ^ 2)) * (h ^ 2)⁻¹)
      ((hp.add hm).const_mul _) (hi.const_mul _),
      integral_const_mul, integral_const_mul,
      MeasureTheory.integral_add
        (f := fun h ↦ (1 + (x + h) ^ 2)⁻¹) (g := fun h ↦ (1 + (x - h) ^ 2)⁻¹) hp hm]
    have h1 : (8 / (1 + x ^ 2)) * ((∫ h in Ioi δ, (1 + (x + h) ^ 2)⁻¹) +
        ∫ h in Ioi δ, (1 + (x - h) ^ 2)⁻¹) ≤ (8 / (1 + x ^ 2)) * (Real.pi + Real.pi) :=
      mul_le_mul_of_nonneg_left (add_le_add hp_le hm_le) (by positivity)
    have h2 : (2 / (1 + x ^ 2)) * ∫ h in Ioi δ, (h ^ 2)⁻¹ ≤ (2 / (1 + x ^ 2)) * 2 :=
      mul_le_mul_of_nonneg_left hinv_δ (by positivity)
    linarith [show (8 / (1 + x ^ 2)) * (Real.pi + Real.pi) + (2 / (1 + x ^ 2)) * 2 =
      (16 * Real.pi + 4) / (1 + x ^ 2) by ring]
  rw [hsplit]
  have htot := (abs_add_le _ _).trans (add_le_add hnear hfar)
  calc Real.pi⁻¹ *
        |(∫ h in Ioc 0 δ,
          (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2) +
        ∫ h in Ioi δ,
          (cauchyCutoff1D R (x + h) + cauchyCutoff1D R (x - h) - 2 * cauchyCutoff1D R x) / h ^ 2|
      ≤ Real.pi⁻¹ * (32 * C₁ / (1 + x ^ 2) + (16 * Real.pi + 4) / (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr Real.pi_pos.le)
    _ = C₀ / (1 + x ^ 2) := by dsimp only [C₀]; ring

private lemma tendsto_pvHalfLaplacian1D_cauchyCutoff1D (x : ℝ) :
    Tendsto (fun n : ℕ ↦ pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) x)
      atTop (𝓝 ((1 - x ^ 2) / (1 + x ^ 2) ^ 2)) := by
  let N₀ : ℕ := Nat.ceil |x| + 1
  rw [← tendsto_add_atTop_iff_nat N₀, ← pvHalfLaplacian1D_inv_one_add_sq x]
  let g : ℝ → ℝ := fun z ↦ (1 + z ^ 2)⁻¹
  have hg_cd : ContDiff ℝ 2 g := ContDiff.inv (by fun_prop) fun _ ↦ by positivity
  have hg_tail : MemCauchyTail1D g :=
    MemCauchyTail1D.of_bounded (C := 1) hg_cd.continuous.aestronglyMeasurable fun z ↦ by
      dsimp only [g]; rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg z])
  have hg_sd_int := ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hg_cd hg_tail x
  rw [pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hg_cd.continuous.locallyIntegrable hg_tail
    hg_sd_int]
  let dom : ℝ → ℝ :=
    (Ioc (0 : ℝ) 1).indicator (fun h ↦ |(g (x + h) + g (x - h) - 2 * g x) / h ^ 2|) +
    (Ioi (1 : ℝ)).indicator (fun h ↦ 4 * (h ^ 2)⁻¹)
  have hdom_int : IntegrableOn dom (Ioi 0) volume := by
    have h1 : IntegrableOn
        ((Ioc (0 : ℝ) 1).indicator (fun h ↦ |(g (x + h) + g (x - h) - 2 * g x) / h ^ 2|))
        (Ioi 0) volume :=
      (IntegrableOn.integrable_indicator
        (hg_sd_int.mono_set Ioc_subset_Ioi_self).norm measurableSet_Ioc).integrableOn
    have hinv : IntegrableOn (fun h : ℝ ↦ 4 * (h ^ 2)⁻¹) (Ioi 1) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
        (fun h hh ↦ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (zero_lt_one.trans hh).le, Real.rpow_natCast])
        measurableSet_Ioi).const_mul 4
    exact h1.add (hinv.integrable_indicator measurableSet_Ioi).integrableOn
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ h in Ioi (0 : ℝ),
      (cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ) (x + h) +
        cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ) (x - h) -
        2 * cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ) x) / h ^ 2)
      atTop (𝓝 (∫ h in Ioi (0 : ℝ), (g (x + h) + g (x - h) - 2 * g x) / h ^ 2)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro n
      have hcd := contDiff_cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ)
      have htail : MemCauchyTail1D (cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ)) :=
        MemCauchyTail1D.of_bounded (C := 1) hcd.continuous.aestronglyMeasurable fun z ↦ by
          rw [abs_of_nonneg (cauchyCutoff1D_nonneg _ z)]
          exact (cauchyCutoff1D_le_inv _ z).trans
            (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z]))
      exact (ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hcd htail x).aestronglyMeasurable
    · intro n
      have hRn : (0 : ℝ) < ((n + N₀ : ℕ) + 1 : ℝ) := by positivity
      have hx_le_R : |x| + 1 ≤ ((n + N₀ : ℕ) + 1 : ℝ) := by
        have hceil : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
        push_cast [N₀]; linarith
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun h hh ↦ ?_
      have hh_pos : 0 < h := hh
      rcases le_or_gt h 1 with hh1 | hh1
      · have hmem : h ∈ Ioc (0 : ℝ) 1 := ⟨hh_pos, hh1⟩
        dsimp only [dom, Pi.add_apply]
        rw [indicator_of_mem hmem, indicator_of_notMem (not_lt.mpr hh1), add_zero]
        have hp : |x + h| ≤ ((n + N₀ : ℕ) + 1 : ℝ) :=
          (abs_add_le x h).trans (by linarith [abs_of_pos hh_pos])
        have hm : |x - h| ≤ ((n + N₀ : ℕ) + 1 : ℝ) :=
          (abs_sub x h).trans (by linarith [abs_of_pos hh_pos])
        have hx0 : |x| ≤ ((n + N₀ : ℕ) + 1 : ℝ) := by linarith
        rw [cauchyCutoff1D_eq_inv_of_abs_le hRn hp, cauchyCutoff1D_eq_inv_of_abs_le hRn hm,
          cauchyCutoff1D_eq_inv_of_abs_le hRn hx0, Real.norm_eq_abs]
      · dsimp only [dom, Pi.add_apply]
        rw [indicator_of_notMem (fun (hm : h ∈ Ioc (0 : ℝ) 1) ↦ not_lt.mpr hm.2 hh1),
          indicator_of_mem hh1, zero_add, Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sq_nonneg h))
        rw [abs_le]; constructor
        · linarith [cauchyCutoff1D_nonneg ((n + N₀ : ℕ) + 1 : ℝ) (x + h),
            cauchyCutoff1D_nonneg ((n + N₀ : ℕ) + 1 : ℝ) (x - h),
            cauchyCutoff1D_le_inv ((n + N₀ : ℕ) + 1 : ℝ) x,
            inv_le_one_of_one_le₀ (by linarith [sq_nonneg x] : 1 ≤ 1 + x ^ 2)]
        · linarith [cauchyCutoff1D_le_inv ((n + N₀ : ℕ) + 1 : ℝ) (x + h),
            cauchyCutoff1D_le_inv ((n + N₀ : ℕ) + 1 : ℝ) (x - h),
            cauchyCutoff1D_nonneg ((n + N₀ : ℕ) + 1 : ℝ) x,
            inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x + h)] : 1 ≤ 1 + (x + h) ^ 2),
            inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x - h)] : 1 ≤ 1 + (x - h) ^ 2)]
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun h hh ↦ ?_
      have hh_pos : 0 < h := hh
      have h_ev : ∀ᶠ n : ℕ in atTop,
          (cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ) (x + h) +
            cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ) (x - h) -
            2 * cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ) x) / h ^ 2 =
          (g (x + h) + g (x - h) - 2 * g x) / h ^ 2 := by
        filter_upwards [eventually_ge_atTop (Nat.ceil (|x| + h))] with n hn
        have hceil : |x| + h ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        have hRn : (0 : ℝ) < ((n + N₀ : ℕ) + 1 : ℝ) := by positivity
        have hp : |x + h| ≤ ((n + N₀ : ℕ) + 1 : ℝ) := by
          have : |x + h| ≤ |x| + h := (abs_add_le x h).trans_eq (by rw [abs_of_pos hh_pos])
          push_cast [N₀]; linarith
        have hm : |x - h| ≤ ((n + N₀ : ℕ) + 1 : ℝ) := by
          have : |x - h| ≤ |x| + h := (abs_sub x h).trans_eq (by rw [abs_of_pos hh_pos])
          push_cast [N₀]; linarith
        have hx0 : |x| ≤ ((n + N₀ : ℕ) + 1 : ℝ) := by push_cast [N₀]; linarith
        rw [cauchyCutoff1D_eq_inv_of_abs_le hRn hp, cauchyCutoff1D_eq_inv_of_abs_le hRn hm,
          cauchyCutoff1D_eq_inv_of_abs_le hRn hx0]
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  refine (hlim_int.const_mul (-Real.pi⁻¹)).congr fun n ↦ ?_
  have hcd := contDiff_cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ)
  have htail : MemCauchyTail1D (cauchyCutoff1D ((n + N₀ : ℕ) + 1 : ℝ)) :=
    MemCauchyTail1D.of_bounded (C := 1) hcd.continuous.aestronglyMeasurable fun z ↦ by
      rw [abs_of_nonneg (cauchyCutoff1D_nonneg _ z)]
      exact (cauchyCutoff1D_le_inv _ z).trans (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z]))
  exact (pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hcd.continuous.locallyIntegrable htail
    (ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hcd htail x)).symm

private lemma eq_zero_of_isStrongFracHeatSolution1D_zero_init {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsStrongFracHeatSolution1D u 0 T) (hu_nn : ∀ x, ∀ r ∈ Ico 0 T, 0 ≤ u x r)
    (hu0 : ∀ x, u x 0 = 0) (x : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) : u x t = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | _
  · exact hu0 x
  · let T₁ : ℝ := (t + T) / 2
    have htT₁ : t < T₁ := by dsimp only [T₁]; linarith [ht.2]
    have hT₁T : T₁ < T := by dsimp only [T₁]; linarith [ht.2]
    obtain ⟨M, hM_nn, hM⟩ := exists_uniform_integral_cauchyTail_of_isStrongFracHeatSolution1D
      hu hu_nn hT₁T
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_uniform_bound_pvHalfLaplacian1D_cauchyCutoff1D
    let F : ℝ → ℝ := fun b ↦ ∫ z, u z b / (1 + z ^ 2)
    have hF_le_rec : ∀ b ∈ Icc 0 T₁, F b ≤ ∫ r in (0 : ℝ)..b, F r := by
      intro b hb
      rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
      · simp [F, hu0]
      · have hbT : b < T := by linarith [hb.2, hT₁T]
        have hstep_n : ∀ n : ℕ, ∫ z, u z b * cauchyCutoff1D (n + 1 : ℝ) z =
            -∫ r in (0 : ℝ)..b, ∫ z, u z r * pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z := by
          intro n
          let R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
          let η : ℝ → ℝ := cauchyCutoff1D R
          have hη_cd := contDiff_cauchyCutoff1D R
          have hη_supp := hasCompactSupport_cauchyCutoff1D hR
          have hη_zero : ∀ z, 2 * R ≤ |z| → η z = 0 := fun z hz ↦ by
            have hdist : 2 ≤ dist (z / R) (0 : ℝ) := by
              rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, le_div_iff₀ hR]; linarith
            simp [η, cauchyCutoff1D, bumpUnit1D.zero_of_le_dist hdist]
          have h_ind_eta : ∀ g : ℝ → ℝ, (fun z ↦ g z * η z) =
              (Ioc (-(2 * R)) (2 * R)).indicator (fun z ↦ g z * η z) := by
            intro g; ext z; by_cases hz : z ∈ Ioc (-(2 * R)) (2 * R)
            · simp [indicator_of_mem hz]
            · have hz_abs : 2 * R ≤ |z| := by
                rw [mem_Ioc, not_and_or, not_lt, not_le] at hz
                rcases hz with h1 | h2
                · have h1' : 2 * R ≤ -z := le_neg.mp h1
                  rw [abs_of_neg (by linarith)]; exact h1'
                · rw [abs_of_pos (by linarith)]; exact h2.le
              simp [indicator_of_notMem hz, hη_zero z hz_abs]
          let G : ℝ → ℝ := fun r ↦ ∫ z, u z r * pvHalfLaplacian1D η z
          have hG_duality : ∀ r ∈ Ioo 0 T,
              G r = -∫ z in (-(2 * R))..(2 * R), deriv (fun s ↦ u z s) r * η z := by
            intro r hr
            have hcont_r : Continuous (fun z ↦ u z r) :=
              hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun _ ↦ ⟨mem_univ _, hr.1.le, hr.2⟩
            have htail_r := memCauchyTail1D_of_isStrongFracHeatSolution1D hu hu_nn ⟨hr.1.le, hr.2⟩
            have hdt_cont : Continuous (fun z ↦ -deriv (fun s ↦ u z s) r) :=
              (hu.continuousOn_deriv_time.comp_continuous (continuous_id.prodMk continuous_const)
                fun _ ↦ ⟨mem_univ _, hr⟩).neg
            have hdual := integral_pvHalfLaplacian1D_mul_eq_of_hasCompactSupport
              hcont_r htail_r hdt_cont (fun z ↦ hu.hasPVHalfLaplacian1DAt z hr) hη_cd hη_supp
            dsimp only [G, η]
            rw [← hdual, ← show η = cauchyCutoff1D R from rfl, h_ind_eta,
              integral_indicator measurableSet_Ioc,
              ← intervalIntegral.integral_of_le (by linarith : -(2 * R) ≤ 2 * R),
              ← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun z _ ↦ ?_; ring
          have hR_ge1 : (1 : ℝ) ≤ R := by dsimp only [R]; linarith
          have hG_bound : ∀ r ∈ Ioc 0 b, |G r| ≤ C₀ * M := by
            intro r hr
            have hr_ico : r ∈ Ico 0 T := ⟨hr.1.le, lt_of_le_of_lt hr.2 hbT⟩
            have hcont_r : Continuous (fun z ↦ u z r) :=
              hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun _ ↦ ⟨mem_univ _, hr_ico⟩
            have htail_r := memCauchyTail1D_of_isStrongFracHeatSolution1D hu hu_nn hr_ico
            have hη_tail : MemCauchyTail1D η :=
              MemCauchyTail1D.of_bounded (C := 1) hη_cd.continuous.aestronglyMeasurable fun z ↦ by
                rw [abs_of_nonneg (cauchyCutoff1D_nonneg R z)]
                exact (cauchyCutoff1D_le_inv R z).trans
                  (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z]))
            have hpv_cont := ContDiff.continuous_pvHalfLaplacian1D_of_memCauchyTail1D hη_cd hη_tail
            have hpt_le : ∀ z : ℝ,
                ‖u z r * pvHalfLaplacian1D η z‖ ≤ C₀ * (u z r / (1 + z ^ 2)) := by
              intro z
              have huz_nn : 0 ≤ u z r := hu_nn z r hr_ico
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg huz_nn]
              calc u z r * |pvHalfLaplacian1D η z|
                  ≤ u z r * (C₀ / (1 + z ^ 2)) :=
                    mul_le_mul_of_nonneg_left (hC₀ R hR_ge1 z) huz_nn
                _ = C₀ * (u z r / (1 + z ^ 2)) := by ring
            have hint_z : Integrable (fun z ↦ u z r * pvHalfLaplacian1D η z) volume :=
              (htail_r.integrable.const_mul C₀).mono' (hcont_r.mul hpv_cont).aestronglyMeasurable
                (Eventually.of_forall hpt_le)
            calc |G r| = ‖∫ z, u z r * pvHalfLaplacian1D η z‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ z, ‖u z r * pvHalfLaplacian1D η z‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ z, C₀ * (u z r / (1 + z ^ 2)) :=
                  integral_mono hint_z.norm (htail_r.integrable.const_mul C₀) hpt_le
              _ = C₀ * ∫ z, u z r / (1 + z ^ 2) := integral_const_mul _ _
              _ ≤ C₀ * M := mul_le_mul_of_nonneg_left (hM r ⟨hr.1.le, hr.2.trans hb.2⟩) hC₀_nn
          have hG_cont : ContinuousOn G (Ioo 0 T) := by
            rw [ContinuousOn]; intro r₀ hr₀
            have hnhds_r₀ : Ioo (r₀ / 2) ((r₀ + T) / 2) ∈ 𝓝 r₀ :=
              Ioo_mem_nhds (half_lt_self hr₀.1) (by linarith [hr₀.2])
            let J : ℝ → ℝ → ℝ := fun r z ↦
              (Ioc (-(2 * R)) (2 * R)).indicator (fun z ↦ deriv (fun s ↦ u z s) r * η z) z
            have hrect_sub : Icc (-(2 * R)) (2 * R) ×ˢ Icc (r₀ / 2) ((r₀ + T) / 2) ⊆
                univ ×ˢ Ioo 0 T := fun p hp ↦ ⟨mem_univ _, half_pos hr₀.1 |>.trans_le hp.2.1,
              hp.2.2.trans_lt (by linarith [hr₀.2])⟩
            have hJ_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2 * η p.1)
                (Icc (-(2 * R)) (2 * R) ×ˢ Icc (r₀ / 2) ((r₀ + T) / 2)) :=
              ((hu.continuousOn_deriv_time.mono hrect_sub).mul
                (hη_cd.continuous.comp continuous_fst).continuousOn)
            obtain ⟨B_J, hB_J⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
              hJ_joint
            have hJ_cont : ContinuousAt (fun r : ℝ ↦ ∫ z, J r z) r₀ := by
              refine MeasureTheory.continuousAt_of_dominated
                (bound := (Ioc (-(2 * R)) (2 * R)).indicator fun _ ↦ max B_J 0) ?_ ?_
                ((integrableOn_const (C := max B_J 0) measure_Ioc_lt_top.ne).integrable_indicator
                  measurableSet_Ioc) ?_
              · filter_upwards [isOpen_Ioo.mem_nhds hr₀] with r hr
                have hc_z : Continuous (fun z ↦ deriv (fun s ↦ u z s) r * η z) :=
                  (hu.continuousOn_deriv_time.comp_continuous
                    (continuous_id.prodMk continuous_const)
                    fun _ ↦ ⟨mem_univ _, hr⟩).mul hη_cd.continuous
                exact hc_z.aestronglyMeasurable.indicator measurableSet_Ioc
              · filter_upwards [hnhds_r₀] with r hr
                refine Eventually.of_forall fun z ↦ ?_
                by_cases hz : z ∈ Ioc (-(2 * R)) (2 * R)
                · dsimp only [J]; rw [indicator_of_mem hz, indicator_of_mem hz]
                  exact (hB_J (z, r) ⟨Ioc_subset_Icc_self hz, ⟨hr.1.le, hr.2.le⟩⟩).trans
                    (le_max_left _ _)
                · dsimp only [J]; rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero]
              · refine Eventually.of_forall fun z ↦ ?_
                by_cases hz : z ∈ Ioc (-(2 * R)) (2 * R)
                · have hev_z : (J · z) =ᶠ[𝓝 r₀] fun r ↦ deriv (fun s ↦ u z s) r * η z := by
                    filter_upwards with r; dsimp only [J]; rw [indicator_of_mem hz]
                  refine ContinuousAt.congr_of_eventuallyEq ?_ hev_z
                  have hc_s : ContinuousOn (fun s ↦ deriv (fun t ↦ u z t) s * η z) (Ioo 0 T) :=
                    (hu.continuousOn_deriv_time.comp
                      (continuous_const.prodMk continuous_id).continuousOn
                      fun _ hs ↦ ⟨mem_univ _, hs⟩).mul continuousOn_const
                  exact hc_s.continuousAt (isOpen_Ioo.mem_nhds hr₀)
                · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
                  filter_upwards with r; dsimp only [J]; rw [indicator_of_notMem hz]
            refine ((hJ_cont.neg).congr_of_eventuallyEq ?_).continuousWithinAt
            filter_upwards [isOpen_Ioo.mem_nhds hr₀] with r hr
            dsimp only [Pi.neg_apply, J]
            rw [hG_duality r hr, intervalIntegral.integral_of_le (by linarith : -(2 * R) ≤ 2 * R),
              ← integral_indicator measurableSet_Ioc]
          have hG_ab : ∀ a ∈ Ioo 0 b,
              ∫ r in a..b, G r =
                (∫ z in (-(2 * R))..(2 * R), u z a * η z) -
                  ∫ z in (-(2 * R))..(2 * R), u z b * η z := by
            intro a ha
            have hrect_sub : Icc (-(2 * R)) (2 * R) ×ˢ Icc a b ⊆ univ ×ˢ Ioo 0 T :=
              fun p hp ↦ ⟨mem_univ _, ha.1.trans_le hp.2.1, hp.2.2.trans_lt hbT⟩
            have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.2 s) p.1 * η p.2)
                (Icc a b ×ˢ Icc (-(2 * R)) (2 * R)) := by
              have hswap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1))
                  (Icc a b ×ˢ Icc (-(2 * R)) (2 * R)) :=
                (continuous_snd.prodMk continuous_fst).continuousOn
              exact ((hu.continuousOn_deriv_time.mono hrect_sub).comp hswap
                fun _ hp ↦ ⟨hp.2, hp.1⟩).mul (hη_cd.continuous.comp continuous_snd).continuousOn
            have hK_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.2 s) p.1 * η p.2)
                ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(2 * R)) (2 * R)))) := by
              rw [Measure.prod_restrict (Ioc a b) (Ioc (-(2 * R)) (2 * R)),
                ← Measure.volume_eq_prod]
              exact (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
            have hcongr_G : ∫ r in a..b, G r =
                -∫ r in a..b, ∫ z in (-(2 * R))..(2 * R), deriv (fun s ↦ u z s) r * η z := by
              rw [← intervalIntegral.integral_neg]
              refine intervalIntegral.integral_congr fun r hr ↦ ?_
              rw [uIcc_of_le ha.2.le] at hr
              rw [hG_duality r ⟨ha.1.trans_le hr.1, lt_of_le_of_lt hr.2 hbT⟩]
            rw [hcongr_G, intervalIntegral.integral_of_le ha.2.le]
            have hcongr_in :
                ∫ r in Ioc a b, ∫ z in (-(2 * R))..(2 * R), deriv (fun s ↦ u z s) r * η z =
                  ∫ r in Ioc a b, ∫ z in Ioc (-(2 * R)) (2 * R), deriv (fun s ↦ u z s) r * η z :=
              setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
                intervalIntegral.integral_of_le (by linarith : -(2 * R) ≤ 2 * R)
            rw [hcongr_in, integral_integral_swap hK_int,
              ← intervalIntegral.integral_of_le (by linarith : -(2 * R) ≤ 2 * R)]
            have hinner_ftc : ∀ z : ℝ,
                ∫ r in Ioc a b, deriv (fun s ↦ u z s) r * η z = (u z b - u z a) * η z := by
              intro z
              rw [← intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_mul_const]
              congr 1
              have hderiv_z : ∀ r ∈ uIcc a b,
                  HasDerivAt (fun s ↦ u z s) (deriv (fun s ↦ u z s) r) r := fun r hr ↦ by
                rw [uIcc_of_le ha.2.le] at hr
                exact (hu.differentiableAt_time z
                  ⟨ha.1.trans_le hr.1, lt_of_le_of_lt hr.2 hbT⟩).hasDerivAt
              have hint_z : IntervalIntegrable (fun r ↦ deriv (fun s ↦ u z s) r) volume a b := by
                have hc_on : ContinuousOn (fun r ↦ deriv (fun s ↦ u z s) r) (uIcc a b) := by
                  rw [uIcc_of_le ha.2.le]
                  exact hu.continuousOn_deriv_time.comp
                    (continuous_const.prodMk continuous_id).continuousOn
                    fun r hr ↦ ⟨mem_univ _, ha.1.trans_le hr.1, lt_of_le_of_lt hr.2 hbT⟩
                exact hc_on.intervalIntegrable
              exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_z hint_z
            rw [intervalIntegral.integral_congr fun z _ ↦ hinner_ftc z]
            have hu_int : ∀ s : ℝ, s ∈ Ioo 0 T →
                IntervalIntegrable (fun z ↦ u z s * η z) volume (-(2 * R)) (2 * R) := fun s hs ↦
              ((hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun _ ↦ ⟨mem_univ _, hs.1.le, hs.2⟩).mul hη_cd.continuous).intervalIntegrable _ _
            rw [show (fun z ↦ (u z b - u z a) * η z) = fun z ↦ u z b * η z - u z a * η z by
              ext z; ring,
              intervalIntegral.integral_sub (hu_int b ⟨hb_pos, hbT⟩)
                (hu_int a ⟨ha.1, ha.2.trans hbT⟩)]
            ring
          have hIoo_mem : Ioo (0 : ℝ) b ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hb_pos
          have hlim_G :
              Tendsto (fun a : ℝ ↦ ∫ r in a..b, G r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..b, G r)) := by
            have hev_eq : (fun a : ℝ ↦ ∫ r in a..b, G r) =ᶠ[𝓝[>] 0]
                fun a : ℝ ↦ ∫ r, (Ioc a b).indicator G r := by
              filter_upwards [hIoo_mem] with a ha
              rw [intervalIntegral.integral_of_le ha.2.le, integral_indicator measurableSet_Ioc]
            rw [intervalIntegral.integral_of_le hb_pos.le, ← integral_indicator measurableSet_Ioc]
            refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
              ((Ioc (0 : ℝ) b).indicator fun _ ↦ C₀ * M) ?_ ?_
              ((integrableOn_const (C := C₀ * M) measure_Ioc_lt_top.ne).integrable_indicator
                measurableSet_Ioc) ?_).congr' hev_eq.symm
            · filter_upwards [hIoo_mem] with a ha
              exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
                ((hG_cont.mono fun r (hr : r ∈ Ioc a b) ↦
                  ⟨ha.1.trans hr.1, lt_of_le_of_lt hr.2 hbT⟩).aestronglyMeasurable
                  measurableSet_Ioc)
            · filter_upwards [hIoo_mem] with a ha
              refine Eventually.of_forall fun r ↦ ?_
              by_cases hr : r ∈ Ioc a b
              · rw [indicator_of_mem hr,
                  indicator_of_mem (⟨ha.1.trans hr.1, hr.2⟩ : r ∈ Ioc (0 : ℝ) b), Real.norm_eq_abs]
                exact hG_bound r ⟨ha.1.trans hr.1, hr.2⟩
              · rw [indicator_of_notMem hr, norm_zero]
                exact indicator_nonneg (fun _ _ ↦ by positivity) r
            · refine Eventually.of_forall fun r ↦ ?_
              by_cases hr : r ∈ Ioc (0 : ℝ) b
              · refine (continuousAt_const.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
                filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr.1)] with a ha
                have hmem_ab : r ∈ Ioc a b := ⟨ha, hr.2⟩
                exact (indicator_of_mem hr G).trans (indicator_of_mem hmem_ab G).symm
              · refine (continuousAt_const.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
                filter_upwards [hIoo_mem] with a ha
                have hnot : r ∉ Ioc a b := fun h ↦ hr ⟨ha.1.trans h.1, h.2⟩
                exact (indicator_of_notMem hr G).trans (indicator_of_notMem hnot G).symm
          have hlim_u : Tendsto (fun a : ℝ ↦ ∫ z in (-(2 * R))..(2 * R), u z a * η z)
              (𝓝[>] 0) (𝓝 0) := by
            have hrect_u : Icc (-(2 * R)) (2 * R) ×ˢ Icc 0 b ⊆ univ ×ˢ Ico 0 T :=
              fun p hp ↦ ⟨mem_univ _, hp.2.1, hp.2.2.trans_lt hbT⟩
            obtain ⟨B_u, hB_u⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
              ((hu.continuousOn.mono hrect_u).mul
                (hη_cd.continuous.comp continuous_fst).continuousOn)
            suffices hlim_ioc : Tendsto (fun a : ℝ ↦ ∫ z in Ioc (-(2 * R)) (2 * R), u z a * η z)
                (𝓝[>] 0) (𝓝 (∫ _ in Ioc (-(2 * R)) (2 * R), (0 : ℝ))) by
              simpa [intervalIntegral.integral_of_le (by linarith : -(2 * R) ≤ 2 * R)]
                using hlim_ioc
            refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
              (fun _ : ℝ ↦ max B_u 0) ?_ ?_
              (integrableOn_const (C := max B_u 0) measure_Ioc_lt_top.ne) ?_
            · filter_upwards [hIoo_mem] with a ha
              exact ((hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun _ ↦ ⟨mem_univ _, ha.1.le, ha.2.trans hbT⟩).mul
                hη_cd.continuous).aestronglyMeasurable
            · filter_upwards [hIoo_mem] with a ha
              refine ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_
              exact (hB_u (z, a) ⟨Ioc_subset_Icc_self hz, ⟨ha.1.le, ha.2.le⟩⟩).trans
                (le_max_left _ _)
            · refine ae_restrict_of_forall_mem measurableSet_Ioc fun z _ ↦ ?_
              have hc_a : ContinuousWithinAt (fun a : ℝ ↦ u z a * η z) (Icc 0 b) 0 :=
                ((hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
                  fun a (ha : a ∈ Icc (0 : ℝ) b) ↦
                    ⟨mem_univ _, ha.1, lt_of_le_of_lt ha.2 hbT⟩).mul
                  continuousOn_const).continuousWithinAt ⟨le_rfl, hb_pos.le⟩
              rw [← nhdsWithin_Ioo_eq_nhdsGT hb_pos]
              simpa [hu0 z] using (hc_a.mono Ioo_subset_Icc_self).tendsto
          have hlim_rhs : Tendsto (fun a : ℝ ↦
              (∫ z in (-(2 * R))..(2 * R), u z a * η z) -
                ∫ z in (-(2 * R))..(2 * R), u z b * η z)
              (𝓝[>] 0) (𝓝 (-∫ z in (-(2 * R))..(2 * R), u z b * η z)) := by
            simpa using hlim_u.sub_const _
          have heq_0 := tendsto_nhds_unique (hlim_G.congr' (by
            filter_upwards [hIoo_mem] with a ha using hG_ab a ha)) hlim_rhs
          rw [intervalIntegral.integral_of_le (by linarith : -(2 * R) ≤ 2 * R),
            ← integral_indicator measurableSet_Ioc, ← h_ind_eta] at heq_0
          linarith
        have hF_lhs_lim : Tendsto (fun n : ℕ ↦ ∫ z, u z b * cauchyCutoff1D (n + 1 : ℝ) z)
            atTop (𝓝 (F b)) := by
          have htail_b := memCauchyTail1D_of_isStrongFracHeatSolution1D hu hu_nn ⟨hb.1, hbT⟩
          have hcont_b : Continuous (fun z ↦ u z b) :=
            hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
              fun _ ↦ ⟨mem_univ _, hb.1, hbT⟩
          refine MeasureTheory.tendsto_integral_of_dominated_convergence
            (fun z ↦ u z b / (1 + z ^ 2)) ?_ htail_b.integrable ?_ ?_
          · intro n
            exact (hcont_b.mul
              (contDiff_cauchyCutoff1D (n + 1 : ℝ)).continuous).aestronglyMeasurable
          · intro n; refine Eventually.of_forall fun z ↦ ?_
            have huz_nn : 0 ≤ u z b := hu_nn z b ⟨hb.1, hbT⟩
            rw [Real.norm_of_nonneg (mul_nonneg huz_nn (cauchyCutoff1D_nonneg _ z)), div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (cauchyCutoff1D_le_inv _ z) huz_nn
          · refine Eventually.of_forall fun z ↦ ?_
            have h_ev : ∀ᶠ n : ℕ in atTop,
                u z b * cauchyCutoff1D (n + 1 : ℝ) z = u z b / (1 + z ^ 2) := by
              filter_upwards [eventually_ge_atTop (Nat.ceil |z|)] with n hn
              have hceil : |z| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
              rw [cauchyCutoff1D_eq_inv_of_abs_le (by positivity) (by linarith), div_eq_mul_inv]
            exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
        have hF_rhs_lim : Tendsto (fun n : ℕ ↦
            -∫ r in (0 : ℝ)..b, ∫ z, u z r * pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z)
            atTop (𝓝 (∫ r in (0 : ℝ)..b, ∫ z, u z r * (-((1 - z ^ 2) / (1 + z ^ 2) ^ 2)))) := by
          have hrw : (fun n : ℕ ↦
              -∫ r in (0 : ℝ)..b, ∫ z, u z r * pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z) =
              fun n : ℕ ↦ ∫ r in (0 : ℝ)..b,
                ∫ z, u z r * (-pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z) := by
            ext n; rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun r _ ↦ ?_
            rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); ring
          rw [hrw]; simp_rw [intervalIntegral.integral_of_le hb_pos.le]
          refine MeasureTheory.tendsto_integral_of_dominated_convergence
            (fun _ : ℝ ↦ C₀ * M) ?_
            (integrableOn_const (C := C₀ * M) measure_Ioc_lt_top.ne) ?_ ?_
          · intro n
            have hmeas_2d : ContinuousOn (fun p : ℝ × ℝ ↦
                u p.2 p.1 * (-pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) p.2))
                (Ioc 0 b ×ˢ univ) := by
              have hcd_n := contDiff_cauchyCutoff1D (n + 1 : ℝ)
              have htail_n : MemCauchyTail1D (cauchyCutoff1D (n + 1 : ℝ)) :=
                MemCauchyTail1D.of_bounded (C := 1) hcd_n.continuous.aestronglyMeasurable fun z ↦ by
                  rw [abs_of_nonneg (cauchyCutoff1D_nonneg _ z)]
                  exact (cauchyCutoff1D_le_inv _ z).trans
                    (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z]))
              have hpv_n := ContDiff.continuous_pvHalfLaplacian1D_of_memCauchyTail1D hcd_n htail_n
              exact (hu.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
                fun p (hp : p ∈ Ioc (0 : ℝ) b ×ˢ (univ : Set ℝ)) ↦
                  ⟨mem_univ _, hp.1.1.le, lt_of_le_of_lt hp.1.2 hbT⟩).mul
                (hpv_n.neg.comp continuous_snd).continuousOn
            have hm := hmeas_2d.aestronglyMeasurable (μ := volume)
              (measurableSet_Ioc.prod MeasurableSet.univ)
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict (Ioc 0 b) univ,
              Measure.restrict_univ] at hm
            exact hm.integral_prod_right'
          · intro n
            refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
            have hr_ico : r ∈ Ico 0 T := ⟨hr.1.le, lt_of_le_of_lt hr.2 hbT⟩
            have htail_r := memCauchyTail1D_of_isStrongFracHeatSolution1D hu hu_nn hr_ico
            have hcont_r : Continuous (fun z ↦ u z r) :=
              hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun _ ↦ ⟨mem_univ _, hr_ico⟩
            have hcd_n := contDiff_cauchyCutoff1D (n + 1 : ℝ)
            have htail_n : MemCauchyTail1D (cauchyCutoff1D (n + 1 : ℝ)) :=
              MemCauchyTail1D.of_bounded (C := 1) hcd_n.continuous.aestronglyMeasurable fun z ↦ by
                rw [abs_of_nonneg (cauchyCutoff1D_nonneg _ z)]
                exact (cauchyCutoff1D_le_inv _ z).trans
                  (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z]))
            have hpv_n := ContDiff.continuous_pvHalfLaplacian1D_of_memCauchyTail1D hcd_n htail_n
            have hpt : ∀ z : ℝ,
                ‖u z r * (-pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z)‖ ≤
                  C₀ * (u z r / (1 + z ^ 2)) := fun z ↦ by
              have huz_nn : 0 ≤ u z r := hu_nn z r hr_ico
              rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg huz_nn]
              calc u z r * |pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z|
                  ≤ u z r * (C₀ / (1 + z ^ 2)) :=
                    mul_le_mul_of_nonneg_left
                      (hC₀ (n + 1 : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n]) z) huz_nn
                _ = C₀ * (u z r / (1 + z ^ 2)) := by ring
            have hint_z := (htail_r.integrable.const_mul C₀).mono'
              (hcont_r.mul hpv_n.neg).aestronglyMeasurable (Eventually.of_forall hpt)
            calc ‖∫ z, u z r * (-pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z)‖
                ≤ ∫ z, ‖u z r * (-pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z)‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ z, C₀ * (u z r / (1 + z ^ 2)) :=
                  integral_mono hint_z.norm (htail_r.integrable.const_mul C₀) hpt
              _ = C₀ * ∫ z, u z r / (1 + z ^ 2) := integral_const_mul _ _
              _ ≤ C₀ * M := mul_le_mul_of_nonneg_left (hM r ⟨hr.1.le, hr.2.trans hb.2⟩) hC₀_nn
          · refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
            have hr_ico : r ∈ Ico 0 T := ⟨hr.1.le, lt_of_le_of_lt hr.2 hbT⟩
            have htail_r := memCauchyTail1D_of_isStrongFracHeatSolution1D hu hu_nn hr_ico
            have hcont_r : Continuous (fun z ↦ u z r) :=
              hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun _ ↦ ⟨mem_univ _, hr_ico⟩
            refine MeasureTheory.tendsto_integral_of_dominated_convergence
              (fun z ↦ C₀ * (u z r / (1 + z ^ 2))) ?_ (htail_r.integrable.const_mul C₀) ?_ ?_
            · intro n
              have hcd_n := contDiff_cauchyCutoff1D (n + 1 : ℝ)
              have htail_n : MemCauchyTail1D (cauchyCutoff1D (n + 1 : ℝ)) :=
                MemCauchyTail1D.of_bounded (C := 1) hcd_n.continuous.aestronglyMeasurable fun z ↦ by
                  rw [abs_of_nonneg (cauchyCutoff1D_nonneg _ z)]
                  exact (cauchyCutoff1D_le_inv _ z).trans
                    (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z]))
              exact (hcont_r.mul (ContDiff.continuous_pvHalfLaplacian1D_of_memCauchyTail1D
                hcd_n htail_n).neg).aestronglyMeasurable
            · intro n; refine Eventually.of_forall fun z ↦ ?_
              have huz_nn : 0 ≤ u z r := hu_nn z r hr_ico
              rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg huz_nn]
              calc u z r * |pvHalfLaplacian1D (cauchyCutoff1D (n + 1 : ℝ)) z|
                  ≤ u z r * (C₀ / (1 + z ^ 2)) :=
                    mul_le_mul_of_nonneg_left
                      (hC₀ (n + 1 : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n]) z) huz_nn
                _ = C₀ * (u z r / (1 + z ^ 2)) := by ring
            · refine Eventually.of_forall fun z ↦ ?_
              exact (tendsto_pvHalfLaplacian1D_cauchyCutoff1D z).neg.const_mul (u z r)
        have hF_eq_int : F b =
            ∫ r in (0 : ℝ)..b, ∫ z, u z r * (-((1 - z ^ 2) / (1 + z ^ 2) ^ 2)) :=
          tendsto_nhds_unique (hF_lhs_lim.congr hstep_n) hF_rhs_lim
        rw [hF_eq_int]
        let k_lim : ℝ → ℝ := fun z ↦ -((1 - z ^ 2) / (1 + z ^ 2) ^ 2)
        have hk_lim_cont : Continuous k_lim :=
          (Continuous.div₀ (by fun_prop) (by fun_prop) fun _ ↦ by positivity).neg
        have hint_lhs : IntervalIntegrable
            (fun r ↦ ∫ z, u z r * (-((1 - z ^ 2) / (1 + z ^ 2) ^ 2))) volume 0 b := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le]
          have hmeas_2d : ContinuousOn
              (fun p : ℝ × ℝ ↦ u p.2 p.1 * (-((1 - p.2 ^ 2) / (1 + p.2 ^ 2) ^ 2)))
              (Ioc 0 b ×ˢ univ) :=
            (hu.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
              fun p (hp : p ∈ Ioc (0 : ℝ) b ×ˢ (univ : Set ℝ)) ↦
                ⟨mem_univ _, hp.1.1.le, lt_of_le_of_lt hp.1.2 hbT⟩).mul
              (hk_lim_cont.comp continuous_snd).continuousOn
          have hm := hmeas_2d.aestronglyMeasurable (μ := volume)
            (measurableSet_Ioc.prod MeasurableSet.univ)
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict (Ioc 0 b) univ,
            Measure.restrict_univ] at hm
          refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono'
            hm.integral_prod_right'
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
          have hr_ico : r ∈ Ico 0 T := ⟨hr.1.le, lt_of_le_of_lt hr.2 hbT⟩
          have htail_r := memCauchyTail1D_of_isStrongFracHeatSolution1D hu hu_nn hr_ico
          have hcont_r : Continuous (fun z ↦ u z r) :=
            hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
              fun _ ↦ ⟨mem_univ _, hr_ico⟩
          have hpt_le : ∀ z : ℝ,
              ‖u z r * (-((1 - z ^ 2) / (1 + z ^ 2) ^ 2))‖ ≤ u z r / (1 + z ^ 2) := fun z ↦ by
            have huz_nn : 0 ≤ u z r := hu_nn z r hr_ico
            have habs_k : |-((1 - z ^ 2) / (1 + z ^ 2) ^ 2)| ≤ (1 + z ^ 2)⁻¹ := by
              rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ 2),
                inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have : |1 - z ^ 2| ≤ 1 + z ^ 2 := by
                rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
              nlinarith [sq_nonneg z]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg huz_nn, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left habs_k huz_nn
          have hint_z := htail_r.integrable.mono'
            (hcont_r.mul hk_lim_cont).aestronglyMeasurable (Eventually.of_forall hpt_le)
          calc ‖∫ z, u z r * (-((1 - z ^ 2) / (1 + z ^ 2) ^ 2))‖
              ≤ ∫ z, ‖u z r * (-((1 - z ^ 2) / (1 + z ^ 2) ^ 2))‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ z, u z r / (1 + z ^ 2) := integral_mono hint_z.norm htail_r.integrable hpt_le
            _ ≤ M := hM r ⟨hr.1.le, hr.2.trans hb.2⟩
        have hint_F : IntervalIntegrable F volume 0 b := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le]
          have hmeas_2d : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1 / (1 + p.2 ^ 2))
              (Ioc 0 b ×ˢ univ) :=
            ContinuousOn.div
              (hu.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
                fun p (hp : p ∈ Ioc (0 : ℝ) b ×ˢ (univ : Set ℝ)) ↦
                  ⟨mem_univ _, hp.1.1.le, lt_of_le_of_lt hp.1.2 hbT⟩)
              (by fun_prop) fun _ _ ↦ by positivity
          have hm := hmeas_2d.aestronglyMeasurable (μ := volume)
            (measurableSet_Ioc.prod MeasurableSet.univ)
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict (Ioc 0 b) univ,
            Measure.restrict_univ] at hm
          refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono'
            hm.integral_prod_right'
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
          have hr_ico : r ∈ Ico 0 T := ⟨hr.1.le, lt_of_le_of_lt hr.2 hbT⟩
          rw [Real.norm_of_nonneg
            (integral_nonneg fun z ↦ div_nonneg (hu_nn z r hr_ico) (by positivity))]
          exact hM r ⟨hr.1.le, hr.2.trans hb.2⟩
        refine intervalIntegral.integral_mono_on hb_pos.le hint_lhs hint_F fun r hr ↦ ?_
        have hr_ico : r ∈ Ico 0 T := ⟨hr.1, lt_of_le_of_lt hr.2 hbT⟩
        have htail_r := memCauchyTail1D_of_isStrongFracHeatSolution1D hu hu_nn hr_ico
        have hcont_r : Continuous (fun z ↦ u z r) :=
          hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
            fun _ ↦ ⟨mem_univ _, hr_ico⟩
        have hpt_le : ∀ z : ℝ, u z r * (-((1 - z ^ 2) / (1 + z ^ 2) ^ 2)) ≤ u z r / (1 + z ^ 2) :=
          fun z ↦ by
            have huz_nn : 0 ≤ u z r := hu_nn z r hr_ico
            have hk_le : -((1 - z ^ 2) / (1 + z ^ 2) ^ 2) ≤ (1 + z ^ 2)⁻¹ := by
              rw [inv_eq_one_div, ← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg z]
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hk_le huz_nn
        have hint_z := htail_r.integrable.mono'
          (hcont_r.mul hk_lim_cont).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
            dsimp only [Pi.mul_apply, k_lim]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn z r hr_ico),
              abs_neg, abs_div, abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ 2)]
            refine mul_le_mul_of_nonneg_left ?_ (hu_nn z r hr_ico)
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have : |1 - z ^ 2| ≤ 1 + z ^ 2 := by
              rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
            nlinarith [sq_nonneg z])
        exact integral_mono hint_z htail_r.integrable hpt_le
    have hgronwall : ∀ k : ℕ, ∀ b ∈ Icc 0 T₁, F b ≤ M * b ^ k / (k.factorial : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro b hb
        simpa using hM b hb
      | succ k ih =>
        intro b hb
        have hbT : b < T := by linarith [hb.2, hT₁T]
        have hint_F : IntervalIntegrable F volume 0 b := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1]
          have hmeas_2d : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1 / (1 + p.2 ^ 2))
              (Ioc 0 b ×ˢ univ) :=
            ContinuousOn.div
              (hu.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
                fun p (hp : p ∈ Ioc (0 : ℝ) b ×ˢ (univ : Set ℝ)) ↦
                  ⟨mem_univ _, hp.1.1.le, lt_of_le_of_lt hp.1.2 hbT⟩)
              (by fun_prop) fun _ _ ↦ by positivity
          have hm := hmeas_2d.aestronglyMeasurable (μ := volume)
            (measurableSet_Ioc.prod MeasurableSet.univ)
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict (Ioc 0 b) univ,
            Measure.restrict_univ] at hm
          refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono'
            hm.integral_prod_right'
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
          have hr_ico : r ∈ Ico 0 T := ⟨hr.1.le, lt_of_le_of_lt hr.2 hbT⟩
          rw [Real.norm_of_nonneg
            (integral_nonneg fun z ↦ div_nonneg (hu_nn z r hr_ico) (by positivity))]
          exact hM r ⟨hr.1.le, hr.2.trans hb.2⟩
        have hint_poly :
            IntervalIntegrable (fun r : ℝ ↦ M * r ^ k / (k.factorial : ℝ)) volume 0 b :=
          (((continuous_id.pow k).const_mul M).div_const (k.factorial : ℝ)).intervalIntegrable 0 b
        calc F b ≤ ∫ r in (0 : ℝ)..b, F r := hF_le_rec b hb
          _ ≤ ∫ r in (0 : ℝ)..b, M * r ^ k / (k.factorial : ℝ) :=
              intervalIntegral.integral_mono_on hb.1 hint_F hint_poly
                fun r hr ↦ ih r ⟨hr.1, hr.2.trans hb.2⟩
          _ = M * (∫ r in (0 : ℝ)..b, r ^ k) / (k.factorial : ℝ) := by
              rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
          _ = M * b ^ (k + 1) / ((k + 1).factorial : ℝ) := by
              rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
              push_cast
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp [hk1, hfac]
    have hFt_zero : F t = 0 := by
      have hFt_nn : 0 ≤ F t := integral_nonneg fun z ↦ div_nonneg (hu_nn z t ht) (by positivity)
      have hlim_zero : Tendsto (fun k : ℕ ↦ M * t ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
        simpa [mul_div_assoc] using
          ((Real.summable_pow_div_factorial t).mul_left M).tendsto_atTop_zero
      have hFt_le0 : F t ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero
        (Eventually.of_forall fun k ↦ hgronwall k t ⟨ht.1, htT₁.le⟩)
      linarith
    have htail_t := memCauchyTail1D_of_isStrongFracHeatSolution1D hu hu_nn ht
    have hcont_t : Continuous (fun z ↦ u z t) :=
      hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, ht⟩
    have hae_zero : (fun z ↦ u z t / (1 + z ^ 2)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z ↦ div_nonneg (hu_nn z t ht) (by positivity))
        htail_t.integrable).mp hFt_zero
    have heq_zero : (fun z ↦ u z t / (1 + z ^ 2)) = 0 :=
      Continuous.ae_eq_iff_eq volume (Continuous.div₀ hcont_t (by fun_prop) fun _ ↦ by positivity)
        continuous_const |>.mp hae_zero
    have hpt_x := congrFun heq_zero x
    dsimp only [Pi.zero_apply] at hpt_x
    exact (div_eq_zero_iff.mp hpt_x).resolve_right (by positivity)

end WidderRepresentationAndSharpness

public section

/-- Widder Poisson representation: every nonnegative strong solution `v` of
`∂_t v + (-Δ)^{1/2} v = 0` on `ℝ × [τ, T)` coincides on `ℝ × [τ, T)` with the Cauchy–Poisson
semigroup applied to its initial trace `v(·, τ)`. -/
theorem eq_cauchyPoissonSemigroup1D_of_isStrongFracHeatSolution1D {v : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ t ∈ Set.Ico τ T, 0 ≤ v x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ico τ T) :
    v x t = cauchyPoissonSemigroup1D τ (fun y ↦ v y τ) x t := by
  let v₀ : ℝ → ℝ → ℝ := fun z r ↦ v z (r + τ)
  have hv' : IsStrongFracHeatSolution1D v (0 + τ) ((T - τ) + τ) := by
    simpa [zero_add, sub_add_cancel] using hv
  have hv₀ : IsStrongFracHeatSolution1D v₀ 0 (T - τ) := hv'.comp_add_time τ
  have hv₀_nn : ∀ z, ∀ r ∈ Ico 0 (T - τ), 0 ≤ v₀ z r := fun z r hr ↦
    hv_nn z (r + τ) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let ν : ℝ → ℝ := fun y ↦ v₀ y 0
  have h0_ico : (0 : ℝ) ∈ Ico 0 (T - τ) := ⟨le_rfl, sub_pos.mpr (ht.1.trans_lt ht.2)⟩
  have hν_cont : Continuous ν :=
    hv₀.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨mem_univ _, h0_ico⟩
  have hν_tail : MemCauchyTail1D ν :=
    memCauchyTail1D_of_isStrongFracHeatSolution1D hv₀ hv₀_nn h0_ico
  let P₀ : ℝ → ℝ → ℝ := cauchyPoissonSemigroup1D 0 ν
  have hP₀_sol : IsStrongFracHeatSolution1D P₀ 0 (T - τ) :=
    (isGlobalStrongFracHeatSolution1D_cauchyPoissonSemigroup1D hν_cont hν_tail 0
      ).isStrongFracHeatSolution1D (sub_pos.mpr (ht.1.trans_lt ht.2))
  let u : ℝ → ℝ → ℝ := fun z r ↦ v₀ z r - P₀ z r
  have hu_sol : IsStrongFracHeatSolution1D u 0 (T - τ) := by
    refine isStrongFracHeatSolution1D_iff.mpr ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · exact hv₀.continuousOn.sub hP₀_sol.continuousOn
    · intro z r hr
      exact (hv₀.differentiableAt_time z hr).sub (hP₀_sol.differentiableAt_time z hr)
    · have hcongr : EqOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2)
          (fun p : ℝ × ℝ ↦ deriv (fun s ↦ v₀ p.1 s) p.2 - deriv (fun s ↦ P₀ p.1 s) p.2)
          (univ ×ˢ Ioo 0 (T - τ)) := by
        intro ⟨z, r⟩ ⟨_, hr⟩
        exact ((hv₀.differentiableAt_time z hr).hasDerivAt.sub
          (hP₀_sol.differentiableAt_time z hr).hasDerivAt).deriv
      exact (hv₀.continuousOn_deriv_time.sub hP₀_sol.continuousOn_deriv_time).congr hcongr
    · intro z r hr
      have hd1 := (hv₀.differentiableAt_time z hr).hasDerivAt
      have hd2 := (hP₀_sol.differentiableAt_time z hr).hasDerivAt
      have hsub : deriv (fun s ↦ u z s) r = deriv (fun s ↦ v₀ z s) r - deriv (fun s ↦ P₀ z s) r :=
        (hd1.sub hd2).deriv
      have hpv := (hv₀.hasPVHalfLaplacian1DAt z hr).sub (hP₀_sol.hasPVHalfLaplacian1DAt z hr)
      rw [hsub]
      have heq : -(deriv (fun s ↦ v₀ z s) r - deriv (fun s ↦ P₀ z s) r) =
          (-deriv (fun s ↦ v₀ z s) r) - (-deriv (fun s ↦ P₀ z s) r) := by ring
      rwa [heq]
  have hu_nn : ∀ z, ∀ r ∈ Ico 0 (T - τ), 0 ≤ u z r := fun z r hr ↦ by
    dsimp only [u, P₀, ν]
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp [cauchyPoissonSemigroup1D_self]
    · linarith [cauchyPoissonSemigroup1D_le_of_isStrongFracHeatSolution1D
        hv₀ hv₀_nn le_rfl hr_pos hr.2 z]
  have hu0 : ∀ z, u z 0 = 0 := fun z ↦ by simp [u, P₀, ν, cauchyPoissonSemigroup1D_self]
  have huz := eq_zero_of_isStrongFracHeatSolution1D_zero_init hu_sol hu_nn hu0 x
    ⟨sub_nonneg.mpr ht.1, sub_lt_sub_right ht.2 τ⟩
  have hv_eq : v x t = P₀ x (t - τ) := by
    have : v₀ x (t - τ) = v x t := by simp [v₀, sub_add_cancel]
    linarith [show u x (t - τ) = v₀ x (t - τ) - P₀ x (t - τ) from rfl]
  have hν_eq : ν = fun y ↦ v y τ := funext fun y ↦ by simp [ν, v₀]
  rw [hv_eq, show P₀ = cauchyPoissonSemigroup1D 0 (fun y ↦ v y τ) by simp [P₀, hν_eq],
    ← cauchyPoissonSemigroup1D_shift_time τ (fun y ↦ v y τ) x (t - τ), sub_add_cancel]

/-- Kernel integral representation on the open strip `ℝ × (τ, T)`: every nonnegative strong
solution `v` on `ℝ × [τ, T)` satisfies `v(x, t) = ∫ y, cauchyHeatKernel1D (x - y) (t - τ) * v y τ`
for every `x : ℝ` and `t ∈ (τ, T)`. -/
theorem eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D {v : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ t ∈ Set.Ico τ T, 0 ≤ v x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo τ T) :
    v x t = ∫ y, cauchyHeatKernel1D (x - y) (t - τ) * v y τ := by
  rw [eq_cauchyPoissonSemigroup1D_of_isStrongFracHeatSolution1D hv hv_nn x ⟨ht.1.le, ht.2⟩,
    cauchyPoissonSemigroup1D_of_lt ht.1]

/-- Widder uniqueness on `ℝ × [τ, T)`: two nonnegative strong solutions `v₁, v₂` of
`∂_t v + (-Δ)^{1/2} v = 0` on `ℝ × [τ, T)` with identical initial trace `v₁(·, τ) = v₂(·, τ)`
coincide everywhere on `ℝ × [τ, T)`. -/
theorem eqOn_of_isStrongFracHeatSolution1D_of_nonneg {v₁ v₂ : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hv₁ : IsStrongFracHeatSolution1D v₁ τ T) (hv₁_nn : ∀ x, ∀ t ∈ Set.Ico τ T, 0 ≤ v₁ x t)
    (hv₂ : IsStrongFracHeatSolution1D v₂ τ T) (hv₂_nn : ∀ x, ∀ t ∈ Set.Ico τ T, 0 ≤ v₂ x t)
    (hinit : ∀ x, v₁ x τ = v₂ x τ) :
    Set.EqOn (Function.uncurry v₁) (Function.uncurry v₂) (Set.univ ×ˢ Set.Ico τ T) := by
  intro ⟨x, t⟩ ⟨_, ht⟩
  dsimp only [Function.uncurry]
  rw [eq_cauchyPoissonSemigroup1D_of_isStrongFracHeatSolution1D hv₁ hv₁_nn x ht,
    eq_cauchyPoissonSemigroup1D_of_isStrongFracHeatSolution1D hv₂ hv₂_nn x ht]
  congr 1; exact funext hinit

/-- Interior `C^∞` regularity: every nonnegative strong solution `v` of
`∂_t v + (-Δ)^{1/2} v = 0` on `ℝ × [τ, T)` is jointly `C^∞` on `ℝ × (τ, T)`. -/
theorem contDiffOn_of_isStrongFracHeatSolution1D_of_nonneg {v : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hv : IsStrongFracHeatSolution1D v τ T) (hv_nn : ∀ x, ∀ t ∈ Set.Ico τ T, 0 ≤ v x t) :
    ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ioo τ T) := by
  rcases le_or_gt T τ with hle | hlt
  · have hemp : (Set.univ : Set ℝ) ×ˢ Set.Ioo τ T = ∅ := by
      ext ⟨_, t⟩; simp only [mem_prod, mem_univ, true_and, mem_Ioo, mem_empty_iff_false, iff_false,
        not_and, not_lt]; intro h; linarith
    rw [hemp]; exact contDiffOn_empty
  · have h0_ico : τ ∈ Ico τ T := ⟨le_rfl, hlt⟩
    have hcont : Continuous (fun y ↦ v y τ) :=
      hv.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, h0_ico⟩
    have htail := memCauchyTail1D_of_isStrongFracHeatSolution1D hv hv_nn h0_ico
    exact ((contDiffOn_cauchyPoissonSemigroup1D hcont htail τ).mono
      (prod_mono_right Ioo_subset_Ioi_self)).congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦
        eq_cauchyPoissonSemigroup1D_of_isStrongFracHeatSolution1D hv hv_nn x ⟨ht.1.le, ht.2⟩

/-- Sharpness of the nonlocal evolution equation vs. harmonicity alone: the linear profile
`u(x, t) = t` is nonnegative, `C^∞`, and harmonic (`∂_{tt} u + ∂_{xx} u = 0`) on
`ℝ × (0, ∞)` with `u(·, 0) = 0`, yet for every `T > 0` it is not a strong fractional heat
solution on `ℝ × [0, T)`. -/
theorem harmonic_const_time_not_strongFracHeatSolution1D :
    let u : ℝ → ℝ → ℝ := fun _ t ↦ t
    (∀ x t, 0 ≤ t → 0 ≤ u x t) ∧
    ContDiff ℝ ∞ (Function.uncurry u) ∧
    (∀ x t, iteratedDeriv 2 (fun s ↦ u x s) t + iteratedDeriv 2 (fun z ↦ u z t) x = 0) ∧
    (∀ x, u x 0 = 0) ∧
    (∀ T > 0, ¬IsStrongFracHeatSolution1D u 0 T) := by
  refine ⟨fun _ t ht ↦ ht, contDiff_snd, fun x t ↦ ?_, fun _ ↦ rfl, fun T hT hu ↦ ?_⟩
  · have h1 : iteratedDeriv 2 (fun s : ℝ ↦ s) t = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) from funext deriv_id, deriv_const]
    have h2 : iteratedDeriv 2 (fun _ : ℝ ↦ t) x = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun _ : ℝ ↦ t) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ t,
        deriv_const]
    linarith
  · have ht : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
    have heq := hu.fracHeat_eq 0 ht
    have hdt : deriv (fun s : ℝ ↦ s) (T / 2) = 1 := deriv_id (T / 2)
    have hpv_eq : pvHalfLaplacian1D (fun _ : ℝ ↦ T / 2) 0 = 0 := pvHalfLaplacian1D_const (T / 2) 0
    rw [hdt, hpv_eq] at heq
    linarith

end

end PaperLib.PDE
