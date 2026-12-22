module

public import PaperLib.Analysis.PDE.KimuraDrift.ForwardSemigroup

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Backward Kimura Semigroup, Parabolic Minimum Principle, and Spectral Duality

Backward spectral semigroup $P_t f$ on $C_c^\infty(0, 1)$, super-polynomial eigen-coefficient
decay, parabolic minimum principle, forward–backward duality, nonnegativity of the forward
interior density $r(t, x)$, smooth compact-support approximation of continuous functions vanishing
at $\{0, 1\}$, and harmonic conservation upper bounds.

## Main declarations

* `KimuraDrift.kimuraBackwardCoeff`, `KimuraDrift.kimuraBackwardSemigroup`,
  `KimuraDrift.IsSmoothCompactIoo`: dual spectral coefficients, backward semigroup, and smooth
  test functions compactly supported in $(0, 1)$.
* `KimuraDrift.exists_abs_kimuraBackwardCoeff_le_pow`,
  `KimuraDrift.summable_abs_kimuraBackwardCoeff_mul_pow`,
  `KimuraDrift.contDiffOn_kimuraBackwardSemigroup_of_compact`,
  `KimuraDrift.kimuraBackwardSemigroup_zero_of_compact`,
  `KimuraDrift.derivWithin_kimuraBackwardSemigroup_of_compact`: rapid coefficient decay, joint
  $C^\infty([0, \infty) \times [0, 1])$ smoothness, $t = 0$ recovery, and backward Kolmogorov PDE.
* `KimuraDrift.kimuraBackwardSemigroup_nonneg_of_compact`,
  `KimuraDrift.kimuraBackwardSemigroup_le_harmonic_of_compact`: parabolic minimum principle
  consequences on $[0, \infty) \times [0, 1]$.
* `KimuraDrift.integral_mul_kimuraInteriorDensity_eq_backward`,
  `KimuraDrift.kimuraInteriorDensity_nonneg`, `KimuraDrift.exists_smoothCompactIoo_near`,
  `KimuraDrift.integral_harmonic_mul_kimuraInteriorDensity_le`: forward–backward duality,
  nonnegativity $r(t, x) \ge 0$, boundary-cutoff polynomial approximation, and harmonic upper bound.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KimuraDrift

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff InnerProductSpace Interval

/-! ### Backward spectral semigroup and rapid eigen-coefficient decay -/

/-- Dual spectral coefficient $c_j(f) = \int_{(0, 1)} f(x)\,\alpha_j(x)\,dx$. -/
def kimuraBackwardCoeff (η β : ℝ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, f x * eigenAlpha η β j x

lemma kimuraBackwardCoeff_def (η β : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    kimuraBackwardCoeff η β f j = ∫ x in Ioo (0 : ℝ) 1, f x * eigenAlpha η β j x := rfl

@[simp]
lemma kimuraBackwardCoeff_zero_fun (η β : ℝ) (j : ℕ) :
    kimuraBackwardCoeff η β (fun _ ↦ 0) j = 0 := by
  simp [kimuraBackwardCoeff]

/-- Backward spectral semigroup
$(P_t f)(x) = \sum_{j=0}^\infty c_j(f) e^{-\lambda_j t} \eta_j(x)$. -/
def kimuraBackwardSemigroup (η β : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑' j, kimuraBackwardCoeff η β f j * Real.exp (-kimuraEigenval η β j * t) * eigenEta η β j x

lemma kimuraBackwardSemigroup_def (η β : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    kimuraBackwardSemigroup η β f t x =
      ∑' j, kimuraBackwardCoeff η β f j * Real.exp (-kimuraEigenval η β j * t) *
        eigenEta η β j x := rfl

/-- Smooth test functions compactly supported inside $(0, 1)$. -/
def IsSmoothCompactIoo (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo (0 : ℝ) 1

/-- Vanishing of `f` outside $(0, 1)$ when `IsSmoothCompactIoo f` holds. -/
theorem IsSmoothCompactIoo.eq_zero_of_notMem {f : ℝ → ℝ} (hf : IsSmoothCompactIoo f)
    {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hf.2 hmem)

/-- Restriction of `IsSmoothCompactIoo f` to `ContDiffOn ℝ ∞ f (Icc 0 1)`. -/
theorem IsSmoothCompactIoo.contDiffOn {f : ℝ → ℝ} (hf : IsSmoothCompactIoo f) :
    ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1) := hf.1.contDiffOn

private lemma kimuraBackwardOpWithin_eq_kimuraBackwardOp_on_Icc (η β : ℝ) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraBackwardOpWithin η β f x = kimuraBackwardOp (kimuraSelectionDrift η β) f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [kimuraBackwardOpWithin_def, kimuraBackwardOp_apply]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp [kimuraBackwardOpWithin_def, kimuraBackwardOp_apply]
  exact kimuraBackwardOpWithin_eq_on_Ioo η β f ⟨hx0, hx1⟩

private lemma IsSmoothCompactIoo.kimuraBackward (η β : ℝ) {f : ℝ → ℝ}
    (hf : IsSmoothCompactIoo f) :
    IsSmoothCompactIoo (kimuraBackwardOp (kimuraSelectionDrift η β) f) := by
  have hf1 : ContDiff ℝ ∞ (deriv f) := hf.1.deriv'
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := hf1.deriv'
  have hcd : ContDiff ℝ ∞ (kimuraBackwardOp (kimuraSelectionDrift η β) f) := by
    rw [kimuraBackwardOp_def]
    exact (contDiff_kimuraDiffCoeff.mul hf2).add ((contDiff_kimuraSelectionDrift η β).mul hf1)
  have hsupp : Function.support (kimuraBackwardOp (kimuraSelectionDrift η β) f) ⊆ tsupport f := by
    intro x hx
    by_contra hnot
    have hzero : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    have hd1 : deriv f =ᶠ[𝓝 x] 0 := hzero.deriv.mono fun _ hy ↦ by simpa using hy
    have hd2 : deriv (deriv f) x = 0 := by simpa using hd1.deriv_eq
    refine hx ?_
    rw [kimuraBackwardOp_apply, hzero.deriv_eq, hd2]
    simp
  exact ⟨hcd, (closure_minimal hsupp isClosed_closure).trans hf.2⟩

private lemma kimuraBackwardCoeff_kimuraBackwardOp (η β : ℝ) {f : ℝ → ℝ}
    (hf : IsSmoothCompactIoo f) (j : ℕ) :
    kimuraBackwardCoeff η β (kimuraBackwardOp (kimuraSelectionDrift η β) f) j =
      -kimuraEigenval η β j * kimuraBackwardCoeff η β f j := by
  rw [kimuraBackwardCoeff_def, kimuraBackwardCoeff_def]
  have h1 : ∫ x in Ioo (0 : ℝ) 1,
      kimuraBackwardOp (kimuraSelectionDrift η β) f x * eigenAlpha η β j x =
      ∫ x in (0 : ℝ)..1, kimuraBackwardOpWithin η β f x * eigenAlpha η β j x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hx ↦ by
      rw [kimuraBackwardOpWithin_eq_on_Ioo η β f hx]
  rw [h1, integral_kimuraBackwardOpWithin_mul_eq η β hf.contDiffOn (contDiffOn_eigenAlpha η β j),
    hf.eq_zero_of_notMem (by simp), hf.eq_zero_of_notMem (by simp),
    mul_zero, mul_zero, add_zero, add_zero,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_neg, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    rw [kimuraForwardOp_eigenAlpha η β j hx]; ring

/-- Super-polynomial decay of `|kimuraBackwardCoeff η β f j|` for $f \in C_c^\infty(0, 1)$. -/
theorem exists_abs_kimuraBackwardCoeff_le_pow (η β : ℝ) {f : ℝ → ℝ}
    (hf : IsSmoothCompactIoo f) (m : ℕ) :
    ∃ C > 0, ∀ j : ℕ,
      |kimuraBackwardCoeff η β f j| ≤
        C * (1 + kimuraEigenval η β j) ^ 2 / (kimuraEigenval η β j) ^ m := by
  let Lstep : (ℝ → ℝ) → (ℝ → ℝ) := kimuraBackwardOp (kimuraSelectionDrift η β)
  have hiter_sc : ∀ k : ℕ, IsSmoothCompactIoo (Lstep^[k] f) := fun k ↦ by
    induction k with
    | zero => exact hf
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.kimuraBackward η β
  have hiter_coeff : ∀ k j : ℕ, kimuraBackwardCoeff η β (Lstep^[k] f) j =
      (-kimuraEigenval η β j) ^ k * kimuraBackwardCoeff η β f j := fun k j ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', kimuraBackwardCoeff_kimuraBackwardOp η β (hiter_sc k) j,
        ih]; ring
  obtain ⟨Cα, hCα, hα⟩ := exists_iteratedDerivWithin_eigenAlpha_bound η β 0
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
    (hiter_sc m).1.continuous.continuousOn.norm
  set M := ‖(Lstep^[m] f) xmax‖ + 1; have hM : 0 < M := by positivity
  refine ⟨M * Cα, mul_pos hM hCα, fun j ↦ ?_⟩; have hlam := kimuraEigenval_pos η β j
  rw [le_div_iff₀ (pow_pos hlam m), show |kimuraBackwardCoeff η β f j| *
        (kimuraEigenval η β j) ^ m = |kimuraBackwardCoeff η β (Lstep^[m] f) j| by
      rw [hiter_coeff m j, abs_mul, abs_pow, abs_neg, abs_of_pos hlam, mul_comm],
    kimuraBackwardCoeff_def]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := fun x ↦ (Lstep^[m] f) x * eigenAlpha η β j x)
    (C := M * (Cα * (1 + kimuraEigenval η β j) ^ 2)) (hs := by simp [Real.volume_Ioo])
    (hC := fun x hx ↦ by
      have hfx : |(Lstep^[m] f) x| ≤ M := by
        have hle : ‖(Lstep^[m] f) x‖ ≤ ‖(Lstep^[m] f) xmax‖ := hxmax (Ioo_subset_Icc_self hx)
        rw [Real.norm_eq_abs] at hle; linarith
      have hαx := hα j x (Ioo_subset_Icc_self hx); simp only [iteratedDerivWithin_zero] at hαx
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hfx hαx (abs_nonneg _) hM.le)
  rw [Real.norm_eq_abs, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, mul_one] at h1; linarith

/-- Summability of $|c_j(f)| (1 + \lambda_j)^k$ for every $f \in C_c^\infty(0, 1)$
and $k \in \mathbb{N}$. -/
theorem summable_abs_kimuraBackwardCoeff_mul_pow (η β : ℝ) {f : ℝ → ℝ}
    (hf : IsSmoothCompactIoo f) (k : ℕ) :
    Summable (fun j ↦ |kimuraBackwardCoeff η β f j| * (1 + kimuraEigenval η β j) ^ k) := by
  obtain ⟨C, hC, hfb⟩ := exists_abs_kimuraBackwardCoeff_le_pow η β hf (k + 4)
  have hlam0 := kimuraEigenval_pos η β 0; set R := 1 + (kimuraEigenval η β 0)⁻¹
  refine Summable.of_nonneg_of_le (fun j ↦
      mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [kimuraEigenval_pos η β j]) _))
    (fun j ↦ ?_) ((summable_inv_kimuraEigenval_sq η β).mul_left (C * R ^ (k + 2)))
  have hlam := kimuraEigenval_pos η β j
  have hrat : 1 + kimuraEigenval η β j ≤ R * kimuraEigenval η β j := by
    have h1 : (1 : ℝ) ≤ (kimuraEigenval η β 0)⁻¹ * kimuraEigenval η β j := by
      rw [← div_eq_inv_mul, one_le_div hlam0]; exact monotone_kimuraEigenval η β (Nat.zero_le j)
    dsimp only [R]; linarith
  have hpow : (1 + kimuraEigenval η β j) ^ (k + 2) ≤
      R ^ (k + 2) * (kimuraEigenval η β j) ^ (k + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hrat _
  have hdiv : (kimuraEigenval η β j) ^ (k + 2) / (kimuraEigenval η β j) ^ (k + 4) =
      (kimuraEigenval η β j)⁻¹ ^ 2 := by
    rw [show (kimuraEigenval η β j) ^ (k + 4) = (kimuraEigenval η β j) ^ (k + 2) *
        (kimuraEigenval η β j) ^ 2 by rw [← pow_add],
      div_mul_eq_div_div, div_self (pow_ne_zero _ hlam.ne'), one_div, inv_pow]
  calc |kimuraBackwardCoeff η β f j| * (1 + kimuraEigenval η β j) ^ k
      ≤ (C * (1 + kimuraEigenval η β j) ^ 2 / (kimuraEigenval η β j) ^ (k + 4)) *
          (1 + kimuraEigenval η β j) ^ k := mul_le_mul_of_nonneg_right (hfb j) (by positivity)
    _ = C * (1 + kimuraEigenval η β j) ^ (k + 2) / (kimuraEigenval η β j) ^ (k + 4) := by
        rw [show (k + 2 : ℕ) = 2 + k by omega, pow_add]; ring
    _ ≤ C * (R ^ (k + 2) * (kimuraEigenval η β j) ^ (k + 2)) /
          (kimuraEigenval η β j) ^ (k + 4) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity)
    _ = C * R ^ (k + 2) * (kimuraEigenval η β j)⁻¹ ^ 2 := by rw [← hdiv]; ring

/-- Joint $C^\infty([0, \infty) \times [0, 1])$ smoothness of `kimuraBackwardSemigroup η β f`
for $f \in C_c^\infty(0, 1)$. -/
theorem contDiffOn_kimuraBackwardSemigroup_of_compact (η β : ℝ) {f : ℝ → ℝ}
    (hf : IsSmoothCompactIoo f) :
    ContDiffOn ℝ ∞ (Function.uncurry (kimuraBackwardSemigroup η β f))
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  refine contDiffOn_spectral_series (convex_Ici 0) (uniqueDiffOn_Ici 0) (kimuraEigenval_pos η β)
    (contDiffOn_eigenEta η β)
    (fun k ↦ (exists_iteratedDerivWithin_eigenEta_bound η β k).choose_spec.1)
    (fun k j x hx ↦ (exists_iteratedDerivWithin_eigenEta_bound η β k).choose_spec.2 j x hx)
    (fun k ↦ summable_abs_kimuraBackwardCoeff_mul_pow η β hf (k + 2)) fun k j t ht ↦ ?_
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _)
    (pow_nonneg (by linarith [kimuraEigenval_pos η β j]) _))
    (Real.exp_le_one_iff.2 (by nlinarith [ht.out, kimuraEigenval_pos η β j]))

/-- Initial-time identity `kimuraBackwardSemigroup η β f 0 x = f x` on $[0, 1]$
for $f \in C_c^\infty(0, 1)$. -/
theorem kimuraBackwardSemigroup_zero_of_compact (η β : ℝ) {f : ℝ → ℝ}
    (hf : IsSmoothCompactIoo f) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraBackwardSemigroup η β f 0 x = f x := by
  have hf_mem : MemLp f 2 (kimuraWeightMeasure η β) := by
    have hcomp : IsCompact (tsupport f) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (hf.2.trans Ioo_subset_Icc_self)
    obtain ⟨_, w₂, _, hw₂, hw⟩ := exists_kimuraWeight_bounds η β
    obtain ⟨r, hr, hsub⟩ : ∃ r > 0, tsupport f ⊆ Icc r (1 - r) := by
      by_cases he : (tsupport f).Nonempty
      · obtain ⟨xmin, hxmin, hmin⟩ := hcomp.exists_isMinOn he continuousOn_id
        obtain ⟨xmax, hxmax, hmax⟩ := hcomp.exists_isMaxOn he continuousOn_id
        exact ⟨min xmin (1 - xmax), lt_min (hf.2 hxmin).1 (sub_pos.2 (hf.2 hxmax).2),
          fun y hy ↦ ⟨(min_le_left _ _).trans (hmin hy), by
            have h1 := min_le_right xmin (1 - xmax); have h2 : y ≤ xmax := hmax hy; linarith⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at he; exact ⟨1 / 4, by norm_num, by simp [he]⟩
    obtain ⟨ym, _, hym⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
      hf.1.continuous.continuousOn.norm
    have hr2 : 0 < r * r := mul_pos hr hr; set K := (‖f ym‖ + 1) / (r * r)
    have hK_le : ∀ y ∈ Ioo (0 : ℝ) 1, |f y| ≤ K * (y * (1 - y)) := fun y hy ↦ by
      by_cases hys : y ∈ tsupport f
      · have hyr := hsub hys; have hpy : r * r ≤ y * (1 - y) := by nlinarith [hyr.1, hyr.2]
        have hfy : |f y| ≤ ‖f ym‖ + 1 := by
          have hle : ‖f y‖ ≤ ‖f ym‖ := hym (Ioo_subset_Icc_self hy); rw [Real.norm_eq_abs] at hle
          linarith
        exact hfy.trans ((by dsimp [K]; field_simp [hr2.ne'] : ‖f ym‖ + 1 = K * (r * r)).symm ▸
          (mul_le_mul_of_nonneg_left hpy (by positivity)))
      · rw [image_eq_zero_of_notMem_tsupport hys, abs_zero]
        exact mul_nonneg (by positivity) (mul_nonneg hy.1.le (sub_nonneg.2 hy.2.le))
    refine (memLp_two_kimuraWeightMeasure_iff η β hf.1.continuous.aestronglyMeasurable).2 ?_
    refine Integrable.mono' (g := fun _ : ℝ ↦ w₂ * K ^ 2)
      (integrableOn_const (C := w₂ * K ^ 2) (by simp))
      (((continuousOn_kimuraWeight η β).aestronglyMeasurable measurableSet_Ioo).mul
        (hf.1.continuous.aestronglyMeasurable.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hpy : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
    have hwy : 0 ≤ kimuraWeight η β y := (kimuraWeight_pos η β hy).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwy (sq_nonneg _))]
    calc kimuraWeight η β y * f y ^ 2
        ≤ (w₂ / (y * (1 - y))) * (K * (y * (1 - y))) ^ 2 := by
          refine mul_le_mul (hw y hy).2 ?_ (sq_nonneg _) (by positivity)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_le y hy) 2
      _ = w₂ * K ^ 2 * (y * (1 - y)) := by field_simp [hpy.ne']
      _ ≤ w₂ * K ^ 2 := mul_le_of_le_one_right (by positivity) (by nlinarith [hy.1, hy.2])
  let fL2 : KimuraL2 η β := hf_mem.toLp f
  have hrepr : ∀ j : ℕ, (eigenEtaLpBasis η β).repr fL2 j =
      kimuraBackwardCoeff η β f j := fun j ↦ by
    rw [HilbertBasis.repr_apply_apply, inner_kimuraL2_eq η β, kimuraBackwardCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [eigenEtaLpBasis_coeFn_ae η β j,
      (ae_kimuraWeightMeasure_iff η β).1 hf_mem.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with y hyb hyf hy
    rw [hyb, hyf, eigenAlpha_eq_raw η β j hy, eigenAlphaRaw_def]
    ring
  have hu_cont : ContinuousOn (fun y ↦ kimuraBackwardSemigroup η β f 0 y) (Icc (0 : ℝ) 1) :=
    (contDiffOn_kimuraBackwardSemigroup_of_compact η β hf).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hy ↦ ⟨le_rfl, hy⟩)
  have hsum_term : ∀ j,
      (eigenEtaLpBasis η β).repr fL2 j • (eigenEtaLpBasis η β j : ℝ → ℝ) =ᵐ[kimuraWeightMeasure η β]
        (fun y ↦ kimuraBackwardCoeff η β f j * eigenEta η β j y) := fun j ↦ by
    filter_upwards [(ae_kimuraWeightMeasure_iff η β).2 (eigenEtaLpBasis_coeFn_ae η β j)] with y hy
    rw [Pi.smul_apply, hy, hrepr j, smul_eq_mul]
  have hae_eq : ∀ y ∈ Ioo (0 : ℝ) 1, kimuraBackwardSemigroup η β f 0 y = f y := by
    by_contra hne; push Not at hne; obtain ⟨y₀, hy₀, hy₀_ne⟩ := hne
    have hpos : 0 < |kimuraBackwardSemigroup η β f 0 y₀ - f y₀| :=
      abs_pos.2 (sub_ne_zero.2 hy₀_ne)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.1
      ((hu_cont.sub hf.1.continuous.continuousOn).abs y₀ (Ioo_subset_Icc_self hy₀))
      (|kimuraBackwardSemigroup η β f 0 y₀ - f y₀| / 2) (half_pos hpos)
    let r : ℝ := min (δ / 2) (min (y₀ / 2) ((1 - y₀) / 2))
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos)
      (lt_min (half_pos hy₀.1) (half_pos (sub_pos.2 hy₀.2)))
    let a : ℝ := y₀ - r; let b : ℝ := y₀ + r
    have ha0 : 0 < a := by
      have h1 : r ≤ y₀ / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith [hy₀.1]
    have hb1 : b < 1 := by
      have h1 : r ≤ (1 - y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith [hy₀.2]
    have hab : a < b := by linarith
    have hIcc_sub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ hy ↦ ⟨ha0.trans_le hy.1, hy.2.trans_lt hb1⟩
    set ε := |kimuraBackwardSemigroup η β f 0 y₀ - f y₀| / 2; have hε_pos : 0 < ε := half_pos hpos
    have hlow : ∀ y ∈ Icc a b, ε ≤ |kimuraBackwardSemigroup η β f 0 y - f y| := fun y hy ↦ by
      have hdist : dist y y₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hr_δ : r ≤ δ / 2 := min_le_left _ _; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hball := hδ_ball (Ioo_subset_Icc_self (hIcc_sub hy)) hdist
      simp only [Real.dist_eq, Pi.sub_apply] at hball
      have h1 : |kimuraBackwardSemigroup η β f 0 y₀ - f y₀| -
          |kimuraBackwardSemigroup η β f 0 y - f y| < ε :=
        (le_abs_self _).trans_lt (by rwa [abs_sub_comm] at hball)
      dsimp only [ε] at h1 ⊢; linarith
    let S : ℕ → ℝ → ℝ := fun N y ↦ ∑ j ∈ Finset.range N,
      kimuraBackwardCoeff η β f j * eigenEta η β j y
    obtain ⟨Cη, _, hη_b⟩ := exists_iteratedDerivWithin_eigenEta_bound η β 0
    let w : ℕ → ℝ := fun j ↦ Cη * (|kimuraBackwardCoeff η β f j| * (1 + kimuraEigenval η β j) ^ 2)
    have hw_sum : Summable w := (summable_abs_kimuraBackwardCoeff_mul_pow η β hf 2).mul_left Cη
    have hw_b : ∀ j, ∀ y ∈ Icc (0 : ℝ) 1,
        |kimuraBackwardCoeff η β f j * eigenEta η β j y| ≤ w j := fun j y hy ↦ by
      have h2 := hη_b j y hy; simp only [iteratedDerivWithin_zero, zero_add] at h2
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by ring)
    have htail : Tendsto (fun N : ℕ ↦ ∑' j : {k : ℕ // k ∉ Finset.range N}, w j) atTop (𝓝 0) := by
      simp_rw [fun N ↦ eq_sub_of_add_eq' (hw_sum.sum_add_tsum_subtype_compl (Finset.range N))]
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' j, w j)).sub hw_sum.hasSum.tendsto_sum_nat
    obtain ⟨w₁, _, hw₁, _, hw_bnds⟩ := exists_kimuraWeight_bounds η β
    have hw_min : ∀ y ∈ Icc a b, w₁ ≤ kimuraWeight η β y := fun y hy ↦ by
      have hyI := hIcc_sub hy
      have hinv : (1 : ℝ) ≤ (y * (1 - y))⁻¹ :=
        (one_le_inv₀ (mul_pos hyI.1 (sub_pos.2 hyI.2))).2 (by nlinarith [hyI.1, hyI.2])
      exact (mul_one w₁).symm.trans_le ((mul_le_mul_of_nonneg_left hinv hw₁.le).trans
        (hw_bnds y hyI).1)
    have hL2_norm : Tendsto (fun N : ℕ ↦
        ‖(∑ j ∈ Finset.range N, (eigenEtaLpBasis η β).repr fL2 j • eigenEtaLpBasis η β j) - fL2‖)
        atTop (𝓝 0) := by
      simpa using (((eigenEtaLpBasis η β).hasSum_repr fL2).tendsto_sum_nat.sub_const fL2).norm
    obtain ⟨N, hN1, hN2⟩ := ((htail.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).and
      (hL2_norm.eventually (Iio_mem_nhds
        (by positivity : 0 < Real.sqrt (w₁ * (b - a)) * (ε / 4))))).exists
    have hSN_diff : ∀ y ∈ Icc a b, ε / 2 ≤ |S N y - f y| := fun y hy ↦ by
      have hyI := Ioo_subset_Icc_self (hIcc_sub hy)
      have hsum_y := Summable.of_norm_bounded hw_sum fun j ↦ by
        rw [Real.norm_eq_abs]; exact hw_b j y hyI
      have hdiff_eq : kimuraBackwardSemigroup η β f 0 y - S N y =
          ∑' j : {k : ℕ // k ∉ Finset.range N},
            kimuraBackwardCoeff η β f j * eigenEta η β j y := by
        rw [show kimuraBackwardSemigroup η β f 0 y = ∑' j,
            kimuraBackwardCoeff η β f j * eigenEta η β j y by simp [kimuraBackwardSemigroup_def] ]
        exact sub_eq_of_eq_add' (hsum_y.sum_add_tsum_subtype_compl (Finset.range N)).symm
      have hsn : Summable (fun j : {k : ℕ // k ∉ Finset.range N} ↦
            ‖kimuraBackwardCoeff η β f j * eigenEta η β j y‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun j ↦ by rw [Real.norm_eq_abs]; exact hw_b j y hyI) (hw_sum.subtype _)
      have htail_lt : |kimuraBackwardSemigroup η β f 0 y - S N y| < ε / 4 := by
        rw [hdiff_eq]
        exact ((norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum
          (fun j ↦ by rw [Real.norm_eq_abs]; exact hw_b j y hyI) hsn
          (hw_sum.subtype _))).trans_lt hN1
      have htri := abs_add_le (kimuraBackwardSemigroup η β f 0 y - S N y) (S N y - f y)
      rw [sub_add_sub_cancel] at htri; linarith [hlow y hy, hε_pos]
    let vN : KimuraL2 η β :=
      (∑ j ∈ Finset.range N, (eigenEtaLpBasis η β).repr fL2 j • eigenEtaLpBasis η β j) - fL2
    have hvN_ae : (vN : ℝ → ℝ) =ᵐ[kimuraWeightMeasure η β] (fun y ↦ S N y - f y) := by
      have hsum_ae : ((∑ j ∈ Finset.range N,
            (eigenEtaLpBasis η β).repr fL2 j • eigenEtaLpBasis η β j : KimuraL2 η β) : ℝ → ℝ)
          =ᵐ[kimuraWeightMeasure η β] S N := by
        clear hN1 hN2 hSN_diff vN
        induction N with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, S]; exact Lp.coeFn_zero _ _ _
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hadd := Lp.coeFn_add
            (∑ j ∈ Finset.range k, (eigenEtaLpBasis η β).repr fL2 j • eigenEtaLpBasis η β j)
            ((eigenEtaLpBasis η β).repr fL2 k • eigenEtaLpBasis η β k)
          have hsm := Lp.coeFn_smul ((eigenEtaLpBasis η β).repr fL2 k) (eigenEtaLpBasis η β k)
          filter_upwards [hadd, ih, hsm, hsum_term k] with y hadd hik hsm ht
          simp only [Pi.add_apply, S, Finset.sum_range_succ] at hadd ⊢; rw [hadd, hik, hsm, ht]
      have hsub := Lp.coeFn_sub
        (∑ j ∈ Finset.range N, (eigenEtaLpBasis η β).repr fL2 j • eigenEtaLpBasis η β j) fL2
      filter_upwards [hsub, hsum_ae, hf_mem.coeFn_toLp] with y hsub hs hf'
      rw [hsub, Pi.sub_apply, hs, hf']
    have hvN_sq : ‖vN‖ ^ 2 = ∫ y, (S N y - f y) ^ 2 ∂(kimuraWeightMeasure η β) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hvN_ae.mono fun y (hy : vN y = S N y - f y) ↦ by
        change inner ℝ (vN y) (vN y) = (S N y - f y) ^ 2
        rw [hy, RCLike.inner_apply, conj_trivial, sq])
    have hint_vN : Integrable (fun y ↦ (S N y - f y) ^ 2) (kimuraWeightMeasure η β) :=
      (memLp_two_iff_integrable_sq ((Lp.memLp vN).ae_eq hvN_ae).aestronglyMeasurable).1
        ((Lp.memLp vN).ae_eq hvN_ae)
    have hlow_sq : w₁ * (b - a) * (ε / 2) ^ 2 ≤ ‖vN‖ ^ 2 := by
      rw [hvN_sq]
      calc w₁ * (b - a) * (ε / 2) ^ 2
          = ∫ _ in Icc a b, w₁ * (ε / 2) ^ 2 := by
            rw [setIntegral_const, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), smul_eq_mul]; ring
        _ ≤ ∫ y in Icc a b, kimuraWeight η β y * (S N y - f y) ^ 2 := by
            have h1 : Integrable (fun y ↦ kimuraWeight η β y * (S N y - f y) ^ 2)
                (volume.restrict (Icc a b)) := by
              have h1' := hint_vN.integrableOn (s := Icc a b)
              rw [IntegrableOn, kimuraWeightMeasure_def, restrict_withDensity measurableSet_Icc,
                Measure.restrict_restrict_of_subset hIcc_sub,
                integrable_withDensity_iff_integrable_smul₀'
                  ((aemeasurable_ofReal_kimuraWeight η β).mono_measure
                    (Measure.restrict_mono hIcc_sub le_rfl))
                  (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1'
              exact h1'.congr ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
                change (ENNReal.ofReal (kimuraWeight η β y)).toReal • (S N y - f y) ^ 2 = _
                rw [smul_eq_mul, ENNReal.toReal_ofReal (hw₁.le.trans (hw_min y hy))])
            exact setIntegral_mono_on (integrableOn_const (C := w₁ * (ε / 2) ^ 2) (by simp))
              h1 measurableSet_Icc fun y hy ↦ mul_le_mul (hw_min y hy)
                (by rw [← sq_abs (S N y - f y)]
                    exact pow_le_pow_left₀ (by positivity) (hSN_diff y hy) 2)
                (by positivity) (hw₁.le.trans (hw_min y hy))
        _ = ∫ y in Icc a b, (S N y - f y) ^ 2 ∂(kimuraWeightMeasure η β) := by
            rw [kimuraWeightMeasure_def, restrict_withDensity measurableSet_Icc,
              Measure.restrict_restrict_of_subset hIcc_sub,
              integral_withDensity_eq_integral_toReal_smul₀
                ((aemeasurable_ofReal_kimuraWeight η β).mono_measure
                  (Measure.restrict_mono hIcc_sub le_rfl))
                (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
            exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
              rw [smul_eq_mul, ENNReal.toReal_ofReal (hw₁.le.trans (hw_min y hy))]
        _ ≤ ∫ y, (S N y - f y) ^ 2 ∂(kimuraWeightMeasure η β) :=
            setIntegral_le_integral hint_vN (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hsq := pow_lt_pow_left₀ hN2 (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hw₁.le (sub_nonneg.2 hab.le))] at hsq
    nlinarith [mul_pos hw₁ (sub_pos.2 hab), sq_pos_of_pos hε_pos]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [hf.eq_zero_of_notMem (by simp)]; simp [kimuraBackwardSemigroup_def]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [hf.eq_zero_of_notMem (by simp)]; simp [kimuraBackwardSemigroup_def]
    · exact hae_eq x ⟨hx0, hx1⟩

/-- Backward Kolmogorov PDE $\partial_t (P_t f) = \mathcal{K}^* (P_t f)$ on
$[0, \infty) \times [0, 1]$ for $f \in C_c^\infty(0, 1)$. -/
theorem derivWithin_kimuraBackwardSemigroup_of_compact (η β : ℝ) {f : ℝ → ℝ}
    (hf : IsSmoothCompactIoo f) {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s ↦ kimuraBackwardSemigroup η β f s x) (Ici 0) t =
      kimuraBackwardOpWithin η β (kimuraBackwardSemigroup η β f t) x := by
  obtain ⟨Cη0, _, hη0⟩ := exists_iteratedDerivWithin_eigenEta_bound η β 0
  have hdt : HasDerivWithinAt (fun s ↦ kimuraBackwardSemigroup η β f s x)
      (∑' j, (-kimuraEigenval η β j) * kimuraBackwardCoeff η β f j *
        Real.exp (-kimuraEigenval η β j * t) * eigenEta η β j x) (Ici 0) t := by
    refine hasDerivWithinAt_tsum_of_convex (convex_Ici (0 : ℝ))
      ((summable_abs_kimuraBackwardCoeff_mul_pow η β hf 3).mul_left Cη0) (fun j s _ ↦ by
        have h1 : HasDerivAt (fun r ↦ Real.exp (-kimuraEigenval η β j * r))
            (Real.exp (-kimuraEigenval η β j * s) * (-kimuraEigenval η β j)) s :=
          ((Real.hasDerivAt_exp (-kimuraEigenval η β j * s)).comp s
            ((hasDerivAt_id s).const_mul (-kimuraEigenval η β j))).congr_deriv (by ring)
        exact (show HasDerivAt (fun r ↦ kimuraBackwardCoeff η β f j *
              Real.exp (-kimuraEigenval η β j * r) * eigenEta η β j x)
            ((-kimuraEigenval η β j) * kimuraBackwardCoeff η β f j *
              Real.exp (-kimuraEigenval η β j * s) * eigenEta η β j x) s from by
          convert (h1.const_mul (kimuraBackwardCoeff η β f j)).mul_const
            (eigenEta η β j x) using 1; ring).hasDerivWithinAt)
      (fun j s hs ↦ by
        have hlam := kimuraEigenval_pos η β j
        have hexp : Real.exp (-kimuraEigenval η β j * s) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hs.out])
        have h2 := hη0 j x hx; simp only [iteratedDerivWithin_zero, zero_add] at h2
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
        have hle1 : kimuraEigenval η β j ≤ 1 + kimuraEigenval η β j := by linarith
        calc kimuraEigenval η β j * |kimuraBackwardCoeff η β f j| *
              Real.exp (-kimuraEigenval η β j * s) * |eigenEta η β j x|
            ≤ (1 + kimuraEigenval η β j) * |kimuraBackwardCoeff η β f j| * 1 *
                (Cη0 * (1 + kimuraEigenval η β j) ^ 2) := by gcongr
          _ = Cη0 * (|kimuraBackwardCoeff η β f j| * (1 + kimuraEigenval η β j) ^ 3) := by ring)
      (fun s hs ↦ Summable.of_norm_bounded
        ((summable_abs_kimuraBackwardCoeff_mul_pow η β hf 2).mul_left Cη0) fun j ↦ by
        have hexp : Real.exp (-kimuraEigenval η β j * s) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hs.out, kimuraEigenval_pos η β j])
        have h2 := hη0 j x hx; simp only [iteratedDerivWithin_zero, zero_add] at h2
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hexp) h2 (abs_nonneg _)
          (abs_nonneg _)).trans_eq (by ring)) ht
  have hsum_a : Summable (fun j ↦
      |kimuraBackwardCoeff η β f j * Real.exp (-kimuraEigenval η β j * t)| *
        (1 + kimuraEigenval η β j) ^ 4) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-kimuraEigenval η β j * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [kimuraEigenval_pos η β j])
      exact (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) hexp) (by positivity)).trans_eq (by ring))
      (summable_abs_kimuraBackwardCoeff_mul_pow η β hf 4)
  rw [hdt.derivWithin (uniqueDiffOn_Ici 0 t ht),
    show kimuraBackwardSemigroup η β f t = fun y ↦ ∑' j, (kimuraBackwardCoeff η β f j *
      Real.exp (-kimuraEigenval η β j * t)) * eigenEta η β j y by
      ext y; rw [kimuraBackwardSemigroup_def],
    kimuraBackwardOpWithin_tsum_eigenEta η β hsum_a hx]
  congr 1; ext j; ring

/-! ### Parabolic minimum principle and backward comparison bounds -/

private lemma parabolic_minimum_principle (η β : ℝ) {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ ∞ (Function.uncurry w) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1))
    (hw_pde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (0 : ℝ) 1,
      derivWithin (fun s ↦ w s x) (Icc (0 : ℝ) T) t = kimuraBackwardOpWithin η β (w t) x)
    (hw_init : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w 0 x)
    (hw_left : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t 0)
    (hw_right : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ w t 1) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w t x := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · intro t ht x hx; rw [le_antisymm ht.2 ht.1]; exact hw_init x hx
  intro t ht x hx
  suffices hε : ∀ ε > 0, 0 ≤ w t x + ε * t by
    by_contra hlt; push Not at hlt
    by_cases ht0 : t = 0
    · rw [ht0] at hlt; linarith [hw_init x hx]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hmid := hε (-w t x / (2 * t)) (div_pos (neg_pos.2 hlt) (by positivity))
      rw [show -w t x / (2 * t) * t = -w t x / 2 by field_simp [htpos.ne'] ] at hmid; linarith
  intro ε hε; let v : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 + ε * p.1
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, hx₀⟩, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨((0 : ℝ), (0 : ℝ)), left_mem_Icc.2 hT, left_mem_Icc.2 zero_le_one⟩
    (hw_cd.continuousOn.add (continuousOn_const.mul continuousOn_fst))
  have hmin' : ∀ s ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) 1,
      w t₀ x₀ + ε * t₀ ≤ w s y + ε * s := fun s hs y hy ↦ by
    have hm : v (t₀, x₀) ≤ v (s, y) := hmin ⟨hs, hy⟩; exact hm
  suffices h0 : 0 ≤ v (t₀, x₀) by exact h0.trans (hmin' t ht x hx)
  by_cases ht0 : t₀ = 0
  · simp only [v, ht0, mul_zero, add_zero]; exact hw_init x₀ hx₀
  by_cases hx0 : x₀ = 0
  · simp only [v, hx0]; linarith [hw_left t₀ ht₀, mul_nonneg hε.le ht₀.1]
  by_cases hx1 : x₀ = 1
  · simp only [v, hx1]; linarith [hw_right t₀ ht₀, mul_nonneg hε.le ht₀.1]
  exfalso; have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht0)
  have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx0), lt_of_le_of_ne hx₀.2 hx1⟩
  have hwt_cd : ContDiffOn ℝ ∞ (fun s ↦ w s x₀) (Icc (0 : ℝ) T) :=
    hw_cd.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs ↦ ⟨hs, hx₀⟩)
  have hvt_d : HasDerivWithinAt (fun s ↦ w s x₀ + ε * s)
      (derivWithin (fun s ↦ w s x₀) (Icc (0 : ℝ) T) t₀ + ε) (Icc (0 : ℝ) T) t₀ :=
    ((hwt_cd.differentiableOn (by norm_num) t₀ ht₀).hasDerivWithinAt).fun_add
      (((hasDerivWithinAt_id t₀ (Icc (0 : ℝ) T)).const_mul ε).congr_deriv (mul_one ε))
  have hdt_nonpos : derivWithin (fun s ↦ w s x₀) (Icc (0 : ℝ) T) t₀ + ε ≤ 0 := by
    have hmono : 𝓝[<] t₀ ≤ 𝓝[Icc (0 : ℝ) T \ {t₀}] t₀ := by
      rw [nhdsWithin_le_iff, mem_nhdsWithin]
      exact ⟨Ioi 0, isOpen_Ioi, ht₀_pos, fun _ ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2.le.trans ht₀.2⟩, h2.ne⟩⟩
    refine le_of_tendsto (by simpa [slope, smul_eq_mul] using
      (hasDerivWithinAt_iff_tendsto_slope.1 hvt_d).mono_left hmono) ?_
    rw [eventually_nhdsWithin_iff]; filter_upwards [Ioi_mem_nhds ht₀_pos] with s hs0 hslt
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (sub_nonpos.2 hslt.le))
      (sub_nonneg.2 (hmin' s ⟨hs0.le, hslt.le.trans ht₀.2⟩ x₀ hx₀))
  have hwx_cd : ContDiffOn ℝ ∞ (w t₀) (Icc (0 : ℝ) 1) :=
    hw_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy ↦ ⟨ht₀, hy⟩)
  have hwx_at : ContDiffAt ℝ ∞ (w t₀) x₀ := hwx_cd.contDiffAt (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)
  have hdx1 : deriv (w t₀) x₀ = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.mono (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)
      fun y hy ↦ by have hm := hmin' t₀ ht₀ y hy; linarith)
  have hdx2 : 0 ≤ deriv (deriv (w t₀)) x₀ := by
    by_contra hlt; push Not at hlt
    have hcont2 : ContinuousAt (deriv (deriv (w t₀))) x₀ :=
      ((by simpa using hwx_at.derivWithin (m := 2) (by simp) :
        ContDiffAt ℝ 2 (deriv (w t₀)) x₀).derivWithin (m := 1) (by norm_num)).continuousAt
    obtain ⟨r, hr_pos, hr_neg⟩ := Metric.continuousAt_iff.1 hcont2
      (-deriv (deriv (w t₀)) x₀ / 2) (by linarith)
    let δ : ℝ := min (r / 2) (min (x₀ / 2) ((1 - x₀) / 2))
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos)
      (lt_min (half_pos hx₀_Ioo.1) (half_pos (sub_pos.2 hx₀_Ioo.2)))
    have hIcc_in : Icc x₀ (x₀ + δ) ⊆ Ioo (0 : ℝ) 1 := fun _ hy ↦
      ⟨hx₀_Ioo.1.trans_le hy.1, by
        have h1 : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith [hy.2, hx₀_Ioo.2]⟩
    have hg1_strict : StrictAntiOn (deriv (w t₀)) (Icc x₀ (x₀ + δ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · have hy_at := hwx_cd.contDiffAt (Icc_mem_nhds (hIcc_in hy).1 (hIcc_in hy).2)
        exact (by simpa using hy_at.derivWithin (m := 1) (by simp) :
          ContDiffAt ℝ 1 (deriv (w t₀)) y).continuousAt.continuousWithinAt
      · have hyI := interior_subset hy
        have hdist : dist y x₀ < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyI.1)]
          have h1 : δ ≤ r / 2 := min_le_left _ _; linarith [hyI.2]
        have hball := hr_neg hdist; rw [Real.dist_eq] at hball
        linarith [(le_abs_self _).trans hball.le]
    have hg0_strict : StrictAntiOn (w t₀) (Icc x₀ (x₀ + δ)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hwx_cd.continuousOn.mono (hIcc_in.trans Ioo_subset_Icc_self)) fun y hy ↦ by
        rw [interior_Icc] at hy
        exact (hg1_strict (left_mem_Icc.2 (by linarith)) (Ioo_subset_Icc_self hy) hy.1).trans_eq
          hdx1
    have hlt_val := hg0_strict (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by linarith)
    have hm := hmin' t₀ ht₀ (x₀ + δ) (Ioo_subset_Icc_self (hIcc_in (right_mem_Icc.2 (by linarith))))
    linarith
  have hpde := hw_pde t₀ ⟨ht₀_pos, ht₀.2⟩ x₀ hx₀_Ioo
  rw [kimuraBackwardOpWithin_eq_on_Ioo η β _ hx₀_Ioo, kimuraBackwardOp_apply,
    hdx1, mul_zero, add_zero] at hpde
  linarith [mul_nonneg (kimuraDiffCoeff_pos hx₀_Ioo).le hdx2]

private lemma derivWithin_kimuraBackwardSemigroup_Icc (η β : ℝ)
    {f : ℝ → ℝ} (hf : IsSmoothCompactIoo f) {T s y : ℝ} (hT : 0 < T)
    (hs : s ∈ Ioc (0 : ℝ) T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    derivWithin (fun r ↦ kimuraBackwardSemigroup η β f r y) (Icc (0 : ℝ) T) s =
      kimuraBackwardOpWithin η β (kimuraBackwardSemigroup η β f s) y := by
  have hcd_s : ContDiffOn ℝ ∞ (fun r ↦ kimuraBackwardSemigroup η β f r y) (Ici 0) :=
    (contDiffOn_kimuraBackwardSemigroup_of_compact η β hf).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hr ↦ ⟨hr, Ioo_subset_Icc_self hy⟩)
  have h1 : HasDerivWithinAt (fun r ↦ kimuraBackwardSemigroup η β f r y)
      (derivWithin (fun r ↦ kimuraBackwardSemigroup η β f r y) (Ici 0) s) (Icc (0 : ℝ) T) s :=
    ((hcd_s.differentiableOn (by norm_num) s hs.1.le).hasDerivWithinAt).mono (fun _ hr ↦ hr.1)
  rw [h1.derivWithin (uniqueDiffOn_Icc hT s ⟨hs.1.le, hs.2⟩)]
  exact derivWithin_kimuraBackwardSemigroup_of_compact η β hf hs.1.le (Ioo_subset_Icc_self hy)

/-- Nonnegativity of `kimuraBackwardSemigroup η β f` for nonnegative $f \in C_c^\infty(0, 1)$. -/
theorem kimuraBackwardSemigroup_nonneg_of_compact (η β : ℝ)
    {f : ℝ → ℝ} (hf : IsSmoothCompactIoo f) (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ kimuraBackwardSemigroup η β f t x := by
  let T : ℝ := max t 1; have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact parabolic_minimum_principle η β hT.le
    ((contDiffOn_kimuraBackwardSemigroup_of_compact η β hf).mono
      (Set.prod_mono (fun _ hs ↦ hs.1) Subset.rfl))
    (fun s hs y hy ↦ derivWithin_kimuraBackwardSemigroup_Icc η β hf hT hs hy)
    (fun y hy ↦ by rw [kimuraBackwardSemigroup_zero_of_compact η β hf hy]; exact hf_nonneg y hy)
    (fun _ _ ↦ by simp [kimuraBackwardSemigroup_def])
    (fun _ _ ↦ by simp [kimuraBackwardSemigroup_def])
    t ⟨ht, le_max_left _ _⟩ x hx

/-- Harmonic comparison bound: if $f \le g$ with $\mathcal{K}^* g = 0$ and $g \ge 0$ on $[0, 1]$,
then $(P_t f)(x) \le g(x)$ on $[0, \infty) \times [0, 1]$. -/
theorem kimuraBackwardSemigroup_le_harmonic_of_compact (η β : ℝ)
    {g : ℝ → ℝ} (hg_cd : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1))
    (hg_harm : ∀ x ∈ Icc (0 : ℝ) 1, kimuraBackwardOpWithin η β g x = 0)
    (hg_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    {f : ℝ → ℝ} (hf : IsSmoothCompactIoo f) (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraBackwardSemigroup η β f t x ≤ g x := by
  let T : ℝ := max t 1; have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let w : ℝ → ℝ → ℝ := fun s y ↦ g y - kimuraBackwardSemigroup η β f s y
  suffices h0 : 0 ≤ w t x by dsimp only [w] at h0; linarith
  have hw_cd : ContDiffOn ℝ ∞ (Function.uncurry w) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) :=
    (hg_cd.comp (contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ)).contDiffOn
      (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ↦ hp.2)).sub
      ((contDiffOn_kimuraBackwardSemigroup_of_compact η β hf).mono
        (Set.prod_mono (fun (s : ℝ) (hs : s ∈ Icc 0 T) ↦ hs.1) Subset.rfl))
  refine parabolic_minimum_principle η β hT.le hw_cd (fun s hs y hy ↦ ?_)
    (fun y hy ↦ by
      dsimp only [w]; rw [kimuraBackwardSemigroup_zero_of_compact η β hf hy]; linarith [hfg y hy])
    (fun _ _ ↦ by
      simpa [w, kimuraBackwardSemigroup_def] using hg_nonneg 0 (left_mem_Icc.2 zero_le_one))
    (fun _ _ ↦ by
      simpa [w, kimuraBackwardSemigroup_def] using hg_nonneg 1 (right_mem_Icc.2 zero_le_one))
    t ⟨ht, le_max_left _ _⟩ x hx
  have hcd_x : ∀ r, 0 ≤ r → ContDiffOn ℝ ∞ (kimuraBackwardSemigroup η β f r) (Icc (0 : ℝ) 1) :=
    fun r hr ↦ (contDiffOn_kimuraBackwardSemigroup_of_compact η β hf).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hw ↦ ⟨hr, hw⟩)
  have hcd_s : ContDiffOn ℝ ∞ (fun r ↦ kimuraBackwardSemigroup η β f r y) (Ici 0) :=
    (contDiffOn_kimuraBackwardSemigroup_of_compact η β hf).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hr ↦ ⟨hr, Ioo_subset_Icc_self hy⟩)
  have hu_d : HasDerivWithinAt (fun r ↦ kimuraBackwardSemigroup η β f r y)
      (derivWithin (fun r ↦ kimuraBackwardSemigroup η β f r y) (Ici 0) s) (Icc (0 : ℝ) T) s :=
    ((hcd_s.differentiableOn (by norm_num) s hs.1.le).hasDerivWithinAt).mono (fun _ hr ↦ hr.1)
  have hw_d : HasDerivWithinAt (fun r ↦ w r y)
      (-derivWithin (fun r ↦ kimuraBackwardSemigroup η β f r y) (Ici 0) s)
      (Icc (0 : ℝ) T) s := by
    convert (hasDerivWithinAt_const s (Icc (0 : ℝ) T) (g y)).fun_sub hu_d using 1; simp
  rw [hw_d.derivWithin (uniqueDiffOn_Icc hT s ⟨hs.1.le, hs.2⟩),
    derivWithin_kimuraBackwardSemigroup_of_compact η β hf hs.1.le (Ioo_subset_Icc_self hy),
    kimuraBackwardOpWithin_eq_on_Ioo η β _ hy, kimuraBackwardOpWithin_eq_on_Ioo η β _ hy,
    kimuraBackwardOp_apply, kimuraBackwardOp_apply]
  have hgx := hg_cd.contDiffAt (Icc_mem_nhds hy.1 hy.2)
  have hux := (hcd_x s hs.1.le).contDiffAt (Icc_mem_nhds hy.1 hy.2)
  have hd1 : deriv (w s) y = deriv g y - deriv (kimuraBackwardSemigroup η β f s) y :=
    ((hgx.differentiableAt (by simp)).hasDerivAt.fun_sub
      (hux.differentiableAt (by simp)).hasDerivAt).deriv
  have hd2 : deriv (deriv (w s)) y =
      deriv (deriv g) y - deriv (deriv (kimuraBackwardSemigroup η β f s)) y := by
    have hev : deriv (w s) =ᶠ[𝓝 y]
        fun z ↦ deriv g z - deriv (kimuraBackwardSemigroup η β f s) z := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact (((hg_cd.contDiffAt (Icc_mem_nhds hz.1 hz.2)).differentiableAt
        (by simp)).hasDerivAt.fun_sub (((hcd_x s hs.1.le).contDiffAt
          (Icc_mem_nhds hz.1 hz.2)).differentiableAt (by simp)).hasDerivAt).deriv
    rw [hev.deriv_eq]
    have hdg : ContDiffAt ℝ 1 (deriv g) y := by simpa using hgx.derivWithin (m := 1) (by simp)
    have hdu : ContDiffAt ℝ 1 (deriv (kimuraBackwardSemigroup η β f s)) y := by
      simpa using hux.derivWithin (m := 1) (by simp)
    exact ((hdg.differentiableAt (by norm_num)).hasDerivAt.fun_sub
      (hdu.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hgh := hg_harm y (Ioo_subset_Icc_self hy)
  rw [kimuraBackwardOpWithin_eq_on_Ioo η β _ hy, kimuraBackwardOp_apply] at hgh
  rw [hd1, hd2]; linarith

/-! ### Forward–backward duality, nonnegativity, and smooth boundary-cutoff approximation -/

/-- Forward–backward spectral duality: for $t > 0$, finite $f_0$, and bounded measurable $f$,
$\int_{(0, 1)} f(x) r(t, x)\,dx = \int_{(0, 1)} (P_t f)(x)\,df_0(x)$. -/
theorem integral_mul_kimuraInteriorDensity_eq_backward (η β : ℝ)
    (f₀ : Measure ℝ) [IsFiniteMeasure f₀] {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)))
    {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ Mf) :
    ∫ x in Ioo (0 : ℝ) 1, f x * kimuraInteriorDensity η β f₀ t x =
      ∫ x in Ioo (0 : ℝ) 1, kimuraBackwardSemigroup η β f t x ∂f₀ := by
  obtain ⟨C₀, _, hcoeff⟩ := exists_abs_kimuraModeCoeff_le η β
  obtain ⟨Cα, _, hα⟩ := exists_iteratedDerivWithin_eigenAlpha_bound η β 0
  obtain ⟨Cη, _, hη⟩ := exists_iteratedDerivWithin_eigenEta_bound η β 0
  have hfb_le : ∀ j, |kimuraBackwardCoeff η β f j| ≤ Mf * Cα * (1 + kimuraEigenval η β j) ^ 2 :=
    fun j ↦ by
      rw [kimuraBackwardCoeff_def]
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
        (f := fun x ↦ f x * eigenAlpha η β j x)
        (C := Mf * (Cα * (1 + kimuraEigenval η β j) ^ 2)) (hs := by simp [Real.volume_Ioo])
        (hC := fun x hx ↦ by
          have h2 := hα j x (Ioo_subset_Icc_self hx); simp only [iteratedDerivWithin_zero] at h2
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hf_bdd x hx) h2 (abs_nonneg _) hMf)
      rw [Real.norm_eq_abs, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one, mul_one] at h1; linarith
  have hLHS : ∫ x in Ioo (0 : ℝ) 1, f x * kimuraInteriorDensity η β f₀ t x =
      ∑' j, kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
        kimuraBackwardCoeff η β f j := by
    simp_rw [fun x ↦ show f x * kimuraInteriorDensity η β f₀ t x = ∑' j,
        (kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t)) *
          (f x * eigenAlpha η β j x) by
      rw [kimuraInteriorDensity_def, ← tsum_mul_left]; congr 1; ext j; ring]
    rw [integral_tsum]
    · congr 1; ext j; rw [integral_const_mul, kimuraBackwardCoeff_def]
    · exact fun j ↦ (hf_meas.mul (((contDiffOn_eigenAlpha η β j).continuousOn.mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).const_mul _
    · have hsum_maj := (summable_pow_mul_exp_neg_kimuraEigenval η β 4 ht).mul_left
        (C₀ * (f₀ (Ioo (0 : ℝ) 1)).toReal * Mf * Cα)
      let B : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (C₀ * (f₀ (Ioo (0 : ℝ) 1)).toReal * Mf *
        Cα * ((1 + kimuraEigenval η β j) ^ 4 * Real.exp (-kimuraEigenval η β j * t)))
      refine ne_of_lt ((tsum_le_tsum (g := B) fun j : ℕ ↦ ?_).trans_lt ?_)
      · calc ∫⁻ x in Ioo (0 : ℝ) 1, ‖kimuraModeCoeff η β f₀ j *
              Real.exp (-kimuraEigenval η β j * t) * (f x * eigenAlpha η β j x)‖ₑ
            ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, B j := by
              refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
              rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
                abs_of_pos (Real.exp_pos _)]
              have h2 := hα j x (Ioo_subset_Icc_self hx); simp only [iteratedDerivWithin_zero] at h2
              exact ENNReal.ofReal_le_ofReal <| (mul_le_mul
                (mul_le_mul_of_nonneg_right (hcoeff f₀ j) (Real.exp_pos _).le)
                (mul_le_mul (hf_bdd x hx) h2 (abs_nonneg _) hMf) (by positivity)
                (by positivity)).trans_eq (by ring)
          _ = B j := by rw [setLIntegral_const, Real.volume_Ioo]; simp
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_maj]
        exact ENNReal.ofReal_lt_top
  have hRHS : ∫ x in Ioo (0 : ℝ) 1, kimuraBackwardSemigroup η β f t x ∂f₀ =
      ∑' j, kimuraBackwardCoeff η β f j * Real.exp (-kimuraEigenval η β j * t) *
        kimuraModeCoeff η β f₀ j := by
    simp_rw [kimuraBackwardSemigroup_def]; rw [integral_tsum]
    · congr 1; ext j; rw [integral_const_mul, kimuraModeCoeff_def]
    · exact fun j ↦ (((contDiffOn_eigenEta η β j).continuousOn.mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).const_mul _
    · have hsum_maj := (summable_pow_mul_exp_neg_kimuraEigenval η β 4 ht).mul_left
        (Mf * Cα * Cη * (f₀ (Ioo (0 : ℝ) 1)).toReal)
      let B0 : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal
        (Mf * Cα * Cη * ((1 + kimuraEigenval η β j) ^ 4 * Real.exp (-kimuraEigenval η β j * t)))
      let B : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal
        (Mf * Cα * Cη * (f₀ (Ioo (0 : ℝ) 1)).toReal *
          ((1 + kimuraEigenval η β j) ^ 4 * Real.exp (-kimuraEigenval η β j * t)))
      refine ne_of_lt ((tsum_le_tsum (g := B) fun j : ℕ ↦ ?_).trans_lt ?_)
      · calc ∫⁻ x in Ioo (0 : ℝ) 1, ‖kimuraBackwardCoeff η β f j *
              Real.exp (-kimuraEigenval η β j * t) * eigenEta η β j x‖ₑ ∂f₀
            ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, B0 j ∂f₀ := by
              refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
              rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have h2 := hη j x (Ioo_subset_Icc_self hx); simp only [iteratedDerivWithin_zero] at h2
              exact ENNReal.ofReal_le_ofReal <| (mul_le_mul
                (mul_le_mul_of_nonneg_right (hfb_le j) (Real.exp_pos _).le) h2 (abs_nonneg _)
                (by positivity)).trans_eq (by ring)
          _ = B j := by
              rw [setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top f₀ _),
                ← ENNReal.ofReal_mul (by positivity)]
              exact congrArg ENNReal.ofReal (by ring)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_maj]
        exact ENNReal.ofReal_lt_top
  rw [hLHS, hRHS]; congr 1; ext j; ring

/-- Nonnegativity $r(t, x) \ge 0$ of `kimuraInteriorDensity η β f₀ t x` on
$(0, \infty) \times [0, 1]$. -/
theorem kimuraInteriorDensity_nonneg (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀]
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ kimuraInteriorDensity η β f₀ t x := by
  have hcont : ContinuousOn (kimuraInteriorDensity η β f₀ t) (Icc (0 : ℝ) 1) :=
    (contDiffOn_kimuraInteriorDensity η β f₀).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hy ↦ ⟨ht, hy⟩)
  have hIoo : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ kimuraInteriorDensity η β f₀ t y := fun y hy ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨r, hr_pos, hr_neg⟩ := Metric.continuousAt_iff.1
      (hcont.continuousAt (Icc_mem_nhds hy.1 hy.2)) (-kimuraInteriorDensity η β f₀ t y / 2)
      (by linarith)
    let rOut : ℝ := min (r / 2) (min (y / 2) ((1 - y) / 2))
    have hrOut : 0 < rOut :=
      lt_min (half_pos hr_pos) (lt_min (half_pos hy.1) (half_pos (sub_pos.2 hy.2)))
    have hr_y : rOut ≤ y / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr_y1 : rOut ≤ (1 - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let φ : ContDiffBump y := ⟨rOut / 2, rOut, half_pos hrOut, half_lt_self hrOut⟩
    have hφ_sc : IsSmoothCompactIoo (φ : ℝ → ℝ) := ⟨φ.contDiff, by
      rw [φ.tsupport_eq]; intro _ hz; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hdual := integral_mul_kimuraInteriorDensity_eq_backward η β f₀ ht
      φ.continuous.aestronglyMeasurable zero_le_one
      (fun _ _ ↦ by rw [abs_of_nonneg φ.nonneg]; exact φ.le_one)
    have hRHS_nonneg : 0 ≤ ∫ z in Ioo (0 : ℝ) 1, kimuraBackwardSemigroup η β φ t z ∂f₀ :=
      setIntegral_nonneg measurableSet_Ioo fun _ hz ↦
        kimuraBackwardSemigroup_nonneg_of_compact η β hφ_sc (fun _ _ ↦ φ.nonneg) ht.le
          (Ioo_subset_Icc_self hz)
    have hLHS_neg : ∫ z in Ioo (0 : ℝ) 1, φ z * kimuraInteriorDensity η β f₀ t z < 0 := by
      have hint_all :
          IntegrableOn (fun z ↦ φ z * kimuraInteriorDensity η β f₀ t z) (Ioo 0 1) volume :=
        ((φ.continuous.continuousOn.mul hcont).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hnonpos : ∀ z ∈ Ioo (0 : ℝ) 1, φ z * kimuraInteriorDensity η β f₀ t z ≤ 0 :=
        fun z _ ↦ by
          by_cases hz : dist z y < rOut
          · have h1 := hr_neg (hz.trans_le ((min_le_left _ _).trans (half_le_self hr_pos.le)))
            rw [Real.dist_eq] at h1
            exact mul_nonpos_of_nonneg_of_nonpos φ.nonneg
              (by linarith [(le_abs_self _).trans h1.le])
          · rw [φ.zero_of_le_dist (not_lt.1 hz), zero_mul]
      have hsub : Icc (y - rOut / 2) (y + rOut / 2) ⊆ Ioo (0 : ℝ) 1 := fun _ hz ↦
        ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
      have hneg_Icc : ∫ z in Icc (y - rOut / 2) (y + rOut / 2),
          φ z * kimuraInteriorDensity η β f₀ t z < 0 := by
        have hle := setIntegral_mono_on (hint_all.mono_set hsub)
          (integrableOn_const (C := kimuraInteriorDensity η β f₀ t y / 2) (by simp))
          measurableSet_Icc fun z hz ↦ by
          have hmem : z ∈ Metric.closedBall y φ.rIn := by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            exact ⟨by dsimp [φ]; linarith [hz.1], by dsimp [φ]; linarith [hz.2]⟩
          rw [φ.one_of_mem_closedBall hmem, one_mul]
          have hdist : dist z y < r := by
            rw [Real.dist_eq, abs_lt]; have h1 : rOut ≤ r / 2 := min_le_left _ _
            exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
          have h1 := hr_neg hdist; rw [Real.dist_eq] at h1; linarith [(le_abs_self _).trans h1.le]
        rw [setIntegral_const, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
          show y + rOut / 2 - (y - rOut / 2) = rOut by ring] at hle; nlinarith
      have hsplit := setIntegral_mono_set (f := fun z ↦ -(φ z * kimuraInteriorDensity η β f₀ t z))
        hint_all.neg ((ae_restrict_mem measurableSet_Ioo).mono fun z hz ↦
          neg_nonneg.2 (hnonpos z hz)) (Eventually.of_forall hsub)
      rw [integral_neg, integral_neg] at hsplit; linarith
    linarith
  have hne : (𝓝[Ioo (0 : ℝ) 1] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; exact hx)
  exact ge_of_tendsto ((hcont x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall hIoo)

/-- Smooth cutoff $\chi_r \in C_c^\infty(0, 1)$ equal to $1$ on $[r, 1 - r]$ for $0 < r < 1/4$. -/
theorem exists_smooth_cutoff_Ioo {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) :
    ∃ χ : ℝ → ℝ, IsSmoothCompactIoo χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ Icc r (1 - r), χ x = 1 := by
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - r, 1 / 2 - r / 2, by linarith, by linarith⟩
  refine ⟨φ, ⟨φ.contDiff, ?_⟩, fun _ ↦ ⟨φ.nonneg, φ.le_one⟩, fun _ hx ↦ ?_⟩
  · rw [φ.tsupport_eq]; intro _ hz; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
    exact ⟨by dsimp [φ] at hz; linarith [hz.1], by dsimp [φ] at hz; linarith [hz.2]⟩
  · apply φ.one_of_mem_closedBall; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by dsimp [φ]; linarith [hx.1], by dsimp [φ]; linarith [hx.2]⟩

/-- Uniform approximation on $[0, 1]$ of $g \in C([0, 1])$ vanishing at $\{0, 1\}$ by
$f \in C_c^\infty(0, 1)$. -/
theorem exists_smoothCompactIoo_near {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, IsSmoothCompactIoo f ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ ε := by
  obtain ⟨δ₀, hδ₀, h0⟩ := Metric.continuousWithinAt_iff.1 (hg 0 (left_mem_Icc.2 zero_le_one))
    (ε / 4) (by positivity)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hg 1 (right_mem_Icc.2 zero_le_one))
    (ε / 4) (by positivity)
  let r : ℝ := min (1 / 8) (min (δ₀ / 2) (δ₁ / 2))
  have hr : 0 < r := lt_min (by norm_num) (lt_min (half_pos hδ₀) (half_pos hδ₁))
  obtain ⟨χ, hχ_sc, hχ_b, hχ_one⟩ :=
    exists_smooth_cutoff_Ioo hr ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / 4) (by positivity)
  refine ⟨fun x ↦ χ x * P.eval x, ⟨hχ_sc.1.mul (by
      have hP_cd : ∀ Q : Polynomial ℝ, ContDiff ℝ ∞ (fun y : ℝ ↦ Q.eval y) := fun Q ↦ by
        induction Q using Polynomial.induction_on' with
        | add p q hp hq => simpa using hp.add hq
        | monomial n a => simpa using contDiff_const.mul (contDiff_id.pow n)
      exact hP_cd P), (tsupport_mul_subset_left (f := χ)).trans hχ_sc.2⟩, fun x hx ↦ ?_⟩
  have hP_x : |P.eval x - g x| < ε / 4 := hP x hx
  by_cases hmid : x ∈ Icc r (1 - r)
  · simp only [hχ_one x hmid, one_mul]; linarith
  · have hg_small : |g x| < ε / 4 := by
      simp only [mem_Icc, not_and_or, not_le] at hmid
      rcases hmid with hlt | hgt
      · have hdist : dist x 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
          exact hlt.trans_le
            ((min_le_right _ _).trans ((min_le_left _ _).trans (half_lt_self hδ₀).le))
        have hb := h0 hx hdist; rwa [hg0, Real.dist_eq, sub_zero] at hb
      · have hdist : dist x 1 < δ₁ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
          have hle : r ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
        have hb := h1 hx hdist; rwa [hg1, Real.dist_eq, sub_zero] at hb
    have hP_small : |P.eval x| ≤ ε / 2 := by
      have htri := abs_add_le (P.eval x - g x) (g x); rw [sub_add_cancel] at htri; linarith
    have hf_small : |χ x * P.eval x| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg (hχ_b x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_b x).2).trans hP_small
    exact (abs_sub _ _).trans (by linarith)

/-- Conservation upper bound against any nonnegative harmonic profile $g \in C^\infty([0, 1])$:
$\int_{(0, 1)} g(x) r(t, x)\,dx \le \int_{(0, 1)} g(x)\,df_0(x)$. -/
theorem integral_harmonic_mul_kimuraInteriorDensity_le (η β : ℝ)
    (f₀ : Measure ℝ) [IsFiniteMeasure f₀] {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ} (hg_cd : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1))
    (hg_harm : ∀ x ∈ Icc (0 : ℝ) 1, kimuraBackwardOpWithin η β g x = 0)
    (hg_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) :
    ∫ x in Ioo (0 : ℝ) 1, g x * kimuraInteriorDensity η β f₀ t x ≤
      ∫ x in Ioo (0 : ℝ) 1, g x ∂f₀ := by
  have hg_cont := hg_cd.continuousOn
  have hρ_cont : ContinuousOn (kimuraInteriorDensity η β f₀ t) (Icc (0 : ℝ) 1) :=
    (contDiffOn_kimuraInteriorDensity η β f₀).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨ht, hx⟩)
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
    (hg_cont.mul hρ_cont).norm
  set M := ‖g xmax * kimuraInteriorDensity η β f₀ t xmax‖ + 1; have hM : 0 < M := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ := min (1 / 8) (ε / (4 * M)); have hr : 0 < r := lt_min (by norm_num) (by positivity)
  obtain ⟨χ, hχ_sc, hχ_b, hχ_one⟩ :=
    exists_smooth_cutoff_Ioo hr ((min_le_left _ _).trans_lt (by norm_num))
  let f : ℝ → ℝ := fun x ↦ if x ∈ Ioo (0 : ℝ) 1 then χ x * g x else 0
  have hf_sc : IsSmoothCompactIoo f := by
    have htsupp : tsupport f ⊆ tsupport χ := by
      refine closure_minimal (fun x hx ↦ subset_closure ?_) isClosed_closure
      by_contra h0; simp only [Function.mem_support, ne_eq, not_not] at h0
      simp only [Function.mem_support, ne_eq, f] at hx
      by_cases hxI : x ∈ Ioo (0 : ℝ) 1 <;> simp [hxI, h0] at hx
    refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ ?_, htsupp.trans hχ_sc.2⟩
    by_cases hxI : x ∈ Ioo (0 : ℝ) 1
    · exact (hχ_sc.1.contDiffAt.mul (hg_cd.contDiffAt
        (Icc_mem_nhds hxI.1 hxI.2))).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds hxI.1 hxI.2) fun _ hy ↦ by simp [f, hy])
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hxI (hχ_sc.2 (htsupp hm)))
  have hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x := fun x hx ↦ by
    by_cases hxI : x ∈ Ioo (0 : ℝ) 1
    · simp only [f, hxI, ↓reduceIte]; exact mul_le_of_le_one_left (hg_nonneg x hx) (hχ_b x).2
    · simp only [f, hxI, ↓reduceIte]; exact hg_nonneg x hx
  obtain ⟨xg, _, hxg⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hg_cont.norm
  have hdual := integral_mul_kimuraInteriorDensity_eq_backward η β f₀ ht
    hf_sc.1.continuous.aestronglyMeasurable (norm_nonneg (g xg)) fun x hx ↦ by
      simp only [f, hx, ↓reduceIte, abs_mul, abs_of_nonneg (hχ_b x).1]
      have hgx_m : ‖g x‖ ≤ ‖g xg‖ := hxg (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs] at hgx_m
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_b x).2).trans hgx_m
  have hback_le : ∫ x in Ioo (0 : ℝ) 1, kimuraBackwardSemigroup η β f t x ∂f₀ ≤
      ∫ x in Ioo (0 : ℝ) 1, g x ∂f₀ := by
    have hcont_u : ContinuousOn (kimuraBackwardSemigroup η β f t) (Icc (0 : ℝ) 1) :=
      (contDiffOn_kimuraBackwardSemigroup_of_compact η β hf_sc).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨ht.le, hx⟩)
    exact setIntegral_mono_on ((hcont_u.integrableOn_Icc (μ := f₀)).mono_set Ioo_subset_Icc_self)
      ((hg_cont.integrableOn_Icc (μ := f₀)).mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      fun _ hx ↦ kimuraBackwardSemigroup_le_harmonic_of_compact η β hg_cd hg_harm hg_nonneg hf_sc
        hfg ht.le (Ioo_subset_Icc_self hx)
  have htail : ∫ x in Ioo (0 : ℝ) 1, (g x - f x) * kimuraInteriorDensity η β f₀ t x ≤ ε := by
    have hmeas_U : MeasurableSet (Ioo (0 : ℝ) r ∪ Ioo (1 - r) 1) :=
      measurableSet_Ioo.union measurableSet_Ioo
    have hle := setIntegral_mono_on
      ((((hg_cont.sub hf_sc.1.continuous.continuousOn).mul hρ_cont).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self)
      ((integrableOn_const (μ := volume) (C := M) (by simp)).indicator hmeas_U)
        measurableSet_Ioo fun x hx ↦ by
        have hρ0 := kimuraInteriorDensity_nonneg η β f₀ ht (Ioo_subset_Icc_self hx)
        by_cases hmid : x ∈ Icc r (1 - r)
        · have hfx : f x = g x := by simp only [f, hx, ↓reduceIte, hχ_one x hmid, one_mul]
          change (g x - f x) * kimuraInteriorDensity η β f₀ t x ≤ _
          rw [hfx, sub_self, zero_mul]; exact Set.indicator_nonneg (fun _ _ ↦ hM.le) x
        · have hmem : x ∈ Ioo (0 : ℝ) r ∪ Ioo (1 - r) 1 := by
            simp only [mem_Icc, not_and_or, not_le] at hmid
            rcases hmid with hlt | hgt
            · exact Or.inl ⟨hx.1, hlt⟩
            · exact Or.inr ⟨hgt, hx.2⟩
          rw [Set.indicator_of_mem hmem]
          have hf0 : 0 ≤ f x := by
            simp only [f, hx, ↓reduceIte]
            exact mul_nonneg (hχ_b x).1 (hg_nonneg x (Ioo_subset_Icc_self hx))
          calc (g x - f x) * kimuraInteriorDensity η β f₀ t x
              ≤ g x * kimuraInteriorDensity η β f₀ t x :=
                mul_le_mul_of_nonneg_right (by linarith) hρ0
            _ ≤ ‖g xmax * kimuraInteriorDensity η β f₀ t xmax‖ := by
                have hle_m : ‖g x * kimuraInteriorDensity η β f₀ t x‖ ≤
                    ‖g xmax * kimuraInteriorDensity η β f₀ t xmax‖ :=
                  hxmax (Ioo_subset_Icc_self hx)
                rw [Real.norm_eq_abs] at hle_m; exact (le_abs_self _).trans hle_m
            _ ≤ M := by linarith
    have hr4 : r < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
    have hU_sub : Ioo (0 : ℝ) r ∪ Ioo (1 - r) 1 ⊆ Ioo (0 : ℝ) 1 :=
      Set.union_subset (Ioo_subset_Ioo_right (by linarith)) (Ioo_subset_Ioo_left (by linarith))
    rw [setIntegral_indicator hmeas_U, Set.inter_eq_right.2 hU_sub,
      setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioo (integrableOn_const (μ := volume) (C := M) (by simp))
        (integrableOn_const (μ := volume) (C := M) (by simp)),
      setIntegral_const, setIntegral_const, measureReal_def, measureReal_def,
      Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul] at hle
    have hr_le : r ≤ ε / (4 * M) := min_le_right _ _
    have hsimp : 2 * (ε / (4 * M)) * M = ε / 2 := by field_simp [hM.ne']; ring
    have h2rM : (r - 0) * M + (1 - (1 - r)) * M ≤ ε := by
      have hmul : 2 * r * M ≤ 2 * (ε / (4 * M)) * M := by gcongr
      linarith
    exact hle.trans h2rM
  have hint_g : IntegrableOn (fun x ↦ g x * kimuraInteriorDensity η β f₀ t x) (Ioo 0 1) volume :=
    ((hg_cont.mul hρ_cont).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hint_f : IntegrableOn (fun x ↦ f x * kimuraInteriorDensity η β f₀ t x) (Ioo 0 1) volume :=
    ((hf_sc.1.continuous.continuousOn.mul hρ_cont).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hdiff : (∫ x in Ioo (0 : ℝ) 1, g x * kimuraInteriorDensity η β f₀ t x) -
      (∫ x in Ioo (0 : ℝ) 1, f x * kimuraInteriorDensity η β f₀ t x) =
      ∫ x in Ioo (0 : ℝ) 1, (g x - f x) * kimuraInteriorDensity η β f₀ t x :=
    (integral_sub hint_g hint_f).symm.trans
      (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring)
  linarith [hdual, hback_le, htail, hdiff]

end KimuraDrift
