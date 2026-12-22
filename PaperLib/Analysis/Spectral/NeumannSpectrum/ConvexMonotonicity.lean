module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.PayneWeinberger

import PaperLib.Analysis.Spectral.NeumannSpectrum.ConvexCounting
import PaperLib.Analysis.Spectral.NeumannSpectrum.Partition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Convex Domain Monotonicity for Neumann Eigenvalues

Proves under standard Lean axioms Funano's convex domain monotonicity inequality
`μ_k(Ω₂) ≤ 92^2 n^2 μ_k(Ω₁)` for variational Neumann eigenvalues of the Laplacian across inclusions
`Ω₁ ≤ Ω₂` of nonempty bounded convex open domains in `ℝ^n` (`1 ≤ n`), derives its quotient and
universal-constant corollaries, and establishes both unconditional exact domain anti-monotonicity
`μ_k(Ω₂) ≤ μ_k(Ω₁)` in dimension `n = 1` and the disconnected non-convex subdomain counterexample
refuting any finite monotonicity constant `C` when convexity of `Ω₁` is dropped.

The proof combines a maximal separated-set Voronoi partition of `Ω₁` with Buser's domain-partition
lower bound (`Partition.lean`), the Payne–Weinberger inequality (`PayneWeinberger.lean`), and
disjointly supported smooth radial bumps on `Ω₂` controlled by star-shaped volume contraction.

## Main declarations

* `PaperLib.Spectral.funano_convex_domain_monotonicity`: Funano's convex domain monotonicity
  inequality `μ_k(Ω₂) ≤ 92^2 n^2 μ_k(Ω₁)` for nonempty bounded convex open domains `Ω₁ ≤ Ω₂` in
  `ℝ^n` (`1 ≤ n`), proved under standard Lean axioms.
* `PaperLib.Spectral.funano_convex_domain_monotonicity_div_le`,
  `PaperLib.Spectral.exists_universal_const_convex_domain_monotonicity`: quotient formulation and
  existence of a universal quadratic-dimension monotonicity constant.
* `PaperLib.Spectral.eq_intervalDomain_of_convex`,
  `PaperLib.Spectral.neumannEigenvalue_anti_of_convex_dim_one`,
  `PaperLib.Spectral.convex_domain_monotonicity_dim_one`: characterization of nonempty bounded
  convex open subsets of `ℝ^1` as open intervals `TauCeti.PDE.intervalDomain a b` (`a < b`) and
  unconditional exact 1D domain anti-monotonicity under standard Lean axioms.
* `PaperLib.Spectral.exists_nonconvex_not_domain_monotonicity`: failure of domain monotonicity for
  every constant `C : ℝ` when convexity of the smaller open domain `Ω₁` is omitted, proved under
  standard Lean axioms.

## References

* Kei Funano, *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean
  convex domain*, arXiv:2603.16135 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Spectral

open Bornology MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE _root_.Spectral
open scoped ENNReal InnerProductSpace Pointwise Topology
/-! ### Section 1: Smooth Radial Cutoff, Star-Shaped Upper Bound, and Voronoi Lower Bound -/

section FunanoProofHelpers

/-- Cubic Hermite transition `s ↦ 2 s^3 - 3 s^2 + 1` mapping `[0, 1]` smoothly from `1` to `0`
with vanishing endpoint derivatives. -/
private def hermiteBump (s : ℝ) : ℝ :=
  2 * s ^ 3 - 3 * s ^ 2 + 1

private theorem hasDerivAt_hermiteBump (s : ℝ) :
    HasDerivAt hermiteBump (6 * s ^ 2 - 6 * s) s := by
  unfold hermiteBump
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * (3 * s ^ 2)) s := by
    simpa [mul_assoc] using (hasDerivAt_pow 3 s).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * s ^ 1)) s := by
    simpa [mul_assoc] using (hasDerivAt_pow 2 s).const_mul (3 : ℝ)
  have h := (h1.sub h2).add (hasDerivAt_const s (1 : ℝ))
  convert h using 1
  ring

/-- `C¹` radial profile equal to `1` on `(-∞, a]`, transitioning via `hermiteBump` on `[a, 1]`,
and equal to `0` on `[1, ∞)`. -/
private def radialProfile (a t : ℝ) : ℝ :=
  if t ≤ a then 1
  else if t < 1 then hermiteBump ((t - a) / (1 - a))
  else 0

/-- Derivative of `radialProfile a`. -/
private def radialProfileDeriv (a t : ℝ) : ℝ :=
  if t ≤ a then 0
  else if t < 1 then (6 * ((t - a) / (1 - a)) ^ 2 - 6 * ((t - a) / (1 - a))) / (1 - a)
  else 0

private theorem radialProfile_eq_one {a t : ℝ} (ht : t ≤ a) : radialProfile a t = 1 := by
  simp [radialProfile, ht]

private theorem radialProfile_eq_zero {a t : ℝ} (ha : a < 1) (ht : 1 ≤ t) :
    radialProfile a t = 0 := by
  have h1 : ¬ t ≤ a := not_le.mpr (ha.trans_le ht)
  have h2 : ¬ t < 1 := not_lt.mpr ht
  simp [radialProfile, h1, h2]

private theorem radialProfileDeriv_eq_zero_of_le {a t : ℝ} (ht : t ≤ a) :
    radialProfileDeriv a t = 0 := by
  simp [radialProfileDeriv, ht]

private theorem radialProfileDeriv_eq_zero_of_one_le {a t : ℝ} (ha : a < 1) (ht : 1 ≤ t) :
    radialProfileDeriv a t = 0 := by
  have h1 : ¬ t ≤ a := not_le.mpr (ha.trans_le ht)
  have h2 : ¬ t < 1 := not_lt.mpr ht
  simp [radialProfileDeriv, h1, h2]

private theorem abs_radialProfileDeriv_le {a : ℝ} (ha : a < 1) (t : ℝ) :
    |radialProfileDeriv a t| ≤ 3 / (2 * (1 - a)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  unfold radialProfileDeriv
  split_ifs with h1 h2
  · rw [abs_zero]; positivity
  · set s : ℝ := (t - a) / (1 - a)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr (le_of_not_ge h1)) h1a.le
    have hs1 : s ≤ 1 := (div_le_one h1a).mpr (by linarith)
    have hnum : |6 * s ^ 2 - 6 * s| ≤ 3 / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (2 * s - 1)]
    rw [abs_div, abs_of_pos h1a]
    calc |6 * s ^ 2 - 6 * s| / (1 - a) ≤ (3 / 2) / (1 - a) :=
          div_le_div_of_nonneg_right hnum h1a.le
      _ = 3 / (2 * (1 - a)) := by field_simp
  · rw [abs_zero]; positivity

private theorem hasDerivAt_radialProfile {a : ℝ} (ha : a < 1) (t : ℝ) :
    HasDerivAt (radialProfile a) (radialProfileDeriv a t) t := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  have hmid : ∀ x : ℝ, HasDerivAt (fun u ↦ hermiteBump ((u - a) / (1 - a)))
      ((6 * ((x - a) / (1 - a)) ^ 2 - 6 * ((x - a) / (1 - a))) / (1 - a)) x := by
    intro x
    have hlin : HasDerivAt (fun u ↦ (u - a) / (1 - a)) (1 / (1 - a)) x :=
      ((hasDerivAt_id x).sub_const a).div_const (1 - a)
    have hcomp := (hasDerivAt_hermiteBump ((x - a) / (1 - a))).comp x hlin
    simpa [Function.comp_def, one_div, div_eq_mul_inv] using hcomp
  rcases lt_trichotomy t a with hta | hta | hat
  · have hEq : radialProfile a =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hta] with u hu
      exact radialProfile_eq_one hu.le
    rw [radialProfileDeriv_eq_zero_of_le hta.le]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hEq
  · rw [hta, radialProfileDeriv_eq_zero_of_le le_rfl]
    have hL : HasDerivWithinAt (radialProfile a) 0 (Set.Iic a) a :=
      (hasDerivWithinAt_const a (Set.Iic a) (1 : ℝ)).congr
        (fun u hu ↦ radialProfile_eq_one hu) (radialProfile_eq_one le_rfl)
    have hR0 : HasDerivWithinAt (fun u ↦ hermiteBump ((u - a) / (1 - a))) 0 (Set.Ico a 1) a := by
      simpa using (hmid a).hasDerivWithinAt
    have hR : HasDerivWithinAt (radialProfile a) 0 (Set.Ico a 1) a := by
      refine hR0.congr (fun u hu ↦ ?_) ?_
      · rcases eq_or_lt_of_le hu.1 with rfl | hlt
        · simp [radialProfile, hermiteBump]
        · simp [radialProfile, not_le.mpr hlt, hu.2]
      · simp [radialProfile, hermiteBump]
    have hU := hL.union hR
    have hmem : Set.Iic a ∪ Set.Ico a 1 ∈ 𝓝 a := by
      refine Filter.mem_of_superset (Iio_mem_nhds ha) fun u hu ↦ ?_
      rcases le_or_gt u a with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt.le, hu⟩
    exact hU.hasDerivAt hmem
  · rcases lt_trichotomy t 1 with ht1 | rfl | h1t
    · have hEq : radialProfile a =ᶠ[𝓝 t] fun u ↦ hermiteBump ((u - a) / (1 - a)) := by
        filter_upwards [Ioo_mem_nhds hat ht1] with u hu
        simp [radialProfile, not_le.mpr hu.1, hu.2]
      have hderiv : radialProfileDeriv a t =
          (6 * ((t - a) / (1 - a)) ^ 2 - 6 * ((t - a) / (1 - a))) / (1 - a) := by
        simp [radialProfileDeriv, not_le.mpr hat, ht1]
      rw [hderiv]
      exact (hmid t).congr_of_eventuallyEq hEq
    · rw [radialProfileDeriv_eq_zero_of_one_le ha le_rfl]
      have hR : HasDerivWithinAt (radialProfile a) 0 (Set.Ici (1 : ℝ)) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Set.Ici (1 : ℝ)) (0 : ℝ)).congr
          (fun u hu ↦ radialProfile_eq_zero ha hu) (radialProfile_eq_zero ha le_rfl)
      have hL0 : HasDerivWithinAt (fun u ↦ hermiteBump ((u - a) / (1 - a))) 0 (Set.Ioc a 1) 1 := by
        have hm := (hmid 1).hasDerivWithinAt (s := Set.Ioc a 1)
        have hval : (6 * ((1 - a) / (1 - a)) ^ 2 - 6 * ((1 - a) / (1 - a))) / (1 - a) = 0 := by
          rw [div_self h1a.ne']; ring
        rwa [hval] at hm
      have hL : HasDerivWithinAt (radialProfile a) 0 (Set.Ioc a 1) 1 := by
        refine hL0.congr (fun u hu ↦ ?_) ?_
        · rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · rw [radialProfile_eq_zero ha le_rfl, div_self h1a.ne']; norm_num [hermiteBump]
          · simp [radialProfile, not_le.mpr hu.1, hlt]
        · rw [radialProfile_eq_zero ha le_rfl, div_self h1a.ne']; norm_num [hermiteBump]
      have hU := hL.union hR
      have hmem : Set.Ioc a 1 ∪ Set.Ici (1 : ℝ) ∈ 𝓝 (1 : ℝ) := by
        refine Filter.mem_of_superset (Ioi_mem_nhds ha) fun u hu ↦ ?_
        rcases le_or_gt u 1 with hle | hgt
        · exact Or.inl ⟨hu, hle⟩
        · exact Or.inr hgt.le
      exact hU.hasDerivAt hmem
    · have hEq : radialProfile a =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [lt_mem_nhds h1t] with u hu
        exact radialProfile_eq_zero ha hu.le
      rw [radialProfileDeriv_eq_zero_of_one_le ha h1t.le]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq

private theorem continuous_radialProfileDeriv {a : ℝ} (ha : a < 1) :
    Continuous (radialProfileDeriv a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  let mid : ℝ → ℝ := fun t ↦ (6 * ((t - a) / (1 - a)) ^ 2 - 6 * ((t - a) / (1 - a))) / (1 - a)
  have hmid_cont : Continuous mid := by fun_prop
  have hmid_a : mid a = 0 := by simp [mid]
  have hmid_1 : mid 1 = 0 := by simp [mid, div_self h1a.ne']
  have hcl : Continuous (fun t ↦ mid (max a (min t 1))) :=
    hmid_cont.comp (continuous_const.max (continuous_id.min continuous_const))
  refine hcl.congr fun t ↦ ?_
  unfold radialProfileDeriv
  split_ifs with h1 h2
  · rw [min_eq_left (h1.trans ha.le), max_eq_left h1, hmid_a]
  · rw [min_eq_left h2.le, max_eq_right (le_of_not_ge h1)]
  · rw [min_eq_right (le_of_not_gt h2), max_eq_right ha.le, hmid_1]

private noncomputable def w1pOfC1 {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf2 : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg2 : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    W1p volume Ω 2 :=
  W1p.mk (hf2.toLp f) (hg2.toLp g) (by
    have hweak0 : HasWeakFDerivOn volume Ω f (fun x ↦ innerSL ℝ (g x)) := by
      have hfd_eq : Set.EqOn (fderiv ℝ f) (fun x ↦ innerSL ℝ (g x))
          (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        fun x hx ↦ (hderiv x hx).fderiv
      have hloc : LocallyIntegrableOn (fderiv ℝ f)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
        have hcont : ContinuousOn (fun x ↦ innerSL ℝ (g x))
            (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
          (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn hg_cont
        exact (hcont.locallyIntegrableOn Ω.isOpen.measurableSet).congr
          ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
            (Filter.Eventually.of_forall hfd_eq.symm))
      have hw := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
        (fun x hx ↦ (hderiv x hx).differentiableAt)
      exact hw.congr_ae_deriv ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
        (Filter.Eventually.of_forall hfd_eq))
    have h1 := hweak0.congr_ae hf2.coeFn_toLp.symm
    refine h1.congr_ae_deriv ?_
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx])

private theorem norm_sq_lp_two_eq_integral {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private theorem pow_div_succ_ge_one_third {n : ℕ} (hn : 1 ≤ n) :
    (1 / 3 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hstep : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n
        ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_natCast_mul n (1 / (n : ℝ))).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
  have hlt3 : (((n : ℝ) + 1) / (n : ℝ)) ^ n ≤ 3 := by
    have heq : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [heq]
    linarith [hstep, Real.exp_one_lt_d9]
  have hinv_eq : ((n : ℝ) / ((n : ℝ) + 1)) ^ n = ((((n : ℝ) + 1) / (n : ℝ)) ^ n)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv_eq, one_div]
  exact inv_anti₀ (by positivity) hlt3

private theorem volume_inter_ball_contraction {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ENNReal.ofReal (θ ^ n) *
        volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ r) ≤
      volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ (θ * r)) := by
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ r
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ ((1 - θ) • x₀) + θ • y
  have hsub : T '' A ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ (θ * r) := by
    rintro _ ⟨y, ⟨hyΩ, hyB⟩, rfl⟩
    refine ⟨hconv hx₀ hyΩ (sub_nonneg.mpr hθ1.le) hθ0.le (by ring), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyB ⊢
    have hdiff : T y - x₀ = θ • (y - x₀) := by
      dsimp only [T]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hθ0.le]
    exact mul_lt_mul_of_pos_left hyB hθ0
  have hvol_img : volume (T '' A) = ENNReal.ofReal (θ ^ n) * volume A := by
    have hT_eq : T '' A = ((fun z ↦ ((1 - θ) • x₀) + z) '' (θ • A)) := by
      ext z
      simp only [Set.mem_image, Set.mem_smul_set, T]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨θ • y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [hT_eq, image_add_left, measure_preimage_add, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hθ0.le n)]
  rw [← hvol_img]
  exact measure_mono hsub

/-- Star-shaped smooth radial test-function upper bound: if `Ω` is a bounded convex open set in
`ℝ^n` (`1 ≤ n`) containing `k + 1` points pairwise at distance at least `2 r` (`r > 0`), then
`μ_k(Ω) ≤ 108 n^2 / r^2`. -/
private theorem neumannEigenvalue_le_of_separated_points {n k : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r)
    (x : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
    (hx_mem : ∀ i, x i ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hx_sep : ∀ i j, i ≠ j → 2 * r ≤ dist (x i) (x j)) :
    neumannEigenvalue Ω k ≤ 108 * (n : ℝ) ^ 2 / r ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := hb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  let θ : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let a : ℝ := θ ^ 2
  have ha1 : a < 1 := by
    dsimp only [a]; nlinarith
  have h1a_ge : 1 / ((n : ℝ) + 1) ≤ 1 - a := by
    have h1θ : 1 - θ = 1 / ((n : ℝ) + 1) := by dsimp only [θ]; field_simp; ring
    have hfac : 1 - a = (1 - θ) * (1 + θ) := by dsimp only [a]; ring
    rw [hfac, h1θ]
    nlinarith
  let f : Fin (k + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i y ↦ radialProfile a (‖y - x i‖ ^ 2 / r ^ 2)
  let g : Fin (k + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i y ↦ (2 * radialProfileDeriv a (‖y - x i‖ ^ 2 / r ^ 2) / r ^ 2) • (y - x i)
  have hderiv : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (g i y)) y := fun i y ↦ by
    have hq0 := (((hasFDerivAt_id y).sub_const (x i)).norm_sq).const_smul (r ^ 2)⁻¹
    have hq_fun : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x i‖ ^ 2 / r ^ 2) =
        ((r ^ 2)⁻¹ • fun z : EuclideanSpace ℝ (Fin n) ↦ ‖id z - x i‖ ^ 2) :=
      funext fun z ↦ by simp [div_eq_inv_mul]
    have hcomp := (hasDerivAt_radialProfile ha1 (‖y - x i‖ ^ 2 / r ^ 2)).comp_hasFDerivAt y
      (by rwa [← hq_fun] at hq0)
    have hderiv_eq : (radialProfileDeriv a (‖y - x i‖ ^ 2 / r ^ 2)) •
        ((r ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (id y - x i) ∘SL
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) = innerSL ℝ (g i y) := by
      ext v
      simp only [g, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
        id_eq]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    exact hderiv_eq ▸ hcomp
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦ by
    refine Continuous.smul
      (f := fun y ↦ 2 * radialProfileDeriv a (‖y - x i‖ ^ 2 / r ^ 2) / r ^ 2)
      (g := fun y ↦ y - x i) ?_ (continuous_id.sub continuous_const)
    exact ((continuous_const.mul ((continuous_radialProfileDeriv ha1).comp
      (((continuous_id.sub continuous_const).norm.pow 2).div_const (r ^ 2)))).div_const (r ^ 2))
  have hf_cont : ∀ i, Continuous (f i) := fun i ↦
    continuous_iff_continuousAt.mpr fun y ↦ (hderiv i y).continuousAt
  have hf_bdd : ∀ i y, ‖f i y‖ ≤ 1 := fun i y ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [f, radialProfile]
    split_ifs with h1 h2
    · norm_num
    · set s : ℝ := (‖y - x i‖ ^ 2 / r ^ 2 - a) / (1 - a)
      have h1a : 0 < 1 - a := sub_pos.mpr ha1
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr (le_of_not_ge h1)) h1a.le
      have hs1 : s ≤ 1 := (div_le_one h1a).mpr (by linarith)
      rw [abs_le]
      dsimp only [hermiteBump]
      constructor
      · have : 2 * s ^ 3 - 3 * s ^ 2 + 1 = (1 - s) ^ 2 * (2 * s + 1) := by ring
        nlinarith [sq_nonneg (1 - s)]
      · have : 2 * s ^ 3 - 3 * s ^ 2 = s ^ 2 * (2 * s - 3) := by ring
        nlinarith [sq_nonneg s]
    · norm_num
  have hg_zero_outside : ∀ i y, y ∉ Metric.ball (x i) r → g i y = 0 := fun i y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
    have hge1 : 1 ≤ ‖y - x i‖ ^ 2 / r ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hr)]
      exact pow_le_pow_left₀ hr.le hy 2
    simp [g, radialProfileDeriv_eq_zero_of_one_le ha1 hge1]
  have hf_zero_outside : ∀ i y, y ∉ Metric.ball (x i) r → f i y = 0 := fun i y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
    have hge1 : 1 ≤ ‖y - x i‖ ^ 2 / r ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hr)]
      exact pow_le_pow_left₀ hr.le hy 2
    exact radialProfile_eq_zero ha1 hge1
  have hg_bdd : ∀ i y, ‖g i y‖ ≤ 3 * ((n : ℝ) + 1) / r := fun i y ↦ by
    by_cases hy : y ∈ Metric.ball (x i) r
    · rw [Metric.mem_ball, dist_eq_norm] at hy
      have hd := abs_radialProfileDeriv_le ha1 (‖y - x i‖ ^ 2 / r ^ 2)
      have h1a : 0 < 1 - a := sub_pos.mpr ha1
      have hdiv_le : 3 / (2 * (1 - a)) ≤ 3 * ((n : ℝ) + 1) / 2 := by
        have h1 : 2 / ((n : ℝ) + 1) ≤ 2 * (1 - a) := by
          rw [show (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) by ring]
          linarith
        calc 3 / (2 * (1 - a)) ≤ 3 / (2 / ((n : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
          _ = 3 * ((n : ℝ) + 1) / 2 := by field_simp
      have hd' : |radialProfileDeriv a (‖y - x i‖ ^ 2 / r ^ 2)| ≤ 3 * ((n : ℝ) + 1) / 2 :=
        hd.trans hdiv_le
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_pos hr)]
      calc 2 * |radialProfileDeriv a (‖y - x i‖ ^ 2 / r ^ 2)| / r ^ 2 * ‖y - x i‖
          ≤ 2 * (3 * ((n : ℝ) + 1) / 2) / r ^ 2 * r := by
            have hleft : 2 * |radialProfileDeriv a (‖y - x i‖ ^ 2 / r ^ 2)| / r ^ 2 ≤
                2 * (3 * ((n : ℝ) + 1) / 2) / r ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
            exact mul_le_mul hleft hy.le (norm_nonneg _) (by positivity)
        _ = 3 * ((n : ℝ) + 1) / r := by field_simp [hr.ne']
    · rw [hg_zero_outside i y hy, norm_zero]; positivity
  have hf2 : ∀ i, MemLp (f i) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun i ↦
    MemLp.of_bound (hf_cont i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hf_bdd i))
  have hg2 : ∀ i, MemLp (g i) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun i ↦
    MemLp.of_bound (hg_cont i).aestronglyMeasurable (3 * ((n : ℝ) + 1) / r)
      (Filter.Eventually.of_forall (hg_bdd i))
  let u : Fin (k + 1) → W1p volume Ω 2 :=
    fun i ↦ w1pOfC1 Ω (f i) (g i) (fun y _ ↦ hderiv i y) (hg_cont i).continuousOn (hf2 i) (hg2 i)
  have hu_val_ae : ∀ i, ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (u i) y = f i y := fun i ↦ by
    dsimp only [u, w1pOfC1]; rw [W1p.value_mk]; exact (hf2 i).coeFn_toLp
  have hu_grad_ae : ∀ i, ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.gradient (u i) y = g i y := fun i ↦ by
    dsimp only [u, w1pOfC1]; rw [W1p.gradient_mk]; exact (hg2 i).coeFn_toLp
  have hdisj : ∀ i j, i ≠ j → Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rw [Metric.mem_ball, dist_comm] at hyi hyj
    have htri := dist_triangle_right (x i) (x j) y
    linarith [hx_sep i j hij]
  have hval_ortho : ∀ i j, i ≠ j → ⟪W1p.value (u i), W1p.value (u j)⟫_ℝ = 0 := by
    intro i j hij
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu_val_ae i, hu_val_ae j] with y hyi hyj
    simp only [Pi.zero_apply]
    rw [hyi, hyj, RCLike.inner_apply, conj_trivial]
    by_cases hbi : y ∈ Metric.ball (x i) r
    · have hbj : y ∉ Metric.ball (x j) r := Set.disjoint_left.mp (hdisj i j hij) hbi
      rw [hf_zero_outside j y hbj, zero_mul]
    · rw [hf_zero_outside i y hbi, mul_zero]
  have hgrad_ortho : ∀ i j, i ≠ j → ⟪W1p.gradient (u i), W1p.gradient (u j)⟫_ℝ = 0 := by
    intro i j hij
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu_grad_ae i, hu_grad_ae j] with y hyi hyj
    simp only [Pi.zero_apply]
    rw [hyi, hyj]
    by_cases hbi : y ∈ Metric.ball (x i) r
    · have hbj : y ∉ Metric.ball (x j) r := Set.disjoint_left.mp (hdisj i j hij) hbi
      rw [hg_zero_outside j y hbj, inner_zero_right]
    · rw [hg_zero_outside i y hbi, inner_zero_left]
  have hu_rayleigh : ∀ i,
      0 < ‖W1p.value (u i)‖ ^ 2 ∧
      ‖W1p.gradient (u i)‖ ^ 2 ≤ (108 * (n : ℝ) ^ 2 / r ^ 2) * ‖W1p.value (u i)‖ ^ 2 := by
    intro i
    let B₁ : Set (EuclideanSpace ℝ (Fin n)) :=
      (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball (x i) (θ * r)
    let B₂ : Set (EuclideanSpace ℝ (Fin n)) :=
      (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball (x i) r
    have hB₁_open : IsOpen B₁ := Ω.isOpen.inter Metric.isOpen_ball
    have hB₂_open : IsOpen B₂ := Ω.isOpen.inter Metric.isOpen_ball
    have hB₁_fin : volume B₁ ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt hfin).ne
    have hB₂_fin : volume B₂ ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt hfin).ne
    have hB₁_pos : 0 < volume.real B₁ := by
      have hneB₁ : B₁.Nonempty := ⟨x i, hx_mem i, Metric.mem_ball_self (mul_pos hθ0 hr)⟩
      exact ENNReal.toReal_pos (hB₁_open.measure_pos volume hneB₁).ne' hB₁_fin
    have hval_ge : volume.real B₁ ≤ ‖W1p.value (u i)‖ ^ 2 := by
      rw [norm_sq_lp_two_eq_integral]
      have hint_f : Integrable (fun y ↦ ‖f i y‖ ^ 2)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := (hf2 i).norm.integrable_sq
      have heq_int : ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value (u i) y‖ ^ 2 =
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖f i y‖ ^ 2 :=
        integral_congr_ae ((hu_val_ae i).mono fun y hy ↦ by dsimp only; rw [hy])
      rw [heq_int]
      calc volume.real B₁
          = ∫ _ in B₁, (1 : ℝ) := by simp [Measure.real]
        _ = ∫ y in B₁, ‖f i y‖ ^ 2 := by
            refine setIntegral_congr_fun hB₁_open.measurableSet fun y hy ↦ ?_
            have hle : ‖y - x i‖ ^ 2 / r ^ 2 ≤ a := by
              rw [div_le_iff₀ (sq_pos_of_pos hr)]
              have hlt : ‖y - x i‖ < θ * r := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
              calc ‖y - x i‖ ^ 2 ≤ (θ * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
                _ = a * r ^ 2 := by dsimp only [a]; ring
            simp [f, radialProfile_eq_one hle]
        _ ≤ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖f i y‖ ^ 2 :=
            setIntegral_mono_set hint_f (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]))
    have hgrad_le : ‖W1p.gradient (u i)‖ ^ 2 ≤
        (3 * ((n : ℝ) + 1) / r) ^ 2 * volume.real B₂ := by
      rw [norm_sq_lp_two_eq_integral]
      have heq_int : ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient (u i) y‖ ^ 2 =
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖g i y‖ ^ 2 :=
        integral_congr_ae ((hu_grad_ae i).mono fun y hy ↦ by dsimp only; rw [hy])
      rw [heq_int]
      have hsub_eq : ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖g i y‖ ^ 2 =
          ∫ y in B₂, ‖g i y‖ ^ 2 := by
        rw [← integral_indicator hB₂_open.measurableSet,
          ← integral_indicator Ω.isOpen.measurableSet]
        congr 1
        ext y
        by_cases hyΩ : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        · by_cases hyB : y ∈ Metric.ball (x i) r
          · simp [B₂, hyΩ, hyB]
          · simp [B₂, hyΩ, hyB, hg_zero_outside i y hyB]
        · simp [B₂, hyΩ]
      rw [hsub_eq]
      have hmono_int : ∫ y in B₂, ‖g i y‖ ^ 2 ≤
          ∫ _ in B₂, (3 * ((n : ℝ) + 1) / r) ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrableOn_const (hs := hB₂_fin)) ?_
        exact Filter.Eventually.of_forall fun y ↦
          pow_le_pow_left₀ (norm_nonneg _) (hg_bdd i y) 2
      simpa [Measure.real, mul_comm] using hmono_int
    have hvol_cmp : (1 / 3 : ℝ) * volume.real B₂ ≤ volume.real B₁ := by
      have h1 := volume_inter_ball_contraction hconv (hx_mem i) (r := r) hθ0 hθ1
      have htoR := ENNReal.toReal_mono hB₁_fin h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hθ0.le n)] at htoR
      have hθ_ge : (1 / 3 : ℝ) ≤ θ ^ n := pow_div_succ_ge_one_third hn
      calc (1 / 3 : ℝ) * volume.real B₂
          ≤ θ ^ n * volume.real B₂ :=
            mul_le_mul_of_nonneg_right hθ_ge ENNReal.toReal_nonneg
        _ ≤ volume.real B₁ := htoR
    have hval_pos : 0 < ‖W1p.value (u i)‖ ^ 2 := hB₁_pos.trans_le hval_ge
    refine ⟨hval_pos, ?_⟩
    have hn1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hcoeff : 3 * (3 * ((n : ℝ) + 1) / r) ^ 2 ≤ 108 * (n : ℝ) ^ 2 / r ^ 2 := by
      have heq1 : 3 * (3 * ((n : ℝ) + 1) / r) ^ 2 = 27 * ((n : ℝ) + 1) ^ 2 / r ^ 2 := by ring
      rw [heq1]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
    calc ‖W1p.gradient (u i)‖ ^ 2
        ≤ (3 * ((n : ℝ) + 1) / r) ^ 2 * volume.real B₂ := hgrad_le
      _ ≤ (3 * ((n : ℝ) + 1) / r) ^ 2 * (3 * volume.real B₁) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (3 * (3 * ((n : ℝ) + 1) / r) ^ 2) * volume.real B₁ := by ring
      _ ≤ (108 * (n : ℝ) ^ 2 / r ^ 2) * ‖W1p.value (u i)‖ ^ 2 :=
          mul_le_mul hcoeff hval_ge hB₁_pos.le (by positivity)
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval_sum : ∑ j : Fin (k + 1), c j • W1p.value (u j) = 0 := by
      have := congrArg (W1p.value (mu := volume) (Omega := Ω) (p := 2)) hc
      simpa [map_sum, map_smul] using this
    have hinner : ⟪W1p.value (u i), ∑ j : Fin (k + 1), c j • W1p.value (u j)⟫_ℝ = 0 := by
      rw [hval_sum, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single i] at hinner
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
      exact (mul_eq_zero.mp hinner).resolve_right (hu_rayleigh i).1.ne'
    · intro j _ hji
      rw [real_inner_smul_right, hval_ortho i j hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let W : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range u)
  have hfinW : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range u)
  have hdimW : Module.finrank ℝ W = k + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine neumannEigenvalue_le_of_finrank hdimW fun w hw _ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  have hval_sq : ‖W1p.value (∑ i : Fin (k + 1), c i • u i)‖ ^ 2 =
      ∑ i : Fin (k + 1), (c i) ^ 2 * ‖W1p.value (u i)‖ ^ 2 := by
    have hmap : W1p.value (∑ i : Fin (k + 1), c i • u i) =
        ∑ i : Fin (k + 1), c i • W1p.value (u i) := by
      simp
    rw [hmap, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, hval_ortho i j hji.symm, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hgrad_sq : ‖W1p.gradient (∑ i : Fin (k + 1), c i • u i)‖ ^ 2 =
      ∑ i : Fin (k + 1), (c i) ^ 2 * ‖W1p.gradient (u i)‖ ^ 2 := by
    have hmap : W1p.gradient (∑ i : Fin (k + 1), c i • u i) =
        ∑ i : Fin (k + 1), c i • W1p.gradient (u i) := by
      simp
    rw [hmap, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, hgrad_ortho i j hji.symm, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hgrad_sq, hval_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc (c i) ^ 2 * ‖W1p.gradient (u i)‖ ^ 2
      ≤ (c i) ^ 2 * ((108 * (n : ℝ) ^ 2 / r ^ 2) * ‖W1p.value (u i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hu_rayleigh i).2 (sq_nonneg _)
    _ = 108 * (n : ℝ) ^ 2 / r ^ 2 * ((c i) ^ 2 * ‖W1p.value (u i)‖ ^ 2) := by ring

private theorem dist_lt_dist_iff_inner_lt {n : ℕ} (x p q : EuclideanSpace ℝ (Fin n)) :
    dist x p < dist x q ↔ 2 * ⟪x, q - p⟫_ℝ < ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

private theorem dist_eq_dist_iff_inner_eq {n : ℕ} (x p q : EuclideanSpace ℝ (Fin n)) :
    dist x p = dist x q ↔ 2 * ⟪x, q - p⟫_ℝ = ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

private theorem volume_bisector_eq_zero {n : ℕ} {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    volume {x : EuclideanSpace ℝ (Fin n) | dist x p = dist x q} = 0 := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (innerSL ℝ (q - p)).toLinearMap
  let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (p + q)
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    AffineSubspace.mk' mid (LinearMap.ker L)
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : q ∈ S := by rw [htop]; trivial
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker] at hmem
    have hdiff : q -ᵥ mid = (1 / 2 : ℝ) • (q - p) := by
      rw [vsub_eq_sub]; dsimp only [mid]; rw [smul_add, smul_sub]; module
    rw [hdiff] at hmem
    change ⟪q - p, (1 / 2 : ℝ) • (q - p)⟫_ℝ = 0 at hmem
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hmem
    have hnorm0 : ‖q - p‖ = 0 := by
      have : ‖q - p‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    exact hpq (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hset_eq : {x : EuclideanSpace ℝ (Fin n) | dist x p = dist x q} = (S : Set _) := by
    ext x
    rw [Set.mem_ofPred_eq, dist_eq_dist_iff_inner_eq, SetLike.mem_coe, AffineSubspace.mem_mk',
      LinearMap.mem_ker]
    change 2 * ⟪x, q - p⟫_ℝ = ‖q‖ ^ 2 - ‖p‖ ^ 2 ↔ ⟪q - p, x -ᵥ mid⟫_ℝ = 0
    rw [vsub_eq_sub, inner_sub_right (q - p) x mid, real_inner_comm (q - p) x]
    have hmid_inner : ⟪q - p, mid⟫_ℝ = (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2 := by
      dsimp only [mid]
      rw [real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm p q]
      ring
    rw [hmid_inner]
    constructor <;> intro h <;> linarith
  rw [hset_eq]
  exact Measure.addHaar_affineSubspace volume S hS_ne_top

/-- Voronoi partition lower bound: if `Ω` is a nonempty bounded convex open domain in `ℝ^n`
(`1 ≤ n`) with no `2 R`-separated family of `k + 1` points (`R > 0`), then
`π^2 / (16 R^2) ≤ μ_k(Ω)`. -/
private theorem pi_sq_div_le_neumannEigenvalue_of_no_separated {n k : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {R : ℝ} (hR : 0 < R)
    (hno : ¬ ∃ x : Fin (k + 1) → EuclideanSpace ℝ (Fin n),
      (∀ i, x i ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      ∀ i j, i ≠ j → 2 * R ≤ dist (x i) (x j)) :
    Real.pi ^ 2 / (16 * R ^ 2) ≤ neumannEigenvalue Ω k := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ p : Fin m → EuclideanSpace ℝ (Fin n),
      (∀ i, p i ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      ∀ i j, i ≠ j → 2 * R ≤ dist (p i) (p j)
  have hP1 : P 1 := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨fun _ ↦ x₀, fun _ ↦ hx₀, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hex : ∃ m, ¬ P m := ⟨k + 1, hno⟩
  let M : ℕ := Nat.find hex
  have hnotPM : ¬ P M := Nat.find_spec hex
  have hM_le : M ≤ k + 1 := Nat.find_min' hex hno
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    push Not at hlt
    interval_cases M
    · exact hnotPM ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    · exact hnotPM hP1
  let m : ℕ := M - 1
  have hm1 : 1 ≤ m := by omega
  have hmk : m ≤ k := by omega
  have hm_lt : m < M := by omega
  have hPm : P m := of_not_not (Nat.find_min hex hm_lt)
  have hnotPm1 : ¬ P (m + 1) := by rwa [show m + 1 = M by omega]
  obtain ⟨p, hp_mem, hp_sep⟩ := hPm
  have hcover : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∃ i : Fin m, dist x (p i) < 2 * R := by
    intro x hx
    by_contra hfar
    push Not at hfar
    apply hnotPm1
    refine ⟨Fin.snoc p x, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hx
      · simpa using hp_mem j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro hij; exact absurd rfl hij
        · intro _; simpa using hfar j'
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro _; simpa [dist_comm] using hfar i'
        · intro hij
          have hij' : i' ≠ j' := fun h ↦ hij (by rw [h])
          simpa using hp_sep i' j' hij'
  let V : Fin m → Opens (EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
        ⋂ j ∈ Finset.univ.erase i, {x | dist x (p i) < dist x (p j)},
      Ω.isOpen.inter (isOpen_biInter_finset fun j _ ↦
        isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))⟩
  have hV_conv : ∀ i, Convex ℝ (V i : Set (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
    refine hconv.inter (convex_iInter fun j ↦ convex_iInter fun _ ↦ ?_)
    intro x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq, dist_lt_dist_iff_inner_lt] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * (2 * ⟪x, p j - p i⟫_ℝ) < a * (‖p j‖ ^ 2 - ‖p i‖ ^ 2) :=
        mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * (2 * ⟪y, p j - p i⟫_ℝ) ≤ b * (‖p j‖ ^ 2 - ‖p i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hy.le hb
      nlinarith
  have hV_ne : ∀ i, (V i : Set (EuclideanSpace ℝ (Fin n))).Nonempty := fun i ↦ by
    refine ⟨p i, hp_mem i, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq]
    intro j ⟨hji, _⟩
    rw [dist_self]
    linarith [hp_sep i j hji.symm]
  have hV_sub : ∀ i, V i ≤ Ω := fun i _ hx ↦ hx.1
  have hV_disj : ∀ i j, i ≠ j →
      volume ((V i : Set (EuclideanSpace ℝ (Fin n))) ∩ (V j : Set (EuclideanSpace ℝ (Fin n)))) =
        0 := by
    intro i j hij
    have hemp : (V i : Set (EuclideanSpace ℝ (Fin n))) ∩ (V j : Set (EuclideanSpace ℝ (Fin n))) =
        ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxi hxj
      have h1 : dist x (p i) < dist x (p j) := by
        have := hxi.2
        simp only [Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq] at this
        exact this j ⟨hij.symm, Finset.mem_univ j⟩
      have h2 : dist x (p j) < dist x (p i) := by
        have := hxj.2
        simp only [Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq] at this
        exact this i ⟨hij, Finset.mem_univ i⟩
      linarith
    rw [hemp, measure_empty]
  have hV_rem : volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      ⋃ i, (V i : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    let B : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ i : Fin m, ⋃ j ∈ Finset.univ.erase i, {x | dist x (p i) = dist x (p j)}
    have hsubB : (Ω : Set (EuclideanSpace ℝ (Fin n))) \
        ⋃ i, (V i : Set (EuclideanSpace ℝ (Fin n))) ⊆ B := by
      intro x ⟨hxΩ, hxU⟩
      have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hm1⟩⟩
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i ↦ dist x (p i)) hne_fin
      have hnotV : x ∉ (V i₀ : Set (EuclideanSpace ℝ (Fin n))) :=
        fun h ↦ hxU (Set.mem_iUnion.mpr ⟨i₀, h⟩)
      have hexj : ∃ j ∈ Finset.univ.erase i₀, ¬ (dist x (p i₀) < dist x (p j)) := by
        by_contra hall
        push Not at hall
        apply hnotV
        refine ⟨hxΩ, ?_⟩
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact fun j hj ↦ hall j hj
      obtain ⟨j, hj, hle⟩ := hexj
      rw [not_lt] at hle
      have heq : dist x (p i₀) = dist x (p j) :=
        le_antisymm (hi₀_min j (Finset.mem_univ j)) hle
      exact Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion₂.mpr ⟨j, hj, heq⟩⟩
    refine measure_mono_null hsubB ?_
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hj ↦ ?_
    have hne_pq : p i ≠ p j := by
      intro heq
      have hsep := hp_sep i j (Finset.mem_erase.mp hj).1.symm
      rw [heq, dist_self] at hsep
      linarith
    exact volume_bisector_eq_zero hne_pq
  have hpart : IsMeasurePartition Ω V := ⟨hm1, hV_ne, hV_sub, hV_disj, hV_rem⟩
  have hKΩ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_valueL_of_convex hn hconv hb
  have hKV : ∀ i, IsCompactOperator (W1p.value (mu := volume) (Omega := V i) (p := 2)) := fun i ↦
    isCompactOperator_valueL_of_convex hn (hV_conv i) (hb.subset (hV_sub i))
  obtain ⟨i₀, hi₀⟩ := buser_exists_le_neumannEigenvalue hn hmk hne hb.measure_lt_top hKΩ hpart hKV
  have hdiam_le : Metric.diam (V i₀ : Set (EuclideanSpace ℝ (Fin n))) ≤ 4 * R := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    have hdist_lt : ∀ z ∈ (V i₀ : Set (EuclideanSpace ℝ (Fin n))), dist z (p i₀) < 2 * R := by
      intro z hz
      obtain ⟨j, hj⟩ := hcover z hz.1
      rcases eq_or_ne j i₀ with rfl | hji
      · exact hj
      · have hlt : dist z (p i₀) < dist z (p j) := by
          have := hz.2
          simp only [Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq] at this
          exact this j ⟨hji, Finset.mem_univ j⟩
        exact hlt.trans hj
    have htri := dist_triangle_right x y (p i₀)
    linarith [hdist_lt x hx, hdist_lt y hy]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdiam_pos : 0 < Metric.diam (V i₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    (V i₀).isOpen.diam_pos (hb.subset (hV_sub i₀)) (hV_ne i₀).choose_spec
  have hpw := payne_weinberger_neumannEigenvalue_one_ge hn (hV_ne i₀) (hV_conv i₀)
    (hb.subset (hV_sub i₀))
  have hsq : Metric.diam (V i₀ : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤ 16 * R ^ 2 := by
    calc Metric.diam (V i₀ : Set (EuclideanSpace ℝ (Fin n))) ^ 2
        ≤ (4 * R) ^ 2 := pow_le_pow_left₀ hdiam_pos.le hdiam_le 2
      _ = 16 * R ^ 2 := by ring
  calc Real.pi ^ 2 / (16 * R ^ 2)
      ≤ Real.pi ^ 2 / Metric.diam (V i₀ : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hdiam_pos) hsq
    _ ≤ neumannEigenvalue (V i₀) 1 := hpw
    _ ≤ neumannEigenvalue Ω k := hi₀

end FunanoProofHelpers

/-! ### Section 2: Funano's Convex Domain Monotonicity Inequality and Corollaries -/

/-- **Funano's convex domain monotonicity inequality** (Funano, 2023): for any two nonempty
bounded convex open domains `Ω₁ ≤ Ω₂` in `ℝ^n` (`1 ≤ n`) and every index `k : ℕ`, the variational
Neumann eigenvalues satisfy `μ_k(Ω₂) ≤ 92^2 n^2 μ_k(Ω₁)`. -/
theorem funano_convex_domain_monotonicity {n : ℕ} (hn : 1 ≤ n)
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv₁ : Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin n))))
    (hconv₂ : Convex ℝ (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hb₂ : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hsub : Ω₁ ≤ Ω₂) (k : ℕ) :
    neumannEigenvalue Ω₂ k ≤ (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 * neumannEigenvalue Ω₁ k := by
  have hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n))).Nonempty := hne₁.mono hsub
  have hb₁ : IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin n))) := hb₂.subset hsub
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [neumannEigenvalue_zero_eq_zero hne₂ hb₂.measure_lt_top,
      neumannEigenvalue_zero_eq_zero hne₁ hb₁.measure_lt_top, mul_zero]
  · let S : Set ℝ :=
      {r : ℝ | 0 < r ∧ ∃ x : Fin (k + 1) → EuclideanSpace ℝ (Fin n),
        (∀ i, x i ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ i j, i ≠ j → 2 * r ≤ dist (x i) (x j)}
    have hS_ne : S.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hne₁
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Ω₁.isOpen x₀ hx₀
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      let δ : ℝ := ε / (2 * ((k : ℝ) + 1))
      have hδ : 0 < δ := by positivity
      let x : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ x₀ + ((i : ℝ) * δ) • e₀
      refine ⟨δ / 2, half_pos hδ, x, ?_, ?_⟩
      · intro i
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hi_lt : (i : ℝ) < (k : ℝ) + 1 := by exact_mod_cast i.isLt
        have hdist : ‖x i - x₀‖ = (i : ℝ) * δ := by
          dsimp only [x]
          rw [add_sub_cancel_left, norm_smul, he₀, mul_one,
            Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg i.val) hδ.le)]
        rw [hdist]
        calc (i : ℝ) * δ < ((k : ℝ) + 1) * δ := mul_lt_mul_of_pos_right hi_lt hδ
          _ = ε / 2 := by dsimp only [δ]; field_simp
          _ < ε := half_lt_self hε
      · intro i j hij
        rw [dist_eq_norm]
        have hdiff : x i - x j = (((i : ℝ) - (j : ℝ)) * δ) • e₀ := by
          dsimp only [x]; rw [add_sub_add_left_eq_sub, ← sub_smul]; ring_nf
        rw [hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        have hne_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
          rcases lt_or_gt_of_ne hne_nat with hlt | hgt
          · have hle : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
            have hleR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hle
            rw [abs_of_neg (by linarith)]; linarith
          · have hle : (j : ℕ) + 1 ≤ (i : ℕ) := hgt
            have hleR : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hle
            rw [abs_of_pos (by linarith)]; linarith
        linarith [mul_le_mul_of_nonneg_right habs hδ.le]
    have hS_bdd : BddAbove S := by
      refine ⟨Metric.diam (Ω₁ : Set (EuclideanSpace ℝ (Fin n))) / 2, ?_⟩
      rintro r ⟨_, x, hx_mem, hx_sep⟩
      let i0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
      let i1 : Fin (k + 1) := ⟨1, Nat.succ_lt_succ hk⟩
      have hne01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
      have h1 := hx_sep i0 i1 hne01
      have h2 := Metric.dist_le_diam_of_mem hb₁ (hx_mem i0) (hx_mem i1)
      linarith
    let r₀ : ℝ := sSup S
    have hr₀_pos : 0 < r₀ := by
      obtain ⟨r₁, hr₁S⟩ := hS_ne
      exact hr₁S.1.trans_le (le_csSup hS_bdd hr₁S)
    have hex_half : ∃ r ∈ S, r₀ / 2 < r :=
      (lt_csSup_iff hS_bdd hS_ne).mp (half_lt_self hr₀_pos)
    obtain ⟨r₁, ⟨_, x, hx_mem, hx_sep⟩, hr₁_gt⟩ := hex_half
    have hupper : neumannEigenvalue Ω₂ k ≤ 108 * (n : ℝ) ^ 2 / (r₀ / 2) ^ 2 :=
      neumannEigenvalue_le_of_separated_points hn hconv₂ hb₂ (half_pos hr₀_pos) x
        (fun i ↦ hsub (hx_mem i)) (fun i j hij ↦ by linarith [hx_sep i j hij])
    have hno_two : ¬ ∃ x : Fin (k + 1) → EuclideanSpace ℝ (Fin n),
        (∀ i, x i ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ i j, i ≠ j → 2 * (2 * r₀) ≤ dist (x i) (x j) := by
      rintro ⟨y, hy_mem, hy_sep⟩
      have hmem : 2 * r₀ ∈ S := ⟨by linarith, y, hy_mem, hy_sep⟩
      linarith [le_csSup hS_bdd hmem]
    have hlower : Real.pi ^ 2 / (16 * (2 * r₀) ^ 2) ≤ neumannEigenvalue Ω₁ k :=
      pi_sq_div_le_neumannEigenvalue_of_no_separated hn hne₁ hconv₁ hb₁
        (by linarith) hno_two
    have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three]
    have hlow_9 : 9 / (64 * r₀ ^ 2) ≤ neumannEigenvalue Ω₁ k := by
      have h64 : 16 * (2 * r₀) ^ 2 = 64 * r₀ ^ 2 := by ring
      rw [h64] at hlower
      exact (div_le_div_of_nonneg_right hpi_sq (by positivity)).trans hlower
    have hupp_eq : 108 * (n : ℝ) ^ 2 / (r₀ / 2) ^ 2 =
        3072 * (n : ℝ) ^ 2 * (9 / (64 * r₀ ^ 2)) := by
      field_simp [hr₀_pos.ne']
      ring
    have hmu1_nn : 0 ≤ neumannEigenvalue Ω₁ k := neumannEigenvalue_nonneg Ω₁ k
    calc neumannEigenvalue Ω₂ k
        ≤ 108 * (n : ℝ) ^ 2 / (r₀ / 2) ^ 2 := hupper
      _ = 3072 * (n : ℝ) ^ 2 * (9 / (64 * r₀ ^ 2)) := hupp_eq
      _ ≤ 3072 * (n : ℝ) ^ 2 * neumannEigenvalue Ω₁ k :=
          mul_le_mul_of_nonneg_left hlow_9 (by positivity)
      _ ≤ (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 * neumannEigenvalue Ω₁ k := by
          have hc : (3072 : ℝ) * (n : ℝ) ^ 2 ≤ (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
            have : (3072 : ℝ) ≤ (92 : ℝ) ^ 2 := by norm_num
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hc hmu1_nn

/-- Quotient form of Funano's convex domain monotonicity inequality:
`μ_k(Ω₂) / (92 n)^2 ≤ μ_k(Ω₁)` for nonempty bounded convex open domains `Ω₁ ≤ Ω₂` in `ℝ^n`
(`1 ≤ n`). -/
theorem funano_convex_domain_monotonicity_div_le {n : ℕ} (hn : 1 ≤ n)
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv₁ : Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin n))))
    (hconv₂ : Convex ℝ (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hb₂ : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hsub : Ω₁ ≤ Ω₂) (k : ℕ) :
    neumannEigenvalue Ω₂ k / (92 * (n : ℝ)) ^ 2 ≤ neumannEigenvalue Ω₁ k := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (92 * (n : ℝ)) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have hfun := funano_convex_domain_monotonicity hn hne₁ hconv₁ hconv₂ hb₂ hsub k
  linarith [show (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 * neumannEigenvalue Ω₁ k =
      neumannEigenvalue Ω₁ k * (92 * (n : ℝ)) ^ 2 by ring]

/-- Existence of a positive universal constant `c > 0` such that `μ_k(Ω₂) ≤ c n^2 μ_k(Ω₁)` for all
dimensions `n ≥ 1`, all nonempty bounded convex open inclusions `Ω₁ ≤ Ω₂` in `ℝ^n`, and all
indices `k : ℕ`. -/
theorem exists_universal_const_convex_domain_monotonicity :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))},
          (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
          Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin n))) →
          Convex ℝ (Ω₂ : Set (EuclideanSpace ℝ (Fin n))) →
          IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin n))) →
          Ω₁ ≤ Ω₂ →
          ∀ k : ℕ,
            neumannEigenvalue Ω₂ k ≤ c * (n : ℝ) ^ 2 * neumannEigenvalue Ω₁ k := by
  refine ⟨(92 : ℝ) ^ 2, by positivity, ?_⟩
  intro n hn Ω₁ Ω₂ hne₁ hconv₁ hconv₂ hb₂ hsub k
  exact funano_convex_domain_monotonicity hn hne₁ hconv₁ hconv₂ hb₂ hsub k

/-! ### Section 3: Unconditional One-Dimensional Convex Domain Monotonicity -/

/-- Every nonempty bounded convex open subset `Ω` of `ℝ^1` equals `intervalDomain a b` for some
real numbers `a < b`. -/
theorem eq_intervalDomain_of_convex {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :
    ∃ a b : ℝ, a < b ∧ Ω = intervalDomain a b := by
  let S : Set ℝ := lineEquiv ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 1)))
  have hmemS : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ Ω ↔ x 0 ∈ S := by
    intro x
    change x ∈ Ω ↔ lineEquiv (x 0) ∈ (Ω : Set _)
    rw [lineEquiv_ofLp_zero, SetLike.mem_coe]
  obtain ⟨x₀, hx₀⟩ := hne
  have hSne : S.Nonempty := ⟨x₀ 0, (hmemS x₀).mp hx₀⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  have hbound : ∀ t ∈ S, |t| ≤ R := by
    intro t ht
    have ht_ball := hR ht
    rw [Metric.mem_closedBall, dist_zero_right, lineEquiv.norm_map, Real.norm_eq_abs] at ht_ball
    exact ht_ball
  have hBddBelow : BddBelow S := ⟨-R, fun t ht ↦ neg_le_of_abs_le (hbound t ht)⟩
  have hBddAbove : BddAbove S := ⟨R, fun t ht ↦ le_of_abs_le (hbound t ht)⟩
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have hsub_Ioo : S ⊆ Set.Ioo a b := by
    intro t ht
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen (lineEquiv t) ht
    have hleft : t - r / 2 ∈ S := by
      apply hball
      rw [Metric.mem_ball, lineEquiv.dist_map, Real.dist_eq,
        show t - r / 2 - t = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hright : t + r / 2 ∈ S := by
      apply hball
      rw [Metric.mem_ball, lineEquiv.dist_map, Real.dist_eq,
        show t + r / 2 - t = r / 2 by ring, abs_of_pos (by linarith)]
      linarith
    exact ⟨lt_of_le_of_lt (csInf_le hBddBelow hleft) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hBddAbove hright)⟩
  have hab : a < b := by
    obtain ⟨t₀, ht₀⟩ := hSne
    exact (hsub_Ioo ht₀).1.trans (hsub_Ioo ht₀).2
  have hIoo_sub : Set.Ioo a b ⊆ S := by
    intro t ht
    obtain ⟨u, huS, hut⟩ := (csInf_lt_iff hBddBelow hSne).mp ht.1
    obtain ⟨v, hvS, htv⟩ := (lt_csSup_iff hBddAbove hSne).mp ht.2
    have huv : 0 < v - u := by linarith
    let w₁ : ℝ := (v - t) / (v - u)
    let w₂ : ℝ := (t - u) / (v - u)
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) huv.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) huv.le
    have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [huv.ne']; ring
    have hcomb := hconv huS hvS hw₁ hw₂ hwsum
    have heq : w₁ • lineEquiv u + w₂ • lineEquiv v = lineEquiv t := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp only [smul_eq_mul, w₁, w₂]
      field_simp [huv.ne']
      ring
    rwa [heq] at hcomb
  have hS_eq : S = Set.Ioo a b := Subset.antisymm hsub_Ioo hIoo_sub
  refine ⟨a, b, hab, ?_⟩
  apply Opens.ext
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, hmemS, hS_eq, mem_intervalDomain]

/-- Unconditional exact domain anti-monotonicity for variational Neumann eigenvalues on nonempty
bounded convex open subsets of `ℝ^1`: if `Ω₁ ≤ Ω₂` are convex open domains in `ℝ^1` with `Ω₁`
nonempty and `Ω₂` bounded, then `μ_k(Ω₂) ≤ μ_k(Ω₁)` for every `k : ℕ` under standard Lean
axioms. -/
theorem neumannEigenvalue_anti_of_convex_dim_one
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 1))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty)
    (hconv₁ : Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))))
    (hconv₂ : Convex ℝ (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))))
    (hb₂ : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))))
    (hsub : Ω₁ ≤ Ω₂) (k : ℕ) :
    neumannEigenvalue Ω₂ k ≤ neumannEigenvalue Ω₁ k := by
  have hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := hne₁.mono hsub
  have hb₁ : IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))) := hb₂.subset hsub
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := eq_intervalDomain_of_convex hne₁ hconv₁ hb₁
  obtain ⟨a₂, b₂, hab₂, rfl⟩ := eq_intervalDomain_of_convex hne₂ hconv₂ hb₂
  have ha : a₂ ≤ a₁ := by
    by_contra hlt
    push Not at hlt
    have hm1 : lineEquiv ((a₁ + min b₁ a₂) / 2) ∈ intervalDomain a₁ b₁ := by
      rw [mem_intervalDomain, lineEquiv_apply_zero, Set.mem_Ioo]
      exact ⟨by linarith [lt_min hab₁ hlt], by linarith [min_le_left b₁ a₂]⟩
    have hm2 : lineEquiv ((a₁ + min b₁ a₂) / 2) ∈ intervalDomain a₂ b₂ := hsub hm1
    rw [mem_intervalDomain, lineEquiv_apply_zero, Set.mem_Ioo] at hm2
    linarith [min_le_right b₁ a₂, hm2.1]
  have hb : b₁ ≤ b₂ := by
    by_contra hlt
    push Not at hlt
    have hm1 : lineEquiv ((max a₁ b₂ + b₁) / 2) ∈ intervalDomain a₁ b₁ := by
      rw [mem_intervalDomain, lineEquiv_apply_zero, Set.mem_Ioo]
      exact ⟨by linarith [le_max_left a₁ b₂], by linarith [max_lt hab₁ hlt]⟩
    have hm2 : lineEquiv ((max a₁ b₂ + b₁) / 2) ∈ intervalDomain a₂ b₂ := hsub hm1
    rw [mem_intervalDomain, lineEquiv_apply_zero, Set.mem_Ioo] at hm2
    linarith [le_max_right a₁ b₂, hm2.2]
  have hlen₁ : 0 < b₁ - a₁ := sub_pos.mpr hab₁
  have hlen_le : b₁ - a₁ ≤ b₂ - a₂ := by linarith
  rw [neumannEigenvalue_intervalDomain hab₂ k, neumannEigenvalue_intervalDomain hab₁ k]
  have hdiv : (k : ℝ) * Real.pi / (b₂ - a₂) ≤ (k : ℝ) * Real.pi / (b₁ - a₁) :=
    div_le_div_of_nonneg_left (by positivity) hlen₁ hlen_le
  exact pow_le_pow_left₀ (by positivity) hdiv 2

/-- Unconditional one-dimensional specialization of Funano's convex domain monotonicity bound
under standard Lean axioms: `μ_k(Ω₂) ≤ 92^2 * 1^2 * μ_k(Ω₁)`. -/
theorem convex_domain_monotonicity_dim_one
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 1))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty)
    (hconv₁ : Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))))
    (hconv₂ : Convex ℝ (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))))
    (hb₂ : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))))
    (hsub : Ω₁ ≤ Ω₂) (k : ℕ) :
    neumannEigenvalue Ω₂ k ≤
      (92 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * neumannEigenvalue Ω₁ k := by
  have hanti := neumannEigenvalue_anti_of_convex_dim_one hne₁ hconv₁ hconv₂ hb₂ hsub k
  have hnn : 0 ≤ neumannEigenvalue Ω₁ k := neumannEigenvalue_nonneg Ω₁ k
  have hmul : neumannEigenvalue Ω₁ k ≤
      (92 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * neumannEigenvalue Ω₁ k := by
    have hc : (1 : ℝ) ≤ (92 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 := by norm_num
    nlinarith
  exact hanti.trans hmul

/-! ### Section 4: Non-Convex Subdomain Sharpness Counterexample -/

/-- Hypothesis-sharpness of subdomain convexity in Funano's domain monotonicity theorem: there
exist open domains `Ω₁ ≤ Ω₂` in `ℝ^1` with `Ω₁` nonempty, `Ω₂` convex and bounded, and `Ω₁` not
convex, such that for every real constant `C : ℝ`, `¬ (μ_1(Ω₂) ≤ C * μ_1(Ω₁))`. -/
theorem exists_nonconvex_not_domain_monotonicity :
    ∃ Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 1)),
      (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      Convex ℝ (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Ω₁ ≤ Ω₂ ∧
      ¬ Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ∀ C : ℝ, ¬ (neumannEigenvalue Ω₂ 1 ≤ C * neumannEigenvalue Ω₁ 1) := by
  let U := intervalDomain (-2) (-1)
  let V := intervalDomain 1 2
  let Ω₁ := U ⊔ V
  let Ω₂ := intervalDomain (-2) 2
  have hneU : (U : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalDomain_iff.mpr (by norm_num)
  have hneV : (V : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalDomain_iff.mpr (by norm_num)
  have hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    hneU.mono Set.subset_union_left
  have hconv₂ : Convex ℝ (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))) := convex_intervalDomain (-2) 2
  have hb₂ : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_intervalDomain
  have hsub : Ω₁ ≤ Ω₂ := by
    refine sup_le ?_ ?_
    · intro x hx
      dsimp only [U, Ω₂] at hx ⊢
      rw [mem_intervalDomain, Set.mem_Ioo] at hx ⊢
      exact ⟨hx.1, by linarith [hx.2]⟩
    · intro x hx
      dsimp only [V, Ω₂] at hx ⊢
      rw [mem_intervalDomain, Set.mem_Ioo] at hx ⊢
      exact ⟨by linarith [hx.1], hx.2⟩
  have hnotconv₁ : ¬ Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro hconv
    let x := lineEquiv (-3 / 2)
    let y := lineEquiv (3 / 2)
    have hx : x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))) :=
      Or.inl (by simp [U, x, mem_intervalDomain, lineEquiv_apply_zero]; norm_num)
    have hy : y ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))) :=
      Or.inr (by simp [V, y, mem_intervalDomain, lineEquiv_apply_zero]; norm_num)
    have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h0 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, y, lineEquiv_apply_zero]
      ring
    rcases hmid with hU | hV
    · rw [SetLike.mem_coe, mem_intervalDomain, Set.mem_Ioo, h0] at hU; linarith
    · rw [SetLike.mem_coe, mem_intervalDomain, Set.mem_Ioo, h0] at hV; linarith
  have hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin 1)))
      (V : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    rw [SetLike.mem_coe, mem_intervalDomain, Set.mem_Ioo] at hxU hxV
    linarith
  have hfinU : volume (U : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ :=
    isBounded_intervalDomain.measure_lt_top
  have hfinV : volume (V : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ :=
    isBounded_intervalDomain.measure_lt_top
  have hmu₁ : neumannEigenvalue Ω₁ 1 = 0 :=
    neumannEigenvalue_one_sup_eq_zero_of_disjoint hdisj hneU hneV hfinU hfinV
  have hmu₂ : 0 < neumannEigenvalue Ω₂ 1 := by
    rw [neumannEigenvalue_intervalDomain (by norm_num : (-2 : ℝ) < 2) 1]
    positivity
  refine ⟨Ω₁, Ω₂, hne₁, hconv₂, hb₂, hsub, hnotconv₁, fun C hle ↦ ?_⟩
  rw [hmu₁, mul_zero] at hle
  linarith

end PaperLib.Spectral
