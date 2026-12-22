module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.Capacity
public import PaperLib.Geometry.Convex.InradiusPerimeter
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.CapacityScaling
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Whole-Space Dirichlet 2-Capacity, Ellipsoids, and Balls

Quantitative whole-space Dirichlet $2$-capacity (`MeasureTheory.dirichletCapacity ... ⊤`) on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), principally for $d \ge 3$, under standard Lean
axioms.

## Main declarations

* `MeasureTheory.ellipsoidCapacityIntegral`, `MeasureTheory.ellipsoidCapacityIntegral_def`,
  `MeasureTheory.integrableOn_ellipsoidCapacity`, `MeasureTheory.ellipsoidCapacityIntegral_pos`,
  `MeasureTheory.ellipsoidCapacityIntegral_one`: elliptic capacity integral $I(a)$ and unit case.
* `MeasureTheory.dirichletCapacity_lt_top_of_isBounded`,
  `MeasureTheory.dirichletCapacity_top_image_affineIsometryEquiv`,
  `MeasureTheory.dirichletCapacity_top_smul`: finiteness, rigid-motion invariance, scaling.
* `MeasureTheory.dirichletCapacity_closedBall_one_top`,
  `MeasureTheory.dirichletCapacity_closedBall_top`,
  `MeasureTheory.four_mul_pi_div_gamma_eq_newtonianUnitCap`: ball capacities and Gamma identity.
* `MeasureTheory.dirichletCapacity_closedEllipsoid`: capacity of axis-aligned closed ellipsoids.

## References

* Michiel van den Berg, Andrea Malchiodi, *On some variational problems involving capacity,
  torsional rigidity, perimeter and measure*, arXiv:2109.04915 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace NNReal
  RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Ellipsoid Capacity Integral -/

section EllipsoidIntegral

/-- Elliptic capacity integral $I(a) = \int_0^\infty \prod_{i=1}^d (a_i^2 + t)^{-1/2}\,dt$ for
an axis-aligned ellipsoid with semi-axes `a : Fin d → ℝ`. -/
def ellipsoidCapacityIntegral {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (∏ i, (a i ^ 2 + t)) ^ (-(1 / 2 : ℝ))

/-- Unfolding identity for `MeasureTheory.ellipsoidCapacityIntegral`. -/
theorem ellipsoidCapacityIntegral_def {d : ℕ} (a : Fin d → ℝ) :
    ellipsoidCapacityIntegral a =
      ∫ t in Set.Ioi (0 : ℝ), (∏ i, (a i ^ 2 + t)) ^ (-(1 / 2 : ℝ)) := by
  rw [ellipsoidCapacityIntegral]

private def ellipsoidIntegrand {d : ℕ} (a : Fin d → ℝ) (t : ℝ) : ℝ :=
  (∏ i : Fin d, (a i ^ 2 + t)) ^ (-(1 / 2 : ℝ))

private lemma ellipsoidIntegrand_pos {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {t : ℝ} (ht : 0 ≤ t) : 0 < ellipsoidIntegrand a t :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ by linarith [sq_pos_of_pos (ha i)]) _

private lemma ellipsoidIntegrand_le_rpow {d : ℕ} (a : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    ellipsoidIntegrand a t ≤ t ^ (-(d : ℝ) / 2) := by
  refine (Real.rpow_le_rpow_of_nonpos (pow_pos ht d) ((by simp : t ^ d = ∏ _i : Fin d, t).trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ ht.le) fun i _ ↦ by linarith [sq_nonneg (a i)]))
    (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    show (d : ℝ) * -(1 / 2 : ℝ) = -(d : ℝ) / 2 by ring]

private lemma continuousOn_ellipsoidIntegrand {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    ContinuousOn (ellipsoidIntegrand a) (Set.Ici 0) := by
  refine ContinuousOn.rpow_const ?_ fun t ht ↦ Or.inl
    (Finset.prod_pos fun i _ ↦ by linarith [sq_pos_of_pos (ha i), ht.out]).ne'
  rw [show (fun t : ℝ ↦ ∏ i : Fin d, (a i ^ 2 + t)) = ∏ i : Fin d, fun t ↦ a i ^ 2 + t by
    ext; simp]
  exact Finset.prod_induction _ (fun g : ℝ → ℝ ↦ ContinuousOn g (Set.Ici 0))
    (fun _ _ hg hh ↦ hg.mul hh) continuousOn_const fun _ _ ↦
    (continuous_const.add continuous_id).continuousOn

/-- For `3 ≤ d` and strictly positive semi-axes `a : Fin d → ℝ`, the ellipsoid capacity
integrand is integrable on `(0, ∞)`. -/
theorem integrableOn_ellipsoidCapacity {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun t : ℝ ↦ (∏ i, (a i ^ 2 + t)) ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
  have hIoc := ((continuousOn_ellipsoidIntegrand ha).mono
    (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)).integrableOn_Icc
    (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hIoi : IntegrableOn (ellipsoidIntegrand a) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) one_pos).mono'
      ((Measurable.aestronglyMeasurable ((Finset.measurable_prod _ fun _ _ ↦
        measurable_const.add measurable_id).pow_const _)).restrict)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (ellipsoidIntegrand_pos ha (zero_lt_one.trans ht).le).le]
        exact ellipsoidIntegrand_le_rpow a (zero_lt_one.trans ht))
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

/-- Strict positivity of `MeasureTheory.ellipsoidCapacityIntegral` for `3 ≤ d` and strictly
positive semi-axes. -/
theorem ellipsoidCapacityIntegral_pos {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) : 0 < ellipsoidCapacityIntegral a := by
  rw [ellipsoidCapacityIntegral_def]
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (ellipsoidIntegrand_pos ha ht.le).le)
    (integrableOn_ellipsoidCapacity hd ha)).2
    ((isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩).trans_le
      (measure_mono fun t ht ↦ ⟨(ellipsoidIntegrand_pos ha ht.le).ne', ht⟩))

/-- Exact evaluation of `MeasureTheory.ellipsoidCapacityIntegral` on the unit sphere `a = 1`. -/
theorem ellipsoidCapacityIntegral_one {d : ℕ} (hd : 3 ≤ d) :
    ellipsoidCapacityIntegral (fun _ : Fin d ↦ (1 : ℝ)) = 2 / ((d : ℝ) - 2) := by
  rw [ellipsoidCapacityIntegral_def]; have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let F : ℝ → ℝ := fun t ↦ -(2 / ((d : ℝ) - 2)) * (1 + t) ^ (1 - (d : ℝ) / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((∏ _i : Fin d, ((1 : ℝ) ^ 2 + t)) ^ (-(1 / 2 : ℝ))) t := fun t ht ↦ by
    have ht1 : 0 < 1 + t := by linarith [ht.out]
    refine (((Real.hasDerivAt_rpow_const (Or.inl ht1.ne')).comp t
      ((hasDerivAt_id t).const_add 1)).const_mul (-(2 / ((d : ℝ) - 2)))).congr_deriv ?_
    simp only [one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht1.le,
      show (1 - (d : ℝ) / 2) - 1 = -(d : ℝ) / 2 by ring,
      show (d : ℝ) * -(1 / 2 : ℝ) = -(d : ℝ) / 2 by ring]
    field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht0 := (tendsto_rpow_neg_atTop (by linarith : 0 < (d : ℝ) / 2 - 1)).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
    simpa [F, mul_zero, Function.comp_def, add_comm,
      show -((d : ℝ) / 2 - 1) = 1 - (d : ℝ) / 2 by ring] using
        ht0.const_mul (-(2 / ((d : ℝ) - 2)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_ellipsoidCapacity hd (fun _ : Fin d ↦ zero_lt_one)) htend]; simp [F]

/-- Algebraic comparison between $4\pi^{d/2}/\Gamma((d-2)/2)$ and the Newtonian unit-ball
capacity constant $d(d-2)\omega_d$. -/
theorem four_mul_pi_div_gamma_eq_newtonianUnitCap {d : ℕ} (hd : 3 ≤ d) :
    4 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 2) / 2) =
      (d : ℝ) * ((d : ℝ) - 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩; have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos1 : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by linarith
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [measureReal_def, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]; simp
  have hG1 : Real.Gamma ((d : ℝ) / 2) = (((d : ℝ) - 2) / 2) * Real.Gamma (((d : ℝ) - 2) / 2) := by
    rw [show (d : ℝ) / 2 = ((d : ℝ) - 2) / 2 + 1 by ring, Real.Gamma_add_one hpos1.ne']
  have hG2 := Real.Gamma_add_one (by linarith : (d : ℝ) / 2 ≠ 0)
  have hpi : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  rw [hvol, hpi, hG2, hG1]
  field_simp [(Real.Gamma_pos_of_pos hpos1).ne', (by linarith : (d : ℝ) ≠ 0),
    (by linarith : (d : ℝ) - 2 ≠ 0)]; norm_num

end EllipsoidIntegral

/-! ### 2. Bounded Finiteness, Rigid-Motion Invariance, and Dilation Scaling -/

section BasicProperties

/-- Every bounded subset of $\mathbb{R}^d$ has finite whole-space Dirichlet $2$-capacity. -/
theorem dirichletCapacity_lt_top_of_isBounded {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K) :
    dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) K ⊤ < ⊤ := by
  obtain ⟨R, hKR⟩ := hK.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  exact ((dirichletCapacity_mono_left volume
    (hKR.trans (closedBall_subset_closedBall (le_max_left R 1))) ⊤).trans
    (dirichletCapacity_anti_right volume _ le_top)).trans_lt
    (dirichletCapacity_closedBall_lt_top volume 0 (lt_of_lt_of_le zero_lt_one (le_max_right R 1)))

/-- Whole-space Dirichlet $2$-capacity is invariant under affine isometries of $\mathbb{R}^d$. -/
theorem dirichletCapacity_top_image_affineIsometryEquiv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) (g '' K) ⊤ =
      dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) K ⊤ := by
  let L := g.linearIsometryEquiv
  have hg_eq : ∀ x, g x = L x + g 0 := fun x ↦ by
    simpa [L, vadd_eq_add, add_comm] using g.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
  have himg : g '' K = (· + g 0) '' (L '' K) := by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨L x, ⟨x, hx, rfl⟩, h ▸ (hg_eq x).symm⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h ▸ hg_eq x⟩⟩
  have hadd := TauCeti.Wiener.dirichletCapacity_image_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (g 0) (L '' K) ⊤
  have hlin := TauCeti.Wiener.dirichletCapacity_linearIsometryEquiv
    (volume : Measure (EuclideanSpace ℝ (Fin d))) L K ⊤
  rw [show (⟨(· + g 0) '' ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
      (Homeomorph.addRight (g 0)).isOpenMap _ isOpen_univ⟩ :
      Opens (EuclideanSpace ℝ (Fin d))) = ⊤ from by
    ext y; simp only [Opens.coe_mk, Opens.coe_top, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y - g 0, sub_add_cancel y (g 0)⟩⟩] at hadd
  rw [show (⟨L '' ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
      L.toHomeomorph.isOpenMap _ isOpen_univ⟩ : Opens (EuclideanSpace ℝ (Fin d))) = ⊤ from by
    ext y; simp, L.measurePreserving.map_eq] at hlin
  rw [himg, hadd, hlin]

/-- Positive dilation scaling of whole-space Dirichlet $2$-capacity in dimension $d \ge 2$. -/
theorem dirichletCapacity_top_smul {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) ((r • ·) '' K) ⊤ =
      ENNReal.ofReal (r ^ (d - 2)) *
        dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) K ⊤ := by
  have hsm := TauCeti.Wiener.dirichletCapacity_smul_set (n := d) hr K ⊤
  rw [show (⟨(r • ·) '' ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
      (Homeomorph.smulOfNeZero r hr.ne').isOpenMap _ isOpen_univ⟩ :
      Opens (EuclideanSpace ℝ (Fin d))) = ⊤ from by
    ext y; simp only [Opens.coe_mk, Opens.coe_top, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨r⁻¹ • y, smul_inv_smul₀ hr.ne' y⟩⟩,
    show r ^ ((d : ℝ) - 2) = r ^ (d - 2) from by
      rw [← Real.rpow_natCast, Nat.cast_sub hd]; norm_num] at hsm; exact hsm

end BasicProperties

/-! ### 3. Smooth Cutoffs, Product Divergence, Cauchy--Schwarz, and Harmonic Capacity Bounds -/

section Helpers

private lemma integrable_norm_fderiv_sq_testFun {d : ℕ}
    (v : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    Integrable (fun x ↦ ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) :=
  (((v.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_fderiv
    one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ).norm (g := (· ^ 2))
      (by norm_num) :
      HasCompactSupport (fun x ↦ ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2))

private lemma gradient_eq_zero_of_eqOn_open {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) {c : ℝ} (hc : ∀ y ∈ U, f y = c) : gradient f x = 0 := by
  simp [gradient, Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) hc)]

private lemma contDiff_ite_const_outside {d : ℕ} {K_in V_in : Set (EuclideanSpace ℝ (Fin d))}
    [DecidablePred (· ∈ K_in)] (hKin : IsCompact K_in) (hVin : IsOpen V_in) (hKV : K_in ⊆ V_in)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ∀ (n : ℕ) ⦃x⦄, x ∉ K_in → ContDiffAt ℝ n u x)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} (hgV : ∀ x ∈ V_in \ K_in, g (u x) = c) :
    ContDiff ℝ ∞ (fun x ↦ if x ∈ K_in then c else g (u x)) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_infty.2 fun n ↦ ?_
  by_cases hxV : x ∈ V_in
  · exact (contDiffAt_const (c := c)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (hVin.mem_nhds hxV) fun y hy ↦ by dsimp only; split_ifs with h; exacts [rfl, hgV y ⟨hy, h⟩])
  · have hxK : x ∉ K_in := fun h ↦ hxV (hKV h)
    exact ((hg.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt.comp x
      (hu n hxK)).congr_of_eventuallyEq (Filter.eventually_of_mem
        (hKin.isClosed.isOpen_compl.mem_nhds hxK)
        fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy)

private lemma exists_plateau_ramp_energy {ε : ℝ} (hε : 0 < ε) (hε4 : 4 * ε < 1) :
    ∃ (g H : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ H ∧ 0 ≤ C ∧
      C ≤ (1 - 4 * ε)⁻¹ ∧ (∀ t ≤ ε, g t = 0 ∧ H t = -C) ∧
      (∀ t, 1 - ε ≤ t → g t = 1 ∧ H t = 0) ∧ (∀ t, HasDerivAt H (deriv g t ^ 2) t) ∧
      (∀ t ∈ Set.Icc (2 * ε) (1 - 2 * ε), 1 ≤ deriv g t) := by
  obtain ⟨ψ, hψc, hψnn, hψle, hψ0, hψ1, hJ⟩ :=
    TauCeti.exists_contDiff_plateau (a := ε) (b := 1 - ε) hε
  set J := ∫ r in ε..(1 - ε), ψ r; have hJ_pos : 0 < J := by linarith
  let g : ℝ → ℝ := fun t ↦ J⁻¹ * ∫ s in ε..t, ψ s
  have hderiv : ∀ t, HasDerivAt g (J⁻¹ * ψ t) t :=
    fun t ↦ ((hψc.continuous.integral_hasStrictDerivAt ε t).hasDerivAt).const_mul J⁻¹
  have hg_der : deriv g = fun t ↦ J⁻¹ * ψ t := funext fun t ↦ (hderiv t).deriv
  have hg_cd : ContDiff ℝ ∞ g := contDiff_infty_iff_deriv.2
    ⟨fun t ↦ (hderiv t).differentiableAt, hg_der ▸ contDiff_const.mul hψc⟩
  have hg0 : ∀ t ≤ ε, g t = 0 := fun t ht ↦ by
    simp [g, intervalIntegral.integral_congr (a := ε) (b := t) (g := fun _ ↦ (0 : ℝ))
      fun s hs ↦ hψ0 s fun h ↦ absurd (Set.uIcc_of_ge ht ▸ hs).2 (not_le.2 h.1)]
  have hg1 : ∀ t, 1 - ε ≤ t → g t = 1 := fun t ht ↦ by
    have hs : ∫ s in ε..t, ψ s = J := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hψc.continuous.intervalIntegrable ε _) (hψc.continuous.intervalIntegrable _ t),
        intervalIntegral.integral_congr (a := 1 - ε) (b := t) (g := fun _ ↦ (0 : ℝ))
          fun s hs ↦ hψ0 s fun h ↦ absurd (Set.uIcc_of_le ht ▸ hs).1 (not_le.2 h.2),
        intervalIntegral.integral_zero, add_zero]
    simp [g, hs, inv_mul_cancel₀ hJ_pos.ne']
  have hf_cd : ContDiff ℝ ∞ (fun s ↦ (J⁻¹ * ψ s) ^ 2) := (contDiff_const.mul hψc).pow 2
  let H : ℝ → ℝ := fun t ↦ ∫ s in (1 : ℝ)..t, (J⁻¹ * ψ s) ^ 2
  have hH_deriv : ∀ t, HasDerivAt H (deriv g t ^ 2) t := fun t ↦ by
    rw [hg_der]; exact (hf_cd.continuous.integral_hasStrictDerivAt 1 t).hasDerivAt
  have hH_cd : ContDiff ℝ ∞ H := contDiff_infty_iff_deriv.2
    ⟨fun t ↦ (hH_deriv t).differentiableAt,
      by rw [funext fun t ↦ (hH_deriv t).deriv, hg_der]; exact hf_cd⟩
  set C : ℝ := ∫ s in ε..(1 : ℝ), (J⁻¹ * ψ s) ^ 2
  have hC_le : C ≤ (1 - 4 * ε)⁻¹ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : ε ≤ 1)
      (hf_cd.continuous.intervalIntegrable (μ := volume) _ _)
      (((continuous_const (y := (1 - 4 * ε)⁻¹)).mul ((continuous_const (y := J⁻¹)).mul
        hψc.continuous)).intervalIntegrable (μ := volume) _ _)
      fun s _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (inv_nonneg.2 hJ_pos.le)
          (hψle s)).trans (inv_anti₀ (by linarith : (0 : ℝ) < 1 - 4 * ε) (by linarith)))
          (mul_nonneg (inv_nonneg.2 hJ_pos.le) (hψnn s))
    simp only [Pi.mul_apply] at h1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) ((continuous_const.mul hψc.continuous).intervalIntegrable _ _),
      hg1 1 (by linarith), hg0 ε le_rfl, sub_zero, mul_one] at h1
    exact h1
  refine ⟨g, H, C, hg_cd, hH_cd, intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
    sq_nonneg _, hC_le, fun t ht ↦ ⟨hg0 t ht, ?_⟩, fun t ht ↦ ⟨hg1 t ht, ?_⟩, hH_deriv,
    fun t ht ↦ ?_⟩
  · have hz : ∫ s in ε..t, (J⁻¹ * ψ s) ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (a := ε) (b := t) (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        simp [hψ0 s fun h ↦ absurd (Set.uIcc_of_ge ht ▸ hs).2 (not_le.2 h.1)],
        intervalIntegral.integral_zero]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf_cd.continuous.intervalIntegrable (μ := volume) 1 ε)
      (hf_cd.continuous.intervalIntegrable (μ := volume) ε t)
    rw [hz, add_zero] at hadd; dsimp only [H, C]; rw [← hadd, intervalIntegral.integral_symm]
  · rw [show H t = ∫ s in (1 : ℝ)..t, (0 : ℝ) from intervalIntegral.integral_congr fun s hs ↦ by
      rcases Set.mem_uIcc.1 hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp [hψ0 s fun h ↦ absurd (by linarith : 1 - ε ≤ s) (not_le.2 h.2)],
      intervalIntegral.integral_zero]
  · have hJ_le : J ≤ 1 - 2 * ε := (intervalIntegral.integral_mono_on (by linarith)
      (hψc.continuous.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      fun r _ ↦ hψle r).trans_eq (by simp; ring)
    rw [hg_der]; dsimp only; rw [hψ1 t (by constructor <;> linarith [ht.1, ht.2]), mul_one]
    exact (one_le_inv₀ hJ_pos).2 (by linarith)

private lemma fderivDivergence_smul_eq {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) : fderivDivergence
      (fun y ↦ φ y • F y) x = ⟪gradient φ x, F x⟫_ℝ + φ x * fderivDivergence F x := by
  have hterm : ∀ j : Fin d, fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
      fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j +
        φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    have hFj : HasFDerivAt (fun y ↦ F y j)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).comp (fderiv ℝ F x)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).hasFDerivAt.comp x
        hF.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [show (fun y ↦ (φ y • F y) j) = fun y ↦ φ y * F y j from rfl,
      (hφ.hasFDerivAt.fun_mul hFj).fderiv, hFj.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := inner_gradient_left (f := φ) (x := x) (y := EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right] at h
  rw [show gradient φ x j = fderiv ℝ φ x (EuclideanSpace.single j 1) by simpa using h,
    RCLike.inner_apply, conj_trivial]; ring

private lemma continuous_fderivDivergence {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [show fderivDivergence F = ∑ j : Fin d,
      fun x ↦ fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) by
    ext x; simp [fderivDivergence_apply]]
  exact Finset.sum_induction _ Continuous (fun _ _ hg hh ↦ hg.add hh) continuous_const fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).contDiff.comp hF).continuous_fderiv
      one_ne_zero).clm_apply continuous_const

private lemma cauchy_schwarz_setIntegral_sq {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) s volume)
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) s volume)
    (hfg : IntegrableOn (fun x ↦ ⟪f x, g x⟫_ℝ) s volume) {A B C : ℝ}
    (hA : ∫ x in s, ‖f x‖ ^ 2 ≤ A) (hB : ∫ x in s, ‖g x‖ ^ 2 ≤ B)
    (hC : C ≤ ∫ x in s, ⟪f x, g x⟫_ℝ) (hC_pos : 0 < C) : C ^ 2 ≤ A * B := by
  set b := ∫ x in s, ‖g x‖ ^ 2; set a := ∫ x in s, ‖f x‖ ^ 2; set c := ∫ x in s, ⟪f x, g x⟫_ℝ
  have hb_nn : 0 ≤ b := setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ a - 2 * t * c + t ^ 2 * b := fun t ↦ by
    have hnn := setIntegral_nonneg (μ := volume) hs (fun x _ ↦ sq_nonneg ‖f x - t • g x‖)
    have hsub : IntegrableOn (fun x ↦ ‖f x‖ ^ 2 - 2 * t * ⟪f x, g x⟫_ℝ) s volume :=
      hf.sub (hfg.const_mul (2 * t))
    have heq : (fun x ↦ ‖f x - t • g x‖ ^ 2) =
        fun x ↦ (‖f x‖ ^ 2 - 2 * t * ⟪f x, g x⟫_ℝ) + t ^ 2 * ‖g x‖ ^ 2 := by
      ext x; rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring
    rw [heq, MeasureTheory.integral_add hsub (hg.const_mul (t ^ 2)),
      MeasureTheory.integral_sub (f := fun x ↦ ‖f x‖ ^ 2)
        (g := fun x ↦ 2 * t * ⟪f x, g x⟫_ℝ) hf (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn; linarith
  rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
  · have hq := hquad (a / (2 * c) + 1)
    have : 2 * (a / (2 * c) + 1) * c = a + 2 * c := by field_simp [(hC_pos.trans_le hC).ne']
    rw [← hb0, mul_zero, add_zero] at hq; linarith
  · have hq := hquad (c / b)
    rw [show a - 2 * (c / b) * c + (c / b) ^ 2 * b = a - c ^ 2 / b by
      field_simp [hb_pos.ne']; ring] at hq
    exact (pow_le_pow_left₀ hC_pos.le hC 2).trans (((div_le_iff₀ hb_pos).mp (by linarith)).trans
      (mul_le_mul hA hB hb_nn ((setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _).trans hA)))

private lemma fderivDivergence_eventuallyEq {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : F =ᶠ[𝓝 x] G) :
    fderivDivergence F x = fderivDivergence G x := by
  simp only [fderivDivergence_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j 1)) (h.fun_comp (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)).fderiv_eq

private structure ExteriorHarmonic (d : ℕ) where
  K_in : Set (EuclideanSpace ℝ (Fin d))
  u : EuclideanSpace ℝ (Fin d) → ℝ
  gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  S : ℝ
  hKin : IsCompact K_in
  hu_diff : ∀ ⦃x⦄, x ∉ K_in → HasFDerivAt u (innerSL ℝ (gradU x)) x
  hg_at : ∀ (n : ℕ) ⦃x⦄, x ∉ K_in → ContDiffAt ℝ n gradU x
  hdiv : ∀ ⦃x⦄, x ∉ K_in → fderivDivergence gradU x = 0
  hu_nhd : ∀ ε > 0, ∃ V_in : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen V_in ∧ K_in ⊆ V_in ∧ ∀ x ∈ V_in \ K_in, 1 - ε ≤ u x
  hu_top : ∀ ε > 0, ∃ R₀ > 0, ∀ x, R₀ ≤ ‖x‖ → x ∉ K_in ∧ u x ≤ ε
  hS_pos : 0 < S
  hflux : Tendsto (fun R : ℝ ↦ ∫ y in sphere (0 : EuclideanSpace ℝ (Fin d)) R,
    ⟪-gradU y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[d - 1]) atTop (𝓝 S)

private lemma ExteriorHarmonic.contDiffAt_u {d : ℕ} (H : ExteriorHarmonic d) :
    ∀ (n : ℕ) ⦃x⦄, x ∉ H.K_in → ContDiffAt ℝ n H.u x := fun n x hx ↦ by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨H.K_inᶜ, H.hKin.isClosed.isOpen_compl.mem_nhds hx,
      H.hKin.isClosed.isOpen_compl.continuousOn_iff.2 fun _ hy ↦ (H.hu_diff hy).continuousAt⟩
  | succ n _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun y ↦ innerSL ℝ (H.gradU y), ⟨H.K_inᶜ, H.hKin.isClosed.isOpen_compl.mem_nhds hx,
      fun _ hy ↦ H.hu_diff hy⟩, ((ContinuousLinearMap.contDiff
        (innerSL ℝ (E := EuclideanSpace ℝ (Fin d)))).contDiffAt).comp x (H.hg_at n hx)⟩

private lemma ExteriorHarmonic.cutoff_flux {d : ℕ} (hd : 1 ≤ d) (H : ExteriorHarmonic d)
    [DecidablePred (· ∈ H.K_in)] {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {V_in : Set (EuclideanSpace ℝ (Fin d))} (hVin : IsOpen V_in) (hKinV : H.K_in ⊆ V_in)
    (hfV : ∀ x ∈ V_in, f x = 0) {R₀ C : ℝ} (hR₀_pos : 0 < R₀)
    (hR₀K : ∀ x, R₀ ≤ ‖x‖ → x ∉ H.K_in) (hfR : ∀ x, R₀ ≤ ‖x‖ → f x = -C) :
    (∀ R > R₀, ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ⟪gradient f x, if x ∈ H.K_in then 0 else H.gradU x⟫_ℝ =
      C * ∫ y in sphere (0 : EuclideanSpace ℝ (Fin d)) R,
        ⟪-H.gradU y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[d - 1]) ∧
    Continuous (fun x ↦ ⟪gradient f x, if x ∈ H.K_in then 0 else H.gradU x⟫_ℝ) := by
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ if x ∈ H.K_in then 0 else f x • H.gradU x
  have hW0 : ∀ ⦃x⦄, x ∈ V_in → W =ᶠ[𝓝 x] fun _ ↦ 0 := fun x hxV ↦
    Filter.eventually_of_mem (hVin.mem_nhds hxV) fun y hy ↦ by
      dsimp [W]; split_ifs; exacts [rfl, by rw [hfV y hy, zero_smul]]
  have hWev : ∀ ⦃x⦄, x ∉ H.K_in → W =ᶠ[𝓝 x] fun y ↦ f y • H.gradU y := fun x hxK ↦
    Filter.eventually_of_mem (H.hKin.isClosed.isOpen_compl.mem_nhds hxK)
      fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have hW_cd : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hxV : x ∈ V_in
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (hW0 hxV)
    · exact ((hf_cd.contDiffAt).smul (H.hg_at 1 fun h ↦ hxV (hKinV h))).congr_of_eventuallyEq
        (hWev fun h ↦ hxV (hKinV h))
  have hdiv_eq : ∀ x, fderivDivergence W x =
      ⟪gradient f x, if x ∈ H.K_in then 0 else H.gradU x⟫_ℝ := fun x ↦ by
    by_cases hxV : x ∈ V_in
    · rw [fderivDivergence_eventuallyEq (hW0 hxV),
        show fderivDivergence (fun _ ↦ (0 : _)) x = 0 from by simp [fderivDivergence_apply],
        gradient_eq_zero_of_eqOn_open hVin hxV hfV, inner_zero_left]
    · have hxK : x ∉ H.K_in := fun h ↦ hxV (hKinV h)
      rw [fderivDivergence_eventuallyEq (hWev hxK),
        fderivDivergence_smul_eq ((hf_cd.differentiable one_ne_zero).differentiableAt)
          ((H.hg_at 1 hxK).differentiableAt one_ne_zero),
        H.hdiv hxK, mul_zero, add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hxK]
  refine ⟨fun R hR ↦ ?_, (continuous_fderivDivergence hW_cd).congr hdiv_eq⟩
  have hgg :=
    PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere hd 0 (hR₀_pos.trans hR)
      hW_cd.continuous.continuousOn hW_cd.contDiffOn
      ((continuous_fderivDivergence hW_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set ball_subset_closedBall)
  simp only [sub_zero] at hgg
  rw [← setIntegral_congr_fun measurableSet_ball fun x _ ↦ hdiv_eq x, hgg,
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ show ⟪W y, ‖y‖⁻¹ • y⟫_ℝ =
      C * ⟪-H.gradU y, ‖y‖⁻¹ • y⟫_ℝ by
        have hn : R₀ ≤ ‖y‖ := (mem_sphere_zero_iff_norm.mp hy) ▸ hR.le
        dsimp [W]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hR₀K y hn)), hfR y hn]
        simp only [neg_smul, inner_neg_left, inner_smul_left, RCLike.conj_to_real]; ring,
    integral_const_mul]

private lemma exists_testFunction_harmonic_energy {d : ℕ} (hd : 1 ≤ d) (H : ExteriorHarmonic d)
    {ε : ℝ} (hε : 0 < ε) (hε4 : 4 * ε < 1) :
    ∃ v : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ), (∀ x ∈ H.K_in, v x = 1) ∧
      (∀ x ∉ H.K_in, H.u x ∈ Set.Icc (2 * ε) (1 - 2 * ε) →
        ‖H.gradU x‖ ≤ ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖) ∧
      ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤ (1 - 4 * ε)⁻¹ * H.S := by
  classical
  obtain ⟨g, Φ, C, hg_cd, hΦ_cd, _, hC_le, h0, h1, hΦd, hg_mid⟩ :=
    exists_plateau_ramp_energy hε hε4
  obtain ⟨V_in, hVin_open, hKin_sub, hVin_ge⟩ := H.hu_nhd ε hε
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := H.hu_top ε hε
  let vFun : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if x ∈ H.K_in then 1 else g (H.u x)
  let v : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ⟨vFun, contDiff_ite_const_outside H.hKin hVin_open hKin_sub H.contDiffAt_u hg_cd
        fun y hy ↦ (h1 (H.u y) (hVin_ge y hy)).1,
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun x hx ↦ by
        by_contra hnot
        obtain ⟨hxK, hux⟩ := hR₀ x (not_le.mp (by simpa [mem_closedBall_zero_iff] using hnot)).le
        exact hx (by dsimp [vFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxK, (h0 _ hux).1]),
      (subset_univ _).trans (by simp)⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if x ∈ H.K_in then 0 else Φ (H.u x)
  have hf_cd : ContDiff ℝ 1 f := (contDiff_ite_const_outside H.hKin hVin_open hKin_sub
    H.contDiffAt_u hΦ_cd fun y hy ↦ (h1 (H.u y) (hVin_ge y hy)).2).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hvev : ∀ ⦃x⦄, x ∉ H.K_in → (v : _ → ℝ) =ᶠ[𝓝 x] fun y ↦ g (H.u y) := fun x hxK ↦
    Filter.eventually_of_mem (H.hKin.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have hnorm_eq : ∀ x, ‖fderiv ℝ (v : _ → ℝ) x‖ ^ 2 =
      ⟪gradient f x, if x ∈ H.K_in then 0 else H.gradU x⟫_ℝ := fun x ↦ by
    by_cases hxV : x ∈ V_in
    · have hv1 : (v : _ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
        (hVin_open.mem_nhds hxV) fun y hy ↦ by
          change vFun y = 1; dsimp [vFun]; split_ifs with hyK
          exacts [rfl, (h1 _ (hVin_ge y ⟨hy, hyK⟩)).1]
      rw [hv1.fderiv_eq, fderiv_const_apply, norm_zero, sq, mul_zero,
        gradient_eq_zero_of_eqOn_open hVin_open hxV fun y hy ↦ by
          dsimp [f]; split_ifs with hyK; exacts [rfl, (h1 (H.u y) (hVin_ge y ⟨hy, hyK⟩)).2],
        inner_zero_left]
    · have hxK : x ∉ H.K_in := fun h ↦ hxV (hKin_sub h)
      have hfev : f =ᶠ[𝓝 x] fun y ↦ Φ (H.u y) := Filter.eventually_of_mem
        (H.hKin.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h hy
      have hgrad_f : gradient f x = (deriv g (H.u x) ^ 2) • H.gradU x := by
        rw [gradient, hfev.fderiv_eq, show (fun y ↦ Φ (H.u y)) = Φ ∘ H.u from rfl,
          ((hΦd (H.u x)).comp_hasFDerivAt x (H.hu_diff hxK)).fderiv, map_smul]; congr 1
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply _
      have hfd_v := ((hg_cd.differentiable (by simp) (H.u x)).hasDerivAt).comp_hasFDerivAt
        x (H.hu_diff hxK)
      rw [(hvev hxK).fderiv_eq, show (fun y ↦ g (H.u y)) = g ∘ H.u from rfl, hfd_v.fderiv,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show ‖innerSL ℝ (H.gradU x)‖ = ‖H.gradU x‖ from
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map _,
        hgrad_f, ite_eq_right_iff.mpr fun h ↦ absurd h hxK, inner_smul_left,
        real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  have hflux_eq := (H.cutoff_flux hd hf_cd hVin_open hKin_sub
    (fun x hx ↦ by dsimp [f]; split_ifs with hxK; exacts [rfl, (h1 _ (hVin_ge x ⟨hx, hxK⟩)).2])
    hR₀_pos (fun x hx ↦ (hR₀ x hx).1) (fun x hx ↦ by
      dsimp [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hR₀ x hx).1,
        (h0 _ (hR₀ x hx).2).2])).1
  have henergy : ∫ x, ‖fderiv ℝ (v : _ → ℝ) x‖ ^ 2 = C * H.S := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨R₀ + 1, fun R hR ↦ by
      have hsupp : Function.support (fun x ↦ ‖fderiv ℝ (v : _ → ℝ) x‖ ^ 2) ⊆ ball 0 R :=
        fun x hx ↦ by
          rw [Function.mem_support] at hx; by_contra hnot
          have h0_nhd : (v : _ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
            ((isOpen_lt continuous_const continuous_norm).mem_nhds
              ((by linarith : R₀ < R).trans_le (not_lt.mp (by simpa using hnot))))
            fun y (hy : R₀ < ‖y‖) ↦ by
              obtain ⟨hyK, huy⟩ := hR₀ y hy.le
              change vFun y = 0; simp [vFun, hyK, (h0 (H.u y) huy).1]
          exact hx (by rw [h0_nhd.fderiv_eq]; simp)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          by by_contra h; exact hx (hsupp h),
        setIntegral_congr_fun measurableSet_ball fun x _ ↦ hnorm_eq x,
        hflux_eq R (by linarith)]⟩)) (H.hflux.const_mul C)
  refine ⟨v, fun x hx ↦ by change vFun x = 1; simp [vFun, hx], fun x hxK hux ↦ ?_,
    henergy.symm ▸ mul_le_mul_of_nonneg_right hC_le H.hS_pos.le⟩
  have hfd := ((hg_cd.differentiable (by simp) (H.u x)).hasDerivAt).comp_hasFDerivAt
    x (H.hu_diff hxK)
  rw [(hvev hxK).fderiv_eq, show (fun y ↦ g (H.u y)) = g ∘ H.u from rfl, hfd.fderiv, norm_smul,
    Real.norm_eq_abs, show ‖innerSL ℝ (H.gradU x)‖ = ‖H.gradU x‖ from
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map _]
  exact le_mul_of_one_le_left (norm_nonneg _) ((hg_mid (H.u x) hux).trans (le_abs_self _))

private lemma tendsto_one_sub_four_inv_mul_ge {C M : ℝ}
    (h : ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4), M ≤ (1 - 4 * η)⁻¹ * C) : M ≤ C := by
  have hc : ContinuousAt (fun η : ℝ ↦ (1 - 4 * η)⁻¹ * C) 0 :=
    ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀
      (by norm_num)).mul continuousAt_const
  exact ge_of_tendsto (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) h)

private lemma dirichletCapacity_lower_of_harmonic {d : ℕ} (hd : 1 ≤ d) (H : ExteriorHarmonic d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKin_sub : H.K_in ⊆ K)
    (hu_pos : ∀ ⦃x⦄, x ∉ H.K_in → 0 < H.u x) (hu_lt : ∀ ⦃x⦄, x ∉ K → H.u x < 1) :
    ENNReal.ofReal H.S ≤
      dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) K ⊤ := by
  classical
  rw [dirichletCapacity_def]; refine le_sInf fun c ⟨φ, hφ, hc⟩ ↦ ?_
  rw [hc, TauCeti.Wiener.setLIntegral_enorm_fderiv_sq_eq_ofReal_integral]
  refine ENNReal.ofReal_le_ofReal ?_
  set I_φ : ℝ := ∫ x, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2
  have hkey : ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ δ > 0,
      H.S ^ 2 ≤ ((1 + 2 * δ) ^ 2 * I_φ) * ((1 - 4 * η)⁻¹ * H.S) := fun η hη δ hδ ↦ by
    have hτ : (1 : ℝ) < (1 + 2 * δ) * ((1 + δ)⁻¹ - 0) := by
      rw [sub_zero, ← div_eq_mul_inv, one_lt_div (by linarith)]; linarith
    obtain ⟨μ, hμc, _, _, hμ0, hμ1, hμd, _⟩ :=
      TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le (inv_pos.2 (by linarith)) zero_le_one hτ
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - μ (φ x)
    let W : Set (EuclideanSpace ℝ (Fin d)) := {x | (1 + δ)⁻¹ < φ x}
    have hW_open : IsOpen W := isOpen_lt continuous_const φ.continuous
    have hKW : K ⊆ W := fun x hx ↦ (inv_lt_one_of_one_lt₀ (by linarith)).trans_le (hφ x hx)
    have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_const.sub hμc).comp φ.contDiff
    have hψ_cpt : HasCompactSupport ψ :=
      φ.hasCompactSupport.comp_left (g := fun t ↦ 1 - μ t) (by simp [hμ1 0 le_rfl])
    have hψ_one : ∀ x ∈ W, ψ x = 1 := fun x hx ↦ by simp [ψ, hμ0 _ (le_of_lt hx)]
    have hψ_grad : ∀ x, ‖gradient ψ x‖ ≤
        (1 + 2 * δ) * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ := fun x ↦ by
      have hder := ((contDiff_const (c := (1 : ℝ))).sub hμc |>.differentiable (by simp)
        (φ x)).hasDerivAt.comp_hasFDerivAt x (φ.contDiff.differentiable (by simp) x).hasFDerivAt
      have hdg : |deriv (fun t ↦ 1 - μ t) (φ x)| ≤ 1 + 2 * δ := by
        rw [show deriv (fun s ↦ 1 - μ s) (φ x) = -deriv μ (φ x) from
          ((hμc.differentiable (by simp) (φ x)).hasDerivAt.const_sub 1).deriv, abs_neg]
        exact hμd (φ x)
      rw [gradient, show ψ = (fun t ↦ 1 - μ t) ∘ φ from rfl, hder.fderiv,
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map, norm_smul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hdg (norm_nonneg _)
    set E_set := tsupport ψ \ W; have hE_cpt : IsCompact E_set := hψ_cpt.isCompact.diff hW_open
    have hE_meas := hE_cpt.measurableSet
    have hE_subKin : E_set ⊆ H.K_inᶜ := fun x hx hKx ↦ hx.2 (hKW (hKin_sub hKx))
    let gradU0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ if x ∈ H.K_in then 0 else H.gradU x
    obtain ⟨R₁, hR₁⟩ := (hψ_cpt.isCompact.union H.hKin).isBounded.subset_closedBall 0
    set R₀ := max R₁ 1 + 1
    have hfluxF := H.cutoff_flux hd
      ((hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).sub (contDiff_const (c := (1 : ℝ))))
      hW_open (hKin_sub.trans hKW) (fun x hx ↦ by simp [hψ_one x hx]) (R₀ := R₀) (C := 1)
      (by positivity) (fun x hx hKx ↦ (mem_closedBall_zero_iff.1 (hR₁ (Or.inr hKx))).not_gt
        (by linarith [le_max_left R₁ 1])) (fun x hx ↦ by
        have hnt : x ∉ tsupport ψ := fun h ↦
          (mem_closedBall_zero_iff.1 (hR₁ (Or.inl h))).not_gt (by linarith [le_max_left R₁ 1])
        simp [image_eq_zero_of_notMem_tsupport hnt])
    have hgrad_sub : ∀ x, gradient (fun y ↦ ψ y - 1) x = gradient ψ x := fun x ↦ by
      rw [gradient, show (fun y ↦ ψ y - 1) = fun y ↦ ψ y + (-1 : ℝ) from rfl,
        fderiv_add_const]; rfl
    have hC_eq : ∫ x in E_set, ⟪gradient ψ x, gradU0 x⟫_ℝ = H.S := by
      refine tendsto_nhds_unique
        (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨R₀ + 1, fun R hR ↦ ?_⟩)) H.hflux
      have hsdiff := setIntegral_sdiff hE_meas ((hfluxF.2.continuousOn.integrableOn_compact
        (μ := volume) (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)
        (fun x hx ↦ mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hR₁ (Or.inl hx.1))).trans_lt
          (by linarith [le_max_left R₁ 1])) : E_set ⊆ ball 0 R)
      rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [hgrad_sub]; by_cases hW : x ∈ W
          · rw [gradient_eq_zero_of_eqOn_open hW_open hW hψ_one, inner_zero_left]
          · rw [gradient_eq_zero_of_eqOn_open (isClosed_tsupport (f := ψ)).isOpen_compl
              (fun h2 ↦ hx.2 ⟨h2, hW⟩) fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy,
              inner_zero_left],
        setIntegral_congr_fun hE_meas fun x _ ↦ by rw [hgrad_sub]] at hsdiff
      linarith [hfluxF.1 R (by linarith)]
    have hE_ne : E_set.Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty.1 hne, setIntegral_empty] at hC_eq
      linarith [H.hS_pos]
    obtain ⟨x₁, hx₁, hx₁_min⟩ := hE_cpt.exists_isMinOn hE_ne fun x hx ↦
      (H.hu_diff (hE_subKin hx)).continuousAt.continuousWithinAt
    obtain ⟨x₂, hx₂, hx₂_max⟩ := hE_cpt.exists_isMaxOn hE_ne fun x hx ↦
      (H.hu_diff (hE_subKin hx)).continuousAt.continuousWithinAt
    set ε := min η (min (H.u x₁ / 2) ((1 - H.u x₂) / 2))
    have hε_pos : 0 < ε := lt_min hη.1 (lt_min (half_pos (hu_pos (hE_subKin hx₁)))
      (half_pos (sub_pos.2 (hu_lt fun hKx ↦ hx₂.2 (hKW hKx)))))
    have hε₁ : ε ≤ H.u x₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε₂ : ε ≤ (1 - H.u x₂) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨v, _, hv_grad, hv_en⟩ := exists_testFunction_harmonic_energy hd H hε_pos
      (by linarith [min_le_left η (min (H.u x₁ / 2) ((1 - H.u x₂) / 2)), hη.2])
    have hv_int := integrable_norm_fderiv_sq_testFun v
    have hg_cont : ContinuousOn (fun x ↦ ‖gradU0 x‖ ^ 2) E_set := fun x hx ↦
      (((H.hg_at 1 (hE_subKin hx)).continuousAt.norm.pow 2).continuousWithinAt).congr
        (fun y hy ↦ by dsimp [gradU0]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hE_subKin hy)])
        (by dsimp [gradU0]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hE_subKin hx)])
    have hB_le : ∫ x in E_set, ‖gradU0 x‖ ^ 2 ≤ (1 - 4 * η)⁻¹ * H.S :=
      (setIntegral_mono_on (hg_cont.integrableOn_compact hE_cpt) hv_int.integrableOn hE_meas
        fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (by
          dsimp only [gradU0]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hE_subKin hx)]
          exact hv_grad x (hE_subKin hx)
            ⟨by have : H.u x₁ ≤ H.u x := hx₁_min hx; linarith,
             by have : H.u x ≤ H.u x₂ := hx₂_max hx; linarith⟩) 2).trans
        ((setIntegral_le_integral hv_int (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
          (hv_en.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith [hη.2])
            (by linarith [min_le_left η (min (H.u x₁ / 2) ((1 - H.u x₂) / 2))])) H.hS_pos.le)))
    have hφ_int := integrable_norm_fderiv_sq_testFun φ
    have hψ_cont : Continuous (gradient ψ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((hψ_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hA_le : ∫ x in E_set, ‖gradient ψ x‖ ^ 2 ≤ (1 + 2 * δ) ^ 2 * I_φ :=
      ((setIntegral_mono_on ((hψ_cont.norm.pow 2).continuousOn.integrableOn_compact hE_cpt)
        (hφ_int.const_mul _).integrableOn hE_meas fun x _ ↦ by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hψ_grad x) 2).trans_eq
        (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hφ_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
          (sq_nonneg _))
    exact cauchy_schwarz_setIntegral_sq hE_meas
      ((hψ_cont.norm.pow 2).continuousOn.integrableOn_compact hE_cpt)
      (hg_cont.integrableOn_compact hE_cpt)
      ((hfluxF.2.congr fun x ↦ by rw [hgrad_sub]).continuousOn.integrableOn_compact hE_cpt)
      hA_le hB_le hC_eq.ge H.hS_pos
  exact tendsto_one_sub_four_inv_mul_ge fun η hη ↦ by
    have hlim1 : Tendsto (fun δ : ℝ ↦ (1 + 2 * δ) ^ 2 * ((1 - 4 * η)⁻¹ * I_φ)) (𝓝[>] 0)
        (𝓝 ((1 - 4 * η)⁻¹ * I_φ)) := by
      simpa using ((by fun_prop : Continuous fun δ : ℝ ↦
        (1 + 2 * δ) ^ 2 * ((1 - 4 * η)⁻¹ * I_φ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim1 (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun δ hδ ↦
      le_of_mul_le_mul_right (by linarith [hkey η hη δ hδ]) H.hS_pos))

private lemma sphere_zero_one_hausdorffMeasure_real {d : ℕ} :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).real (sphere 0 1) =
      (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at h; rw [measureReal_def, h, ENNReal.toReal_mul]; rfl

private lemma tendsto_sphere_integral_of_pinch {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {lo hi : ℝ → ℝ} {c : ℝ}
    (hf_cont : ∀ᶠ R in atTop, ContinuousOn f (sphere (0 : EuclideanSpace ℝ (Fin d)) R))
    (hpinch : ∀ᶠ R in atTop, ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      lo R ≤ R ^ (d - 1) * f (R • u) ∧ R ^ (d - 1) * f (R • u) ≤ hi R)
    (hlo : Tendsto lo atTop (𝓝 c)) (hhi : Tendsto hi atTop (𝓝 c)) :
    Tendsto (fun R ↦ ∫ y in sphere (0 : EuclideanSpace ℝ (Fin d)) R, f y ∂μHE[d - 1])
      atTop (𝓝 (c * ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)))) := by
  let M₀ := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).real (sphere 0 1)
  have hmeas_lt : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (sphere 0 1) < ⊤ := by
    have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin d))
    rw [finrank_euclideanSpace_fin] at h; rw [h]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := d)) measure_ball_lt_top
  have hev : ∀ᶠ R in atTop, lo R * M₀ ≤
      ∫ y in sphere (0 : EuclideanSpace ℝ (Fin d)) R, f y ∂μHE[d - 1] ∧
      ∫ y in sphere (0 : EuclideanSpace ℝ (Fin d)) R, f y ∂μHE[d - 1] ≤ hi R * M₀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hf_cont, hpinch] with R hR hfR hpin
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (d - 1) 0 hR, smul_eq_mul,
      ← integral_const_mul (R ^ (d - 1))]; simp only [zero_add]
    have hg_cont : ContinuousOn (fun u ↦ R ^ (d - 1) * f (R • u)) (sphere 0 1) :=
      continuousOn_const.mul (hfR.comp (continuousOn_id.const_smul R) fun u hu ↦ by
        simp [mem_sphere_zero_iff_norm.mp hu, norm_smul, abs_of_pos hR])
    have hg_int := IntegrableOn.of_bound hmeas_lt
      (hg_cont.aestronglyMeasurable isClosed_sphere.measurableSet) (max |lo R| |hi R|)
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_abs_le (lo R), le_max_left |lo R| |hi R|, (hpin u hu).1],
          by linarith [le_abs_self (hi R), le_max_right |lo R| |hi R|, (hpin u hu).2]⟩)
    refine ⟨?_, ?_⟩
    · simpa [M₀, smul_eq_mul, mul_comm M₀ (lo R)] using setIntegral_mono_on
        (integrableOn_const hmeas_lt.ne) hg_int isClosed_sphere.measurableSet
        fun u hu ↦ (hpin u hu).1
    · simpa [M₀, smul_eq_mul, mul_comm M₀ (hi R)] using setIntegral_mono_on hg_int
        (integrableOn_const hmeas_lt.ne) isClosed_sphere.measurableSet fun u hu ↦ (hpin u hu).2
  change Tendsto _ _ (𝓝 (c * _))
  rw [← sphere_zero_one_hausdorffMeasure_real]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.mul_const M₀) (hhi.mul_const M₀)
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

end Helpers

/-! ### 4. Ellipsoidal Coordinates and Exact Capacity of Axis-Aligned Ellipsoids -/

section EllipsoidCapacity

private lemma contDiffAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff.contDiffAt.of_le le_top
    ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private def ellipsoidPhi {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  ∑ i : Fin d, x i ^ 2 / (a i ^ 2 + s)

private def ellipsoidQ {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  ∑ i : Fin d, x i ^ 2 / (a i ^ 2 + s) ^ 2

private lemma exists_ne_zero_of_notMem_closedEllipsoid {d : ℕ} (a : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) : ∃ i : Fin d, x i ≠ 0 := by
  by_contra h; push Not at h; rw [Convex.mem_closedEllipsoid, not_le] at hx
  have hz : (∑ i : Fin d, (x i / a i) ^ 2) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [h i]
  linarith

private lemma strictAntiOn_ellipsoidPhi {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) :
    StrictAntiOn (ellipsoidPhi a x) (Set.Ici 0) := fun _ hs _ _ hst ↦ by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_of_notMem_closedEllipsoid a hx
  exact Finset.sum_lt_sum (fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _)
    (by linarith [sq_pos_of_pos (ha i), hs.out]) (by linarith)) ⟨i₀, Finset.mem_univ _,
      div_lt_div_of_pos_left (sq_pos_of_ne_zero hi₀)
        (by linarith [sq_pos_of_pos (ha i₀), hs.out]) (by linarith)⟩

private lemma exists_ellipsoidCoord {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) :
    ∃ s : ℝ, 0 < s ∧ ellipsoidPhi a x s = 1 := by
  have hx0 : 1 < ellipsoidPhi a x 0 := by
    rw [Convex.mem_closedEllipsoid, not_le] at hx; simpa [ellipsoidPhi, div_pow] using hx
  set B : ℝ := ‖x‖ ^ 2 + 1; have hB : 0 < B := by positivity
  have hphi_B : ellipsoidPhi a x B < 1 := by
    refine (?_ : ellipsoidPhi a x B ≤ ‖x‖ ^ 2 / B).trans_lt ((div_lt_one hB).mpr (by linarith))
    rw [ellipsoidPhi, EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦
      div_le_div_of_nonneg_left (sq_nonneg _) hB (by linarith [sq_nonneg (a i)])
  have hcont : ContinuousOn (ellipsoidPhi a x) (Set.Ici 0) := by
    rw [show ellipsoidPhi a x = ∑ i : Fin d, fun s ↦ x i ^ 2 / (a i ^ 2 + s) by
      ext; simp [ellipsoidPhi]]
    exact Finset.sum_induction _ (fun g : ℝ → ℝ ↦ ContinuousOn g (Set.Ici 0))
      (fun _ _ hg hh ↦ hg.add hh) continuousOn_const fun i _ ↦ continuousOn_const.div
        (continuous_const.add continuous_id).continuousOn fun s hs ↦ by
          linarith [sq_pos_of_pos (ha i), hs.out]
  obtain ⟨s, hs, hs_eq⟩ :=
    intermediate_value_Icc' hB.le (hcont.mono Set.Icc_subset_Ici_self) ⟨hphi_B.le, hx0.le⟩
  exact ⟨s, lt_of_le_of_ne hs.1 (by rintro rfl; linarith), hs_eq⟩

private noncomputable def ellipsoidCoord {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hx : x ∈ Convex.closedEllipsoid a then 0
  else Classical.choose (exists_ellipsoidCoord ha hx)

private lemma ellipsoidCoord_pos {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) :
    0 < ellipsoidCoord ha x := by
  dsimp only [ellipsoidCoord]; split_ifs
  exact (Classical.choose_spec (exists_ellipsoidCoord ha hx)).1

private lemma ellipsoidPhi_ellipsoidCoord {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) :
    ellipsoidPhi a x (ellipsoidCoord ha x) = 1 := by
  dsimp only [ellipsoidCoord]; split_ifs
  exact (Classical.choose_spec (exists_ellipsoidCoord ha hx)).2

private lemma ellipsoidQ_pos {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) {s : ℝ} (hs : 0 ≤ s) :
    0 < ellipsoidQ a x s := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_of_notMem_closedEllipsoid a hx
  exact Finset.sum_pos' (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨i₀, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hi₀)
      (sq_pos_of_pos (by linarith [sq_pos_of_pos (ha i₀)]))⟩

private lemma aMax_pos {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    0 < Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ a :=
  lt_of_lt_of_le (ha ⟨0, hd⟩) (Finset.le_sup' a (Finset.mem_univ ⟨0, hd⟩))

private lemma ellipsoidCoord_bounds {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) :
    ‖x‖ ^ 2 - (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ a) ^ 2 ≤ ellipsoidCoord ha x ∧
      ellipsoidCoord ha x ≤ ‖x‖ ^ 2 := by
  set aMax := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ a
  have haMax_pos := aMax_pos hd ha
  set s := ellipsoidCoord ha x; have hs_pos := ellipsoidCoord_pos ha hx
  have hphi := ellipsoidPhi_ellipsoidCoord ha hx
  have hlow : ‖x‖ ^ 2 / (aMax ^ 2 + s) ≤ 1 := by
    rw [← hphi, ellipsoidPhi, EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs,
      Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _)
      (by linarith [sq_pos_of_pos (ha i)])
      (by linarith [sq_le_sq' (by linarith [ha i]) (Finset.le_sup' a (Finset.mem_univ i))])
  have hhigh : 1 ≤ ‖x‖ ^ 2 / s := by
    rw [← hphi, ellipsoidPhi, EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs,
      Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦
      div_le_div_of_nonneg_left (sq_nonneg _) hs_pos (by linarith [sq_nonneg (a i)])
  exact ⟨by linarith [(div_le_one (by positivity : 0 < aMax ^ 2 + s)).mp hlow],
    by linarith [(one_le_div hs_pos).mp hhigh]⟩

private lemma continuousOn_ellipsoidCoord {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    ContinuousOn (ellipsoidCoord ha) (Convex.closedEllipsoid a)ᶜ := by
  have hopen := (Convex.isCompact_closedEllipsoid ha).isClosed.isOpen_compl
  rw [hopen.continuousOn_iff]; intro x₀ hx₀; rw [Metric.continuousAt_iff]; intro ε hε
  set s₀ := ellipsoidCoord ha x₀; have hs₀_pos := ellipsoidCoord_pos ha hx₀
  set η := min (ε / 2) (s₀ / 2); have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hs₀_pos)
  have hs_nn : 0 ≤ s₀ - η := by linarith [min_le_right (ε / 2) (s₀ / 2)]
  have hs_add : 0 ≤ s₀ + η := (add_pos hs₀_pos hη_pos).le
  have hanti := strictAntiOn_ellipsoidPhi ha hx₀; have hphi₀ := ellipsoidPhi_ellipsoidCoord ha hx₀
  have hcont_phi : ∀ t : ℝ, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ellipsoidPhi a x t) :=
    fun t ↦ continuous_multiset_sum Finset.univ.val fun i _ ↦
      ((EuclideanSpace.proj i).continuous.pow 2).div_const _
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (((hcont_phi (s₀ - η)).continuousAt.eventually (lt_mem_nhds
      (by rw [← hphi₀]; exact hanti hs_nn hs₀_pos.le (by linarith) :
        (1 : ℝ) < ellipsoidPhi a x₀ (s₀ - η)))).and
      (((hcont_phi (s₀ + η)).continuousAt.eventually (gt_mem_nhds
        (by rw [← hphi₀]; exact hanti hs₀_pos.le hs_add (by linarith) :
          ellipsoidPhi a x₀ (s₀ + η) < (1 : ℝ)))).and (hopen.mem_nhds hx₀)))
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩; obtain ⟨h1, h2, hxU⟩ := hδ_ball hx
  have hanti_x := strictAntiOn_ellipsoidPhi ha hxU
  have hphi_x := ellipsoidPhi_ellipsoidCoord ha hxU
  have hsx_nn : 0 ≤ ellipsoidCoord ha x := (ellipsoidCoord_pos ha hxU).le
  have hlow : s₀ - η < ellipsoidCoord ha x := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | hlt
    · rw [h] at hphi_x; linarith
    · exact absurd (hanti_x hsx_nn hs_nn hlt) (by linarith)
  have hhigh : ellipsoidCoord ha x < s₀ + η := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | hlt
    · rw [← h] at hphi_x; linarith
    · exact absurd (hanti_x hs_add hsx_nn hlt) (by linarith)
  rw [Real.dist_eq, abs_lt]
  have := min_le_left (ε / 2) (s₀ / 2); exact ⟨by linarith, by linarith⟩

private def ellipsoidCoordFDeriv {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (s : ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin d, ((2 * x i) / ((a i ^ 2 + s) * ellipsoidQ a x s)) • EuclideanSpace.proj i

private lemma ellipsoidCoordFDeriv_apply {d : ℕ} (a : Fin d → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ellipsoidCoordFDeriv a x s v =
      ∑ i : Fin d, (2 * x i * v i) / ((a i ^ 2 + s) * ellipsoidQ a x s) := by
  simp only [ellipsoidCoordFDeriv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasFDerivAt_ellipsoidCoord {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ Convex.closedEllipsoid a) :
    HasFDerivAt (ellipsoidCoord ha) (ellipsoidCoordFDeriv a x₀ (ellipsoidCoord ha x₀)) x₀ := by
  have hopen := (Convex.isCompact_closedEllipsoid ha).isClosed.isOpen_compl
  set s₀ := ellipsoidCoord ha x₀; have hs₀ := ellipsoidCoord_pos ha hx₀
  set Q₀ := ellipsoidQ a x₀ s₀; have hQ₀ := ellipsoidQ_pos ha hx₀ hs₀.le
  let D : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ i : Fin d, x₀ i ^ 2 / ((a i ^ 2 + ellipsoidCoord ha x) * (a i ^ 2 + s₀))
  have hs_cont := (continuousOn_ellipsoidCoord ha).continuousAt (hopen.mem_nhds hx₀)
  have hD_lim : Tendsto D (𝓝 x₀) (𝓝 Q₀) := by
    simpa [D, Q₀, ellipsoidQ] using tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.div
      (by rw [sq (a i ^ 2 + s₀)]; exact (tendsto_const_nhds.add hs_cont).mul_const _)
      (sq_pos_of_pos (by linarith [sq_pos_of_pos (ha i)])).ne'
  let C₀ := ∑ i : Fin d, (a i ^ 2)⁻¹; let C₁ := ∑ i : Fin d, 2 * |x₀ i| / a i ^ 4
  let C₂ := ∑ i : Fin d, 2 * |x₀ i| / a i ^ 2
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (D x)⁻¹ * (C₀ * ‖x - x₀‖ + C₁ * |ellipsoidCoord ha x - s₀|) + |(D x)⁻¹ - Q₀⁻¹| * C₂
  have hB_lim : Tendsto B (𝓝 x₀) (𝓝 0) := by
    simpa [B, s₀] using ((hD_lim.inv₀ hQ₀.ne').mul
      (((tendsto_const_nhds (x := C₀)).mul (continuous_sub_right x₀).norm.continuousAt).add
        ((tendsto_const_nhds (x := C₁)).mul (hs_cont.sub_const s₀).abs))).add
      (((hD_lim.inv₀ hQ₀.ne').sub_const Q₀⁻¹).abs.mul_const C₂)
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hB_lim
  filter_upwards [hopen.mem_nhds hx₀, hD_lim.eventually (lt_mem_nhds (half_lt_self hQ₀))]
    with x hx hxD
  set s := ellipsoidCoord ha x; have hs := ellipsoidCoord_pos ha hx
  have hD := (half_pos hQ₀).trans hxD
  let N := ∑ i : Fin d, (x i ^ 2 - x₀ i ^ 2) / (a i ^ 2 + s)
  let A := ∑ i : Fin d, 2 * x₀ i * (x i - x₀ i) / (a i ^ 2 + s₀)
  have hdiff : (s - s₀) * D x = N := by
    have h0 := sub_eq_zero.mpr
      ((ellipsoidPhi_ellipsoidCoord ha hx).trans (ellipsoidPhi_ellipsoidCoord ha hx₀).symm)
    rw [ellipsoidPhi, ellipsoidPhi, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦
      show x i ^ 2 / (a i ^ 2 + s) - x₀ i ^ 2 / (a i ^ 2 + s₀) = (x i ^ 2 - x₀ i ^ 2) /
        (a i ^ 2 + s) - (s - s₀) * (x₀ i ^ 2 / ((a i ^ 2 + s) * (a i ^ 2 + s₀))) from by
        have h1 : 0 < a i ^ 2 + s := by linarith [sq_pos_of_pos (ha i)]
        have h2 : 0 < a i ^ 2 + s₀ := by linarith [sq_pos_of_pos (ha i)]
        field_simp [h1.ne', h2.ne']; ring, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    linarith [show N = _ from rfl, show D x = _ from rfl]
  have hL : ellipsoidCoordFDeriv a x₀ s₀ (x - x₀) = A * Q₀⁻¹ := by
    rw [ellipsoidCoordFDeriv_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : 0 < a i ^ 2 + s₀ := by linarith [sq_pos_of_pos (ha i)]
    simp only [PiLp.sub_apply]; dsimp only [Q₀]; field_simp [h1.ne', hQ₀.ne']
  have hcoord : ∀ i : Fin d, |x i - x₀ i| ≤ ‖x - x₀‖ := fun i ↦ by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - x₀) i
  have hNA : |N - A| ≤ (C₀ * ‖x - x₀‖ + C₁ * |s - s₀|) * ‖x - x₀‖ := by
    dsimp only [C₀, C₁, N, A]; rw [← Finset.sum_sub_distrib]
    simp_rw [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hds : 0 < a i ^ 2 + s := by linarith [sq_pos_of_pos (ha i), hs]
    have hds0 : 0 < a i ^ 2 + s₀ := by linarith [sq_pos_of_pos (ha i), hs₀]
    rw [show (x i ^ 2 - x₀ i ^ 2) / (a i ^ 2 + s) - 2 * x₀ i * (x i - x₀ i) / (a i ^ 2 + s₀) =
        (x i - x₀ i) ^ 2 / (a i ^ 2 + s) + 2 * x₀ i * (x i - x₀ i) * (s₀ - s) /
          ((a i ^ 2 + s) * (a i ^ 2 + s₀)) by field_simp [hds.ne', hds0.ne']; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_sq, abs_of_pos hds, ← sq_abs (x i - x₀ i)]
      exact (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2)
        (sq_pos_of_pos (ha i)) (by linarith)).trans_eq (by ring)
    · rw [abs_div, abs_of_pos (mul_pos hds hds0), abs_mul, abs_mul, abs_mul, abs_two,
        abs_sub_comm s₀ s, div_eq_mul_inv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoord i)
          (by positivity)) (abs_nonneg _)) (inv_anti₀ (pow_pos (ha i) 4)
        (by nlinarith [sq_pos_of_pos (ha i)])) (by positivity) (by positivity)).trans_eq (by ring)
  have hA : |A| ≤ C₂ * ‖x - x₀‖ := by
    dsimp only [C₂, A]; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hds0 : 0 < a i ^ 2 + s₀ := by linarith [sq_pos_of_pos (ha i), hs₀]
    rw [abs_div, abs_of_pos hds0, abs_mul, abs_mul, abs_two, div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hcoord i) (by positivity))
      (inv_anti₀ (sq_pos_of_pos (ha i)) (by linarith)) (by positivity)
      (by positivity)).trans_eq (by ring)
  have hstep : |s - s₀ - ellipsoidCoordFDeriv a x₀ s₀ (x - x₀)| ≤
      (D x)⁻¹ * |N - A| + |(D x)⁻¹ - Q₀⁻¹| * |A| := by
    rw [show s - s₀ - ellipsoidCoordFDeriv a x₀ s₀ (x - x₀) =
        (D x)⁻¹ * (N - A) + ((D x)⁻¹ - Q₀⁻¹) * A by
      rw [(eq_mul_inv_iff_mul_eq₀ hD.ne').2 hdiff, hL]; ring]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos (inv_pos.mpr hD)])
      (by rw [abs_mul]))
  rw [Real.norm_eq_abs]; rcases eq_or_ne ‖x - x₀‖ 0 with h0 | hne
  · rw [h0, inv_zero, zero_mul]; dsimp only [B]; positivity
  · have hnp : 0 < ‖x - x₀‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
    dsimp only [s] at hNA; dsimp only [B]
    exact ((mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 hnp.le)).trans_eq (by ring)).trans
      (add_le_add (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hNA
          (inv_nonneg.2 hnp.le)).trans_eq (by field_simp [hnp.ne'])) (inv_nonneg.2 hD.le))
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hA
          (inv_nonneg.2 hnp.le)).trans_eq (by field_simp [hnp.ne'])) (abs_nonneg _)))

private lemma contDiffAt_ellipsoidCoord {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ Convex.closedEllipsoid a) (n : ℕ) :
    ContDiffAt ℝ n (ellipsoidCoord ha) x₀ := by
  have hopen := (Convex.isCompact_closedEllipsoid ha).isClosed.isOpen_compl
  induction n generalizing x₀ with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨(Convex.closedEllipsoid a)ᶜ, hopen.mem_nhds hx₀, continuousOn_ellipsoidCoord ha⟩
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x ↦ ellipsoidCoordFDeriv a x (ellipsoidCoord ha x),
      ⟨(Convex.closedEllipsoid a)ᶜ, hopen.mem_nhds hx₀,
        fun _ hx ↦ hasFDerivAt_ellipsoidCoord ha hx⟩, ?_⟩
    have hcont_s := ih hx₀
    have hQ_pos := (ellipsoidQ_pos ha hx₀ (ellipsoidCoord_pos ha hx₀).le).ne'
    have hQ_cd : ContDiffAt ℝ n (fun x ↦ ellipsoidQ a x (ellipsoidCoord ha x)) x₀ :=
      ContDiffAt.sum fun i _ ↦ ((contDiffAt_coord i x₀ n).pow 2).div
        (((contDiffAt_const (c := a i ^ 2)).add hcont_s).pow 2)
        (sq_pos_of_pos (by linarith [sq_pos_of_pos (ha i), ellipsoidCoord_pos ha hx₀])).ne'
    exact ContDiffAt.sum fun i _ ↦ (((contDiffAt_const (c := (2 : ℝ))).mul
      (contDiffAt_coord i x₀ n)).div (((contDiffAt_const (c := a i ^ 2)).add hcont_s).mul hQ_cd)
        (mul_ne_zero (by linarith [sq_pos_of_pos (ha i), ellipsoidCoord_pos ha hx₀]) hQ_pos)).smul
      (contDiffAt_const (c := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i))

private def ellipsoidTail {d : ℕ} (a : Fin d → ℝ) (s : ℝ) : ℝ :=
  ellipsoidCapacityIntegral a - ∫ t in (0 : ℝ)..s, ellipsoidIntegrand a t

private lemma hasDerivAt_ellipsoidIntegrand {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (ellipsoidIntegrand a)
      (-(1 / 2 : ℝ) * ellipsoidIntegrand a s * ∑ i : Fin d, (a i ^ 2 + s)⁻¹) s := by
  have hfac : ∀ i : Fin d, 0 < a i ^ 2 + s := fun i ↦ by linarith [sq_pos_of_pos (ha i)]
  have hprod : ∀ S : Finset (Fin d), HasDerivAt (fun t ↦ ∏ i ∈ S, (a i ^ 2 + t))
      ((∏ i ∈ S, (a i ^ 2 + s)) * ∑ i ∈ S, (a i ^ 2 + s)⁻¹) s := fun S ↦ by
    refine Finset.induction_on S (by simpa using hasDerivAt_const s (1 : ℝ)) fun j T hjT ih ↦ ?_
    simp_rw [Finset.prod_insert hjT, Finset.sum_insert hjT]
    exact (((hasDerivAt_id s).const_add (a j ^ 2)).mul ih).congr_deriv
      (by simp only [id_eq]; field_simp [(hfac j).ne'])
  set P := ∏ i : Fin d, (a i ^ 2 + s); have hP : 0 < P := Finset.prod_pos fun i _ ↦ hfac i
  refine ((Real.hasDerivAt_rpow_const (Or.inl hP.ne') (p := -(1 / 2 : ℝ))).comp s
    (hprod Finset.univ)).congr_deriv ?_
  rw [show -(1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ) - 1) * (P * ∑ i : Fin d, (a i ^ 2 + s)⁻¹) =
      -(1 / 2 : ℝ) * (P ^ (-(1 / 2 : ℝ) - 1) * P) * ∑ i : Fin d, (a i ^ 2 + s)⁻¹ by ring,
    ← Real.rpow_add_one hP.ne', sub_add_cancel]; rfl

private lemma ellipsoidTail_eq_setIntegral {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) {s : ℝ} (hs : 0 ≤ s) :
    ellipsoidTail a s = ∫ t in Set.Ioi s, ellipsoidIntegrand a t := by
  have hint := integrableOn_ellipsoidCapacity hd ha
  have hsum : ellipsoidCapacityIntegral a =
      (∫ t in (0 : ℝ)..s, ellipsoidIntegrand a t) + ∫ t in Set.Ioi s, ellipsoidIntegrand a t := by
    rw [ellipsoidCapacityIntegral_def, ← Set.Ioc_union_Ioi_eq_Ioi hs,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hs)),
      intervalIntegral.integral_of_le hs]; rfl
  rw [ellipsoidTail, hsum]; ring

private lemma ellipsoidTail_pos {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) {s : ℝ} (hs : 0 ≤ s) : 0 < ellipsoidTail a s := by
  rw [ellipsoidTail_eq_setIntegral hd ha hs]
  exact (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t
    ht ↦ (ellipsoidIntegrand_pos ha (hs.trans ht.out.le)).le)
    ((integrableOn_ellipsoidCapacity hd ha).mono_set (Set.Ioi_subset_Ioi hs))).2
    ((isOpen_Ioi.measure_pos volume ⟨s + 1, lt_add_one s⟩).trans_le (measure_mono fun t ht ↦
      ⟨(ellipsoidIntegrand_pos ha (hs.trans ht.out.le)).ne', ht⟩))

private lemma ellipsoidTail_lt_of_pos {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs : 0 < s) : ellipsoidTail a s < ellipsoidCapacityIntegral a := by
  have hcont := (continuousOn_ellipsoidIntegrand ha).mono (Set.Icc_subset_Ici_self :
    Set.Icc 0 s ⊆ Set.Ici 0)
  have hpos : 0 < ∫ t in (0 : ℝ)..s, ellipsoidIntegrand a t := by
    rw [intervalIntegral.integral_of_le hs.le]
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (ellipsoidIntegrand_pos ha ht.1.le).le)
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).2
      ((isOpen_Ioo.measure_pos volume ⟨s / 2, by linarith, by linarith⟩).trans_le
        (measure_mono fun t ht ↦ ⟨(ellipsoidIntegrand_pos ha ht.1.le).ne', ht.1, ht.2.le⟩))
  rw [ellipsoidTail]; linarith

private lemma tendsto_ellipsoidTail_atTop {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) : Tendsto (ellipsoidTail a) atTop (𝓝 0) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht0 : Tendsto (fun s : ℝ ↦ s ^ (1 - (d : ℝ) / 2)) atTop (𝓝 0) := by
    simpa [show -((d : ℝ) / 2 - 1) = 1 - (d : ℝ) / 2 by ring] using
      tendsto_rpow_neg_atTop (by linarith : 0 < (d : ℝ) / 2 - 1)
  refine squeeze_zero' (eventually_atTop.2 ⟨0, fun s hs ↦ (ellipsoidTail_pos hd ha hs).le⟩)
    (eventually_atTop.2 ⟨1, fun s hs ↦ ?_⟩)
    (by simpa [mul_zero] using ht0.const_mul (2 / ((d : ℝ) - 2)))
  have hs0 : 0 < s := by linarith
  rw [ellipsoidTail_eq_setIntegral hd ha hs0.le]
  have hint2 := integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) hs0
  have hle := setIntegral_mono_on ((integrableOn_ellipsoidCapacity hd ha).mono_set
    (Set.Ioi_subset_Ioi hs0.le)) hint2 measurableSet_Ioi fun t ht ↦
      ellipsoidIntegrand_le_rpow a (hs0.trans ht)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t ↦ -(2 / ((d : ℝ) - 2)) * t ^ (1 - (d : ℝ) / 2))
    (fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hs0 ht.out).ne')).const_mul
      (-(2 / ((d : ℝ) - 2)))).congr_deriv (by
        rw [show (1 - (d : ℝ) / 2) - 1 = -(d : ℝ) / 2 by ring, ← mul_assoc]
        field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]; ring))
    hint2 (by simpa [mul_zero] using ht0.const_mul (-(2 / ((d : ℝ) - 2))))] at hle
  exact hle.trans_eq (by ring)

private def ellipsoidPotFun {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ellipsoidTail a (ellipsoidCoord ha x) / ellipsoidCapacityIntegral a

private def ellipsoidGrad {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ -(2 / ellipsoidCapacityIntegral a) *
    ellipsoidIntegrand a (ellipsoidCoord ha x) *
    (x j / ((a j ^ 2 + ellipsoidCoord ha x) * ellipsoidQ a x (ellipsoidCoord ha x)))

private lemma hasFDerivAt_ellipsoidPotFun {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) :
    HasFDerivAt (ellipsoidPotFun ha) (innerSL ℝ (ellipsoidGrad ha x)) x := by
  have hs := ellipsoidCoord_pos ha hx; have hc := continuousOn_ellipsoidIntegrand ha
  have htail : HasDerivAt (ellipsoidTail a) (-ellipsoidIntegrand a (ellipsoidCoord ha x))
      (ellipsoidCoord ha x) :=
    ((hasDerivAt_const _ (ellipsoidCapacityIntegral a)).sub
      (intervalIntegral.integral_hasDerivAt_right
        ((hc.mono (Set.uIcc_of_le hs.le ▸ Set.Icc_subset_Ici_self)).intervalIntegrable)
        ((hc.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi _ hs)
        ((hc.mono Set.Ioi_subset_Ici_self).continuousAt (isOpen_Ioi.mem_nhds hs)))).congr_deriv
      (by dsimp only [ellipsoidIntegrand]; ring)
  refine ((htail.div_const (ellipsoidCapacityIntegral a)).comp_hasFDerivAt x
    (hasFDerivAt_ellipsoidCoord ha hx)).congr_fderiv (by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_innerSL_apply,
        PiLp.inner_apply, ellipsoidGrad, ellipsoidCoordFDeriv_apply, RCLike.inner_apply,
        conj_trivial]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma contDiffAt_ellipsoidGrad {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a)
    (n : ℕ) : ContDiffAt ℝ n (ellipsoidGrad ha) x := by
  have hs_cd := contDiffAt_ellipsoidCoord ha hx n; have hs_pos := ellipsoidCoord_pos ha hx
  have hprod : ContDiffAt ℝ n (fun t ↦ ∏ i : Fin d, (a i ^ 2 + t)) (ellipsoidCoord ha x) := by
    rw [show (fun t : ℝ ↦ ∏ i : Fin d, (a i ^ 2 + t)) = ∏ i : Fin d, fun t ↦ a i ^ 2 + t by
      ext; simp]
    exact Finset.prod_induction _ (fun g : ℝ → ℝ ↦ ContDiffAt ℝ n g (ellipsoidCoord ha x))
      (fun _ _ hg hh ↦ hg.mul hh) contDiffAt_const fun _ _ ↦ contDiffAt_const.add contDiffAt_id
  have hP_cd : ContDiffAt ℝ n (fun y ↦ ellipsoidIntegrand a (ellipsoidCoord ha y)) x :=
    (ContDiffAt.rpow_const_of_ne (f := fun t ↦ ∏ i : Fin d, (a i ^ 2 + t)) (p := -(1 / 2 : ℝ))
      hprod (Finset.prod_pos fun i _ ↦ by
        linarith [sq_pos_of_pos (ha i), hs_pos]).ne').comp x hs_cd
  have hQ_pos := (ellipsoidQ_pos ha hx hs_pos.le).ne'
  have hQ_cd : ContDiffAt ℝ n (fun y ↦ ellipsoidQ a y (ellipsoidCoord ha y)) x :=
    ContDiffAt.sum fun i _ ↦ ((contDiffAt_coord i x n).pow 2).div
      (((contDiffAt_const (c := a i ^ 2)).add hs_cd).pow 2)
      (sq_pos_of_pos (by linarith [sq_pos_of_pos (ha i)])).ne'
  have hpi : ContDiffAt ℝ n (fun y j ↦ -(2 / ellipsoidCapacityIntegral a) *
      ellipsoidIntegrand a (ellipsoidCoord ha y) *
      (y j / ((a j ^ 2 + ellipsoidCoord ha y) * ellipsoidQ a y (ellipsoidCoord ha y)))) x :=
    contDiffAt_pi.2 fun j ↦ ((contDiffAt_const (c := -(2 / ellipsoidCapacityIntegral a))).mul
      hP_cd).mul ((contDiffAt_coord j x n).div (((contDiffAt_const (c := a j ^ 2)).add
        hs_cd).mul hQ_cd) (mul_ne_zero (by linarith [sq_pos_of_pos (ha j)]) hQ_pos))
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ]
    EuclideanSpace ℝ (Fin d)).contDiff.contDiffAt.comp x hpi

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  refine (hf.fun_mul ((hasDerivAt_inv hg0).comp_hasFDerivAt x hg)).congr_fderiv (by
    ext v; simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    field_simp [hg0]; ring)

private lemma fderivDivergence_ellipsoidGrad {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Convex.closedEllipsoid a) :
    fderivDivergence (ellipsoidGrad ha) x = 0 := by
  set s := ellipsoidCoord ha x; have hs_pos := ellipsoidCoord_pos ha hx
  set Q := ellipsoidQ a x s; have hQ_pos := ellipsoidQ_pos ha hx hs_pos.le
  have hQ0 : Q ≠ 0 := hQ_pos.ne'
  set P := ellipsoidIntegrand a s; set Ssum := ∑ i : Fin d, (a i ^ 2 + s)⁻¹
  set R := ∑ i : Fin d, x i ^ 2 / (a i ^ 2 + s) ^ 3; have hs_fd := hasFDerivAt_ellipsoidCoord ha hx
  have hP_fd : HasFDerivAt (fun y ↦ ellipsoidIntegrand a (ellipsoidCoord ha y))
      ((-(1 / 2 : ℝ) * P * Ssum) • ellipsoidCoordFDeriv a x s) x := by
    convert (hasDerivAt_ellipsoidIntegrand ha hs_pos).comp_hasFDerivAt x hs_fd using 1
    ext v; simp
  have hQ_fd : HasFDerivAt (fun y ↦ ellipsoidQ a y (ellipsoidCoord ha y))
      (∑ i : Fin d, ((2 * x i / (a i ^ 2 + s) ^ 2) • EuclideanSpace.proj i -
        (2 * x i ^ 2 / (a i ^ 2 + s) ^ 3) • ellipsoidCoordFDeriv a x s)) x := by
    refine (HasFDerivAt.sum (u := Finset.univ)
      (A := fun i y ↦ y i ^ 2 / (a i ^ 2 + ellipsoidCoord ha y) ^ 2) fun i _ ↦ ?_
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [ellipsoidQ])
    have hai : a i ^ 2 + s ≠ 0 := (by linarith [sq_pos_of_pos (ha i)] : 0 < a i ^ 2 + s).ne'
    have hnum := ((hasFDerivAt_coord i x).pow 2).congr_fderiv
      (by ext v; simp [PiLp.proj_apply] : _ = (2 * x i) • EuclideanSpace.proj i)
    have hden : HasFDerivAt (fun y ↦ (a i ^ 2 + ellipsoidCoord ha y) ^ 2)
        ((2 * (a i ^ 2 + s)) • ellipsoidCoordFDeriv a x s) x :=
      (((hasFDerivAt_const (a i ^ 2) x).fun_add hs_fd).pow 2).congr_fderiv (by
        ext v; simp only [zero_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          show ellipsoidCoord ha x = s from rfl]; ring)
    exact (hasFDerivAt_fun_div hnum hden (pow_ne_zero 2 hai)).congr_fderiv (by
      ext v; simp [PiLp.proj_apply, show ellipsoidCoord ha x = s from rfl]; field_simp [hai])
  have hds : ∀ j : Fin d, ellipsoidCoordFDeriv a x s (EuclideanSpace.single j 1) =
      2 * x j / ((a j ^ 2 + s) * Q) := fun j ↦ by
    rw [ellipsoidCoordFDeriv_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [Q]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ ellipsoidGrad ha y j) x (EuclideanSpace.single j 1) =
      -(2 / ellipsoidCapacityIntegral a) * ((-P * Ssum / Q ^ 2) * (x j ^ 2 / (a j ^ 2 + s) ^ 2) +
        (P / Q) * (a j ^ 2 + s)⁻¹ + (-4 * P / Q ^ 2) * (x j ^ 2 / (a j ^ 2 + s) ^ 3) +
        (4 * P * R / Q ^ 3) * (x j ^ 2 / (a j ^ 2 + s) ^ 2)) := fun j ↦ by
    set c₀ := -(2 / ellipsoidCapacityIntegral a)
    have hai : a j ^ 2 + s ≠ 0 := (by linarith [sq_pos_of_pos (ha j)] : 0 < a j ^ 2 + s).ne'
    have hrat := hasFDerivAt_fun_div (hasFDerivAt_coord j x)
      (((hasFDerivAt_const (a j ^ 2) x).fun_add hs_fd).fun_mul hQ_fd) (mul_ne_zero hai hQ_pos.ne')
    rw [show (fun y ↦ ellipsoidGrad ha y j) = fun y ↦ c₀ * ellipsoidIntegrand a
          (ellipsoidCoord ha y) * (y j / ((a j ^ 2 + ellipsoidCoord ha y) *
          ellipsoidQ a y (ellipsoidCoord ha y))) from rfl,
      (((hasFDerivAt_const c₀ x).fun_mul hP_fd).fun_mul hrat).fderiv]
    simp only [add_apply, sub_apply, zero_apply, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, PiLp.proj_apply, show ellipsoidCoord ha x = s from rfl,
      show ellipsoidQ a x s = Q from rfl, show ellipsoidIntegrand a s = P from rfl, hds]
    have hQ_eval : (∑ i : Fin d, (2 * x i / (a i ^ 2 + s) ^ 2 *
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i -
        2 * x i ^ 2 / (a i ^ 2 + s) ^ 3 * (2 * x j / ((a j ^ 2 + s) * Q)))) =
        2 * x j / (a j ^ 2 + s) ^ 2 - 2 * R * (2 * x j / ((a j ^ 2 + s) * Q)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; congr 1
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
          (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
      · dsimp only [R]; rw [Finset.mul_sum]
        exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [show (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j = 1 by simp,
      mul_one, hQ_eval]; dsimp only [c₀]
    field_simp [hai, hQ0]; ring
  rw [fderivDivergence_apply]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  change -(2 / ellipsoidCapacityIntegral a) * ((-P * Ssum / Q ^ 2) * Q + (P / Q) * Ssum +
    (-4 * P / Q ^ 2) * R + (4 * P * R / Q ^ 3) * Q) = 0
  rw [show (-P * Ssum / Q ^ 2) * Q + (P / Q) * Ssum + (-4 * P / Q ^ 2) * R +
      (4 * P * R / Q ^ 3) * Q = 0 by field_simp [hQ_pos.ne']; ring, mul_zero]

/-- Exact whole-space Dirichlet $2$-capacity of a nondegenerate axis-aligned closed ellipsoid
`Convex.closedEllipsoid a` in dimension $d \ge 3$. -/
theorem dirichletCapacity_closedEllipsoid {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) :
    (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Convex.closedEllipsoid a) ⊤).toReal =
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
        ((d : ℝ) / 2 - 1)) * (ellipsoidCapacityIntegral a)⁻¹ := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  set I₀ := ellipsoidCapacityIntegral a; have hI₀_pos := ellipsoidCapacityIntegral_pos hd ha
  set ω₀ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set S := (2 / I₀) * ((d : ℝ) * ω₀)
  have hω_pos : 0 < ω₀ := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne
  have hS_pos : 0 < S := by positivity
  have hS_eq : S = ((d : ℝ) * ((d : ℝ) - 2) * ω₀ / ((d : ℝ) / 2 - 1)) * I₀⁻¹ := by
    dsimp only [S]; rw [show (d : ℝ) / 2 - 1 = ((d : ℝ) - 2) / 2 by ring]
    field_simp [hI₀_pos.ne', (by linarith : (d : ℝ) - 2 ≠ 0)]
  set aMax := Finset.univ.sup' ⟨⟨0, hd1⟩, Finset.mem_univ _⟩ a
  have haMax_pos := aMax_pos hd1 ha
  have ha_le : ∀ i : Fin d, a i ^ 2 ≤ aMax ^ 2 := fun i ↦
    sq_le_sq' (by linarith [ha i]) (Finset.le_sup' a (Finset.mem_univ i))
  have hout_of_gt : ∀ x : EuclideanSpace ℝ (Fin d), aMax < ‖x‖ →
      x ∉ Convex.closedEllipsoid a := fun x hx hmem ↦ by
    rw [Convex.mem_closedEllipsoid] at hmem
    have hsq : ‖x‖ ^ 2 ≤ aMax ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
      refine ((Finset.sum_le_sum fun i _ ↦ (by field_simp [(ha i).ne'] :
          x i ^ 2 = a i ^ 2 * (x i / a i) ^ 2).le.trans
        (mul_le_mul_of_nonneg_right (ha_le i) (sq_nonneg _))).trans_eq
          (Finset.mul_sum ..).symm).trans (mul_le_of_le_one_right (sq_nonneg _) hmem)
    nlinarith [norm_nonneg x]
  have hu_nhd : ∀ ε > 0, ∃ V_in : Set (EuclideanSpace ℝ (Fin d)), IsOpen V_in ∧
      Convex.closedEllipsoid a ⊆ V_in ∧
      ∀ x ∈ V_in \ Convex.closedEllipsoid a, 1 - ε ≤ ellipsoidPotFun ha x := fun ε hε ↦ by
    set M := ellipsoidIntegrand a 0; have hM_pos := ellipsoidIntegrand_pos ha le_rfl
    set δ₀ := ε * I₀ / M; have hδ₀_pos : 0 < δ₀ := by positivity
    refine ⟨{x | ellipsoidPhi a x δ₀ < 1}, isOpen_lt (continuous_multiset_sum Finset.univ.val
        fun i _ ↦ ((EuclideanSpace.proj i).continuous.pow 2).div_const _) continuous_const,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hx0 : x = 0
      · simp [ellipsoidPhi, hx0]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx0 (by ext i; exact h i)
      have hlt_i₀ : x i₀ ^ 2 / (a i₀ ^ 2 + δ₀) < x i₀ ^ 2 / (a i₀ ^ 2 + 0) :=
        div_lt_div_of_pos_left (sq_pos_of_ne_zero hi₀) (by linarith [sq_pos_of_pos (ha i₀)])
          (by linarith)
      refine (Finset.sum_lt_sum (f := fun i ↦ x i ^ 2 / (a i ^ 2 + δ₀))
          (g := fun i ↦ x i ^ 2 / (a i ^ 2 + 0))
          (fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _)
            (by linarith [sq_pos_of_pos (ha i)]) (by linarith [hδ₀_pos]))
        ⟨i₀, Finset.mem_univ _, hlt_i₀⟩).trans_le ?_
      rw [Convex.mem_closedEllipsoid] at hx; simpa [ellipsoidPhi, div_pow] using hx
    · set s := ellipsoidCoord ha x; have hs_pos := ellipsoidCoord_pos ha hx.2
      have hxlt : ellipsoidPhi a x δ₀ < 1 := hx.1
      have hs_lt : s < δ₀ := by
        by_contra hle; push Not at hle
        have hle1 : ellipsoidPhi a x s ≤ ellipsoidPhi a x δ₀ := Finset.sum_le_sum fun i _ ↦
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [sq_pos_of_pos (ha i)])
            (by linarith)
        have hphi_s := ellipsoidPhi_ellipsoidCoord ha hx.2
        rw [show ellipsoidCoord ha x = s from rfl] at hphi_s; linarith
      have h1 := intervalIntegral.integral_mono_on hs_pos.le
        (((continuousOn_ellipsoidIntegrand ha).mono
          (Set.uIcc_of_le hs_pos.le ▸ Set.Icc_subset_Ici_self)).intervalIntegrable)
        (continuous_const.intervalIntegrable (μ := volume) _ _)
        (fun t ht ↦ Real.rpow_le_rpow_of_nonpos
          (Finset.prod_pos fun i _ ↦ by linarith [sq_pos_of_pos (ha i)])
          (Finset.prod_le_prod₀ (fun i _ ↦ by linarith [sq_nonneg (a i)])
            fun i _ ↦ by linarith [ht.1]) (by norm_num) :
          ∀ t ∈ Set.Icc (0 : ℝ) s, ellipsoidIntegrand a t ≤ M)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      have hdiff :
          1 - ellipsoidPotFun ha x = (∫ t in (0 : ℝ)..s, ellipsoidIntegrand a t) / I₀ := by
        dsimp only [ellipsoidPotFun, ellipsoidTail]
        rw [show ellipsoidCapacityIntegral a = I₀ from rfl,
          show ellipsoidCoord ha x = s from rfl, sub_div, div_self hI₀_pos.ne', sub_sub_cancel]
      linarith [(div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hs_lt.le
        hM_pos.le)) hI₀_pos.le).trans_eq (show δ₀ * M / I₀ = ε by
          dsimp only [δ₀]; rw [div_mul_cancel₀ _ hM_pos.ne', mul_div_cancel_right₀ _ hI₀_pos.ne'])]
  have hu_top : ∀ ε > 0, ∃ R₀ > 0, ∀ x, R₀ ≤ ‖x‖ →
      x ∉ Convex.closedEllipsoid a ∧ ellipsoidPotFun ha x ≤ ε := fun ε hε ↦ by
    obtain ⟨S₁, hS₁⟩ := eventually_atTop.1
      ((tendsto_ellipsoidTail_atTop hd ha).eventually (Iio_mem_nhds (mul_pos hε hI₀_pos)))
    set R₀ := √(max S₁ 0) + aMax + 1
    have haR : aMax < R₀ := by linarith [Real.sqrt_nonneg (max S₁ 0)]
    refine ⟨R₀, haMax_pos.trans haR, fun x hx ↦ ?_⟩
    have hxK := hout_of_gt x (haR.trans_le hx)
    have : √(max S₁ 0) ^ 2 = max S₁ 0 := Real.sq_sqrt (by positivity)
    have : R₀ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (haMax_pos.trans haR).le hx 2
    have : max S₁ 0 + aMax ^ 2 ≤ R₀ ^ 2 := by nlinarith [Real.sqrt_nonneg (max S₁ 0)]
    exact ⟨hxK, (div_le_iff₀ hI₀_pos).2
      (hS₁ _ (by linarith [(ellipsoidCoord_bounds hd1 ha hxK).1, le_max_left S₁ 0])).le⟩
  have hflux : Tendsto (fun R : ℝ ↦ ∫ y in sphere (0 : EuclideanSpace ℝ (Fin d)) R,
      ⟪-ellipsoidGrad ha y, ‖y‖⁻¹ • y⟫_ℝ ∂μHE[d - 1]) atTop (𝓝 S) := by
    have hlim_aux : ∀ c : ℝ, Tendsto (fun R : ℝ ↦ (2 / I₀) * R ^ (d - 2) *
        (R ^ 2 + c) ^ (-(d : ℝ) / 2) * (R ^ 2 - c)) atTop (𝓝 (2 / I₀)) := fun c ↦ by
      have hq : Tendsto (fun R : ℝ ↦ c / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_id)
      have hlim1 : Tendsto (fun R : ℝ ↦ (2 / I₀) * ((1 + c / R ^ 2) ^ (-(d : ℝ) / 2) *
          (1 - c / R ^ 2))) atTop (𝓝 (2 / I₀)) := by
        simpa using (((hq.const_add (1 : ℝ)).rpow_const (Or.inl (by norm_num))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)).const_mul (2 / I₀)
      refine hlim1.congr' ((eventually_gt_atTop (√(|c| + 1) + 1)).mono fun R hR ↦ ?_)
      have hR0 : 0 < R := by linarith [Real.sqrt_nonneg (|c| + 1)]
      have hsq := pow_lt_pow_left₀ (by linarith : √(|c| + 1) < R) (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at hsq
      rw [show 1 + c / R ^ 2 = (R ^ 2 + c) * (R ^ 2)⁻¹ by field_simp [(sq_pos_of_pos hR0).ne'],
        Real.mul_rpow (by linarith [neg_abs_le c]) (inv_nonneg.2 (sq_nonneg R)),
        show ((R ^ 2)⁻¹) ^ (-(d : ℝ) / 2) = R ^ (d : ℝ) from by
          rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le,
            ← Real.rpow_mul hR0.le]; congr 1; ring,
        mul_assoc, show R ^ (d : ℝ) * (1 - c / R ^ 2) = R ^ (d - 2) * (R ^ 2 - c) from by
          rw [Real.rpow_natCast, show R ^ d = R ^ (d - 2) * R ^ 2 by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]]; field_simp [hR0.ne']]; ring
    refine tendsto_sphere_integral_of_pinch
      (lo := fun R ↦ (2 / I₀) * R ^ (d - 2) * (R ^ 2 + aMax ^ 2) ^ (-(d : ℝ) / 2) *
        (R ^ 2 - aMax ^ 2))
      (hi := fun R ↦ (2 / I₀) * R ^ (d - 2) * (R ^ 2 - aMax ^ 2) ^ (-(d : ℝ) / 2) *
        (R ^ 2 + aMax ^ 2)) ?_ ?_ (hlim_aux (aMax ^ 2))
      (by simpa [sub_neg_eq_add, sub_eq_add_neg] using hlim_aux (-(aMax ^ 2)))
    · filter_upwards [eventually_gt_atTop aMax] with R hR y hy
      have hnorm : R = ‖y‖ := (mem_sphere_zero_iff_norm.1 hy).symm
      have hy0 : y ≠ 0 := fun h ↦ by linarith [hnorm, h ▸ norm_zero, haMax_pos.trans hR]
      exact (((contDiffAt_ellipsoidGrad ha (hout_of_gt y (hnorm ▸ hR)) 0).continuousAt.neg).inner
        ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy0)).smul
          continuousAt_id)).continuousWithinAt
    · filter_upwards [eventually_gt_atTop aMax] with R hR u hu
      have hR0 : 0 < R := haMax_pos.trans hR
      have hnormRu : ‖R • u‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR0.le, mem_sphere_zero_iff_norm.1 hu, mul_one]
      have hxRu := hout_of_gt (R • u) (by rw [hnormRu]; exact hR)
      set s := ellipsoidCoord ha (R • u); set Q := ellipsoidQ a (R • u) s
      set P := ellipsoidIntegrand a s; have hs_pos := ellipsoidCoord_pos ha hxRu
      have hQ_pos := ellipsoidQ_pos ha hxRu hs_pos.le
      have hR2 : 0 < R ^ 2 - aMax ^ 2 := by nlinarith
      have hsb := ellipsoidCoord_bounds hd1 ha hxRu; rw [hnormRu] at hsb
      have hais : ∀ i : Fin d, R ^ 2 - aMax ^ 2 ≤ a i ^ 2 + s ∧ a i ^ 2 + s ≤ R ^ 2 + aMax ^ 2 :=
        fun i ↦ ⟨by linarith [sq_pos_of_pos (ha i), hsb.1], by linarith [ha_le i, hsb.2]⟩
      set w : Fin d → ℝ := fun i ↦ (R • u) i ^ 2 / (a i ^ 2 + s)
      have hw1 : ∑ i : Fin d, w i = 1 := ellipsoidPhi_ellipsoidCoord ha hxRu
      have hval : R ^ (d - 1) * ⟪-ellipsoidGrad ha (R • u), ‖R • u‖⁻¹ • (R • u)⟫_ℝ =
          (2 / I₀) * R ^ (d - 2) * (P * Q⁻¹) := by
        rw [show ‖R • u‖⁻¹ • (R • u) = u by
            rw [hnormRu, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul],
          inner_neg_left, PiLp.inner_apply]
        have h1 : ∀ j : Fin d, ⟪ellipsoidGrad ha (R • u) j, u j⟫_ℝ =
            -((2 / I₀) * P * Q⁻¹ * R⁻¹) * w j := fun j ↦ by
          have hai : a j ^ 2 + s ≠ 0 := (by linarith [sq_pos_of_pos (ha j)] : 0 < a j ^ 2 + s).ne'
          change u j * (-(2 / I₀) * P * ((R * u j) / ((a j ^ 2 + s) * Q))) =
            -((2 / I₀) * P * Q⁻¹ * R⁻¹) * ((R * u j) ^ 2 / (a j ^ 2 + s))
          field_simp [hai, hQ_pos.ne', hR0.ne']
        simp_rw [h1, ← Finset.mul_sum, hw1, mul_one, neg_neg, show d - 1 = (d - 2) + 1 by omega,
          pow_succ]; field_simp [hR0.ne']
      have hexp : (d : ℝ) * -(1 / 2 : ℝ) = -(d : ℝ) / 2 := by ring
      have hprod_hi : ∏ i : Fin d, (a i ^ 2 + s) ≤ (R ^ 2 + aMax ^ 2) ^ d :=
        (Finset.prod_le_prod₀ (fun i _ ↦ by linarith [sq_pos_of_pos (ha i)])
          fun i _ ↦ (hais i).2).trans_eq (by simp)
      have hprod_lo : (R ^ 2 - aMax ^ 2) ^ d ≤ ∏ i : Fin d, (a i ^ 2 + s) :=
        (by simp : (R ^ 2 - aMax ^ 2) ^ d = ∏ _i : Fin d, (R ^ 2 - aMax ^ 2)).trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ hR2.le) fun i _ ↦ (hais i).1)
      have hP_lo : (R ^ 2 + aMax ^ 2) ^ (-(d : ℝ) / 2) ≤ P :=
        (Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun i _ ↦ by
          linarith [sq_pos_of_pos (ha i)]) hprod_hi (by norm_num)).trans_eq' (by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hexp])
      have hP_hi : P ≤ (R ^ 2 - aMax ^ 2) ^ (-(d : ℝ) / 2) :=
        (Real.rpow_le_rpow_of_nonpos (pow_pos hR2 d) hprod_lo (by norm_num)).trans_eq (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR2.le, hexp])
      have hQ_rw : Q = ∑ i : Fin d, (a i ^ 2 + s)⁻¹ * w i := Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [w]; field_simp [(by linarith [sq_pos_of_pos (ha i)] : 0 < a i ^ 2 + s).ne']
      have hQ_lo : R ^ 2 - aMax ^ 2 ≤ Q⁻¹ := le_inv_of_le_inv₀ hQ_pos <| hQ_rw ▸
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (inv_anti₀ hR2 (hais i).1)
          (by positivity)).trans_eq (by rw [← Finset.mul_sum, hw1, mul_one])
      have hQ_hi : Q⁻¹ ≤ R ^ 2 + aMax ^ 2 := inv_le_of_inv_le₀ (by positivity) <| hQ_rw ▸
        (by rw [← Finset.mul_sum, hw1, mul_one] :
          ∑ i : Fin d, (R ^ 2 + aMax ^ 2)⁻¹ * w i = (R ^ 2 + aMax ^ 2)⁻¹).symm ▸
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (inv_anti₀
            (by linarith [sq_pos_of_pos (ha i)] : 0 < a i ^ 2 + s) (hais i).2) (by positivity)
      rw [hval]; have hcoeff : 0 ≤ (2 / I₀) * R ^ (d - 2) := by positivity
      exact ⟨(mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left
          (mul_le_mul hP_lo hQ_lo hR2.le (Real.rpow_nonneg (by positivity) _)) hcoeff),
        (mul_le_mul_of_nonneg_left (mul_le_mul hP_hi hQ_hi (inv_nonneg.2 hQ_pos.le)
          (Real.rpow_nonneg hR2.le _)) hcoeff).trans_eq (mul_assoc _ _ _).symm⟩
  let H : ExteriorHarmonic d :=
    { K_in := Convex.closedEllipsoid a, u := ellipsoidPotFun ha, gradU := ellipsoidGrad ha, S := S
      hKin := Convex.isCompact_closedEllipsoid ha, hu_diff := fun _ ↦ hasFDerivAt_ellipsoidPotFun ha
      hg_at := fun n _ hx ↦ contDiffAt_ellipsoidGrad ha hx n
      hdiv := fun _ ↦ fderivDivergence_ellipsoidGrad ha
      hu_nhd := hu_nhd, hu_top := hu_top, hS_pos := hS_pos, hflux := hflux }
  have hlow := dirichletCapacity_lower_of_harmonic hd1 H subset_rfl
    (fun _ hx ↦ div_pos (ellipsoidTail_pos hd ha (ellipsoidCoord_pos ha hx).le) hI₀_pos)
    (fun _ hx ↦ (div_lt_one hI₀_pos).2 (ellipsoidTail_lt_of_pos ha (ellipsoidCoord_pos ha hx)))
  have hupp_real : (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Convex.closedEllipsoid a) ⊤).toReal ≤ S := tendsto_one_sub_four_inv_mul_ge fun ε hε ↦ by
    obtain ⟨v, hv1, _, hv_en⟩ :=
      exists_testFunction_harmonic_energy hd1 H hε.1 (by linarith [hε.2])
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (inv_nonneg.2 (by linarith [hε.2])) hS_pos.le)
      (((dirichletCapacity_le_of_testFunction v fun x hx ↦ (hv1 x hx).ge).trans_eq
        (TauCeti.Wiener.setLIntegral_enorm_fderiv_sq_eq_ofReal_integral volume v)).trans
        (ENNReal.ofReal_le_ofReal hv_en))
  have hupp : dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Convex.closedEllipsoid a) ⊤ ≤ ENNReal.ofReal S :=
    (ENNReal.ofReal_toReal (dirichletCapacity_lt_top_of_isBounded
      (Convex.isCompact_closedEllipsoid ha).isBounded).ne).symm ▸
      ENNReal.ofReal_le_ofReal hupp_real
  rw [le_antisymm hupp hlow, ENNReal.toReal_ofReal hS_pos.le, hS_eq]

end EllipsoidCapacity

/-! ### 5. Exact Capacity of Closed Euclidean Balls -/

section BallCapacity

/-- Exact whole-space Dirichlet $2$-capacity of the unit closed ball in $\mathbb{R}^d$ for
$d \ge 3$. -/
theorem dirichletCapacity_closedBall_one_top {d : ℕ} (hd : 3 ≤ d) :
    dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ⊤ =
      ENNReal.ofReal ((d : ℝ) * ((d : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have heq : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
      Convex.closedEllipsoid (fun _ : Fin d ↦ (1 : ℝ)) := by
    ext x; rw [mem_closedBall_zero_iff, Convex.mem_closedEllipsoid,
      ← sq_le_one_iff₀ (norm_nonneg x), EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hcap := dirichletCapacity_closedEllipsoid hd (fun _ : Fin d ↦ zero_lt_one)
  rw [← heq, ellipsoidCapacityIntegral_one hd] at hcap
  have hreal : (dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ⊤).toReal =
      (d : ℝ) * ((d : ℝ) - 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [hcap]; field_simp [(by linarith : (d : ℝ) - 2 ≠ 0), (by linarith : (d : ℝ) / 2 - 1 ≠ 0)]
  rw [← ENNReal.ofReal_toReal (dirichletCapacity_lt_top_of_isBounded
    (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1))).ne, hreal]

/-- Exact whole-space Dirichlet $2$-capacity of any closed ball `Metric.closedBall x₀ r` in
$\mathbb{R}^d$ for $d \ge 3$ and $0 \le r$. -/
theorem dirichletCapacity_closedBall_top {d : ℕ} (hd : 3 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall x₀ r) ⊤ =
      ENNReal.ofReal (r ^ (d - 2) * ((d : ℝ) * ((d : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa [Metric.closedBall_zero, zero_pow (by omega : d - 2 ≠ 0)] using
      dirichletCapacity_singleton_eq_zero (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (by simpa [finrank_euclideanSpace_fin] using hd) (U := ⊤) (mem_univ x₀)
  · have himg : Metric.closedBall x₀ r = (AffineIsometryEquiv.vaddConst ℝ x₀) ''
        ((r • ·) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      ext y; simp only [Set.mem_image, mem_closedBall, dist_eq_norm,
        AffineIsometryEquiv.coe_vaddConst, vadd_eq_add]
      refine ⟨fun hy ↦ ⟨y - x₀, ⟨r⁻¹ • (y - x₀), ?_, smul_inv_smul₀ hr_pos.ne' _⟩,
          sub_add_cancel y x₀⟩, ?_⟩
      · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
          inv_mul_le_iff₀ hr_pos]; simpa using hy
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr_pos.le]
        simpa using mul_le_of_le_one_right hr_pos.le hw
    rw [himg, dirichletCapacity_top_image_affineIsometryEquiv,
      dirichletCapacity_top_smul (by omega : 2 ≤ d) hr_pos,
      dirichletCapacity_closedBall_one_top hd, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]

end BallCapacity

end MeasureTheory

end
