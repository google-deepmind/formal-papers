/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry
public import PaperLib.Analysis.Spectral.TorsionalRigidity.BoundaryDistance

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Hersch–Protter Inradius Lower Bound for Bounded Open Convex Domains

Establishes the Hersch–Protter geometric lower bound
`π² / (4 ρ(Ω)²) ≤ λ₁(Ω)` for the first variational Dirichlet eigenvalue of the Laplacian on
every nonempty, bounded, open convex domain `Ω ⊆ ℝ^d` (`d ≥ 1`) under standard Lean axioms,
together with exact inradius formulas for open intervals and coordinate boxes and concrete
sharpness and strict-inequality witnesses on `(0, 1)` and `(0, 1)²`.

## Main declarations

* `DirichletLaplacian.hersch_protter_dirichletVariationalEigenvalue_one`: the Hersch–Protter
  inradius lower bound `π² / (4 * inradius Ω ^ 2) ≤ dirichletVariationalEigenvalue Ω 1` for any
  nonempty, bounded, open convex set `Ω ⊆ ℝ^d` (`d ≥ 1`).
* `DirichletLaplacian.inradius_intervalDomain`: exact inradius `(b - a) / 2` of `intervalDomain a b`
  when `a < b`.
* `DirichletLaplacian.inradius_boxDomain`: exact inradius `minᵢ (bᵢ - aᵢ) / 2` of `boxDomain a b`
  for `d ≥ 1` and `aᵢ < bᵢ`.
* `DirichletLaplacian.hersch_protter_intervalDomain_zero_one_eq`: sharpness witness on `(0, 1)`,
  where equality holds (`π² / (4 ρ((0, 1))²) = π² = λ₁((0, 1))`).
* `DirichletLaplacian.hersch_protter_unitSquare_lt`: strict-inequality non-vacuity witness on the
  open unit square `(0, 1)²`, where `π² / (4 ρ((0, 1)²)²) = π² < 2π² = λ₁((0, 1)²)`.

## References

* Kei Funano, *Some universal inequalities for Dirichlet eigenvalues of the Laplacian on a
  Euclidean convex domain*, arXiv:2604.11114 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletLaplacian

open Bornology Filter InnerProductSpace _root_.MeasureTheory Metric Set TauCeti TauCeti.PDE
open TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Real Topology

/-! ### 1D Half-Interval Picone Inequality -/

section HalfIntervalPicone

private theorem halfInterval_picone {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f =ᶠ[𝓝 0] 0) :
    (Real.pi / (2 * L)) ^ 2 * ∫ t in Ioo 0 L, f t ^ 2 ≤
      ∫ t in Ioo 0 L, deriv f t ^ 2 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hf0
  let δ : ℝ := min (r / 2) (L / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos hL)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_lt_L : δ < L := (min_le_right _ _).trans_lt (half_lt_self hL)
  have hδ_le_L : δ ≤ L := hδ_lt_L.le
  have hzero_on : ∀ t ∈ Icc 0 δ, f t = 0 ∧ deriv f t = 0 := by
    intro t ht
    have hev : f =ᶠ[𝓝 t] 0 := by
      refine Filter.Eventually.mono (Metric.ball_mem_nhds t (sub_pos.2 hδ_lt_r)) fun s hs ↦ ?_
      apply hball
      rw [Real.dist_eq, sub_zero]
      have hts : |s - t| < r - δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have htab : |t| ≤ δ := (abs_of_nonneg ht.1).le.trans ht.2
      calc |s| = |(s - t) + t| := by ring_nf
        _ ≤ |s - t| + |t| := abs_add_le _ _
        _ < (r - δ) + δ := add_lt_add_of_lt_of_le hts htab
        _ = r := by ring
    exact ⟨hev.eq_of_nhds, by simpa using hev.deriv_eq⟩
  let ω : ℝ := Real.pi / (2 * L)
  have hω_pos : 0 < ω := div_pos Real.pi_pos (by positivity)
  let q : ℝ → ℝ := fun t ↦ ω * Real.cos (ω * t) / Real.sin (ω * t)
  let H : ℝ → ℝ := fun t ↦ f t ^ 2 * q t
  let H' : ℝ → ℝ := fun t ↦
    deriv f t ^ 2 - ω ^ 2 * f t ^ 2 - (deriv f t - f t * q t) ^ 2
  have hsin_pos : ∀ t ∈ Icc δ L, 0 < Real.sin (ω * t) := fun t ht ↦ by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hω_pos (hδ_pos.trans_le ht.1)) ?_
    have hωt : ω * t ≤ Real.pi / 2 := by
      calc ω * t ≤ ω * L := mul_le_mul_of_nonneg_left ht.2 hω_pos.le
        _ = Real.pi / 2 := by dsimp only [ω]; field_simp [hL.ne']
    linarith [Real.pi_pos]
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hderiv_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hH_deriv : ∀ t ∈ uIcc δ L, HasDerivAt H (H' t) t := by
    intro t ht
    rw [uIcc_of_le hδ_le_L] at ht
    have hsin_ne : Real.sin (ω * t) ≠ 0 := (hsin_pos t ht).ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hsin_d : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
      simpa [mul_comm] using hlin.sin
    have hcos_d : HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * s))
        (-(ω ^ 2 * Real.sin (ω * t))) t := by
      have h := (hlin.cos).const_mul ω
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using h
    have hq_d : HasDerivAt q (-(ω ^ 2) - q t ^ 2) t := by
      have hdiv := hcos_d.div hsin_d hsin_ne
      have hsc : Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (ω * t)
      have heq : (-(ω ^ 2 * Real.sin (ω * t)) * Real.sin (ω * t) -
          ω * Real.cos (ω * t) * (ω * Real.cos (ω * t))) / Real.sin (ω * t) ^ 2 =
          -(ω ^ 2) - q t ^ 2 := by
        dsimp only [q]
        field_simp [hsin_ne]
      exact heq ▸ hdiv
    have hf_d : HasDerivAt (fun s : ℝ ↦ f s ^ 2) (2 * f t * deriv f t) t := by
      convert (hf_diff t).hasDerivAt.pow 2 using 1
      ring
    have hprod := hf_d.mul hq_d
    have heq' : 2 * f t * deriv f t * q t + f t ^ 2 * (-(ω ^ 2) - q t ^ 2) = H' t := by
      dsimp only [H']
      ring
    exact heq' ▸ hprod
  have hq_contOn : ContinuousOn q (uIcc δ L) := by
    rw [uIcc_of_le hδ_le_L]
    refine ContinuousOn.div
      (Continuous.continuousOn (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      (Continuous.continuousOn (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))
      (fun t ht ↦ (hsin_pos t ht).ne')
  have hH'_contOn : ContinuousOn H' (uIcc δ L) :=
    ((hderiv_cont.continuousOn.pow 2).sub
      (continuousOn_const.mul (hf.continuous.continuousOn.pow 2))).sub
      ((hderiv_cont.continuousOn.sub (hf.continuous.continuousOn.mul hq_contOn)).pow 2)
  have hFTC : ∫ t in δ..L, H' t = H L - H δ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH'_contOn.intervalIntegrable
  have hHL : H L = 0 := by
    have hωL : ω * L = Real.pi / 2 := by dsimp only [ω]; field_simp [hL.ne']
    simp [H, q, hωL, Real.cos_pi_div_two]
  have hHδ : H δ = 0 := by
    simp [H, (hzero_on δ ⟨hδ_pos.le, le_rfl⟩).1]
  have hrhs_cont : Continuous (fun t : ℝ ↦ deriv f t ^ 2 - ω ^ 2 * f t ^ 2) :=
    (hderiv_cont.pow 2).sub (continuous_const.mul (hf.continuous.pow 2))
  have hle_int : (0 : ℝ) ≤ ∫ t in δ..L, (deriv f t ^ 2 - ω ^ 2 * f t ^ 2) := by
    calc (0 : ℝ) = H L - H δ := by rw [hHL, hHδ, sub_zero]
      _ = ∫ t in δ..L, H' t := hFTC.symm
      _ ≤ ∫ t in δ..L, (deriv f t ^ 2 - ω ^ 2 * f t ^ 2) := by
        refine intervalIntegral.integral_mono_on hδ_le_L hH'_contOn.intervalIntegrable
          (hrhs_cont.intervalIntegrable δ L) fun t _ ↦ ?_
        dsimp only [H']
        linarith [sq_nonneg (deriv f t - f t * q t)]
  have hint1 : IntervalIntegrable (fun t ↦ deriv f t ^ 2) volume δ L :=
    (hderiv_cont.pow 2).intervalIntegrable δ L
  have hint2 : IntervalIntegrable (fun t ↦ ω ^ 2 * f t ^ 2) volume δ L :=
    (continuous_const.mul (hf.continuous.pow 2)).intervalIntegrable δ L
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hle_int
  have hf_zero_int : ∫ t in (0 : ℝ)..δ, f t ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le hδ_pos.le] at ht; simp [(hzero_on t ht).1],
      intervalIntegral.integral_zero]
  have hderiv_zero_int : ∫ t in (0 : ℝ)..δ, deriv f t ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le hδ_pos.le] at ht; simp [(hzero_on t ht).2],
      intervalIntegral.integral_zero]
  have hcf2 : Continuous (fun t : ℝ ↦ f t ^ 2) := hf.continuous.pow 2
  have hcd2 : Continuous (fun t : ℝ ↦ deriv f t ^ 2) := hderiv_cont.pow 2
  have hf_eq : ∫ t in Ioo 0 L, f t ^ 2 = ∫ t in δ..L, f t ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcf2.intervalIntegrable 0 δ) (hcf2.intervalIntegrable δ L),
      hf_zero_int, zero_add]
  have hderiv_eq : ∫ t in Ioo 0 L, deriv f t ^ 2 = ∫ t in δ..L, deriv f t ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcd2.intervalIntegrable 0 δ) (hcd2.intervalIntegrable δ L),
      hderiv_zero_int, zero_add]
  dsimp only [ω] at hle_int
  rw [hf_eq, hderiv_eq]
  linarith

end HalfIntervalPicone

/-! ### Voronoi-Sector Decomposition and Polytope Poincaré Inequality -/

section PolytopePoincare

private def halfspaceInter {d N : ℕ} (ν : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x | ∀ i : Fin N, ⟪ν i, x⟫_ℝ < c i}, by
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin N, ⟪ν i, x⟫_ℝ < c i} =
      ⋂ i : Fin N, (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪ν i, x⟫_ℝ) ⁻¹' Iio (c i) by
        ext x; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage (continuous_const.inner continuous_id)⟩

private theorem mem_halfspaceInter {d N : ℕ} {ν : Fin N → EuclideanSpace ℝ (Fin d)}
    {c : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfspaceInter ν c ↔ ∀ i : Fin N, ⟪ν i, x⟫_ℝ < c i :=
  Iff.rfl

private theorem norm_fderiv_testFunction_sq {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(Omega, ℝ)) :
    Integrable (fun x ↦ (φ x) ^ 2) volume ∧
      Integrable (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) volume := by
  have h1 : Integrable (fun x ↦ (φ x) ^ 2) volume :=
    (φ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
  have hgrad0 : ∀ x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := fun x hx ↦ by
    have hev : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      notMem_tsupport_iff_eventuallyEq.1 hx
    simp [gradient, ((hasFDerivAt_const (𝕜 := ℝ) 0 x).congr_of_eventuallyEq hev).fderiv]
  have h2 : Integrable (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) volume :=
    ((φ.contDiff.continuous_gradient (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
        change ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 = 0
        rw [hgrad0 x hx, norm_zero, zero_pow two_ne_zero])
  exact ⟨h1, h2⟩

private theorem polytope_sector_slice_bound {m N : ℕ}
    {ν : Fin N → EuclideanSpace ℝ (Fin (m + 1))} (hν : ∀ i, ‖ν i‖ = 1) (c : Fin N → ℝ)
    (hP_bd : Bornology.IsBounded
      (halfspaceInter ν c : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (i : Fin N) (φ : 𝓓(halfspaceInter ν c, ℝ)) :
    (Real.pi / (2 * inradius (halfspaceInter ν c))) ^ 2 *
        ∫ x in {x ∈ (halfspaceInter ν c : Set (EuclideanSpace ℝ (Fin (m + 1)))) |
          (∀ j, c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ) ∧
            ∀ j < i, c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ}, (φ x) ^ 2 ≤
      ∫ x in {x ∈ (halfspaceInter ν c : Set (EuclideanSpace ℝ (Fin (m + 1)))) |
        (∀ j, c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ) ∧
          ∀ j < i, c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ},
        ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2 := by
  let P := halfspaceInter ν c
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x ∈ (P : Set (EuclideanSpace ℝ (Fin (m + 1)))) |
      (∀ j, c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ) ∧
        ∀ j < i, c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ}
  have hS_meas : MeasurableSet S := by
    have hcont (j : Fin N) : Continuous
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ c j - ⟪ν j, x⟫_ℝ) :=
      continuous_const.sub (continuous_const.inner continuous_id)
    have h1 : IsClosed {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ∀ j, c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ} := by
      rw [show {x : EuclideanSpace ℝ (Fin (m + 1)) |
          ∀ j, c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ} =
        ⋂ j : Fin N, {x | c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ} by ext; simp]
      exact isClosed_iInter fun j ↦ isClosed_le (hcont i) (hcont j)
    have h2 : IsOpen {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ∀ j < i, c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ} := by
      rw [show {x : EuclideanSpace ℝ (Fin (m + 1)) |
          ∀ j < i, c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ} =
        ⋂ j ∈ Finset.univ.filter (· < i), {x | c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ} by
          ext; simp]
      exact isOpen_biInter_finset fun j _ ↦ isOpen_lt (hcont i) (hcont j)
    exact (P.isOpen.measurableSet.inter (h1.measurableSet.inter h2.measurableSet))
  have hv_orth : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict
      (fun _ : Fin (m + 1) ↦ ν i)) := by
    rw [orthonormal_iff_ite]
    intro a b
    obtain rfl := Subtype.ext ((mem_singleton_iff.1 a.property).trans
        (mem_singleton_iff.1 b.property).symm)
    simp [hν i]
  obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).trans (Fintype.card_fin (m + 1)).symm)
    hv_orth
  have hb0' : b 0 = ν i := hb0 0 (mem_singleton 0)
  let e₀ : ℝ ≃ᵐ ℝ :=
    { toFun := fun t ↦ c i - t, invFun := fun t ↦ c i - t,
      left_inv := fun t ↦ by ring, right_inv := fun t ↦ by ring,
      measurable_toFun := (continuous_const.sub continuous_id).measurable,
      measurable_invFun := (continuous_const.sub continuous_id).measurable }
  let slab0 : ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
  let step1 : ℝ × (Fin m → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    e₀.prodCongr (MeasurableEquiv.refl _)
  let Φ : ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    (step1.trans slab0).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have hmp_slab0 : MeasurePreserving slab0 (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).comp <| by
      simpa [volume_pi] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0).symm
  have hmp_e₀ : MeasurePreserving e₀ volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left (c i)
  have hmp_step1 : MeasurePreserving step1 (volume.prod volume) (volume.prod volume) :=
    hmp_e₀.prod (MeasurePreserving.id volume)
  have hmp_Φ : MeasurePreserving Φ (volume.prod volume) volume :=
    b.measurePreserving_repr_symm.comp (hmp_slab0.comp hmp_step1)
  have hΦ_eq (t : ℝ) (y : Fin m → ℝ) :
      Φ (t, y) = (c i - t) • ν i + ∑ j : Fin m, y j • b j.succ := by
    have h1 : Φ (t, y) = b.repr.symm (WithLp.toLp 2 (Fin.insertNth 0 (c i - t) y)) := rfl
    rw [h1, ← b.sum_repr_symm, Fin.sum_univ_succ]
    simp [Fin.insertNth_zero', hb0']
  have hΦ_line (t : ℝ) (y : Fin m → ℝ) : Φ (t, y) = Φ (0, y) - t • ν i := by
    rw [hΦ_eq t y, hΦ_eq 0 y, sub_zero, sub_smul]
    abel
  have hΦ_inner (t : ℝ) (y : Fin m → ℝ) : ⟪ν i, Φ (t, y)⟫_ℝ = c i - t := by
    rw [hΦ_eq t y, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν i,
      one_pow, mul_one, inner_sum, Finset.sum_eq_zero (fun j _ ↦ ?_), add_zero]
    rw [inner_smul_right, ← hb0', b.orthonormal.inner_eq_zero (Fin.succ_ne_zero j).symm,
      mul_zero]
  have hcompl : (P : Set (EuclideanSpace ℝ (Fin (m + 1))))ᶜ.Nonempty := by
    refine ⟨c i • ν i, fun hmem ↦ ?_⟩
    have hlt := hmem i
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hν i, one_pow, mul_one] at hlt
    exact lt_irrefl (c i) hlt
  have hslice_bound : ∀ y : Fin m → ℝ,
      (Real.pi / (2 * inradius P)) ^ 2 * ∫ t : ℝ, S.indicator (fun x ↦ (φ x) ^ 2) (Φ (t, y)) ≤
        ∫ t : ℝ, S.indicator (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2)
          (Φ (t, y)) := by
    intro y
    let A : Set ℝ := {t : ℝ | Φ (t, y) ∈ S}
    have hA_meas : MeasurableSet A :=
      hS_meas.preimage (by
        have hc : Continuous fun t : ℝ ↦ Φ (0, y) - t • ν i :=
          continuous_const.sub (continuous_id.smul continuous_const)
        simpa only [funext fun t ↦ hΦ_line t y] using hc.measurable)
    have hA_sub : A ⊆ Ioc 0 (inradius P) := by
      intro t ht
      have htP : Φ (t, y) ∈ P := ht.1
      have hti : c i - ⟪ν i, Φ (t, y)⟫_ℝ = t := by rw [hΦ_inner]; ring
      have ht_pos : 0 < t := by rw [← hti]; linarith [htP i]
      have hball : Metric.ball (Φ (t, y)) t ⊆ (P : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
        intro w hw j
        have hdist : ‖w - Φ (t, y)‖ < t := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hle_j : t ≤ c j - ⟪ν j, Φ (t, y)⟫_ℝ :=
          calc t = c i - ⟪ν i, Φ (t, y)⟫_ℝ := hti.symm
            _ ≤ c j - ⟪ν j, Φ (t, y)⟫_ℝ := ht.2.1 j
        have hcs : ⟪ν j, w - Φ (t, y)⟫_ℝ ≤ ‖w - Φ (t, y)‖ := by
          calc ⟪ν j, w - Φ (t, y)⟫_ℝ ≤ ‖ν j‖ * ‖w - Φ (t, y)‖ := real_inner_le_norm _ _
            _ = ‖w - Φ (t, y)‖ := by rw [hν j, one_mul]
        have hadd : ⟪ν j, w⟫_ℝ = ⟪ν j, Φ (t, y)⟫_ℝ + ⟪ν j, w - Φ (t, y)⟫_ℝ := by
          rw [← inner_add_right, add_sub_cancel]
        linarith
      have hle_bd : t ≤ boundaryDist P (Φ (t, y)) := by
        rw [boundaryDist_def]
        refine (Metric.le_infDist hcompl).2 fun z hz ↦ ?_
        by_contra hlt
        push Not at hlt
        exact hz (hball (by rwa [Metric.mem_ball, dist_comm]))
      exact ⟨ht_pos, hle_bd.trans (boundaryDist_le_inradius hP_bd htP)⟩
    have hind_val : (fun t ↦ S.indicator (fun x ↦ (φ x) ^ 2) (Φ (t, y))) =
        A.indicator (fun t ↦ (φ (Φ (t, y))) ^ 2) := by
      ext t; by_cases ht : Φ (t, y) ∈ S <;> simp [A, ht]
    have hind_grad : (fun t ↦ S.indicator
        (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2) (Φ (t, y))) =
        A.indicator (fun t ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y))‖ ^ 2) := by
      ext t; by_cases ht : Φ (t, y) ∈ S <;> simp [A, ht]
    rw [hind_val, hind_grad, integral_indicator hA_meas, integral_indicator hA_meas]
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · simp [hAe]
    · let L : ℝ := sSup A
      have hL_pos : 0 < L := by
        obtain ⟨t₀, ht₀⟩ := hAne
        exact (hA_sub ht₀).1.trans_le (le_csSup ⟨inradius P, fun _ ht ↦ (hA_sub ht).2⟩ ht₀)
      have hL_le : L ≤ inradius P := csSup_le hAne fun _ ht ↦ (hA_sub ht).2
      have hIoo_sub : Ioo 0 L ⊆ A := by
        intro s hs
        obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup hAne hs.2
        have hts_nn : 0 ≤ t - s := (sub_pos.2 hst).le
        have hstep (j : Fin N) :
            c j - ⟪ν j, Φ (s, y)⟫_ℝ ≥ (c j - ⟪ν j, Φ (t, y)⟫_ℝ) - (t - s) := by
          have hdiff : Φ (s, y) = Φ (t, y) + (t - s) • ν i := by
            rw [hΦ_line s y, hΦ_line t y, sub_smul]
            abel
          have hcs : ⟪ν j, ν i⟫_ℝ ≤ 1 := by
            calc ⟪ν j, ν i⟫_ℝ ≤ ‖ν j‖ * ‖ν i‖ := real_inner_le_norm _ _
              _ = 1 := by rw [hν j, hν i, mul_one]
          rw [hdiff, inner_add_right, inner_smul_right]
          nlinarith
        have hsi : c i - ⟪ν i, Φ (s, y)⟫_ℝ = s := by rw [hΦ_inner]; ring
        have hti : c i - ⟪ν i, Φ (t, y)⟫_ℝ = t := by rw [hΦ_inner]; ring
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
        · have hj_ge := hstep j
          have htj := ht.2.1 j
          rw [hti] at htj
          linarith [hs.1]
        · rw [hsi]
          have hj_ge := hstep j
          have htj := ht.2.1 j
          rw [hti] at htj
          linarith
        · rw [hsi]
          have hj_ge := hstep j
          have htj := ht.2.2 j hj
          rw [hti] at htj
          linarith
      have hA_sub_L : A ⊆ Ioc 0 L := fun t ht ↦
        ⟨(hA_sub ht).1, le_csSup ⟨inradius P, fun _ h ↦ (hA_sub h).2⟩ ht⟩
      have hAe_eq : A =ᵐ[volume] Ioo 0 L := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun t ⟨htA, htI⟩ ↦ ?_) (measure_singleton L),
          measure_mono_null (fun t ⟨htI, htA⟩ ↦ htA (hIoo_sub htI))
            (by simp : volume (∅ : Set ℝ) = 0)⟩
        have hIoc := hA_sub_L htA
        exact (hIoc.2.eq_or_lt.resolve_right fun hlt ↦ htI ⟨hIoc.1, hlt⟩)
      rw [setIntegral_congr_set hAe_eq, setIntegral_congr_set hAe_eq]
      let f : ℝ → ℝ := fun t ↦ φ (Φ (t, y))
      have hΦ_contDiff : ContDiff ℝ 1 (fun t : ℝ ↦ Φ (t, y)) := by
        have heq : (fun t : ℝ ↦ Φ (t, y)) = fun t ↦ Φ (0, y) - t • ν i :=
          funext fun t ↦ hΦ_line t y
        rw [heq]
        exact contDiff_const.sub (contDiff_id.smul contDiff_const)
      have hf_cd : ContDiff ℝ 1 f := (φ.contDiff.of_le (by simp)).comp hΦ_contDiff
      have hf0 : f =ᶠ[𝓝 0] 0 := by
        have h0_not_P : Φ (0, y) ∉ (P : Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun hmem ↦ by
          have hlt := hmem i
          rw [hΦ_inner, sub_zero] at hlt
          exact lt_irrefl (c i) hlt
        have h0_not_ts : Φ (0, y) ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          fun h ↦ h0_not_P (φ.tsupport_subset h)
        have hev : ∀ᶠ t in 𝓝 0,
            Φ (t, y) ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          ((isClosed_tsupport _).isOpen_compl.preimage hΦ_contDiff.continuous).mem_nhds
            h0_not_ts
        exact hev.mono fun t ht ↦
          show (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y)) = 0 from
            image_eq_zero_of_notMem_tsupport ht
      have hpicone := halfInterval_picone hL_pos hf_cd hf0
      have hinr_pos : 0 < inradius P := hL_pos.trans_le hL_le
      have hcoeff : (Real.pi / (2 * inradius P)) ^ 2 ≤ (Real.pi / (2 * L)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      have hmul : (Real.pi / (2 * inradius P)) ^ 2 * ∫ t in Ioo 0 L, f t ^ 2 ≤
          (Real.pi / (2 * L)) ^ 2 * ∫ t in Ioo 0 L, f t ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (integral_nonneg fun _ ↦ sq_nonneg _)
      have hderiv_le : ∀ t : ℝ, deriv f t ^ 2 ≤
          ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y))‖ ^ 2 := by
        intro t
        have hline_d : HasDerivAt (fun s : ℝ ↦ Φ (s, y)) (-ν i) t := by
          have heq : (fun s : ℝ ↦ Φ (s, y)) = fun s ↦ Φ (0, y) - s • ν i :=
            funext fun s ↦ hΦ_line s y
          rw [heq]
          simpa using ((hasDerivAt_id t).smul_const (ν i)).const_sub (Φ (0, y))
        have hφ_d : HasFDerivAt (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y))) (Φ (t, y)) :=
          (φ.contDiff.differentiable (by simp) _).hasFDerivAt
        have hf_d : HasDerivAt f
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y)) (-ν i)) t :=
          hφ_d.comp_hasDerivAt t hline_d
        have hgrad_eq : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y)) (-ν i) =
            ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y)), -ν i⟫_ℝ := by
          rw [inner_gradient_left]
        rw [hf_d.deriv, hgrad_eq, ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y)), -ν i⟫_ℝ|
            ≤ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y))‖ * ‖-ν i‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y))‖ := by
              rw [norm_neg, hν i, mul_one]
      have hint_d : IntegrableOn (fun t ↦ deriv f t ^ 2) (Ioo 0 L) volume :=
        ((hf_cd.continuous_deriv le_rfl).pow 2).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hint_g : IntegrableOn
          (fun t ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (Φ (t, y))‖ ^ 2)
          (Ioo 0 L) volume :=
        ((((φ.contDiff.continuous_gradient (by simp)).comp
          hΦ_contDiff.continuous).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      exact hmul.trans (hpicone.trans (setIntegral_mono_on hint_d hint_g measurableSet_Ioo
        fun t _ ↦ hderiv_le t))
  obtain ⟨hphi_int, hgrad_int⟩ := norm_fderiv_testFunction_sq φ
  have h1 : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ S.indicator (fun x ↦ (φ x) ^ 2) (Φ p))
      (volume.prod volume) :=
    hmp_Φ.integrable_comp_of_integrable (hphi_int.indicator hS_meas)
  have h2 : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
      S.indicator (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2) (Φ p))
      (volume.prod volume) :=
    hmp_Φ.integrable_comp_of_integrable (hgrad_int.indicator hS_meas)
  calc (Real.pi / (2 * inradius P)) ^ 2 * ∫ x in S, (φ x) ^ 2
      = (Real.pi / (2 * inradius P)) ^ 2 * ∫ x, S.indicator (fun z ↦ (φ z) ^ 2) x := by
        rw [integral_indicator hS_meas]
    _ = (Real.pi / (2 * inradius P)) ^ 2 *
          ∫ p : ℝ × (Fin m → ℝ),
            S.indicator (fun z ↦ (φ z) ^ 2) (Φ p) ∂(volume.prod volume) := by
        rw [← hmp_Φ.integral_comp' (g := S.indicator (fun z ↦ (φ z) ^ 2))]
    _ = ∫ y : Fin m → ℝ, (Real.pi / (2 * inradius P)) ^ 2 *
          ∫ t : ℝ, S.indicator (fun z ↦ (φ z) ^ 2) (Φ (t, y)) := by
        rw [integral_prod_symm _ h1, ← integral_const_mul]
    _ ≤ ∫ y : Fin m → ℝ, ∫ t : ℝ, S.indicator
          (fun z ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z‖ ^ 2) (Φ (t, y)) :=
        integral_mono (h1.integral_prod_right.const_mul _) h2.integral_prod_right hslice_bound
    _ = ∫ p : ℝ × (Fin m → ℝ), S.indicator
          (fun z ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z‖ ^ 2)
          (Φ p) ∂(volume.prod volume) :=
        (integral_prod_symm _ h2).symm
    _ = ∫ x, S.indicator (fun z ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z‖ ^ 2) x :=
        hmp_Φ.integral_comp'
          (g := S.indicator (fun z ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z‖ ^ 2))
    _ = ∫ x in S, ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2 :=
        integral_indicator hS_meas

private theorem w1p0_poincare_of_testFunction {d : ℕ}
    (P : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ)
    (htest : ∀ φ : 𝓓(P, ℝ),
      C * ∫ x, (φ x) ^ 2 ≤ ∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2)
    (u : W1p0 volume P 2) :
    C * dirichletL2NormSq u ≤ dirichletEnergy u := by
  have hclosed : IsClosed {v : W1p volume P 2 |
      C * ‖W1p.value v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2} :=
    isClosed_le (continuous_const.mul (W1p.value.continuous.norm.pow 2))
      (W1p.gradient.continuous.norm.pow 2)
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.property
  · rw [mem_ofPred_eq, ← dirichletL2NormSq_def, ← dirichletEnergy_def] at hmem
    exact hmem
  have hval_eq : ∫ x in (P : Set _), (W1p.value (W1p.ofTestFunctionₗ volume P 2 φ) x) ^ 2 =
      ∫ x, (φ x) ^ 2 :=
    (integral_congr_ae <| (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono
      fun _ hx ↦ by rw [hx]).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)),
          zero_pow two_ne_zero])
  have hgrad0 : ∀ x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := fun x hx ↦ by
    have hev : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      notMem_tsupport_iff_eventuallyEq.1 hx
    simp [gradient, ((hasFDerivAt_const (𝕜 := ℝ) 0 x).congr_of_eventuallyEq hev).fderiv]
  have hgrad_eq : ∫ x in (P : Set _),
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume P 2 φ) x‖ ^ 2 =
      ∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 :=
    (integral_congr_ae <|
      (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := P) 2 φ).mono fun _ hx ↦ by
        simp [W1p.gradient_ofTestFunctionₗ, hx]).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hgrad0 x (fun h ↦ hx (φ.tsupport_subset h)), norm_zero, zero_pow two_ne_zero])
  have hv_sq := W1p.integral_value_sq_eq_norm_value_sq (W1p.ofTestFunctionₗ volume P 2 φ)
  have hg_sq := W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
    (W1p.ofTestFunctionₗ volume P 2 φ)
  rw [mem_ofPred_eq, ← hv_sq, ← hg_sq, hval_eq, hgrad_eq]
  exact htest φ

private theorem polytope_poincare {m N : ℕ} (hN : 0 < N)
    {ν : Fin N → EuclideanSpace ℝ (Fin (m + 1))} (hν : ∀ i, ‖ν i‖ = 1) (c : Fin N → ℝ)
    (hP_ne : (halfspaceInter ν c : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty)
    (hP_bd : Bornology.IsBounded
      (halfspaceInter ν c : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    Real.pi ^ 2 / (4 * inradius (halfspaceInter ν c) ^ 2) ≤
      dirichletVariationalEigenvalue (halfspaceInter ν c) 1 := by
  let P := halfspaceInter ν c
  let S : Fin N → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun i ↦
    {x ∈ (P : Set (EuclideanSpace ℝ (Fin (m + 1)))) |
      (∀ j, c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ) ∧
        ∀ j < i, c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ}
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ by
    have hcont (j : Fin N) : Continuous
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ c j - ⟪ν j, x⟫_ℝ) :=
      continuous_const.sub (continuous_const.inner continuous_id)
    have h1 : IsClosed {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ∀ j, c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ} := by
      rw [show {x : EuclideanSpace ℝ (Fin (m + 1)) |
          ∀ j, c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ} =
        ⋂ j : Fin N, {x | c i - ⟪ν i, x⟫_ℝ ≤ c j - ⟪ν j, x⟫_ℝ} by ext; simp]
      exact isClosed_iInter fun j ↦ isClosed_le (hcont i) (hcont j)
    have h2 : IsOpen {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ∀ j < i, c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ} := by
      rw [show {x : EuclideanSpace ℝ (Fin (m + 1)) |
          ∀ j < i, c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ} =
        ⋂ j ∈ Finset.univ.filter (· < i), {x | c i - ⟪ν i, x⟫_ℝ < c j - ⟪ν j, x⟫_ℝ} by
          ext; simp]
      exact isOpen_biInter_finset fun j _ ↦ isOpen_lt (hcont i) (hcont j)
    exact P.isOpen.measurableSet.inter (h1.measurableSet.inter h2.measurableSet)
  have hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij ↦
    Set.disjoint_left.2 fun x hxi hxj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · linarith [hxi.2.1 j, hxj.2.2 i hlt]
      · linarith [hxj.2.1 i, hxi.2.2 j hlt]
  have hS_union : ⋃ i : Fin N, S i = (P : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases mem_iUnion.1 hx with ⟨i, hi⟩; exact hi.1
    · have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      let m₀ : ℝ := Finset.univ.inf' huniv fun j : Fin N ↦ c j - ⟪ν j, x⟫_ℝ
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' huniv fun j : Fin N ↦ c j - ⟪ν j, x⟫_ℝ
      let T : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ c j - ⟪ν j, x⟫_ℝ = m₀
      have hT : T.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk.symm⟩⟩
      let i : Fin N := T.min' hT
      have hi_mem : i ∈ T := Finset.min'_mem T hT
      have hi_eq : c i - ⟪ν i, x⟫_ℝ = m₀ := (Finset.mem_filter.1 hi_mem).2
      refine mem_iUnion.2 ⟨i, hx, fun j ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hi_eq]; exact Finset.inf'_le _ (Finset.mem_univ j)
      · rw [hi_eq]
        have hle : m₀ ≤ c j - ⟪ν j, x⟫_ℝ := Finset.inf'_le _ (Finset.mem_univ j)
        refine hle.lt_of_ne' fun heq ↦ ?_
        have hjT : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ j, heq⟩
        exact absurd (Finset.min'_le T j hjT) (not_le_of_gt hj)
  have hsum_ind : ∀ {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      Integrable f volume →
      ∑ i : Fin N, ∫ x in S i, f x = ∫ x in (P : Set (EuclideanSpace ℝ (Fin (m + 1)))), f x := by
    intro f hf
    have hind (i : Fin N) : ∫ x in S i, f x = ∫ x, (S i).indicator f x :=
      (integral_indicator (hS_meas i)).symm
    simp_rw [hind]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hf.indicator (hS_meas i),
      ← integral_indicator P.isOpen.measurableSet]
    congr 1
    ext x
    by_cases hxP : x ∈ (P : Set (EuclideanSpace ℝ (Fin (m + 1))))
    · have hxu : x ∈ ⋃ i : Fin N, S i := hS_union.symm ▸ hxP
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxu
      rw [Set.indicator_of_mem hxP,
        Finset.sum_eq_single i
          (fun j _ hji ↦ Set.indicator_of_notMem (fun hj ↦
            Set.disjoint_left.1 (hS_disj j i hji) hj hi) f)
          (fun h ↦ (h (Finset.mem_univ i)).elim),
        Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem hxP, Finset.sum_eq_zero]
      intro i _
      exact Set.indicator_of_notMem (fun hi ↦ hxP (hS_union ▸ mem_iUnion.2 ⟨i, hi⟩)) f
  have htest : ∀ φ : 𝓓(P, ℝ),
      (Real.pi / (2 * inradius P)) ^ 2 * ∫ x, (φ x) ^ 2 ≤
        ∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2 := by
    intro φ
    obtain ⟨hphi_int, hgrad_int⟩ := norm_fderiv_testFunction_sq φ
    have hgrad0 : ∀ x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := fun x hx ↦ by
      have hev : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hx
      simp [gradient, ((hasFDerivAt_const (𝕜 := ℝ) 0 x).congr_of_eventuallyEq hev).fderiv]
    have hphi_P : ∫ x in (P : Set _), (φ x) ^ 2 = ∫ x, (φ x) ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)),
          zero_pow two_ne_zero]
    have hgrad_P : ∫ x in (P : Set _), ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2 =
        ∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hgrad0 x (fun h ↦ hx (φ.tsupport_subset h)), norm_zero, zero_pow two_ne_zero]
    rw [← hphi_P, ← hgrad_P, ← hsum_ind hphi_int, ← hsum_ind hgrad_int, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ polytope_sector_slice_bound hν c hP_bd i φ
  refine le_dirichletVariationalEigenvalue_one hP_ne fun u hu ↦ ?_
  rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hu)]
  have hrew : Real.pi ^ 2 / (4 * inradius P ^ 2) = (Real.pi / (2 * inradius P)) ^ 2 := by ring
  rw [hrew]
  exact w1p0_poincare_of_testFunction P ((Real.pi / (2 * inradius P)) ^ 2) htest u

end PolytopePoincare

/-! ### Outer Polytope Approximation and Main Hersch–Protter Theorem -/

section ConvexApproximation

private theorem exists_separating_halfspace_of_notMem_closure {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ K) :
    ∃ (ν : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin d)),
      y₀ ∈ K ∧ ‖ν‖ = 1 ∧ (∀ y ∈ K, ⟪ν, y - y₀⟫_ℝ ≤ 0) ∧ ⟪ν, z - y₀⟫_ℝ = ‖z - y₀‖ := by
  obtain ⟨y₀, hy₀K, hy₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
  have hne : z - y₀ ≠ 0 := sub_ne_zero.2 fun h ↦ hz (h ▸ hy₀K)
  have hnorm_pos : 0 < ‖z - y₀‖ := norm_pos_iff.2 hne
  let ν : EuclideanSpace ℝ (Fin d) := (‖z - y₀‖)⁻¹ • (z - y₀)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hsep : ∀ y ∈ K, ⟪ν, y - y₀⟫_ℝ ≤ 0 := by
    intro y hyK
    let u := y - y₀
    have hraw : ⟪z - y₀, u⟫_ℝ ≤ 0 := by
      by_contra hlt
      push Not at hlt
      let t : ℝ := min (1 : ℝ) (⟪z - y₀, u⟫_ℝ / (‖u‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hlt (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have hcomb : y₀ + t • u ∈ K := by
        simpa [u, vsub_eq_sub] using
          hK_conv.add_smul_sub_mem hy₀K hyK ⟨ht_pos.le, ht_le1⟩
      have hdist_le : dist z y₀ ≤ dist z (y₀ + t • u) := hy₀_min hcomb
      have hsq_le : ‖z - y₀‖ ^ 2 ≤ ‖(z - y₀) - t • u‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, show z - (y₀ + t • u) = (z - y₀) - t • u by abel]
          at hdist_le
        exact pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
      rw [norm_sub_sq_real (z - y₀) (t • u), norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        inner_smul_right] at hsq_le
      have hcancel : 2 * (t * ⟪z - y₀, u⟫_ℝ) ≤ t ^ 2 * ‖u‖ ^ 2 := by linarith
      have hdiv : 2 * ⟪z - y₀, u⟫_ℝ ≤ t * ‖u‖ ^ 2 := by
        have h1 : t * (2 * ⟪z - y₀, u⟫_ℝ) ≤ t * (t * ‖u‖ ^ 2) := by linarith
        exact le_of_mul_le_mul_left h1 ht_pos
      have ht_bd : t ≤ ⟪z - y₀, u⟫_ℝ / (‖u‖ ^ 2 + 1) := min_le_right _ _
      have hmul : t * ‖u‖ ^ 2 ≤ ⟪z - y₀, u⟫_ℝ := by
        calc t * ‖u‖ ^ 2 ≤ (⟪z - y₀, u⟫_ℝ / (‖u‖ ^ 2 + 1)) * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_right ht_bd (sq_nonneg _)
          _ = ⟪z - y₀, u⟫_ℝ * (‖u‖ ^ 2 / (‖u‖ ^ 2 + 1)) := by ring
          _ ≤ ⟪z - y₀, u⟫_ℝ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ hlt.le
              rw [div_le_one (by positivity)]
              linarith
          _ = ⟪z - y₀, u⟫_ℝ := mul_one _
      linarith
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hnorm_pos.le) hraw
  have hval : ⟪ν, z - y₀⟫_ℝ = ‖z - y₀‖ := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
  exact ⟨ν, y₀, hy₀K, hν_norm, hsep, hval⟩

private theorem compl_nonempty_of_isBounded_space {d : ℕ} [NeZero d]
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) : sᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hs.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let y : EuclideanSpace ℝ (Fin d) := (max R 0 + 1) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  refine ⟨y, fun hy ↦ ?_⟩
  have hlt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hy
  have hnorm : ‖y‖ = max R 0 + 1 := by
    simp [y, norm_smul, Real.norm_of_nonneg (by linarith [le_max_right R 0] : 0 ≤ max R 0 + 1)]
  linarith [le_max_left R 0]

private theorem exists_polytope_sandwich {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 0 < N) (ν : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ),
      (∀ i, ‖ν i‖ = 1) ∧
      Ω ≤ halfspaceInter ν c ∧
      Bornology.IsBounded (halfspaceInter ν c : Set (EuclideanSpace ℝ (Fin d))) ∧
      inradius (halfspaceInter ν c) ≤ inradius Ω + ε := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hK_conv : Convex ℝ K := hconv.closure
  have hK_comp : IsCompact K := hbd.isCompact_closure
  have hK_ne : K.Nonempty := hne.mono subset_closure
  let Ωε : Set (EuclideanSpace ℝ (Fin d)) := ⋃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
    Metric.ball x ε
  have hΩε_open : IsOpen Ωε := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  obtain ⟨M₀, hM₀⟩ := hbd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΩ_ball : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖x‖ < M := fun x hx ↦ by
    have hx' : ‖x‖ < M₀ := by simpa [Metric.mem_ball, dist_zero_right] using hM₀ hx
    exact hx'.trans_le (le_max_left _ _)
  let R : ℝ := Real.sqrt d * (M + 1)
  let Kbad : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R \ Ωε
  have hKbad_comp : IsCompact Kbad :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).diff hΩε_open
  have hKbad_notK : ∀ z ∈ Kbad, z ∉ K := fun z hz hzK ↦ by
    obtain ⟨w, hwΩ, hw_dist⟩ := Metric.mem_closure_iff.1 hzK ε hε
    exact hz.2 (mem_biUnion hwΩ (by simpa [Metric.mem_ball] using hw_dist))
  have hcover : ∀ z ∈ Kbad, ∃ (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖ν‖ = 1 ∧ (∀ w ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪ν, w⟫_ℝ < c) ∧ c < ⟪ν, z⟫_ℝ := by
    intro z hz
    obtain ⟨ν, y₀, _, hν_norm, hsep, hval⟩ :=
      exists_separating_halfspace_of_notMem_closure hK_conv hK_comp hK_ne (hKbad_notK z hz)
    have hy₀_not : z ≠ y₀ := by
      rintro rfl
      exact hKbad_notK z hz ‹_›
    have hpos : 0 < ‖z - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy₀_not)
    refine ⟨ν, ⟪ν, y₀⟫_ℝ, hν_norm, fun w hwΩ ↦ ?_, ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen w hwΩ
      have hw_mem : w + (r / 2) • ν ∈ K := subset_closure <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, hν_norm, mul_one]
        exact half_lt_self hr
      have h1 := hsep _ hw_mem
      rw [show w + (r / 2) • ν - y₀ = (w - y₀) + (r / 2) • ν by abel,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow,
        mul_one, inner_sub_right] at h1
      linarith
    · rw [inner_sub_right] at hval
      linarith
  choose ν_pt c_pt hν_pt_norm hν_pt_lt hν_pt_gt using hcover
  let U : Kbad → Set (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ {x | c_pt z.val z.property < ⟪ν_pt z.val z.property, x⟫_ℝ}
  have hU_open : ∀ z : Kbad, IsOpen (U z) := fun z ↦
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hcov2 : Kbad ⊆ ⋃ z : Kbad, U z := fun z hz ↦
    mem_iUnion.2 ⟨⟨z, hz⟩, hν_pt_gt z hz⟩
  obtain ⟨F, hF⟩ := hKbad_comp.elim_finite_subcover U hU_open hcov2
  let m : ℕ := F.card
  let eF : Fin m ≃ F := (F.equivFin).symm
  let eBox : Fin (d + d) → EuclideanSpace ℝ (Fin d) :=
    Fin.addCases (fun j ↦ EuclideanSpace.single j (1 : ℝ))
      (fun j ↦ -EuclideanSpace.single j (1 : ℝ))
  let cBox : Fin (d + d) → ℝ := fun _ ↦ M + 1
  let ν : Fin (m + (d + d)) → EuclideanSpace ℝ (Fin d) :=
    Fin.addCases (fun k ↦ ν_pt (eF k).val.val (eF k).val.property) eBox
  let c : Fin (m + (d + d)) → ℝ :=
    Fin.addCases (fun k ↦ c_pt (eF k).val.val (eF k).val.property) cBox
  have hN_pos : 0 < m + (d + d) := by
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    omega
  have hν_norm : ∀ i, ‖ν i‖ = 1 := fun i ↦ by
    refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_) i
    · dsimp only [ν]
      rw [Fin.addCases_left]
      exact hν_pt_norm (eF k).val.val (eF k).val.property
    · dsimp only [ν]
      rw [Fin.addCases_right]
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) l
      · dsimp only [eBox]; rw [Fin.addCases_left]; simp
      · dsimp only [eBox]; rw [Fin.addCases_right]; simp
  let P := halfspaceInter ν c
  have hΩ_le : Ω ≤ P := by
    intro w hwΩ
    change ∀ i, ⟪ν i, w⟫_ℝ < c i
    refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_)
    · dsimp only [ν, c]
      rw [Fin.addCases_left, Fin.addCases_left]
      exact hν_pt_lt (eF k).val.val (eF k).val.property w hwΩ
    · dsimp only [ν, c]
      rw [Fin.addCases_right, Fin.addCases_right]
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) l
      · dsimp only [eBox, cBox]
        rw [Fin.addCases_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
          star_trivial, one_mul]
        exact (le_abs_self (w j)).trans_lt ((PiLp.norm_apply_le w j).trans_lt
          ((hΩ_ball w hwΩ).trans (by linarith)))
      · dsimp only [eBox, cBox]
        rw [Fin.addCases_right, inner_neg_left, EuclideanSpace.inner_single_left,
          starRingEnd_apply, star_trivial, one_mul]
        exact (neg_le_abs (w j)).trans_lt ((PiLp.norm_apply_le w j).trans_lt
          ((hΩ_ball w hwΩ).trans (by linarith)))
  have hP_sub_ball : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 R := by
    intro x hxP
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have hcoord (j : Fin d) : ‖x j‖ ^ 2 ≤ (M + 1) ^ 2 := by
      have hpos : x j < M + 1 := by
        have hx1 := hxP (Fin.natAdd m (Fin.castAdd d j))
        dsimp only [ν, c, eBox, cBox] at hx1
        rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_left,
          EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul] at hx1
        exact hx1
      have hneg : -x j < M + 1 := by
        have hx2 := hxP (Fin.natAdd m (Fin.natAdd d j))
        dsimp only [ν, c, eBox, cBox] at hx2
        rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right,
          inner_neg_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
          star_trivial, one_mul] at hx2
        exact hx2
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
    calc Real.sqrt (∑ j : Fin d, ‖x j‖ ^ 2)
        ≤ Real.sqrt (∑ _j : Fin d, (M + 1) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ hcoord j)
      _ = Real.sqrt ((d : ℝ) * (M + 1) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = R := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
  have hP_bd : Bornology.IsBounded (P : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.isBounded_closedBall.subset hP_sub_ball
  have hP_sub_Ωε : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ωε := by
    intro x hxP
    by_contra hx_not
    have hx_bad : x ∈ Kbad := ⟨hP_sub_ball hxP, hx_not⟩
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.1 (hF hx_bad)
    have hlt := hxP (Fin.castAdd (d + d) (eF.symm ⟨z, hzF⟩))
    simp only [ν, c, Fin.addCases_left, Equiv.apply_symm_apply] at hlt
    exact lt_asymm hxz hlt
  have hinrad_le : inradius P ≤ inradius Ω + ε := by
    by_contra hlt
    push Not at hlt
    have hP_ne : (P : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      hne.mono (SetLike.coe_subset_coe.2 hΩ_le)
    obtain ⟨x₀, hx₀P⟩ := hP_ne
    have himg_ne : (boundaryDist P '' (P : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
      ⟨boundaryDist P x₀, x₀, hx₀P, rfl⟩
    rw [inradius_def P] at hlt
    obtain ⟨_, ⟨x, hxP, rfl⟩, hrx⟩ := exists_lt_of_lt_csSup himg_ne hlt
    let r : ℝ := boundaryDist P x
    let r' : ℝ := (inradius Ω + (r - ε)) / 2
    have hr'_gt : inradius Ω < r' := by dsimp only [r']; linarith
    have hr'_pos : 0 < r' := (inradius_nonneg Ω).trans_lt hr'_gt
    have hr'_add : r' + ε < r := by dsimp only [r']; linarith
    have hball_closed_sub : Metric.closedBall x r' ⊆ K := by
      intro z hz
      by_contra hzK
      obtain ⟨νz, y₀, hy₀K, hνz_norm, hsep, hval⟩ :=
        exists_separating_halfspace_of_notMem_closure hK_conv hK_comp hK_ne hzK
      have hz_ne : z ≠ y₀ := fun h ↦ hzK (h ▸ hy₀K)
      have hz_pos : 0 < ‖z - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz_ne)
      let z' : EuclideanSpace ℝ (Fin d) := z + ε • νz
      have hz'_ball : z' ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z' - x‖ = ‖(z - x) + ε • νz‖ := by congr 1; simp [z']; abel
          _ ≤ ‖z - x‖ + ‖ε • νz‖ := norm_add_le _ _
          _ = dist z x + ε := by
              rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg hε.le, hνz_norm, mul_one]
          _ ≤ r' + ε := add_le_add_left (Metric.mem_closedBall.1 hz) ε
          _ < r := hr'_add
      have hz'_Ωε : z' ∈ Ωε := hP_sub_Ωε (ball_boundaryDist_subset P x hz'_ball)
      obtain ⟨w, hwΩ, hw_dist⟩ := mem_iUnion₂.1 hz'_Ωε
      have hdist_lt : ‖z' - w‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hw_dist
      have hupper : ⟪νz, z' - w⟫_ℝ < ε := by
        calc ⟪νz, z' - w⟫_ℝ ≤ ‖νz‖ * ‖z' - w‖ := real_inner_le_norm _ _
          _ = ‖z' - w‖ := by rw [hνz_norm, one_mul]
          _ < ε := hdist_lt
      have hlower : ε < ⟪νz, z' - w⟫_ℝ := by
        have hdecomp : z' - w = (z - y₀) + ε • νz - (w - y₀) := by simp [z']; abel
        rw [hdecomp, inner_sub_right, inner_add_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hνz_norm, one_pow, mul_one, hval]
        linarith [hsep w (subset_closure hwΩ)]
      exact lt_irrefl ε (hlower.trans hupper)
    have hball_Ω : Metric.ball x r' ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      have hint_sub : Metric.ball x r' ⊆ interior K :=
        interior_maximal (Metric.ball_subset_closedBall.trans hball_closed_sub) Metric.isOpen_ball
      have hint_eq : interior K = (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        (hconv.interior_closure_eq_interior_of_nonempty_interior
          (by rwa [Ω.isOpen.interior_eq])).trans Ω.isOpen.interior_eq
      exact hint_eq ▸ hint_sub
    have hxΩ : x ∈ Ω := hball_Ω (Metric.mem_ball_self hr'_pos)
    have hcomplΩ := compl_nonempty_of_isBounded_space hbd
    have hr'_le_bd : r' ≤ boundaryDist Ω x := by
      rw [boundaryDist_def]
      refine (Metric.le_infDist hcomplΩ).2 fun y hy ↦ ?_
      by_contra hy_lt
      push Not at hy_lt
      exact hy (hball_Ω (by rwa [Metric.mem_ball, dist_comm]))
    have hr'_le_inrad : r' ≤ inradius Ω := hr'_le_bd.trans (boundaryDist_le_inradius hbd hxΩ)
    linarith
  exact ⟨m + (d + d), hN_pos, ν, c, hν_norm, hΩ_le, hP_bd, hinrad_le⟩

/-- **Hersch–Protter Inradius Lower Bound**: for every nonempty, bounded, open convex domain
`Ω ⊆ ℝ^d` (`d ≥ 1`), the first variational Dirichlet eigenvalue satisfies
`π² / (4 ρ(Ω)²) ≤ λ₁(Ω)`. -/
theorem hersch_protter_dirichletVariationalEigenvalue_one {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Real.pi ^ 2 / (4 * inradius Ω ^ 2) ≤ dirichletVariationalEigenvalue Ω 1 := by
  have ⟨x₀, hx₀⟩ := hne
  have hcompl := compl_nonempty_of_isBounded_space hbd
  have hρ_pos : 0 < inradius Ω :=
    (boundaryDist_pos_of_mem hcompl hx₀).trans_le (boundaryDist_le_inradius hbd hx₀)
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      Real.pi ^ 2 / (4 * (inradius Ω + ε) ^ 2) ≤ dirichletVariationalEigenvalue Ω 1 := by
    intro ε hε
    obtain ⟨N, hN, ν, c, hν, hΩ_le, hP_bd, hinrad_P⟩ := exists_polytope_sandwich hbd hne hconv hε
    let P := halfspaceInter ν c
    have hP_ne : (P : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      hne.mono (SetLike.coe_subset_coe.2 hΩ_le)
    have hpoly : Real.pi ^ 2 / (4 * inradius P ^ 2) ≤ dirichletVariationalEigenvalue P 1 := by
      cases d with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m => exact polytope_poincare hN hν c hP_ne hP_bd
    have hinrad_P_pos : 0 < inradius P := by
      have hcomplP := compl_nonempty_of_isBounded_space hP_bd
      exact (boundaryDist_pos_of_mem hcomplP (hΩ_le hx₀)).trans_le
        (boundaryDist_le_inradius hP_bd (hΩ_le hx₀))
    have hmono_P : Real.pi ^ 2 / (4 * (inradius Ω + ε) ^ 2) ≤ Real.pi ^ 2 / (4 * inradius P ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinrad_P_pos.le hinrad_P 2) (by norm_num))
    exact hmono_P.trans (hpoly.trans (dirichletVariationalEigenvalue_anti_domain hΩ_le hne 1))
  have htend : Tendsto (fun ε : ℝ ↦ Real.pi ^ 2 / (4 * (inradius Ω + ε) ^ 2))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / (4 * inradius Ω ^ 2))) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ Real.pi ^ 2 / (4 * (inradius Ω + ε) ^ 2)) 0 := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2)) ?_
      positivity
    have hcw : Tendsto (fun ε : ℝ ↦ Real.pi ^ 2 / (4 * (inradius Ω + ε) ^ 2))
        (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / (4 * (inradius Ω + 0) ^ 2))) :=
      hcont.continuousWithinAt (s := Ioi 0)
    simpa only [add_zero] using hcw
  exact le_of_tendsto htend
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hε_bound ε hε)

end ConvexApproximation

/-! ### Exact Inradii of Intervals and Boxes, and Sharpness Witnesses -/

section InradiiAndWitnesses

/-- The inradius of an open interval `(a, b) ⊆ ℝ¹` (`a < b`) is `(b - a) / 2`. -/
theorem inradius_intervalDomain {a b : ℝ} (hab : a < b) :
    inradius (intervalDomain a b) = (b - a) / 2 := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (a + b) / 2
  have heq : intervalDomain a b = ballOpen c ((b - a) / 2) := by
    ext x
    change x ∈ intervalDomain a b ↔ x ∈ ballOpen c ((b - a) / 2)
    rw [mem_intervalDomain, mem_ballOpen, Metric.mem_ball, dist_eq_norm,
      EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _), abs_lt]
    dsimp only [c]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq]
  exact inradius_ballOpen c (by linarith)

/-- The inradius of a nonempty open coordinate box `∏ᵢ (aᵢ, bᵢ) ⊆ ℝ^d` (`d ≥ 1`) is
`minᵢ (bᵢ - aᵢ) / 2`. -/
theorem inradius_boxDomain {d : ℕ} [NeZero d] {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    inradius (boxDomain a b) =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ (b i - a i) / 2) := by
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin d ↦ (b i - a i) / 2
  have hr_pos : 0 < r := (Finset.lt_inf'_iff _).2 fun i _ ↦ by linarith [hab i]
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
  have hbd_box : Bornology.IsBounded (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := Real.sqrt (∑ i : Fin d, (max |a i| |b i|) ^ 2))).subset fun x hx ↦ by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨
        by linarith [(mem_boxDomain.1 hx i).1, neg_le_abs (a i), le_max_left |a i| |b i|],
        by linarith [(mem_boxDomain.1 hx i).2, le_abs_self (b i), le_max_right |a i| |b i|]⟩) 2
  have hcompl : (boxDomain a b : Set (EuclideanSpace ℝ (Fin d)))ᶜ.Nonempty :=
    compl_nonempty_of_isBounded_space hbd_box
  have hball_sub : Metric.ball c r ⊆ (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    rw [SetLike.mem_coe, mem_boxDomain]
    intro i
    have hxi : |x i - c i| < r :=
      (PiLp.norm_apply_le (x - c) i).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    have hr_le : r ≤ (b i - a i) / 2 := Finset.inf'_le _ (Finset.mem_univ i)
    rw [abs_lt] at hxi
    dsimp only [c] at hxi
    exact ⟨by linarith, by linarith⟩
  have hlower : r ≤ inradius (boxDomain a b) := by
    have hc_mem : c ∈ boxDomain a b := by
      rw [mem_boxDomain]
      intro i
      exact ⟨by dsimp [c]; linarith [hab i], by dsimp [c]; linarith [hab i]⟩
    have hle_bd : r ≤ boundaryDist (boxDomain a b) c := by
      rw [boundaryDist_def]
      refine (Metric.le_infDist hcompl).2 fun z hz ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hz (hball_sub (by rwa [Metric.mem_ball, dist_comm]))
    exact hle_bd.trans (boundaryDist_le_inradius hbd_box hc_mem)
  have hupper : inradius (boxDomain a b) ≤ r := by
    obtain ⟨x₀, hx₀⟩ := nonempty_boxDomain_iff.2 hab
    rw [inradius_def]
    refine csSup_le ⟨boundaryDist (boxDomain a b) x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin d ↦ (b i - a i) / 2)
    have hr_i₀ : r = (b i₀ - a i₀) / 2 := hi₀
    by_cases hmid : x i₀ ≤ (a i₀ + b i₀) / 2
    · let z : EuclideanSpace ℝ (Fin d) := x + (a i₀ - x i₀) • EuclideanSpace.single i₀ (1 : ℝ)
      have hz_not : z ∈ (boxDomain a b : Set (EuclideanSpace ℝ (Fin d)))ᶜ := fun hmem ↦ by
        have hlt := (mem_boxDomain.1 hmem i₀).1
        simp [z] at hlt
      have hdist : dist x z ≤ r := by
        rw [dist_eq_norm, show x - z = (x i₀ - a i₀) • EuclideanSpace.single i₀ (1 : ℝ) by
            dsimp only [z]; simp [sub_smul],
          norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.2 (mem_boxDomain.1 hx i₀).1)]
        have hsingle : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
        rw [hsingle, mul_one]
        linarith
      rw [boundaryDist_def]
      exact (Metric.infDist_le_dist_of_mem hz_not).trans hdist
    · push Not at hmid
      let z : EuclideanSpace ℝ (Fin d) := x + (b i₀ - x i₀) • EuclideanSpace.single i₀ (1 : ℝ)
      have hz_not : z ∈ (boxDomain a b : Set (EuclideanSpace ℝ (Fin d)))ᶜ := fun hmem ↦ by
        have hlt := (mem_boxDomain.1 hmem i₀).2
        simp [z] at hlt
      have hdist : dist x z ≤ r := by
        rw [dist_eq_norm, show x - z = -((b i₀ - x i₀) • EuclideanSpace.single i₀ (1 : ℝ)) by
            dsimp only [z]; abel,
          norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (sub_pos.2 (mem_boxDomain.1 hx i₀).2)]
        have hsingle : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
        rw [hsingle, mul_one]
        linarith
      rw [boundaryDist_def]
      exact (Metric.infDist_le_dist_of_mem hz_not).trans hdist
  exact le_antisymm hupper hlower

/-- **Sharpness witness**: on the open unit interval `(0, 1) ⊆ ℝ¹`, `inradius (intervalDomain 0 1) =
1 / 2` and equality holds in the Hersch–Protter lower bound:
`π² / (4 ρ((0, 1))²) = π² = λ₁((0, 1))`. -/
theorem hersch_protter_intervalDomain_zero_one_eq :
    Real.pi ^ 2 / (4 * inradius (intervalDomain 0 1) ^ 2) =
      dirichletVariationalEigenvalue (intervalDomain 0 1) 1 := by
  rw [inradius_intervalDomain zero_lt_one, dirichletVariationalEigenvalue_intervalDomain_zero_one]
  norm_num

/-- **Strict-inequality non-vacuity witness**: on the open unit square `(0, 1)² ⊆ ℝ²`,
`inradius = 1 / 2` and the Hersch–Protter lower bound is strictly sharp below the true eigenvalue:
`π² / (4 ρ((0, 1)²)²) = π² < 2π² = λ₁((0, 1)²)`. -/
theorem hersch_protter_unitSquare_lt :
    Real.pi ^ 2 / (4 * inradius (boxDomain ![0, 0] ![1, 1]) ^ 2) <
      dirichletVariationalEigenvalue (boxDomain ![0, 0] ![1, 1]) 1 := by
  have hab : ∀ i : Fin 2, (![(0 : ℝ), 0] i) < (![(1 : ℝ), 1] i) := fun i ↦ by
    fin_cases i <;> exact zero_lt_one
  have hinr : inradius (boxDomain ![(0 : ℝ), 0] ![1, 1]) = 1 / 2 := by
    rw [inradius_boxDomain hab]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by norm_num)) ?_
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i <;> norm_num
  rw [hinr, dirichletVariationalEigenvalue_rect_one zero_lt_one zero_lt_one]
  norm_num
  nlinarith [sq_pos_of_pos Real.pi_pos]

end InradiiAndWitnesses

end DirichletLaplacian
