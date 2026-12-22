module

public import PaperLib.Analysis.SeveralComplexVariables.BergmanRemovability

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Explicit Bergman Kernels on the Unit Disc, Polydisc, and Punctured Polydisc

This module computes the explicit Bergman reproducing kernel on the complex open unit disc
`Metric.ball (0 : ℂ) 1` for arbitrary additive Haar measures and for two-dimensional Lebesgue area
measure, defines the unit polydisc `Complex.piLpUnitPolydisc` and the partially punctured polydisc
`Complex.piLpPuncturedPolydisc` in `PiLp 2 (fun _ : Fin n ↦ ℂ)`, and combines product Bergman
kernel multiplicativity with $L^2$-removability of complex coordinate hyperplanes to compute the
explicit Bergman kernel on both domains.

## Main declarations

* `Complex.bergmanKernel_unitDisk_addHaar`: explicit formula for `Complex.bergmanKernel` on
  `Metric.ball (0 : ℂ) 1` with respect to any additive Haar measure on `ℂ`.
* `Complex.bergmanKernel_unitDisk`: explicit formula
  `(Real.pi * (1 - z * starRingEnd ℂ w) ^ 2)⁻¹` for Lebesgue area measure on `ℂ`.
* `Complex.piLpUnitPolydisc`, `Complex.piLpUnitPolydisc_def`, `Complex.mem_piLpUnitPolydisc_iff`,
  `Complex.isOpen_piLpUnitPolydisc`, `Complex.isBounded_piLpUnitPolydisc`: unit polydisc in
  `PiLp 2 (fun _ : Fin n ↦ ℂ)` and its topological and metric API.
* `Complex.piLpPuncturedPolydisc`, `Complex.piLpPuncturedPolydisc_def`,
  `Complex.mem_piLpPuncturedPolydisc_iff`, `Complex.piLpPuncturedPolydisc_eq_sdiff_iUnion`,
  `Complex.isOpen_piLpPuncturedPolydisc`, `Complex.isBounded_piLpPuncturedPolydisc`: partially
  punctured polydisc avoiding the coordinate hyperplanes indexed by `S : Set (Fin n)`.
* `Complex.bergmanKernel_piLpUnitPolydisc`, `Complex.bergmanKernel_piLpPuncturedPolydisc`: explicit
  product formulas for the Bergman kernels of `Complex.piLpUnitPolydisc n` and
  `Complex.piLpPuncturedPolydisc S`.
* `Complex.bergmanKernel_piLpUnitPolydisc_zero`: value of the Bergman kernel of
  `Complex.piLpUnitPolydisc n` at the origin `(0, 0)`.

## References

* Rasha Almughrabi, *Bergman Kernels of Two Dimensional Monomial Polyhedra*, arXiv:2303.14268
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace Complex

/-! ### Bergman kernel of the complex unit disc -/

/-- **Bergman kernel of the unit disc for an additive Haar measure**: for any additive Haar
measure `μ` on `ℂ` and `z, w ∈ Metric.ball (0 : ℂ) 1`,
`bergmanKernel μ (Metric.ball (0 : ℂ) 1) z w = ((μ.real (Metric.ball 0 1))⁻¹ : ℂ) * ((1 - z *
conj w) ^ 2)⁻¹`. -/
theorem bergmanKernel_unitDisk_addHaar (μ : Measure ℂ) [μ.IsAddHaarMeasure] {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanKernel μ (ball (0 : ℂ) 1) z w =
      ((μ.real (ball (0 : ℂ) 1))⁻¹ : ℂ) * ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by
  let U : Set ℂ := ball (0 : ℂ) 1
  let φ : ℂ → ℂ := fun x ↦ (x - w) / (1 - starRingEnd ℂ w * x)
  let ψ : ℂ → ℂ := fun x ↦ (x - (-w)) / (1 - starRingEnd ℂ (-w) * x)
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnw_norm : ‖-w‖ < 1 := (norm_neg w).trans_lt hw_norm
  have hφ_diff : DifferentiableOn ℂ φ U :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hψ_diff : DifferentiableOn ℂ ψ U :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm
  have hφ_maps : MapsTo φ U U :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hψ_maps : MapsTo ψ U U :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm
  have hleft : LeftInvOn ψ φ U :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hright : RightInvOn ψ φ U := fun x hx ↦ by
    simpa only [φ, ψ, neg_neg] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm hx
  have hφ : IsBiholomorphicOn φ U U :=
    IsBiholomorphicOn.of_inv hφ_diff hψ_diff hφ_maps hψ_maps hleft hright
  have haut := bergmanKernel_of_automorphism (μ := μ) isOpen_ball hφ hz hw
  have hφw : φ w = 0 := by simp [φ]
  have hbal : ∀ x ∈ U, ∀ c : ℂ, ‖c‖ ≤ 1 → c • x ∈ U := fun x hx c hc ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg x) hc).trans_lt hx
  have hzero : bergmanKernel μ U (φ z) 0 = ((μ.real U)⁻¹ : ℂ) :=
    bergmanKernel_zero_right isOpen_ball isBounded_ball (mem_ball_self zero_lt_one) hbal
      (hφ_maps hz)
  have hden : ∀ x ∈ U, 1 - starRingEnd ℂ w * x ≠ 0 := fun x hx ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hx hw
  have hdet : ∀ x ∈ U, LinearMap.det (fderiv ℂ φ x).toLinearMap =
      (1 - starRingEnd ℂ w * w) / (1 - starRingEnd ℂ w * x) ^ 2 := fun x hx ↦ by
    rw [LinearMap.det_ring]
    change fderiv ℂ φ x 1 = _
    rw [fderiv_apply_one_eq_deriv,
      (TauCeti.hasDerivAt_unitDiscMoebiusFormula w x (hden x hx)).deriv]
  have hconj_den : starRingEnd ℂ (1 - starRingEnd ℂ w * w) = 1 - starRingEnd ℂ w * w := by
    simp [mul_comm]
  rw [haut, hφw, hzero, hdet z hz, hdet w hw]
  have hden_z : 1 - starRingEnd ℂ w * z ≠ 0 := hden z hz
  have hden_w : 1 - starRingEnd ℂ w * w ≠ 0 := hden w hw
  have hprod : ((1 - starRingEnd ℂ w * w) / (1 - starRingEnd ℂ w * z) ^ 2) *
      starRingEnd ℂ ((1 - starRingEnd ℂ w * w) / (1 - starRingEnd ℂ w * w) ^ 2) =
      ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by
    rw [map_div₀, map_pow, hconj_den, mul_comm z (starRingEnd ℂ w)]
    field_simp [hden_z, hden_w]
  rw [hprod]

/-- **Bergman kernel of the complex unit disc**: for all `z, w ∈ Metric.ball (0 : ℂ) 1`,
`bergmanKernel volume (Metric.ball (0 : ℂ) 1) z w = (Real.pi * (1 - z * conj w) ^ 2)⁻¹`. -/
theorem bergmanKernel_unitDisk {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanKernel (volume : Measure ℂ) (ball (0 : ℂ) 1) z w =
      (Real.pi * (1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by
  have hvol : (volume : Measure ℂ).real (ball (0 : ℂ) 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  rw [bergmanKernel_unitDisk_addHaar volume hz hw, hvol, ← mul_inv_rev,
    mul_comm ((1 - z * starRingEnd ℂ w) ^ 2)]

/-! ### Unit polydisc and partially punctured polydisc in `PiLp 2` -/

/-- The open unit polydisc in `PiLp 2 (fun _ : Fin n ↦ ℂ)`, consisting of points whose
coordinates all lie in `Metric.ball (0 : ℂ) 1`. -/
def piLpUnitPolydisc (n : ℕ) : Set (PiLp 2 (fun _ : Fin n ↦ ℂ)) :=
  {z | ∀ i : Fin n, z i ∈ ball (0 : ℂ) 1}

/-- Definitional unfolding of `Complex.piLpUnitPolydisc`. -/
lemma piLpUnitPolydisc_def (n : ℕ) :
    piLpUnitPolydisc n =
      {z : PiLp 2 (fun _ : Fin n ↦ ℂ) | ∀ i : Fin n, z i ∈ ball (0 : ℂ) 1} := by
  rfl

/-- Membership characterization for `Complex.piLpUnitPolydisc`. -/
@[simp, grind =] theorem mem_piLpUnitPolydisc_iff {n : ℕ} {z : PiLp 2 (fun _ : Fin n ↦ ℂ)} :
    z ∈ piLpUnitPolydisc n ↔ ∀ i : Fin n, ‖z i‖ < 1 := by
  simp [piLpUnitPolydisc_def]

/-- The open unit polydisc `Complex.piLpUnitPolydisc n` is open in `PiLp 2`. -/
theorem isOpen_piLpUnitPolydisc (n : ℕ) : IsOpen (piLpUnitPolydisc n) := by
  have h : piLpUnitPolydisc n =
      ⋂ i : Fin n, (fun z : PiLp 2 (fun _ : Fin n ↦ ℂ) ↦ z i) ⁻¹' ball (0 : ℂ) 1 := by
    ext z
    simp [piLpUnitPolydisc_def]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ball.preimage (PiLp.continuous_apply 2 _ i)

/-- The open unit polydisc `Complex.piLpUnitPolydisc n` is bounded in `PiLp 2`. -/
theorem isBounded_piLpUnitPolydisc (n : ℕ) : Bornology.IsBounded (piLpUnitPolydisc n) := by
  refine (Metric.isBounded_closedBall (x := (0 : PiLp 2 (fun _ : Fin n ↦ ℂ)))
    (r := Real.sqrt n)).subset fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L2]
  rw [mem_piLpUnitPolydisc_iff] at hz
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖z i‖ ^ 2
      ≤ ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ pow_le_one₀ (norm_nonneg (z i)) (hz i).le
    _ = n := by simp

/-- The partially punctured unit polydisc in `PiLp 2 (fun _ : Fin n ↦ ℂ)` obtained by removing
the coordinate hyperplanes `{z | z i = 0}` for `i ∈ S`. -/
def piLpPuncturedPolydisc {n : ℕ} (S : Set (Fin n)) : Set (PiLp 2 (fun _ : Fin n ↦ ℂ)) :=
  {z | (∀ i : Fin n, ‖z i‖ < 1) ∧ (∀ i ∈ S, z i ≠ 0)}

/-- Definitional unfolding of `Complex.piLpPuncturedPolydisc`. -/
lemma piLpPuncturedPolydisc_def {n : ℕ} (S : Set (Fin n)) :
    piLpPuncturedPolydisc S =
      {z : PiLp 2 (fun _ : Fin n ↦ ℂ) | (∀ i : Fin n, ‖z i‖ < 1) ∧ (∀ i ∈ S, z i ≠ 0)} := by
  rfl

/-- Membership characterization for `Complex.piLpPuncturedPolydisc`. -/
@[simp, grind =] theorem mem_piLpPuncturedPolydisc_iff {n : ℕ} (S : Set (Fin n))
    {z : PiLp 2 (fun _ : Fin n ↦ ℂ)} :
    z ∈ piLpPuncturedPolydisc S ↔ (∀ i : Fin n, ‖z i‖ < 1) ∧ (∀ i ∈ S, z i ≠ 0) := by
  rfl

/-- Expression of `Complex.piLpPuncturedPolydisc S` as the unit polydisc minus the union of
coordinate hyperplanes indexed by `S`. -/
theorem piLpPuncturedPolydisc_eq_sdiff_iUnion {n : ℕ} (S : Set (Fin n)) :
    piLpPuncturedPolydisc S =
      piLpUnitPolydisc n \ ⋃ i : S, {z : PiLp 2 (fun _ : Fin n ↦ ℂ) | z i.val = 0} := by
  ext z
  simp

/-- The partially punctured polydisc `Complex.piLpPuncturedPolydisc S` is open in `PiLp 2`. -/
theorem isOpen_piLpPuncturedPolydisc {n : ℕ} (S : Set (Fin n)) :
    IsOpen (piLpPuncturedPolydisc S) := by
  rw [piLpPuncturedPolydisc_eq_sdiff_iUnion]
  refine (isOpen_piLpUnitPolydisc n).sdiff (isClosed_iUnion_of_finite fun i ↦ ?_)
  exact isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i.val)

/-- The partially punctured polydisc `Complex.piLpPuncturedPolydisc S` is bounded in `PiLp 2`. -/
theorem isBounded_piLpPuncturedPolydisc {n : ℕ} (S : Set (Fin n)) :
    Bornology.IsBounded (piLpPuncturedPolydisc S) := by
  refine (isBounded_piLpUnitPolydisc n).subset fun z hz ↦ ?_
  rw [mem_piLpPuncturedPolydisc_iff] at hz
  exact mem_piLpUnitPolydisc_iff.mpr hz.1

/-! ### Bergman kernels of the unit polydisc and partially punctured polydisc -/

/-- **Bergman kernel of the unit polydisc**: for all `z, w ∈ Complex.piLpUnitPolydisc n`, the
Bergman kernel with respect to `Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))`
equals `∏ i : Fin n, (Real.pi * (1 - z i * conj (w i)) ^ 2)⁻¹`. -/
theorem bergmanKernel_piLpUnitPolydisc {n : ℕ} {z w : PiLp 2 (fun _ : Fin n ↦ ℂ)}
    (hz : z ∈ piLpUnitPolydisc n) (hw : w ∈ piLpUnitPolydisc n) :
    bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))
        (piLpUnitPolydisc n) z w =
      ∏ i : Fin n, (Real.pi * (1 - z i * starRingEnd ℂ (w i)) ^ 2)⁻¹ := by
  have hz' : ∀ i : Fin n, z i ∈ ball (0 : ℂ) 1 := fun i ↦
    mem_ball_zero_iff.mpr ((mem_piLpUnitPolydisc_iff.mp hz) i)
  have hw' : ∀ i : Fin n, w i ∈ ball (0 : ℂ) 1 := fun i ↦
    mem_ball_zero_iff.mpr ((mem_piLpUnitPolydisc_iff.mp hw) i)
  rw [piLpUnitPolydisc_def]
  rw [bergmanKernel_piLp (fun _ : Fin n ↦ (volume : Measure ℂ)) (fun _ ↦ isOpen_ball) hz' hw']
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact bergmanKernel_unitDisk (hz' i) (hw' i)

/-- **Bergman kernel of the partially punctured polydisc**: removing the coordinate hyperplanes
`{z | z i = 0}` for `i ∈ S` leaves the Bergman kernel on `Complex.piLpPuncturedPolydisc S`
identical to the Bergman kernel of the full unit polydisc. -/
theorem bergmanKernel_piLpPuncturedPolydisc {n : ℕ} (S : Set (Fin n))
    {z w : PiLp 2 (fun _ : Fin n ↦ ℂ)}
    (hz : z ∈ piLpPuncturedPolydisc S) (hw : w ∈ piLpPuncturedPolydisc S) :
    bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))
        (piLpPuncturedPolydisc S) z w =
      ∏ i : Fin n, (Real.pi * (1 - z i * starRingEnd ℂ (w i)) ^ 2)⁻¹ := by
  rw [piLpPuncturedPolydisc_eq_sdiff_iUnion] at hz hw ⊢
  rw [bergmanKernel_sdiff_iUnion_hyperplanes (isOpen_piLpUnitPolydisc n) Subtype.val
    (fun _ ↦ 0) hz hw]
  exact bergmanKernel_piLpUnitPolydisc hz.1 hw.1

/-- Value at the origin: on the `n`-dimensional unit polydisc `Complex.piLpUnitPolydisc n`, the
Bergman kernel at `(0, 0)` equals `((Real.pi : ℂ) ^ n)⁻¹`. -/
theorem bergmanKernel_piLpUnitPolydisc_zero (n : ℕ) :
    bergmanKernel (piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))
        (piLpUnitPolydisc n) 0 0 =
      ((Real.pi : ℂ) ^ n)⁻¹ := by
  have h0 : (0 : PiLp 2 (fun _ : Fin n ↦ ℂ)) ∈ piLpUnitPolydisc n := by
    simp
  rw [bergmanKernel_piLpUnitPolydisc h0 h0]
  simp

end Complex
