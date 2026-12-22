module

public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Cell-Average Oscillation and Polytopal Finite-Volume Helpers

Reusable Layer 3 finite-volume discretization primitives (`cellAvg`, `piecewiseTimeApprox`) and
analytical $L^1$ cell-oscillation estimates on shape-regular polytopal partitions of `Fin d → ℝ`,
supporting the Shi–Shu (2018) polytopal Lax–Wendroff weak convergence theorem.

## Main declarations

- `NumericalAnalysis.FiniteVolume.cellAvg`,
  `NumericalAnalysis.FiniteVolume.cellAvg_def`,
  `NumericalAnalysis.FiniteVolume.cellAvg_zero`,
  `NumericalAnalysis.FiniteVolume.cellAvg_const`,
  `NumericalAnalysis.FiniteVolume.piecewiseTimeApprox`,
  `NumericalAnalysis.FiniteVolume.piecewiseTimeApprox_def`,
  `NumericalAnalysis.FiniteVolume.piecewiseTimeApprox_eq_of_mem_Ico`,
  `NumericalAnalysis.FiniteVolume.sum_temporal_ibp`,
  `NumericalAnalysis.FiniteVolume.sum_involution_antisym`,
 - `NumericalAnalysis.FiniteVolume.volume_real_closedBall_pi`,
  `NumericalAnalysis.FiniteVolume.abs_cellAvg_le`,
  `NumericalAnalysis.FiniteVolume.cellAvg_swap_error`,
  `NumericalAnalysis.FiniteVolume.tendsto_prod_l1_spatial_osc_zero`,
  `NumericalAnalysis.FiniteVolume.cell_l1_oscillation_bound`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NumericalAnalysis.FiniteVolume

section PolytopalOscillation

variable {d : ℕ}

/-- Exact cell average $\bar{u}_K = |K|^{-1} \int_K u(x)\,dx$ of a scalar field `u` over a
measurable polytopal cell `K ⊆ Fin d → ℝ`. -/
noncomputable def cellAvg (K : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) : ℝ :=
  (volume.real K)⁻¹ * ∫ x in K, u x

theorem cellAvg_def (K : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) :
    cellAvg K u = (volume.real K)⁻¹ * ∫ x in K, u x :=
  rfl

@[simp, grind =]
theorem cellAvg_zero (K : Set (Fin d → ℝ)) :
    cellAvg K (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [cellAvg]

/-- The cell average of a constant state `c` on a cell `K` of finite nonzero volume equals `c`. -/
theorem cellAvg_const {K : Set (Fin d → ℝ)} (hK0 : 0 < volume.real K) (c : ℝ) :
    cellAvg K (fun _ ↦ c) = c := by
  rw [cellAvg_def, setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul]

/-- Piecewise-constant-in-time reconstruction $U_h(t, x) = u_h^{\lfloor t / \Delta t \rfloor}(x)$
for a discrete time-level family `u_h : ℕ → (Fin d → ℝ) → ℝ` and time step `dt > 0`. -/
noncomputable def piecewiseTimeApprox (dt : ℝ) (u_h : ℕ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  u_h (Nat.floor (t / dt)) x

theorem piecewiseTimeApprox_def (dt : ℝ) (u_h : ℕ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) :
    piecewiseTimeApprox dt u_h t x = u_h (Nat.floor (t / dt)) x :=
  rfl

/-- On each time slab $[n\,\Delta t, (n + 1)\,\Delta t)$ with $\Delta t > 0$,
`piecewiseTimeApprox dt u_h t x` agrees identically with `u_h n x`. -/
theorem piecewiseTimeApprox_eq_of_mem_Ico {dt : ℝ} (hdt : 0 < dt)
    (u_h : ℕ → (Fin d → ℝ) → ℝ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) (x : Fin d → ℝ) :
    piecewiseTimeApprox dt u_h t x = u_h n x := by
  rw [piecewiseTimeApprox_def]
  congr 1
  rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hdt.le)]
  exact ⟨(le_div_iff₀ hdt).mpr ht.1, (div_lt_iff₀ hdt).mpr (by simpa [Nat.cast_add] using ht.2)⟩

/-- Discrete summation by parts for sequences `a, b : ℕ → ℝ` with `b (N + 1) = 0`. -/
theorem sum_temporal_ibp (a b : ℕ → ℝ) (N : ℕ) (hbN : b (N + 1) = 0) :
    ∑ n ∈ Finset.range (N + 1), (a (n + 1) - a n) * b n =
      -(a 0 * b 0) - ∑ n ∈ Finset.range (N + 1), a (n + 1) * (b (n + 1) - b n) := by
  have hsplit : ∑ n ∈ Finset.range (N + 1), (a (n + 1) - a n) * b n =
      (∑ n ∈ Finset.range (N + 1), a (n + 1) * b n) -
        ∑ n ∈ Finset.range (N + 1), a n * b n := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hshift : ∑ n ∈ Finset.range (N + 1), a n * b n =
      (∑ n ∈ Finset.range N, a (n + 1) * b (n + 1)) + a 0 * b 0 :=
    Finset.sum_range_succ' (fun n ↦ a n * b n) N
  have htop : ∑ n ∈ Finset.range (N + 1), a (n + 1) * b (n + 1) =
      ∑ n ∈ Finset.range N, a (n + 1) * b (n + 1) := by
    rw [Finset.sum_range_succ, hbN, mul_zero, add_zero]
  have hrhs : ∑ n ∈ Finset.range (N + 1), a (n + 1) * (b (n + 1) - b n) =
      (∑ n ∈ Finset.range (N + 1), a (n + 1) * b (n + 1)) -
        ∑ n ∈ Finset.range (N + 1), a (n + 1) * b n := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  linarith

/-- Involution cancellation for an anti-symmetric flux over a `swap`-invariant finite set. -/
theorem sum_involution_antisym {ι : Type*} (S : Finset ι)
    (swap : ι → ι) (hswap_inv : ∀ z, swap (swap z) = z)
    (hS : ∀ z ∈ S, swap z ∈ S)
    (G : ι → ℝ) (hanti : ∀ z ∈ S, G z + G (swap z) = 0) :
    ∑ z ∈ S, G z = 0 := by
  have hbij : ∑ z ∈ S, G (swap z) = ∑ z ∈ S, G z :=
    Finset.sum_bij (fun z _ ↦ swap z) (fun z hz ↦ hS z hz)
      (fun a _ b _ hab ↦ by have := congrArg swap hab; rwa [hswap_inv, hswap_inv] at this)
      (fun b hb ↦ ⟨swap b, hS b hb, hswap_inv b⟩) (fun _ _ ↦ rfl)
  have hadd : (∑ z ∈ S, G z) + (∑ z ∈ S, G (swap z)) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero hanti
  linarith

/-- In the sup-norm on `Fin d → ℝ`, the closed ball `Metric.closedBall x r` for `0 ≤ r` has
Lebesgue measure `(2 * r) ^ d`. -/
theorem volume_real_closedBall_pi (x : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = (2 * r) ^ d := by
  have hpi : Metric.closedBall x r = Set.univ.pi (fun i : Fin d ↦ Metric.closedBall (x i) r) := by
    ext y
    simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Set.mem_pi, Set.mem_univ, true_implies]
  rw [Measure.real, hpi, volume_pi_pi]
  simp only [Real.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

/-- If `|u x| ≤ M_u` everywhere on a measurable cell `K` of finite positive volume, then the cell
average satisfies `|cellAvg K u| ≤ M_u`. -/
theorem abs_cellAvg_le {K : Set (Fin d → ℝ)} (hK_meas : MeasurableSet K)
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {u : (Fin d → ℝ) → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    {M_u : ℝ} (hu_bdd : ∀ x, |u x| ≤ M_u) :
    |cellAvg K u| ≤ M_u := by
  have hu_int : IntegrableOn u K volume :=
    (integrableOn_const (C := M_u) hK_fin).mono' hu_meas.restrict
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu_bdd x)
  have hu_abs_int : IntegrableOn (fun x ↦ |u x|) K volume := by
    change Integrable (fun x ↦ |u x|) (volume.restrict K)
    simpa [Real.norm_eq_abs] using hu_int.norm
  rw [cellAvg_def, abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
  calc (volume.real K)⁻¹ * |∫ x in K, u x|
      ≤ (volume.real K)⁻¹ * ∫ x in K, |u x| := by
        gcongr; simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := u) (μ := volume.restrict K)
    _ ≤ (volume.real K)⁻¹ * ∫ _ in K, M_u :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hu_abs_int (integrableOn_const (C := M_u) hK_fin) hK_meas
            fun x _ ↦ hu_bdd x)
          (inv_nonneg.mpr hK_pos.le)
    _ = M_u := by
        rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- Swapping a cell average `cellAvg K u` against a continuous function `ψ` of oscillation `≤ δ`
on `K` incurs error at most `2 * M_u * δ * volume.real K`. -/
theorem cellAvg_swap_error {K : Set (Fin d → ℝ)} (hK_meas : MeasurableSet K)
    (hK_fin : volume K ≠ ⊤) (hK_pos : 0 < volume.real K)
    {u : (Fin d → ℝ) → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    {M_u : ℝ} (hMu : 0 ≤ M_u) (hu_bdd : ∀ x, |u x| ≤ M_u)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : Continuous ψ) {δ : ℝ}
    (hosc : ∀ x ∈ K, ∀ y ∈ K, |ψ x - ψ y| ≤ δ) :
    |cellAvg K u * (∫ x in K, ψ x) - ∫ x in K, u x * ψ x| ≤
      2 * M_u * δ * volume.real K := by
  have hK_ne : K.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measureReal_empty] at hK_pos; exact lt_irrefl 0 hK_pos
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hψ_bdd : ∀ y ∈ K, ‖ψ y‖ ≤ ‖ψ x₀‖ + δ := fun y hy ↦ by
    have := hosc y hy x₀ hx₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (ψ y) (ψ x₀)]
  have hψ_int : IntegrableOn ψ K volume :=
    (integrableOn_const (C := ‖ψ x₀‖ + δ) hK_fin).mono' hψ.aestronglyMeasurable.restrict
      ((ae_restrict_mem hK_meas).mono hψ_bdd)
  have hu_int : IntegrableOn u K volume :=
    (integrableOn_const (C := M_u) hK_fin).mono' hu_meas.restrict
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu_bdd x)
  have huψ_int : IntegrableOn (fun x ↦ u x * ψ x) K volume :=
    (integrableOn_const (C := M_u * (‖ψ x₀‖ + δ)) hK_fin).mono'
      (hu_meas.mul hψ.aestronglyMeasurable).restrict
      ((ae_restrict_mem hK_meas).mono fun x hx ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hu_bdd x) (hψ_bdd x hx) (norm_nonneg _) hMu)
  have huBar_bdd : |cellAvg K u| ≤ M_u :=
    abs_cellAvg_le hK_meas hK_fin hK_pos hu_meas hu_bdd
  have hzero_const : ∫ x in K, (cellAvg K u - u x) * ψ x₀ = 0 := by
    rw [integral_mul_const, integral_sub (integrableOn_const (C := cellAvg K u) hK_fin) hu_int,
      setIntegral_const, smul_eq_mul, cellAvg_def, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne',
      one_mul, sub_self, zero_mul]
  have hdiff_int : IntegrableOn (fun x ↦ (cellAvg K u - u x) * ψ x₀) K volume :=
    ((integrableOn_const (C := cellAvg K u) hK_fin).sub hu_int).mul_const (ψ x₀)
  have hrew : cellAvg K u * (∫ x in K, ψ x) - ∫ x in K, u x * ψ x =
      ∫ x in K, (cellAvg K u - u x) * (ψ x - ψ x₀) := by
    rw [← integral_const_mul, ← integral_sub (hψ_int.const_mul _) huψ_int]
    have h1 := integral_sub ((hψ_int.const_mul (cellAvg K u)).sub huψ_int) hdiff_int
    change (∫ x in K, (cellAvg K u * ψ x - u x * ψ x) - (cellAvg K u - u x) * ψ x₀) =
      (∫ x in K, (cellAvg K u * ψ x - u x * ψ x)) -
        ∫ x in K, (cellAvg K u - u x) * ψ x₀ at h1
    rw [hzero_const, sub_zero] at h1
    rw [← h1]
    exact setIntegral_congr_fun hK_meas fun x _ ↦ by ring
  rw [hrew]
  have hint_err : IntegrableOn (fun x ↦ |(cellAvg K u - u x) * (ψ x - ψ x₀)|) K volume := by
    have h0 : Integrable (fun x ↦ (cellAvg K u - u x) * (ψ x - ψ x₀)) (volume.restrict K) :=
      (((hψ_int.const_mul (cellAvg K u)).sub huψ_int).sub hdiff_int).congr
        (Eventually.of_forall fun x ↦ by
          change (cellAvg K u * ψ x - u x * ψ x) - (cellAvg K u - u x) * ψ x₀ = _
          ring)
    change Integrable (fun x ↦ |(cellAvg K u - u x) * (ψ x - ψ x₀)|) (volume.restrict K)
    simpa [Real.norm_eq_abs] using h0.norm
  calc |∫ x in K, (cellAvg K u - u x) * (ψ x - ψ x₀)|
      ≤ ∫ x in K, |(cellAvg K u - u x) * (ψ x - ψ x₀)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun x ↦ (cellAvg K u - u x) * (ψ x - ψ x₀)) (μ := volume.restrict K)
    _ ≤ ∫ _ in K, (2 * M_u * δ) := by
        refine setIntegral_mono_on hint_err (integrableOn_const hK_fin) hK_meas fun x hx ↦ ?_
        rw [abs_mul]
        have h1 : |cellAvg K u - u x| ≤ 2 * M_u :=
          (abs_sub _ _).trans (by linarith [huBar_bdd, hu_bdd x])
        exact mul_le_mul h1 (hosc x hx x₀ hx₀) (abs_nonneg _) (by positivity)
    _ = 2 * M_u * δ * volume.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma integrable_indicator_box {u : ℝ → (Fin d → ℝ) → ℝ} {M_u T R : ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u) :
    Integrable (Set.indicator (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R + 1))
      (Function.uncurry u)) (volume : Measure (ℝ × (Fin d → ℝ))) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  let B_TX : Set (ℝ × (Fin d → ℝ)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (R + 1)
  have hBTX_meas : MeasurableSet B_TX := measurableSet_Icc.prod measurableSet_closedBall
  have hBTX_fin : μ_prod B_TX ≠ ⊤ := by
    rw [show μ_prod B_TX = volume.restrict (Set.Ioi (0 : ℝ)) (Set.Icc 0 T) *
      volume (Metric.closedBall (0 : Fin d → ℝ) (R + 1)) from Measure.prod_prod _ _]
    exact ENNReal.mul_ne_top
      (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) isCompact_Icc.measure_lt_top))
      (isCompact_closedBall (0 : Fin d → ℝ) (R + 1)).measure_lt_top.ne
  have hmeas_eq : (volume : Measure (ℝ × (Fin d → ℝ))).restrict B_TX = μ_prod.restrict B_TX := by
    have hvol_prod : (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume := rfl
    rw [hvol_prod, ← Measure.prod_restrict,
      show μ_prod.restrict B_TX =
        ((volume.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Icc 0 T)).prod
          (volume.restrict (Metric.closedBall 0 (R + 1))) from (Measure.prod_restrict _ _).symm]
    congr 1
    rw [Measure.restrict_restrict measurableSet_Icc]
    refine (Measure.restrict_congr_set <| MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩).symm
    · have hsub : (Set.Icc (0 : ℝ) T ∩ Set.Ioi 0) \ Set.Icc 0 T = ∅ := by
        ext t; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, h2⟩; exact h2 h1
      rw [hsub, measure_empty]
    · refine measure_mono_null (t := {0}) (fun t ⟨ht1, ht2⟩ ↦ ?_) (by simp)
      simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ioi, not_and, not_lt] at ht1 ht2
      exact Set.mem_singleton_iff.mpr (le_antisymm (ht2 ht1) ht1.1)
  rw [integrable_indicator_iff hBTX_meas]
  change IntegrableOn (Function.uncurry u) B_TX volume
  rw [IntegrableOn, hmeas_eq]
  exact (integrableOn_const (C := M_u) hBTX_fin).mono' hu_meas.restrict
    ((ae_restrict_of_ae hu_bdd).mono fun p hp ↦ by
      simpa [Real.norm_eq_abs, Function.uncurry] using hp)

private lemma spatial_shift_compact_approx_bound
    {u_cut g : ℝ × (Fin d → ℝ) → ℝ}
    (hu_cut_int : Integrable u_cut volume)
    (hg_cont : Continuous g) (hgsupp : HasCompactSupport g)
    {η R_g δ : ℝ} (hη : 0 < η) (hRg : ∀ x ∈ tsupport g, ‖x‖ < R_g)
    (hg_dist : ∫ p : ℝ × (Fin d → ℝ), ‖u_cut p - g p‖ ≤ η / 3)
    (hδ : ∀ ⦃x y : ℝ × (Fin d → ℝ)⦄, dist x y < δ →
      dist (g x) (g y) < η / (3 * ((volume : Measure (ℝ × (Fin d → ℝ))).real
        (Metric.closedBall 0 (R_g + 1)) + 1)))
    {z : Fin d → ℝ} (hz_lt_δ : ‖z‖ < δ) (hz_lt_1 : ‖z‖ < 1) :
    ∫ p : ℝ × (Fin d → ℝ), |u_cut (p + (0, z)) - u_cut p| ∂volume ≤ η := by
  let Bg : Set (ℝ × (Fin d → ℝ)) := Metric.closedBall 0 (R_g + 1)
  have hBg_fin : (volume : Measure (ℝ × (Fin d → ℝ))) Bg ≠ ⊤ :=
    (isCompact_closedBall (0 : ℝ × (Fin d → ℝ)) (R_g + 1)).measure_lt_top.ne
  have hvol_pos : 0 < (volume : Measure (ℝ × (Fin d → ℝ))).real Bg + 1 :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let e_z : (ℝ × (Fin d → ℝ)) ≃ᵐ (ℝ × (Fin d → ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight z)
  have hmp_z : MeasurePreserving e_z volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume z)
  have hez_eq : ∀ p : ℝ × (Fin d → ℝ), e_z p = p + (0, z) := fun ⟨t, x⟩ ↦
    Prod.ext (add_zero t).symm rfl
  have hshift_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ u_cut (p + (0, z))) volume := by
    have h1 := hmp_z.integrable_comp_of_integrable hu_cut_int
    have hfun : (fun p : ℝ × (Fin d → ℝ) ↦ u_cut (p + (0, z))) = u_cut ∘ e_z :=
      funext fun p ↦ by rw [Function.comp_apply, hez_eq]
    rwa [hfun]
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hgsupp
  have hgz_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ g (p + (0, z))) volume := by
    have h1 := hmp_z.integrable_comp_of_integrable hg_int
    have hfun : (fun p : ℝ × (Fin d → ℝ) ↦ g (p + (0, z))) = g ∘ e_z :=
      funext fun p ↦ by rw [Function.comp_apply, hez_eq]
    rwa [hfun]
  have h1_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ |u_cut (p + (0, z)) - g (p + (0, z))|)
      volume := by simpa [Real.norm_eq_abs] using (hshift_int.sub hgz_int).norm
  have h2_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ |g (p + (0, z)) - g p|) volume := by
    simpa [Real.norm_eq_abs] using (hgz_int.sub hg_int).norm
  have h3_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ |g p - u_cut p|) volume := by
    simpa [Real.norm_eq_abs] using (hg_int.sub hu_cut_int).norm
  have hle_sum : ∫ p, |u_cut (p + (0, z)) - u_cut p| ∂volume ≤
      (∫ p, |u_cut (p + (0, z)) - g (p + (0, z))| ∂volume) +
      (∫ p, |g (p + (0, z)) - g p| ∂volume) +
      (∫ p, |g p - u_cut p| ∂volume) := by
    have htri : ∀ p : ℝ × (Fin d → ℝ),
        |u_cut (p + (0, z)) - u_cut p| ≤
          |u_cut (p + (0, z)) - g (p + (0, z))| + |g (p + (0, z)) - g p| + |g p - u_cut p| :=
      fun p ↦ by
        calc |u_cut (p + (0, z)) - u_cut p|
            = |(u_cut (p + (0, z)) - g (p + (0, z))) + (g (p + (0, z)) - g p) +
                (g p - u_cut p)| := by ring_nf
          _ ≤ |(u_cut (p + (0, z)) - g (p + (0, z))) + (g (p + (0, z)) - g p)| +
                |g p - u_cut p| := abs_add_le _ _
          _ ≤ (|u_cut (p + (0, z)) - g (p + (0, z))| + |g (p + (0, z)) - g p|) +
                |g p - u_cut p| := add_le_add_left (abs_add_le _ _) _
    have h12_int := h1_int.add h2_int
    calc ∫ p, |u_cut (p + (0, z)) - u_cut p| ∂volume
        ≤ ∫ p, ((|u_cut (p + (0, z)) - g (p + (0, z))| + |g (p + (0, z)) - g p|) +
            |g p - u_cut p|) ∂volume :=
          integral_mono (by simpa [Real.norm_eq_abs] using (hshift_int.sub hu_cut_int).norm)
            (h12_int.add h3_int) htri
      _ = (∫ p, (|u_cut (p + (0, z)) - g (p + (0, z))| + |g (p + (0, z)) - g p|) ∂volume) +
            ∫ p, |g p - u_cut p| ∂volume := integral_add h12_int h3_int
      _ = _ := by rw [integral_add h1_int h2_int]
  have hterm1 : ∫ p : ℝ × (Fin d → ℝ), |u_cut (p + (0, z)) - g (p + (0, z))| ∂volume ≤ η / 3 := by
    have heq := hmp_z.integral_comp' (g := fun q : ℝ × (Fin d → ℝ) ↦ |u_cut q - g q|)
    simp only [hez_eq] at heq; rw [heq]; simpa [Real.norm_eq_abs] using hg_dist
  have hterm3 : ∫ p : ℝ × (Fin d → ℝ), |g p - u_cut p| ∂volume ≤ η / 3 := by
    have heq : (fun p : ℝ × (Fin d → ℝ) ↦ |g p - u_cut p|) = fun p ↦ ‖u_cut p - g p‖ :=
      funext fun p ↦ by rw [Real.norm_eq_abs, abs_sub_comm]
    rw [heq]; exact hg_dist
  have hterm2 : ∫ p : ℝ × (Fin d → ℝ), |g (p + (0, z)) - g p| ∂volume ≤ η / 3 := by
    have hzero_out : ∀ p ∉ Bg, |g (p + (0, z)) - g p| = 0 := fun p hpBg ↦ by
      have hpnorm : R_g + 1 < ‖p‖ := by
        simpa [Bg, Metric.mem_closedBall, dist_zero_right, not_le] using hpBg
      have h1 : g p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [hRg p hm]
      have h2 : g (p + (0, z)) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have hpz : ‖p + (0, z)‖ < R_g := hRg (p + (0, z)) hm
        have hznorm : ‖((0 : ℝ), z)‖ = ‖z‖ := by simp [Prod.norm_def]
        have hsub : ‖p‖ ≤ ‖p + (0, z)‖ + ‖((0 : ℝ), z)‖ := by
          have h := norm_sub_le (p + (0, z)) (0, z)
          simpa using h
        linarith
      simp [h1, h2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    calc ∫ p in Bg, |g (p + (0, z)) - g p| ∂volume
        ≤ ∫ _ in Bg, (η / (3 * ((volume : Measure (ℝ × (Fin d → ℝ))).real Bg + 1))) ∂volume :=
          setIntegral_mono_on h2_int.integrableOn (integrableOn_const hBg_fin)
            measurableSet_closedBall fun p _ ↦ by
            have hd : dist (p + (0, z)) p < δ := by
              simpa [dist_eq_norm, Prod.norm_def] using hz_lt_δ
            simpa [Real.dist_eq] using (hδ hd).le
      _ = (volume : Measure (ℝ × (Fin d → ℝ))).real Bg *
            (η / (3 * ((volume : Measure (ℝ × (Fin d → ℝ))).real Bg + 1))) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ((volume : Measure (ℝ × (Fin d → ℝ))).real Bg + 1) *
            (η / (3 * ((volume : Measure (ℝ × (Fin d → ℝ))).real Bg + 1))) := by
          gcongr; linarith
      _ = η / 3 := by have hne := hvol_pos.ne'; field_simp
  linarith

/-- $L^1$ spatial-translation continuity for a bounded measurable space-time function `u`
restricted to `[0, T] × closedBall 0 R` under shifts `‖z‖ ≤ r m → 0`. -/
theorem tendsto_prod_l1_spatial_osc_zero
    {u : ℝ → (Fin d → ℝ) → ℝ} {M_u T R : ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (nhds 0)) :
    ∀ η > 0, ∀ᶠ m in atTop, ∀ z : Fin d → ℝ, ‖z‖ ≤ r m →
      ∫ p in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Fin d → ℝ) R,
        |u p.1 (p.2 + z) - u p.1 p.2| ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η := by
  intro η hη
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  let B_TX : Set (ℝ × (Fin d → ℝ)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (R + 1)
  let B_TX_in : Set (ℝ × (Fin d → ℝ)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 R
  have hu_cut_int := integrable_indicator_box (T := T) (R := R) hu_meas hu_bdd
  obtain ⟨g, hgsupp, hg_dist, hg_cont, _⟩ :=
    hu_cut_int.exists_hasCompactSupport_integral_sub_le (show 0 < η / 3 by positivity)
  have huc : UniformContinuous g := hgsupp.uniformContinuous_of_continuous hg_cont
  obtain ⟨R_g, _, hRg⟩ := hgsupp.isBounded.exists_pos_norm_lt
  let Bg : Set (ℝ × (Fin d → ℝ)) := Metric.closedBall 0 (R_g + 1)
  have hvol_pos : 0 < (volume : Measure (ℝ × (Fin d → ℝ))).real Bg + 1 :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc
    (η / (3 * ((volume : Measure (ℝ × (Fin d → ℝ))).real Bg + 1))) (by positivity)
  filter_upwards [(tendsto_order.mp hr).2 (min δ 1) (lt_min hδpos zero_lt_one)] with m hm z hz
  have hz_lt_δ : ‖z‖ < δ := lt_of_le_of_lt hz (lt_of_lt_of_le hm (min_le_left _ _))
  have hz_lt_1 : ‖z‖ < 1 := lt_of_le_of_lt hz (lt_of_lt_of_le hm (min_le_right _ _))
  let u_cut : ℝ × (Fin d → ℝ) → ℝ := Set.indicator B_TX (Function.uncurry u)
  let e_z : (ℝ × (Fin d → ℝ)) ≃ᵐ (ℝ × (Fin d → ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight z)
  have hmp_z : MeasurePreserving e_z volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume z)
  have hez_eq : ∀ p : ℝ × (Fin d → ℝ), e_z p = p + (0, z) := fun ⟨t, x⟩ ↦
    Prod.ext (add_zero t).symm rfl
  have hshift_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ u_cut (p + (0, z))) volume := by
    have h1 := hmp_z.integrable_comp_of_integrable hu_cut_int
    have hfun : (fun p : ℝ × (Fin d → ℝ) ↦ u_cut (p + (0, z))) = u_cut ∘ e_z :=
      funext fun p ↦ by rw [Function.comp_apply, hez_eq]
    rwa [hfun]
  have hle_full : ∫ p in B_TX_in, |u p.1 (p.2 + z) - u p.1 p.2| ∂μ_prod ≤
      ∫ p : ℝ × (Fin d → ℝ), |u_cut (p + (0, z)) - u_cut p| ∂volume := by
    have h1 : ∫ p in B_TX_in, |u p.1 (p.2 + z) - u p.1 p.2| ∂μ_prod =
        ∫ p in B_TX_in, |u_cut (p + (0, z)) - u_cut p| ∂μ_prod := by
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_closedBall) fun p hp ↦ ?_
      have hp1 : p ∈ B_TX := ⟨hp.1, Metric.closedBall_subset_closedBall (by linarith) hp.2⟩
      have hp2 : p + (0, z) ∈ B_TX := by
        refine ⟨by simpa using hp.1, ?_⟩
        simp only [Metric.mem_closedBall, dist_zero_right, Prod.snd_add]
        have hx2 : ‖p.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
        exact (norm_add_le _ _).trans (by linarith)
      simp [u_cut, Set.indicator_of_mem hp1, Set.indicator_of_mem hp2, Function.uncurry]
    rw [h1]
    exact integral_mono_measure
      ((Measure.restrict_le_self).trans (Measure.prod_mono Measure.restrict_le_self le_rfl))
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using (hshift_int.sub hu_cut_int).norm)
  exact hle_full.trans (spatial_shift_compact_approx_bound hu_cut_int hg_cont hgsupp hη hRg
    hg_dist hδ hz_lt_δ hz_lt_1)

/-- Helper: measurability of the piecewise-constant-in-time reconstruction on `(0, ∞) × ℝ^d`. -/
theorem aestronglyMeasurable_piecewiseTimeApprox {dt : ℝ}
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume) :
    AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ piecewiseTimeApprox dt u_h p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hfloor_meas : Measurable (fun p : ℝ × (Fin d → ℝ) ↦ Nat.floor (p.1 / dt)) := by
    have hmon : Monotone (Nat.floor : ℝ → ℕ) := fun _ _ h ↦ Nat.floor_mono h
    exact hmon.measurable.comp (measurable_fst.div_const dt)
  refine aestronglyMeasurable_iff_aemeasurable.mpr ?_
  have hsplit : (fun p : ℝ × (Fin d → ℝ) ↦ piecewiseTimeApprox dt u_h p.1 p.2) =
      fun p ↦ ∑' k : ℕ, Set.indicator {q : ℝ × (Fin d → ℝ) | Nat.floor (q.1 / dt) = k}
        (fun q ↦ u_h k q.2) p := by
    funext p
    rw [tsum_eq_single (Nat.floor (p.1 / dt))]
    · simp [piecewiseTimeApprox]
    · intro k hk; simp [Set.indicator, hk.symm]
  rw [hsplit]
  exact AEMeasurable.tsum fun k ↦
    ((hu_h_meas k).comp_snd.aemeasurable).indicator (hfloor_meas (measurableSet_singleton k))

private lemma qmp_triple_snd {I : Set ℝ} {A B : Set (Fin d → ℝ)} (hI : I ⊆ Set.Ioi (0 : ℝ)) :
    QuasiMeasurePreserving
      (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ (q.1.1, q.2))
      (((volume.restrict I).prod (volume.restrict A)).prod (volume.restrict B))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hmeas : Measurable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hzero' : ((volume.restrict I).prod (volume.restrict B)) s = 0 :=
    le_antisymm ((Measure.prod_mono (Measure.restrict_mono hI le_rfl)
      Measure.restrict_le_self s).trans hzero.le) (zero_le)
  have hstep1 := measurePreserving_prodAssoc
    (volume.restrict I) (volume.restrict A) (volume.restrict B)
  have hstep2 := (MeasurePreserving.id (volume.restrict I)).prod
    (Measure.measurePreserving_swap (μ := volume.restrict A) (ν := volume.restrict B))
  have hstep3 := (measurePreserving_prodAssoc
    (volume.restrict I) (volume.restrict B) (volume.restrict A)).symm
  have hcomp := hstep3.comp (hstep2.comp hstep1)
  have hpre : (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ (q.1.1, q.2)) ⁻¹' s =
      (⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ ⇑MeasurableEquiv.prodAssoc) ⁻¹'
        (s ×ˢ Set.univ) := by
    ext ⟨⟨t, y⟩, x⟩
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  rw [hpre, hcomp.measure_preimage (hs.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, hzero', zero_mul]

private lemma qmp_triple_shift {μ : Measure (ℝ × (Fin d → ℝ))} {ν : Measure (Fin d → ℝ)}
    (hμ : μ ≤ (volume.restrict (Set.Ioi (0 : ℝ))).prod volume) (hν : ν ≤ volume) :
    QuasiMeasurePreserving
      (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ (q.1.1, q.1.2 + q.2))
      (μ.prod ν) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have hmeas : Measurable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ (q.1.1, q.1.2 + q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  refine le_antisymm (((Measure.prod_mono hμ hν) _).trans ?_) zero_le
  let e_sh : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ≃ᵐ (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) :=
    { toFun := fun q ↦ ((q.1.1, q.1.2 + q.2), q.2)
      invFun := fun q ↦ ((q.1.1, q.1.2 - q.2), q.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      measurable_toFun := hmeas.prodMk measurable_snd
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)).prodMk measurable_snd }
  have hpre : (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ (q.1.1, q.1.2 + q.2)) ⁻¹' s =
      e_sh ⁻¹' (s ×ˢ Set.univ) := by ext ⟨⟨t, y⟩, z⟩; simp [e_sh]
  rw [hpre, Measure.prod_apply_symm (e_sh.measurable (hs.prod MeasurableSet.univ))]
  refine le_of_eq <| (lintegral_eq_zero_iff (measurable_measure_prodMk_right (μ := μ_prod)
    (e_sh.measurable (hs.prod MeasurableSet.univ)))).mpr (Eventually.of_forall fun z ↦ ?_)
  have hslice : (fun p : ℝ × (Fin d → ℝ) ↦ (p, z)) ⁻¹' (e_sh ⁻¹' (s ×ˢ Set.univ)) =
      (fun p : ℝ × (Fin d → ℝ) ↦ (p.1, p.2 + z)) ⁻¹' s := by ext ⟨t, y⟩; simp [e_sh]
  dsimp only [Pi.zero_apply]
  rw [hslice]
  exact ((MeasurePreserving.id _).prod (measurePreserving_add_right volume z)).measure_preimage
    hs.nullMeasurableSet |>.trans hzero

private lemma neigh_vol_ratio_le
    {K : Type*} {cell : K → Set (Fin d → ℝ)} (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {h C_diam C_vol : ℝ} (hh_pos : 0 < h) (hC_diam : 0 ≤ C_diam) (hC_vol : 0 < C_vol)
    (hcell_vol_lb : ∀ κ, C_vol * h ^ d ≤ volume.real (cell κ))
    {hneigh : K → Finset K}
    (hneigh_near : ∀ κ, ∀ κ' ∈ hneigh κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ', ‖x - y‖ ≤ C_diam * h) :
    ∀ κ, ∀ κ' ∈ hneigh κ,
      volume.real (cell κ') / volume.real (cell κ) ≤ (2 * C_diam) ^ d / C_vol := by
  intro κ κ' hκ'
  have hK_ne : (cell κ).Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have := hcell_pos κ; rw [hne, measureReal_empty] at this; exact lt_irrefl 0 this
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hsub : cell κ' ⊆ Metric.closedBall x₀ (C_diam * h) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hneigh_near κ κ' hκ' x₀ hx₀ y hy
  have h1 : volume.real (cell κ') ≤ (2 * C_diam * h) ^ d := by
    calc volume.real (cell κ')
        ≤ volume.real (Metric.closedBall x₀ (C_diam * h)) :=
          measureReal_mono hsub (isCompact_closedBall x₀ (C_diam * h)).measure_lt_top.ne
      _ = (2 * (C_diam * h)) ^ d := volume_real_closedBall_pi x₀ (by positivity)
      _ = (2 * C_diam * h) ^ d := by ring_nf
  rw [div_le_div_iff₀ (hcell_pos κ) hC_vol]
  have hpow : (2 * C_diam * h) ^ d = (2 * C_diam) ^ d * h ^ d := mul_pow _ _ _
  calc volume.real (cell κ') * C_vol
      ≤ (2 * C_diam * h) ^ d * C_vol := mul_le_mul_of_nonneg_right h1 hC_vol.le
    _ = (2 * C_diam) ^ d * (C_vol * h ^ d) := by rw [hpow]; ring
    _ ≤ (2 * C_diam) ^ d * volume.real (cell κ) :=
        mul_le_mul_of_nonneg_left (hcell_vol_lb κ) (by positivity)

private lemma cell_tri_lhs_bound
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {dt M_u : ℝ} (hdt_pos : 0 < dt)
    {u_n : (Fin d → ℝ) → ℝ} (hu_meas : AEStronglyMeasurable u_n volume)
    (hu_bdd : ∀ x, |u_n x| ≤ M_u)
    {n : ℕ} {κ κ' : K} :
    let I_n : Set ℝ := Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)
    let μ_tri : Measure ((ℝ × (Fin d → ℝ)) × (Fin d → ℝ)) :=
      ((volume.restrict I_n).prod (volume.restrict (cell κ))).prod (volume.restrict (cell κ'))
    dt * ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| ≤
      (volume.real (cell κ))⁻¹ * ∫ q, |u_n q.2 - u_n q.1.2| ∂μ_tri := by
  intro I_n μ_tri
  have hvol_In : volume.real I_n = dt := by
    rw [Measure.real, Real.volume_Ioo]
    have hsub : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by simp [Nat.cast_add]; ring
    rw [hsub, ENNReal.toReal_ofReal hdt_pos.le]
  have hIn_fin : volume I_n ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict I_n) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hIn_fin.lt_top⟩
  have : IsFiniteMeasure (volume.restrict (cell κ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ).lt_top⟩
  have : IsFiniteMeasure (volume.restrict (cell κ')) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ').lt_top⟩
  have hu_int_κ : IntegrableOn u_n (cell κ) volume :=
    (integrableOn_const (C := M_u) (hcell_fin κ)).mono' hu_meas.restrict
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu_bdd x)
  have hpt1 : ∀ x : Fin d → ℝ, |u_n x - cellAvg (cell κ) u_n| ≤
      (volume.real (cell κ))⁻¹ * ∫ y in cell κ, |u_n x - u_n y| := fun x ↦ by
    have heq : u_n x - cellAvg (cell κ) u_n =
        (volume.real (cell κ))⁻¹ * ∫ y in cell κ, (u_n x - u_n y) := by
      rw [integral_sub (integrableOn_const (C := u_n x) (hcell_fin κ)) hu_int_κ,
        setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ (hcell_pos κ).ne', one_mul, cellAvg_def]
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (hcell_pos κ))]
    gcongr
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (f := fun y ↦ u_n x - u_n y) (μ := volume.restrict (cell κ))
  have hint_u2 : Integrable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u_n q.2 - u_n q.1.2|)
      μ_tri := by
    have hm_q2 : AEStronglyMeasurable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ u_n q.2) μ_tri :=
      hu_meas.restrict.comp_snd
    have hm_q12 : AEStronglyMeasurable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ u_n q.1.2)
        μ_tri := (hu_meas.restrict.comp_snd (μ := volume.restrict I_n)).comp_fst
    have hsub := hm_q2.sub hm_q12
    exact (integrable_const (2 * M_u)).mono'
      (by simpa [Real.norm_eq_abs] using hsub.norm)
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hu_bdd q.2, hu_bdd q.1.2]))
  rw [integral_prod_symm _ hint_u2]
  have hinner_eq : ∀ x : Fin d → ℝ,
      ∫ p, |u_n x - u_n p.2| ∂((volume.restrict I_n).prod (volume.restrict (cell κ))) =
      dt * ∫ y in cell κ, |u_n x - u_n y| := fun x ↦ by
    have hsub : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ u_n x - u_n p.2)
        ((volume.restrict I_n).prod (volume.restrict (cell κ))) :=
      aestronglyMeasurable_const.sub (hu_meas.restrict.comp_snd (μ := volume.restrict I_n))
    rw [integral_prod _ ((integrable_const (2 * M_u)).mono'
      (by simpa [Real.norm_eq_abs] using hsub.norm)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hu_bdd x, hu_bdd p.2])))]
    simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    exact congrArg (· * _) hvol_In
  simp_rw [hinner_eq, integral_const_mul]
  rw [← mul_assoc, mul_comm (volume.real (cell κ))⁻¹ dt, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hdt_pos.le
  rw [← integral_const_mul]
  have hint_l : IntegrableOn (fun x ↦ |u_n x - cellAvg (cell κ) u_n|) (cell κ') volume := by
    have hsub : AEStronglyMeasurable (fun x ↦ u_n x - cellAvg (cell κ) u_n) volume :=
      hu_meas.sub aestronglyMeasurable_const
    have hbar : |cellAvg (cell κ) u_n| ≤ M_u :=
      abs_cellAvg_le (hcell_meas κ) (hcell_fin κ) (hcell_pos κ) hu_meas hu_bdd
    exact (integrableOn_const (C := 2 * M_u) (hcell_fin κ')).mono'
      (by simpa [Real.norm_eq_abs] using hsub.norm.restrict)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith [hu_bdd x]))
  have hint_r : IntegrableOn
      (fun x ↦ (volume.real (cell κ))⁻¹ * ∫ y in cell κ, |u_n x - u_n y|) (cell κ') volume := by
    have h1 := hint_u2.integral_prod_right
    simp_rw [hinner_eq] at h1
    exact (h1.const_mul (dt⁻¹ * (volume.real (cell κ))⁻¹)).congr
      (Eventually.of_forall fun x ↦ by dsimp only; have hdt_ne := hdt_pos.ne'; field_simp)
  exact setIntegral_mono_on hint_l hint_r (hcell_meas κ') fun x _ ↦ hpt1 x

private lemma cell_tri_rhs_bound
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    {dt M_u : ℝ} (hdt_pos : 0 < dt)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {n : ℕ} (hIn_sub : Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ⊆ Set.Ioi 0)
    {κ κ' : K} :
    let I_n : Set ℝ := Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)
    let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
    let μ_tri : Measure ((ℝ × (Fin d → ℝ)) × (Fin d → ℝ)) :=
      ((volume.restrict I_n).prod (volume.restrict (cell κ))).prod (volume.restrict (cell κ'))
    ∫ q, |u_h n q.2 - u_h n q.1.2| ∂μ_tri ≤
      volume.real (cell κ) * (∫ p in I_n ×ˢ cell κ',
        |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod) +
      volume.real (cell κ') * (∫ p in I_n ×ˢ cell κ,
        |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod) +
      ∫ p in I_n ×ˢ cell κ, (∫ x in cell κ', |u p.1 x - u p.1 p.2|) ∂μ_prod := by
  intro I_n μ_prod μ_tri
  have hIn_fin : volume I_n ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict I_n) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hIn_fin.lt_top⟩
  have : IsFiniteMeasure (volume.restrict (cell κ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ).lt_top⟩
  have : IsFiniteMeasure (volume.restrict (cell κ')) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ').lt_top⟩
  have hU_eq : ∀ t ∈ I_n, ∀ x : Fin d → ℝ, piecewiseTimeApprox dt u_h t x = u_h n x :=
    fun t ht x ↦ piecewiseTimeApprox_eq_of_mem_Ico hdt_pos u_h ⟨ht.1.le, ht.2⟩ x
  have hμ_prod_eq : ∀ (S : Set (Fin d → ℝ)),
      μ_prod.restrict (I_n ×ˢ S) = (volume.restrict I_n).prod (volume.restrict S) := fun S ↦ by
    rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hIn_sub]
  have hu_int_prod : ∀ S, volume S ≠ ⊤ →
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦ |u_h n p.2 - u p.1 p.2|)
        ((volume.restrict I_n).prod (volume.restrict S)) := fun S hSfin ↦ by
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hSfin.lt_top⟩
    have hle_m : (volume.restrict I_n).prod (volume.restrict S) ≤ μ_prod :=
      Measure.prod_mono (Measure.restrict_mono hIn_sub le_rfl) Measure.restrict_le_self
    have hsub := ((hu_h_meas n).comp_snd.mono_measure hle_m).sub (hu_meas.mono_measure hle_m)
    refine (integrable_const (2 * M_u)).mono'
      (by simpa [Real.norm_eq_abs, Function.uncurry] using hsub.norm) ?_
    filter_upwards [ae_mono hle_m hu_bdd] with p hp
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith [hu_h_bdd n p.2, hp])
  have hqmp := qmp_triple_snd (I := I_n) (A := cell κ) (B := cell κ') hIn_sub
  have htriple_int : Integrable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦
        |u q.1.1 q.2 - u q.1.1 q.1.2|) μ_tri := by
    have hsub := (hu_meas.comp_quasiMeasurePreserving hqmp).sub
      ((hu_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hIn_sub le_rfl)
        Measure.restrict_le_self)).comp_fst)
    refine (integrable_const (2 * M_u)).mono'
      (by simpa [Real.norm_eq_abs, Function.uncurry] using hsub.norm) ?_
    filter_upwards [hqmp.ae hu_bdd, QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_mono (Measure.prod_mono (Measure.restrict_mono hIn_sub le_rfl)
        Measure.restrict_le_self) hu_bdd)] with q hq1 hq2
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  have hint_u2 : Integrable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u_h n q.2 - u_h n q.1.2|)
      μ_tri := by
    have hm_q2 : AEStronglyMeasurable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ u_h n q.2)
        μ_tri := (hu_h_meas n).restrict.comp_snd
    have hm_q12 : AEStronglyMeasurable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ u_h n q.1.2)
        μ_tri := ((hu_h_meas n).restrict.comp_snd (μ := volume.restrict I_n)).comp_fst
    exact (integrable_const (2 * M_u)).mono'
      (by simpa [Real.norm_eq_abs] using (hm_q2.sub hm_q12).norm)
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hu_h_bdd n q.2, hu_h_bdd n q.1.2]))
  let e_swap3 : ((ℝ × (Fin d → ℝ)) × (Fin d → ℝ)) ≃ᵐ ((ℝ × (Fin d → ℝ)) × (Fin d → ℝ)) :=
    (MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm)).trans
        MeasurableEquiv.prodAssoc.symm
  let μ_tri' : Measure ((ℝ × (Fin d → ℝ)) × (Fin d → ℝ)) :=
    ((volume.restrict I_n).prod (volume.restrict (cell κ'))).prod (volume.restrict (cell κ))
  have hcomp_mp : MeasurePreserving e_swap3 μ_tri μ_tri' :=
    ((measurePreserving_prodAssoc (volume.restrict I_n) (volume.restrict (cell κ'))
      (volume.restrict (cell κ))).symm).comp
      (((MeasurePreserving.id (volume.restrict I_n)).prod
        (Measure.measurePreserving_swap (μ := volume.restrict (cell κ))
          (ν := volume.restrict (cell κ')))).comp
        (measurePreserving_prodAssoc (volume.restrict I_n) (volume.restrict (cell κ))
          (volume.restrict (cell κ'))))
  have hint_t1_r : Integrable
      (fun r : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u_h n r.1.2 - u r.1.1 r.1.2|) μ_tri' :=
    (hu_int_prod (cell κ') (hcell_fin κ')).comp_fst (volume.restrict (cell κ))
  have hint_t1 : Integrable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u_h n q.2 - u q.1.1 q.2|)
      μ_tri := by
    have h1 := hcomp_mp.integrable_comp_of_integrable hint_t1_r
    rwa [show (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u_h n q.2 - u q.1.1 q.2|) =
      (fun r : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u_h n r.1.2 - u r.1.1 r.1.2|) ∘ e_swap3 from
      funext fun ⟨⟨_, _⟩, _⟩ ↦ rfl]
  have hint_t2 : Integrable
      (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u_h n q.1.2 - u q.1.1 q.1.2|) μ_tri :=
    (hu_int_prod (cell κ) (hcell_fin κ)).comp_fst (volume.restrict (cell κ'))
  have hstep_tri : ∫ q, |u_h n q.2 - u_h n q.1.2| ∂μ_tri ≤
      (∫ q, |u_h n q.2 - u q.1.1 q.2| ∂μ_tri) +
      (∫ q, |u_h n q.1.2 - u q.1.1 q.1.2| ∂μ_tri) +
      (∫ q, |u q.1.1 q.2 - u q.1.1 q.1.2| ∂μ_tri) := by
    have h12 := hint_t1.add hint_t2
    calc ∫ q, |u_h n q.2 - u_h n q.1.2| ∂μ_tri
        ≤ ∫ q, ((|u_h n q.2 - u q.1.1 q.2| + |u_h n q.1.2 - u q.1.1 q.1.2|) +
            |u q.1.1 q.2 - u q.1.1 q.1.2|) ∂μ_tri := by
          refine integral_mono hint_u2 (h12.add htriple_int) fun q ↦ ?_
          calc |u_h n q.2 - u_h n q.1.2|
              = |(u_h n q.2 - u q.1.1 q.2) + (u q.1.1 q.2 - u q.1.1 q.1.2) -
                  (u_h n q.1.2 - u q.1.1 q.1.2)| := by ring_nf
            _ ≤ |(u_h n q.2 - u q.1.1 q.2) + (u q.1.1 q.2 - u q.1.1 q.1.2)| +
                  |u_h n q.1.2 - u q.1.1 q.1.2| := abs_sub _ _
            _ ≤ (|u_h n q.2 - u q.1.1 q.2| + |u q.1.1 q.2 - u q.1.1 q.1.2|) +
                  |u_h n q.1.2 - u q.1.1 q.1.2| := add_le_add_left (abs_add_le _ _) _
            _ = _ := by ring
      _ = (∫ q, (|u_h n q.2 - u q.1.1 q.2| + |u_h n q.1.2 - u q.1.1 q.1.2|) ∂μ_tri) +
            ∫ q, |u q.1.1 q.2 - u q.1.1 q.1.2| ∂μ_tri := integral_add h12 htriple_int
      _ = _ := by rw [integral_add hint_t1 hint_t2]
  have heval1 : ∫ q, |u_h n q.2 - u q.1.1 q.2| ∂μ_tri =
      volume.real (cell κ) *
        ∫ p in I_n ×ˢ cell κ', |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod := by
    have hmp_eq : ∫ q, |u_h n q.2 - u q.1.1 q.2| ∂μ_tri =
        ∫ r, |u_h n r.1.2 - u r.1.1 r.1.2| ∂μ_tri' := hcomp_mp.integral_comp'
      (g := fun r : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u_h n r.1.2 - u r.1.1 r.1.2|)
    rw [hmp_eq, integral_prod_symm _ hint_t1_r]
    simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
    congr 1; rw [hμ_prod_eq (cell κ')]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod (hcell_meas κ'))).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          filter_upwards [ae_restrict_mem (hcell_meas κ')] with x hx
          exact ⟨ht, hx⟩)] with p hp
    rw [hU_eq p.1 hp.1 p.2]
  have heval2 : ∫ q, |u_h n q.1.2 - u q.1.1 q.1.2| ∂μ_tri =
      volume.real (cell κ') *
        ∫ p in I_n ×ˢ cell κ, |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod := by
    rw [integral_prod_symm _ hint_t2]
    simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
    congr 1; rw [hμ_prod_eq (cell κ)]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod (hcell_meas κ))).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          filter_upwards [ae_restrict_mem (hcell_meas κ)] with x hx
          exact ⟨ht, hx⟩)] with p hp
    rw [hU_eq p.1 hp.1 p.2]
  have heval3 : ∫ q, |u q.1.1 q.2 - u q.1.1 q.1.2| ∂μ_tri =
      ∫ p in I_n ×ˢ cell κ, (∫ x in cell κ', |u p.1 x - u p.1 p.2|) ∂μ_prod := by
    rw [hμ_prod_eq (cell κ), integral_prod _ htriple_int]
  rwa [heval1, heval2, heval3] at hstep_tri

private lemma cell_tri_slab_bound
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {dt M_u : ℝ} (hdt_pos : 0 < dt)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {n : ℕ} (hIn_sub : Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ⊆ Set.Ioi 0)
    {κ κ' : K} :
    let I_n : Set ℝ := Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)
    let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
    dt * ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)| ≤
      (∫ p in I_n ×ˢ cell κ', |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod) +
      (volume.real (cell κ')) / (volume.real (cell κ)) *
        (∫ p in I_n ×ˢ cell κ, |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod) +
      (volume.real (cell κ))⁻¹ *
        ∫ p in I_n ×ˢ cell κ, (∫ x in cell κ', |u p.1 x - u p.1 p.2|) ∂μ_prod := by
  intro I_n μ_prod
  calc dt * ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)|
      ≤ (volume.real (cell κ))⁻¹ * ∫ q, |u_h n q.2 - u_h n q.1.2|
          ∂(((volume.restrict I_n).prod (volume.restrict (cell κ))).prod
            (volume.restrict (cell κ'))) :=
        cell_tri_lhs_bound hcell_meas hcell_fin hcell_pos hdt_pos (hu_h_meas n) (hu_h_bdd n)
    _ ≤ (volume.real (cell κ))⁻¹ *
          (volume.real (cell κ) * (∫ p in I_n ×ˢ cell κ',
              |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod) +
           volume.real (cell κ') * (∫ p in I_n ×ˢ cell κ,
              |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod) +
           ∫ p in I_n ×ˢ cell κ, (∫ x in cell κ', |u p.1 x - u p.1 p.2|) ∂μ_prod) :=
        mul_le_mul_of_nonneg_left
          (cell_tri_rhs_bound hcell_meas hcell_fin hdt_pos hu_h_meas hu_h_bdd hu_meas hu_bdd
            hIn_sub)
          (inv_nonneg.mpr (hcell_pos κ).le)
    _ = _ := by
        have hvne := (hcell_pos κ).ne'
        rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hvne, one_mul,
          ← mul_assoc, div_eq_inv_mul, mul_comm (volume.real (cell κ))⁻¹]

private lemma sum_disj_prod_le
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    {dt T : ℝ} (hdt_pos : 0 < dt) {N_act : ℕ} (hN_le : (N_act : ℝ) * dt ≤ T)
    (S : Finset K) (B : Set (Fin d → ℝ)) (f : ℝ × (Fin d → ℝ) → ℝ)
    (hSB : ∀ κ ∈ S, cell κ ⊆ B) (hf_nn : ∀ p, 0 ≤ f p)
    (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) T ×ˢ B)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume)) :
    ∑ n ∈ Finset.range N_act, ∑ κ ∈ S,
        ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ, f p
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤
      ∫ p in Set.Icc (0 : ℝ) T ×ˢ B, f p
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  let U_set : Set (ℝ × (Fin d → ℝ)) := ⋃ p ∈ (Finset.range N_act ×ˢ S),
    (Set.Ioo ((p.1 : ℝ) * dt) (((p.1 + 1 : ℕ) : ℝ) * dt) ×ˢ cell p.2)
  have hslab_sub : ∀ n ∈ Finset.range N_act,
      Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ⊆ Set.Icc 0 T := fun n hn t ht ↦ by
    have hhi : ((n + 1 : ℕ) : ℝ) * dt ≤ (N_act : ℝ) * dt :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hn) hdt_pos.le
    have h0 : 0 ≤ (n : ℝ) * dt := by positivity
    exact ⟨le_trans h0 ht.1.le, ht.2.le.trans (hhi.trans hN_le)⟩
  have hU_sub : U_set ⊆ Set.Icc (0 : ℝ) T ×ˢ B :=
    Set.iUnion₂_subset fun p hp ↦ Set.prod_mono
      (hslab_sub p.1 (Finset.mem_product.mp hp).1) (hSB p.2 (Finset.mem_product.mp hp).2)
  have hdisj : Set.Pairwise (↑(Finset.range N_act ×ˢ S))
      (Function.onFun (AEDisjoint μ_prod) fun p : ℕ × K ↦
        Set.Ioo ((p.1 : ℝ) * dt) (((p.1 + 1 : ℕ) : ℝ) * dt) ×ˢ cell p.2) := by
    intro a _ b _ hab
    change μ_prod ((Set.Ioo ((a.1 : ℝ) * dt) (((a.1 + 1 : ℕ) : ℝ) * dt) ×ˢ cell a.2) ∩
      (Set.Ioo ((b.1 : ℝ) * dt) (((b.1 + 1 : ℕ) : ℝ) * dt) ×ˢ cell b.2)) = 0
    rw [Set.prod_inter_prod, Measure.prod_prod]
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 ↦ hab (Prod.ext h1 h2)
      rw [show volume (cell a.2 ∩ cell b.2) = 0 from hcell_disj h2, mul_zero]
    · have hinter : Set.Ioo ((a.1 : ℝ) * dt) (((a.1 + 1 : ℕ) : ℝ) * dt) ∩
          Set.Ioo ((b.1 : ℝ) * dt) (((b.1 + 1 : ℕ) : ℝ) * dt) = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, ha2⟩, ⟨hb1, _⟩⟩
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have : ((a.1 + 1 : ℕ) : ℝ) * dt ≤ (b.1 : ℝ) * dt :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hdt_pos.le
          linarith
        · have : ((b.1 + 1 : ℕ) : ℝ) * dt ≤ (a.1 : ℝ) * dt :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hdt_pos.le
          linarith
      rw [hinter, measure_empty, zero_mul]
  have hU2 : U_set = ⋃ p : (Finset.range N_act ×ˢ S),
      (Set.Ioo ((p.val.1 : ℝ) * dt) (((p.val.1 + 1 : ℕ) : ℝ) * dt) ×ˢ cell p.val.2) := by
    ext q; simp [U_set]
  have hsum_eq : ∑ n ∈ Finset.range N_act, ∑ κ ∈ S,
        ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ, f p ∂μ_prod =
      ∫ p in U_set, f p ∂μ_prod := by
    rw [← Finset.sum_product', hU2]
    symm
    have hiU := integral_iUnion_ae
      (s := fun p : (Finset.range N_act ×ˢ S) ↦
        Set.Ioo ((p.val.1 : ℝ) * dt) (((p.val.1 + 1 : ℕ) : ℝ) * dt) ×ˢ cell p.val.2)
      (fun p ↦ (measurableSet_Ioo.prod (hcell_meas p.val.2)).nullMeasurableSet)
      (fun a b hab ↦ hdisj a.property b.property (Subtype.coe_ne_coe.mpr hab))
      (hU2 ▸ hf_int.mono_set hU_sub)
    rw [hiU, tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.range N_act ×ˢ S) fun p ↦
      ∫ q in Set.Ioo ((p.1 : ℝ) * dt) (((p.1 + 1 : ℕ) : ℝ) * dt) ×ˢ cell p.2, f q ∂μ_prod
  rw [hsum_eq]
  exact setIntegral_mono_set hf_int (Eventually.of_forall hf_nn) hU_sub.eventuallySubset

private lemma cell_osc_part1_bound
    {K : Type*} [DecidableEq K] {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    {dt : ℝ} (hdt_pos : 0 < dt) {hneigh : K → Finset K} {M_ov : ℕ}
    {S_κ : Finset K}
    (hneigh_ov : ∀ κ' (S : Finset K), (S.filter (fun κ ↦ κ' ∈ hneigh κ)).card ≤ M_ov)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    {N_act : ℕ} {T R η : ℝ} (hN_le : (N_act : ℝ) * dt ≤ T)
    (hSκ_neigh : ∀ κ ∈ S_κ, ∀ κ' ∈ hneigh κ, cell κ' ⊆ Metric.closedBall 0 (R + 1))
    (hL1_int : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦
        |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2|)
      (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R + 1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hL1 : ∫ p in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R + 1),
      |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2|
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η) :
    ∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
          |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2|
            ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤
      (M_ov : ℝ) * η := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  let S_all : Finset K := S_κ.biUnion hneigh
  have hswap1 : ∀ n : ℕ, ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
          |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod ≤
      (M_ov : ℝ) * ∑ κ' ∈ S_all,
        ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
          |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod := fun n ↦ by
    have hre : ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
            |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod =
        ∑ κ' ∈ S_all, ((S_κ.filter (fun κ ↦ κ' ∈ hneigh κ)).card : ℝ) *
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
            |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod := by
      calc _ = ∑ κ ∈ S_κ, ∑ κ' ∈ S_all, if κ' ∈ hneigh κ then
              ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
                |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod else 0 := by
            refine Finset.sum_congr rfl fun κ hκ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext κ'; simp only [Finset.mem_filter, Finset.mem_biUnion, S_all]
            exact ⟨fun h ↦ ⟨⟨κ, hκ, h⟩, h⟩, fun h ↦ h.2⟩
        _ = ∑ κ' ∈ S_all, ∑ κ ∈ S_κ, if κ' ∈ hneigh κ then
              ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
                |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun κ' _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hre, Finset.mul_sum]
    exact Finset.sum_le_sum fun κ' _ ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hneigh_ov κ' S_κ)
        (setIntegral_nonneg (measurableSet_Ioo.prod (hcell_meas κ')) fun _ _ ↦ abs_nonneg _)
  calc _ ≤ ∑ n ∈ Finset.range N_act, (M_ov : ℝ) * ∑ κ' ∈ S_all,
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
            |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod :=
        Finset.sum_le_sum fun n _ ↦ hswap1 n
    _ = (M_ov : ℝ) * ∑ n ∈ Finset.range N_act, ∑ κ' ∈ S_all,
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
            |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod := by rw [← Finset.mul_sum]
    _ ≤ (M_ov : ℝ) * ∫ p in Set.Icc 0 T ×ˢ Metric.closedBall 0 (R + 1),
          |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod := by
        refine mul_le_mul_of_nonneg_left
          (sum_disj_prod_le hcell_meas hcell_disj hdt_pos hN_le S_all (Metric.closedBall 0 (R + 1))
            _ (fun κ' hκ' ↦ by
              obtain ⟨κ, hκ, hmem⟩ := Finset.mem_biUnion.mp hκ'
              exact hSκ_neigh κ hκ κ' hmem)
            (fun _ ↦ abs_nonneg _) hL1_int)
          (Nat.cast_nonneg _)
    _ ≤ (M_ov : ℝ) * η := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg _)

private lemma cell_osc_part3_inner_le
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    {h dt C_diam M_u : ℝ}
    {hneigh : K → Finset K}
    (hneigh_near : ∀ κ, ∀ κ' ∈ hneigh κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ', ‖x - y‖ ≤ C_diam * h)
    {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {n : ℕ} (hIn_sub : Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ⊆ Set.Ioi 0) (κ : K) :
    let I_n : Set ℝ := Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)
    let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
    ∑ κ' ∈ hneigh κ, ∫ p in I_n ×ˢ cell κ, (∫ x in cell κ', |u p.1 x - u p.1 p.2|) ∂μ_prod ≤
      ∫ p in I_n ×ˢ cell κ,
        (∫ z in Metric.closedBall 0 (C_diam * h), |u p.1 (p.2 + z) - u p.1 p.2|) ∂μ_prod := by
  intro I_n μ_prod
  let B_z : Set (Fin d → ℝ) := Metric.closedBall 0 (C_diam * h)
  have hBz_fin : volume B_z ≠ ⊤ := (isCompact_closedBall 0 (C_diam * h)).measure_lt_top.ne
  have hIn_fin : volume I_n ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict B_z) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBz_fin.lt_top⟩
  have : IsFiniteMeasure (volume.restrict I_n) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hIn_fin.lt_top⟩
  have : IsFiniteMeasure (volume.restrict (cell κ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ).lt_top⟩
  have hμ_eq : μ_prod.restrict (I_n ×ˢ cell κ) =
      (volume.restrict I_n).prod (volume.restrict (cell κ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hIn_sub]
  have hshift_int : Integrable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦
        |u q.1.1 (q.1.2 + q.2) - u q.1.1 q.1.2|)
      (((volume.restrict I_n).prod (volume.restrict (cell κ))).prod (volume.restrict B_z)) := by
    have hqmp := qmp_triple_shift (μ := (volume.restrict I_n).prod (volume.restrict (cell κ)))
      (ν := volume.restrict B_z)
      (Measure.prod_mono (Measure.restrict_mono hIn_sub le_rfl) Measure.restrict_le_self)
      Measure.restrict_le_self
    have hsub := (hu_meas.comp_quasiMeasurePreserving hqmp).sub
      ((hu_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hIn_sub le_rfl)
        Measure.restrict_le_self)).comp_fst)
    refine (integrable_const (2 * M_u)).mono'
      (by simpa [Real.norm_eq_abs, Function.uncurry] using hsub.norm) ?_
    filter_upwards [hqmp.ae hu_bdd, QuasiMeasurePreserving.ae
      Measure.quasiMeasurePreserving_fst (ae_mono
        (Measure.prod_mono (Measure.restrict_mono hIn_sub le_rfl) Measure.restrict_le_self)
        hu_bdd)] with q hq1 hq2
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  rw [hμ_eq]
  have hterm_int : ∀ κ' ∈ hneigh κ,
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦ ∫ x in cell κ', |u p.1 x - u p.1 p.2|)
        ((volume.restrict I_n).prod (volume.restrict (cell κ))) := fun κ' _ ↦ by
    have : IsFiniteMeasure (volume.restrict (cell κ')) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ').lt_top⟩
    have hqmp := qmp_triple_snd (I := I_n) (A := cell κ) (B := cell κ') hIn_sub
    have hsub := (hu_meas.comp_quasiMeasurePreserving hqmp).sub
      ((hu_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hIn_sub le_rfl)
        Measure.restrict_le_self)).comp_fst)
    let μ_tri_k : Measure ((ℝ × (Fin d → ℝ)) × (Fin d → ℝ)) :=
      ((volume.restrict I_n).prod (volume.restrict (cell κ))).prod (volume.restrict (cell κ'))
    have hint3 : Integrable
        (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ |u q.1.1 q.2 - u q.1.1 q.1.2|) μ_tri_k := by
      refine (integrable_const (2 * M_u)).mono'
        (by simpa [Real.norm_eq_abs, Function.uncurry] using hsub.norm) ?_
      filter_upwards [hqmp.ae hu_bdd, QuasiMeasurePreserving.ae
        Measure.quasiMeasurePreserving_fst (ae_mono
          (Measure.prod_mono (Measure.restrict_mono hIn_sub le_rfl) Measure.restrict_le_self)
          hu_bdd)] with q hq1 hq2
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
    exact hint3.integral_prod_left
  rw [← MeasureTheory.integral_finsetSum _ hterm_int]
  refine integral_mono_ae (MeasureTheory.integrable_finsetSum _ hterm_int)
    hshift_int.integral_prod_left ?_
  filter_upwards [hshift_int.prod_right_ae, QuasiMeasurePreserving.ae
    Measure.quasiMeasurePreserving_snd (ae_restrict_mem (hcell_meas κ))] with p hp_int hp_mem
  have hpre : (fun z ↦ p.2 + z) ⁻¹' Metric.closedBall p.2 (C_diam * h) = B_z := by
    ext z; simp [B_z, Metric.mem_closedBall, dist_eq_norm]
  have hmp := measurePreserving_add_left volume p.2
  have hcov : ∫ z in B_z, |u p.1 (p.2 + z) - u p.1 p.2| =
      ∫ x in Metric.closedBall p.2 (C_diam * h), |u p.1 x - u p.1 p.2| := by
    have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft p.2)
      (fun x ↦ |u p.1 x - u p.1 p.2|) (Metric.closedBall p.2 (C_diam * h))
    rwa [hpre] at h1
  have hint_ball : IntegrableOn (fun x ↦ |u p.1 x - u p.1 p.2|)
      (Metric.closedBall p.2 (C_diam * h)) volume := by
    have h1 := (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft p.2)
      (s := Metric.closedBall p.2 (C_diam * h)) (f := fun x ↦ |u p.1 x - u p.1 p.2|)).mp
    rw [hpre] at h1; exact h1 hp_int
  rw [hcov]
  have hU_sub : (⋃ κ' ∈ hneigh κ, cell κ') ⊆ Metric.closedBall p.2 (C_diam * h) :=
    Set.iUnion₂_subset fun κ' hκ' x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hneigh_near κ κ' hκ' p.2 hp_mem x hx
  have hU2 : (⋃ κ' ∈ hneigh κ, cell κ') = ⋃ κ' : hneigh κ, cell κ'.val := by ext x; simp
  have hsum_eq : ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u p.1 x - u p.1 p.2| =
      ∫ x in (⋃ κ' ∈ hneigh κ, cell κ'), |u p.1 x - u p.1 p.2| := by
    rw [hU2]; symm
    rw [integral_iUnion_ae (fun κ' : hneigh κ ↦ (hcell_meas κ'.val).nullMeasurableSet)
      (fun a b hab ↦ hcell_disj (Subtype.coe_ne_coe.mpr hab)) (hU2 ▸ hint_ball.mono_set hU_sub),
      tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (hneigh κ) fun κ' ↦ ∫ x in cell κ', |u p.1 x - u p.1 p.2|
  rw [hsum_eq]
  exact setIntegral_mono_set hint_ball
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hU_sub.eventuallySubset

private lemma cell_osc_part3_bound
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    {h dt C_diam C_vol M_u : ℝ} (hh_pos : 0 < h) (hdt_pos : 0 < dt)
    (hC_diam : 0 ≤ C_diam) (hC_vol : 0 < C_vol)
    (hcell_vol_lb : ∀ κ, C_vol * h ^ d ≤ volume.real (cell κ))
    {hneigh : K → Finset K}
    (hneigh_near : ∀ κ, ∀ κ' ∈ hneigh κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ', ‖x - y‖ ≤ C_diam * h)
    {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {N_act : ℕ} {S_κ : Finset K} {T R η : ℝ} (hN_le : (N_act : ℝ) * dt ≤ T)
    (hslab_sub : ∀ n ∈ Finset.range N_act,
      Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ⊆ Set.Ioi 0)
    (hSκ_in : ∀ κ ∈ S_κ, cell κ ⊆ Metric.closedBall 0 R)
    (hosc : ∀ z : Fin d → ℝ, ‖z‖ ≤ C_diam * h →
      ∫ p in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Fin d → ℝ) R,
        |u p.1 (p.2 + z) - u p.1 p.2|
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η) :
    ∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        (volume.real (cell κ))⁻¹ *
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ,
            (∫ x in cell κ', |u p.1 x - u p.1 p.2|)
              ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤
      ((2 * C_diam) ^ d / C_vol) * η := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  let B_TX_in : Set (ℝ × (Fin d → ℝ)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 R
  let B_z : Set (Fin d → ℝ) := Metric.closedBall 0 (C_diam * h)
  have hBz_fin : volume B_z ≠ ⊤ := (isCompact_closedBall 0 (C_diam * h)).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B_z) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBz_fin.lt_top⟩
  have hBTXin_fin : μ_prod B_TX_in ≠ ⊤ := by
    rw [show μ_prod B_TX_in = volume.restrict (Set.Ioi (0 : ℝ)) (Set.Icc 0 T) *
      volume (Metric.closedBall (0 : Fin d → ℝ) R) from Measure.prod_prod _ _]
    exact ENNReal.mul_ne_top
      (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) isCompact_Icc.measure_lt_top))
      (isCompact_closedBall (0 : Fin d → ℝ) R).measure_lt_top.ne
  have : IsFiniteMeasure (μ_prod.restrict B_TX_in) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBTXin_fin.lt_top⟩
  have hshift_all : Integrable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦
        |u q.1.1 (q.1.2 + q.2) - u q.1.1 q.1.2|)
      ((μ_prod.restrict B_TX_in).prod (volume.restrict B_z)) := by
    have hqmp := qmp_triple_shift (μ := μ_prod.restrict B_TX_in) (ν := volume.restrict B_z)
      Measure.restrict_le_self Measure.restrict_le_self
    have hsub := (hu_meas.comp_quasiMeasurePreserving hqmp).sub (hu_meas.restrict.comp_fst)
    refine (integrable_const (2 * M_u)).mono'
      (by simpa [Real.norm_eq_abs, Function.uncurry] using hsub.norm) ?_
    filter_upwards [hqmp.ae hu_bdd, QuasiMeasurePreserving.ae
      Measure.quasiMeasurePreserving_fst (ae_restrict_of_ae hu_bdd)] with q hq1 _
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  calc _ ≤ (C_vol * h ^ d)⁻¹ * ∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ,
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ,
            (∫ z in B_z, |u p.1 (p.2 + z) - u p.1 p.2|) ∂μ_prod := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun κ _ ↦ ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul (inv_anti₀ (by positivity) (hcell_vol_lb κ))
          (cell_osc_part3_inner_le hcell_meas hcell_disj hcell_fin hneigh_near hu_meas
            hu_bdd (hslab_sub n hn) κ)
          (Finset.sum_nonneg fun κ' _ ↦ setIntegral_nonneg
            (measurableSet_Ioo.prod (hcell_meas κ)) fun _ _ ↦
            setIntegral_nonneg (hcell_meas κ') fun _ _ ↦ abs_nonneg _)
          (by positivity)
    _ ≤ (C_vol * h ^ d)⁻¹ *
          ∫ p in B_TX_in, (∫ z in B_z, |u p.1 (p.2 + z) - u p.1 p.2|) ∂μ_prod := by
        refine mul_le_mul_of_nonneg_left
          (sum_disj_prod_le hcell_meas hcell_disj hdt_pos hN_le S_κ (Metric.closedBall 0 R) _
            hSκ_in (fun _ ↦ setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ abs_nonneg _)
            hshift_all.integral_prod_left)
          (by positivity)
    _ = (C_vol * h ^ d)⁻¹ *
          ∫ z in B_z, (∫ p in B_TX_in, |u p.1 (p.2 + z) - u p.1 p.2| ∂μ_prod) := by
        rw [integral_integral_swap hshift_all]
    _ ≤ (C_vol * h ^ d)⁻¹ * ∫ _ in B_z, η := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hshift_all.integral_prod_right
          (integrableOn_const hBz_fin) measurableSet_closedBall fun z hz ↦ ?_) (by positivity)
        exact hosc z (by simpa [B_z, Metric.mem_closedBall, dist_zero_right] using hz)
    _ = (C_vol * h ^ d)⁻¹ * (volume.real B_z * η) := by rw [setIntegral_const, smul_eq_mul]
    _ = ((2 * C_diam) ^ d / C_vol) * η := by
        rw [volume_real_closedBall_pi 0 (by positivity)]
        have hpow : (2 * (C_diam * h)) ^ d = (2 * C_diam) ^ d * h ^ d := by
          rw [← mul_pow]; ring_nf
        rw [hpow]
        have hhd_ne : h ^ d ≠ 0 := (pow_pos hh_pos d).ne'
        have hCv_ne : C_vol ≠ 0 := hC_vol.ne'
        field_simp

/-- Local $L^1$ cell-neighborhood oscillation bound: for a single mesh level with shape-regular
cells, neighborhood overlap `≤ M_ov`, diameter bound `≤ C_diam * h`, volume lower bound
`C_vol * h^d ≤ |K|`, and $L^1$ approximation + spatial-translation oscillation bounds `≤ η`,
the weighted sum of neighbor cell deviations `∫_{K_{κ'}} |u_h n x - uBar n κ|` over all active
time slabs and cells is bounded by `((M_ov : ℝ) + ((M_ov : ℝ) + 1) * (2 * C_diam)^d / C_vol) * η`.
-/
theorem cell_l1_oscillation_bound
    {K : Type*} [DecidableEq K]
    {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {h dt C_diam C_vol : ℝ} (hh_pos : 0 < h) (hdt_pos : 0 < dt)
    (hC_diam : 0 ≤ C_diam) (hC_vol : 0 < C_vol)
    (hcell_vol_lb : ∀ κ, C_vol * h ^ d ≤ volume.real (cell κ))
    {hneigh : K → Finset K} {M_ov : ℕ}
    (hneigh_card : ∀ κ, (hneigh κ).card ≤ M_ov)
    (hneigh_ov : ∀ κ' (S : Finset K), (S.filter (fun κ ↦ κ' ∈ hneigh κ)).card ≤ M_ov)
    (hneigh_near : ∀ κ, ∀ κ' ∈ hneigh κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ', ‖x - y‖ ≤ C_diam * h)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    {M_u : ℝ} (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {N_act : ℕ} {S_κ : Finset K} {T R η : ℝ}
    (hN_le : (N_act : ℝ) * dt ≤ T)
    (hSκ_in : ∀ κ ∈ S_κ, cell κ ⊆ Metric.closedBall 0 R)
    (hSκ_neigh : ∀ κ ∈ S_κ, ∀ κ' ∈ hneigh κ, cell κ' ⊆ Metric.closedBall 0 (R + 1))
    (hL1 : ∫ p in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R + 1),
      |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2|
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η)
    (hosc : ∀ z : Fin d → ℝ, ‖z‖ ≤ C_diam * h →
      ∫ p in Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Fin d → ℝ) R,
        |u p.1 (p.2 + z) - u p.1 p.2|
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η) :
    ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)| ≤
      ((M_ov : ℝ) + ((M_ov : ℝ) + 1) * (2 * C_diam) ^ d / C_vol) * η := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  let B_TX : Set (ℝ × (Fin d → ℝ)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (R + 1)
  have hvol_ratio := neigh_vol_ratio_le hcell_pos hh_pos hC_diam hC_vol hcell_vol_lb hneigh_near
  have hslab_sub : ∀ n ∈ Finset.range N_act,
      Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ⊆ Set.Ioi 0 := fun n _ _ ht ↦
    lt_of_le_of_lt (by positivity) ht.1
  have hpart123 : ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)| ≤
      (∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ',
          |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod) +
      (∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        (volume.real (cell κ')) / (volume.real (cell κ)) *
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ,
            |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod) +
      (∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        (volume.real (cell κ))⁻¹ *
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ,
            (∫ x in cell κ', |u p.1 x - u p.1 p.2|) ∂μ_prod) := by
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun κ _ ↦
      Finset.sum_le_sum fun κ' _ ↦
        cell_tri_slab_bound hcell_meas hcell_fin hcell_pos hdt_pos hu_h_meas hu_h_bdd hu_meas
          hu_bdd (hslab_sub n hn)
  have hBTX_fin : μ_prod B_TX ≠ ⊤ := by
    rw [show μ_prod B_TX = volume.restrict (Set.Ioi (0 : ℝ)) (Set.Icc 0 T) *
      volume (Metric.closedBall (0 : Fin d → ℝ) (R + 1)) from Measure.prod_prod _ _]
    exact ENNReal.mul_ne_top
      (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) isCompact_Icc.measure_lt_top))
      (isCompact_closedBall (0 : Fin d → ℝ) (R + 1)).measure_lt_top.ne
  have hL1_int : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦
      |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2|) B_TX μ_prod := by
    have hsub := (aestronglyMeasurable_piecewiseTimeApprox (dt := dt) hu_h_meas).sub hu_meas
    exact (integrableOn_const (C := 2 * M_u) hBTX_fin).mono'
      (by simpa [Real.norm_eq_abs, Function.uncurry] using hsub.norm.restrict)
      ((ae_restrict_of_ae hu_bdd).mono fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have hu1 : |piecewiseTimeApprox dt u_h p.1 p.2| ≤ M_u := hu_h_bdd _ p.2
        exact (abs_sub _ _).trans (by linarith))
  have hP1 := cell_osc_part1_bound hcell_meas hcell_disj hdt_pos hneigh_ov hN_le hSκ_neigh
    hL1_int hL1
  have hP2 : ∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        (volume.real (cell κ')) / (volume.real (cell κ)) *
          ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ,
            |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod ≤
      (M_ov : ℝ) * ((2 * C_diam) ^ d / C_vol) * η := by
    calc _ ≤ ∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ, ∑ _κ' ∈ hneigh κ,
            ((2 * C_diam) ^ d / C_vol) *
              ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ,
                |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod :=
          Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun κ' hκ' ↦
            mul_le_mul_of_nonneg_right (hvol_ratio κ κ' hκ')
              (setIntegral_nonneg (measurableSet_Ioo.prod (hcell_meas κ)) fun _ _ ↦ abs_nonneg _)
      _ ≤ (M_ov : ℝ) * ((2 * C_diam) ^ d / C_vol) *
            ∑ n ∈ Finset.range N_act, ∑ κ ∈ S_κ,
              ∫ p in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ cell κ,
                |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun κ _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hneigh_card κ) (by positivity))
            (setIntegral_nonneg (measurableSet_Ioo.prod (hcell_meas κ)) fun _ _ ↦ abs_nonneg _)
      _ ≤ (M_ov : ℝ) * ((2 * C_diam) ^ d / C_vol) *
            ∫ p in B_TX, |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2| ∂μ_prod :=
          mul_le_mul_of_nonneg_left (sum_disj_prod_le hcell_meas hcell_disj hdt_pos hN_le S_κ
            (Metric.closedBall 0 (R + 1)) _
            (fun κ hκ ↦ (hSκ_in κ hκ).trans (Metric.closedBall_subset_closedBall (by linarith)))
            (fun _ ↦ abs_nonneg _) hL1_int) (by positivity)
      _ ≤ (M_ov : ℝ) * ((2 * C_diam) ^ d / C_vol) * η :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
  have hP3 := cell_osc_part3_bound hcell_meas hcell_disj hcell_fin hh_pos hdt_pos hC_diam
    hC_vol hcell_vol_lb hneigh_near hu_meas hu_bdd hN_le hslab_sub hSκ_in hosc
  calc _ ≤ (M_ov : ℝ) * η + (M_ov : ℝ) * ((2 * C_diam) ^ d / C_vol) * η +
          ((2 * C_diam) ^ d / C_vol) * η :=
        hpart123.trans (add_le_add (add_le_add hP1 hP2) hP3)
    _ = ((M_ov : ℝ) + ((M_ov : ℝ) + 1) * (2 * C_diam) ^ d / C_vol) * η := by ring

end PolytopalOscillation

end NumericalAnalysis.FiniteVolume
