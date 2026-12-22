module

public import PaperLib.Analysis.CrouzeixPalencia.BoundaryDoubleLayer

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.StarConvex

/-!
# Conjugate Cauchy Extension and Neumann Convex-Hull Contraction

Proves continuity up to the boundary, convex-hull boundary image inclusion, and supremum
contraction of the conjugate Cauchy extension.

## Main declarations

- `Complex.SmoothConvexBoundary.conjugateCauchyExtension`.
- `Complex.SmoothConvexBoundary.diffContOnCl_conjugateCauchyExtension`.
- `Complex.SmoothConvexBoundary.image_frontier_conjugateCauchyExtension_subset_convexHull`.
- `Complex.SmoothConvexBoundary.uniformNormOn_conjugateCauchyExtension_le`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace Complex

namespace SmoothConvexBoundary

variable {Ω : Set ℂ} (B : SmoothConvexBoundary Ω)

/-! ### Part 1: Holomorphy and Boundary Cauchy Integral Formula -/

/-- The Cauchy transform $C(\varphi, \cdot)$ of any continuous boundary function
$\varphi \in \mathcal{C}(\partial \Omega)$ is holomorphic on $\Omega$. -/
theorem differentiableOn_cauchyTransform {φ : ℂ → ℂ} (hφ : ContinuousOn φ (frontier Ω)) :
    DifferentiableOn ℂ (B.cauchyTransform φ) Ω := by
  let _ := hφ
  intro z hz
  have hdix : B.cauchyTransform φ =
      fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.dixonH2 φ B.param 0 B.arcLength w := by
    ext w
    rw [B.cauchyTransform_def, TauCeti.Contour.dixonH2_def]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [div_eq_mul_inv, mul_assoc]
  rw [hdix]
  have hd := TauCeti.Contour.hasDerivAt_dixonH2 (f := φ) (a := 0) (b := B.arcLength)
    B.continuous_param.continuousOn (fun s _ ↦ B.param_ne_of_mem hz s)
  exact (hd.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).differentiableAt.differentiableWithinAt

/-- Radial contraction Cauchy formula at $z \in \Omega$: for every $r \in (0, 1)$,
$f(z) = \frac{1}{2\pi i} \int_0^L f(z + r(\sigma(s) - z)) \frac{\sigma'(s)}{\sigma(s) - z}\,ds$. -/
private theorem radial_cauchy_integral_eq_self {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {z : ℂ} (hz : z ∈ Ω) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∫ s in (0 : ℝ)..B.arcLength,
        f (z + (r : ℂ) * (B.param s - z)) * ((B.param s - z)⁻¹ * deriv B.param s)) = f z := by
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  let γ : ℝ → ℂ := fun s ↦ z + (r : ℂ) * (B.param s - z)
  have hγ_c1 : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_const.mul
      ((B.contDiff_param.of_le (m := 1) (by decide)).sub contDiff_const))
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 B.arcLength :=
    hγ_c1.contDiffOn.absolutelyContinuousOnInterval
  have hγ_deriv : ∀ s : ℝ, deriv γ s = (r : ℂ) * deriv B.param s := by
    intro s
    have hd : HasDerivAt γ ((r : ℂ) * deriv B.param s) s := by
      change HasDerivAt (fun t ↦ z + (r : ℂ) * (B.param t - z)) _ s
      exact (((B.differentiable_param s).hasDerivAt.sub_const z).const_mul (r : ℂ)).const_add z
    exact hd.deriv
  have hγ_in : ∀ s : ℝ, γ s ∈ Ω := by
    intro s
    have hcombo : γ s = (1 - r) • z + r • B.param s := by
      dsimp only [γ]; simp only [Complex.real_smul]; push_cast; ring
    have hint_mem : (1 - r) • z + r • B.param s ∈ interior Ω :=
      B.convex_domain.combo_interior_closure_mem_interior
        (by rwa [B.isOpen_domain.interior_eq]) (B.param_mem_closure s)
        (sub_pos.mpr hr1) hr0.le (sub_add_cancel 1 r)
    rw [hcombo]
    exact interior_subset hint_mem
  have hγ_closed : γ 0 = γ B.arcLength := by
    dsimp only [γ]
    have hp := B.periodic_param 0
    rw [zero_add] at hp
    rw [hp]
  have hγ_off : ∀ s ∈ uIcc 0 B.arcLength, γ s ≠ z := by
    intro s _ h_eq
    have hmul : (r : ℂ) * (B.param s - z) = 0 := by
      dsimp only [γ] at h_eq; linear_combination h_eq
    exact B.param_ne_of_mem hz s (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hrc0))
  have hkernel : ∀ s : ℝ, (γ s - z)⁻¹ * deriv γ s = (B.param s - z)⁻¹ * deriv B.param s := by
    intro s
    rw [hγ_deriv s]
    dsimp only [γ]
    have hsub : z + (r : ℂ) * (B.param s - z) - z = (r : ℂ) * (B.param s - z) := by ring
    rw [hsub, mul_inv]
    calc ((r : ℂ)⁻¹ * (B.param s - z)⁻¹) * ((r : ℂ) * deriv B.param s)
        = ((r : ℂ)⁻¹ * (r : ℂ)) * ((B.param s - z)⁻¹ * deriv B.param s) := by ring
      _ = (B.param s - z)⁻¹ * deriv B.param s := by rw [inv_mul_cancel₀ hrc0, one_mul]
  have hbase_int : IntervalIntegrable (fun s ↦ (γ s - z)⁻¹ * deriv γ s) volume 0 B.arcLength := by
    simp_rw [hkernel]
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ B.continuous_deriv_param.continuousOn
    exact (B.continuous_param.continuousOn.sub continuousOn_const).inv₀
      fun s _ ↦ sub_ne_zero.mpr (B.param_ne_of_mem hz s)
  have hwind : TauCeti.Contour.windingNumber γ 0 B.arcLength z = 1 := by
    rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_c1.continuous.continuousOn
      hγ_off hbase_int]
    simp_rw [hkernel]
    rw [B.winding_integral_eq z hz, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  have hcif := TauCeti.Contour.cauchyIntegralFormula_starConvex (B.convex_domain.starConvex hz)
    B.isOpen_domain hf hγ_ac (fun s _ ↦ hγ_in s) hγ_closed hγ_off
  rw [hwind, mul_one] at hcif
  have hlhs : (∫ s in (0 : ℝ)..B.arcLength,
      f (γ s) * ((B.param s - z)⁻¹ * deriv B.param s)) =
      ∫ s in (0 : ℝ)..B.arcLength, deriv γ s • (f (γ s) / (γ s - z)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← hkernel s, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hlhs, hcif, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- **Boundary Cauchy Integral Formula**: for every
$f \in \mathcal{A}(\Omega)$ (`DiffContOnCl ℂ f Ω`) and $z \in \Omega$, $C(f, z) = f(z)$. -/
theorem cauchyTransform_eq_self {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) {z : ℂ} (hz : z ∈ Ω) :
    B.cauchyTransform f z = f z := by
  have huc : UniformContinuousOn f (closure Ω) :=
    B.isBounded_domain.isCompact_closure.uniformContinuousOn_of_continuous hf.continuousOn
  let K : ℝ → ℂ := fun s ↦ (B.param s - z)⁻¹ * deriv B.param s
  have hK_cont : Continuous K :=
    ((B.continuous_param.sub continuous_const).inv₀
      fun s ↦ sub_ne_zero.mpr (B.param_ne_of_mem hz s)).mul B.continuous_deriv_param
  obtain ⟨M_K, hMK_le⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := B.arcLength)).exists_bound_of_continuousOn
      hK_cont.continuousOn
  have hMK_pos : 0 < max M_K 1 := lt_max_of_lt_right zero_lt_one
  obtain ⟨R_z, hRz_le⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := B.arcLength)).exists_bound_of_continuousOn
      (B.continuous_param.sub continuous_const).continuousOn
  have hRz_pos : 0 < max R_z 1 := lt_max_of_lt_right zero_lt_one
  apply eq_of_forall_dist_le
  intro ε hε
  have hε_scaled : 0 < ε / ((max M_K 1) * B.arcLength) :=
    div_pos hε (mul_pos hMK_pos B.arcLength_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc _ hε_scaled
  let r : ℝ := max (1 / 2) (1 - δ / (2 * max R_z 1))
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (sub_lt_self 1 (div_pos hδ_pos (by positivity)))
  have hpt_in : ∀ s : ℝ, z + (r : ℂ) * (B.param s - z) ∈ closure Ω := by
    intro s
    have hc : z + (r : ℂ) * (B.param s - z) = (1 - r) • z + r • B.param s := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hc]
    exact B.convex_domain.closure (subset_closure hz) (B.param_mem_closure s)
      (sub_nonneg.mpr hr1.le) hr0.le (sub_add_cancel 1 r)
  rw [dist_eq_norm, ← B.radial_cauchy_integral_eq_self hf.differentiableOn hz hr0 hr1,
    B.cauchyTransform_def, ← mul_sub]
  have hint1 : IntervalIntegrable (fun s ↦ f (B.param s) * K s) volume 0 B.arcLength :=
    ((hf.continuousOn.comp_continuous B.continuous_param B.param_mem_closure).mul
      hK_cont).intervalIntegrable 0 B.arcLength
  have hint2 : IntervalIntegrable
      (fun s ↦ f (z + (r : ℂ) * (B.param s - z)) * K s) volume 0 B.arcLength :=
    ((hf.continuousOn.comp_continuous
      (continuous_const.add (continuous_const.mul (B.continuous_param.sub continuous_const)))
      hpt_in).mul hK_cont).intervalIntegrable 0 B.arcLength
  rw [← intervalIntegral.integral_sub hint1 hint2, norm_mul]
  have hinv_le : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hint_le : ‖∫ s in (0 : ℝ)..B.arcLength,
      (f (B.param s) * K s - f (z + (r : ℂ) * (B.param s - z)) * K s)‖ ≤
      (ε / ((max M_K 1) * B.arcLength) * max M_K 1) * |B.arcLength - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le B.arcLength_pos.le] at hs
    have hs_Icc : s ∈ Icc (0 : ℝ) B.arcLength := Ioc_subset_Icc_self hs
    rw [← sub_mul, norm_mul]
    have hdist_lt : dist (B.param s) (z + (r : ℂ) * (B.param s - z)) < δ := by
      rw [dist_eq_norm, show B.param s - (z + (r : ℂ) * (B.param s - z)) =
          ((1 - r : ℝ) : ℂ) * (B.param s - z) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1)]
      have hle_r : 1 - δ / (2 * max R_z 1) ≤ r := le_max_right _ _
      have h1mr : 1 - r ≤ δ / (2 * max R_z 1) := by linarith
      calc (1 - r) * ‖B.param s - z‖
          ≤ (δ / (2 * max R_z 1)) * max R_z 1 :=
            mul_le_mul h1mr ((hRz_le s hs_Icc).trans (le_max_left _ _)) (norm_nonneg _)
              (div_nonneg hδ_pos.le (by positivity))
        _ = δ / 2 := by field_simp [hRz_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have hf_lt : ‖f (B.param s) - f (z + (r : ℂ) * (B.param s - z))‖ ≤
        ε / ((max M_K 1) * B.arcLength) := by
      rw [← dist_eq_norm]
      exact (hδ (B.param s) (B.param_mem_closure s) _ (hpt_in s) hdist_lt).le
    exact mul_le_mul hf_lt ((hMK_le s hs_Icc).trans (le_max_left _ _)) (norm_nonneg _)
      hε_scaled.le
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
        ‖∫ s in (0 : ℝ)..B.arcLength,
          (f (B.param s) * K s - f (z + (r : ℂ) * (B.param s - z)) * K s)‖
      ≤ 1 * ((ε / ((max M_K 1) * B.arcLength) * max M_K 1) * |B.arcLength - 0|) :=
        mul_le_mul hinv_le hint_le (norm_nonneg _) zero_le_one
    _ = ε := by
        rw [one_mul, sub_zero, abs_of_pos B.arcLength_pos]
        field_simp [hMK_pos.ne', B.arcLength_pos.ne']

/-- **Conjugated Cauchy Representation**: for $f \in \mathcal{A}(\Omega)$
and $z \in \Omega$,
$C(\overline{f}, z) = \int_0^L \overline{f(\sigma(s))}\,\mu(\sigma(s), z)\,ds - \overline{f(z)}$. -/
theorem cauchyTransform_conj_eq_doubleLayer_sub {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω)
    {z : ℂ} (hz : z ∈ Ω) :
    B.cauchyTransform (star ∘ f) z =
      (∫ s in (0 : ℝ)..B.arcLength,
        star (f (B.param s)) * (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ)) -
        star (f z) := by
  have hstar_self : star (f z) = star (B.cauchyTransform f z) :=
    congrArg star (B.cauchyTransform_eq_self hf hz).symm
  have hcont_f : Continuous fun s ↦ f (B.param s) :=
    hf.continuousOn.comp_continuous B.continuous_param B.param_mem_closure
  have hcont_K : Continuous fun s ↦ (B.param s - z)⁻¹ * deriv B.param s :=
    ((B.continuous_param.sub continuous_const).inv₀
      fun s ↦ sub_ne_zero.mpr (B.param_ne_of_mem hz s)).mul B.continuous_deriv_param
  have hint_f : IntervalIntegrable
      (fun s ↦ f (B.param s) * ((B.param s - z)⁻¹ * deriv B.param s)) volume 0 B.arcLength :=
    (hcont_f.mul hcont_K).intervalIntegrable 0 B.arcLength
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hconj_int : star (B.cauchyTransform f z) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ s in (0 : ℝ)..B.arcLength,
          star (f (B.param s)) * (star (B.outwardNormal s) / (star (B.param s) - star z)) := by
    rw [B.cauchyTransform_def, Complex.star_def, map_mul]
    have hcomm := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm hint_f
    change (∫ s in (0 : ℝ)..B.arcLength, (starRingEnd ℂ) (f (B.param s) *
      ((B.param s - z)⁻¹ * deriv B.param s))) =
      (starRingEnd ℂ) (∫ s in (0 : ℝ)..B.arcLength, _) at hcomm
    rw [← hcomm]
    have hc1 : (starRingEnd ℂ) ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) =
        -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
      rw [map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, neg_inv]
    rw [hc1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [B.deriv_param_eq_I_mul_outwardNormal s, map_mul, map_mul, map_mul, map_inv₀,
      map_sub, Complex.conj_I, ← Complex.star_def]
    field_simp [hpi0, Complex.I_ne_zero]
  have hcauchy_cf : B.cauchyTransform (star ∘ f) z =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ s in (0 : ℝ)..B.arcLength,
          star (f (B.param s)) * (B.outwardNormal s / (B.param s - z)) := by
    rw [B.cauchyTransform_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Function.comp_apply, B.deriv_param_eq_I_mul_outwardNormal s]
    field_simp [hpi0, Complex.I_ne_zero]
  rw [eq_sub_iff_add_eq, hstar_self, hcauchy_cf, hconj_int, ← mul_add]
  have hint1 : IntervalIntegrable
      (fun s ↦ star (f (B.param s)) * (B.outwardNormal s / (B.param s - z)))
      volume 0 B.arcLength := by
    refine ((continuous_star.comp hcont_f).mul ?_).intervalIntegrable 0 B.arcLength
    exact B.continuous_outwardNormal.div (B.continuous_param.sub continuous_const)
      fun s ↦ sub_ne_zero.mpr (B.param_ne_of_mem hz s)
  have hint2 : IntervalIntegrable
      (fun s ↦ star (f (B.param s)) * (star (B.outwardNormal s) / (star (B.param s) - star z)))
      volume 0 B.arcLength := by
    refine ((continuous_star.comp hcont_f).mul ?_).intervalIntegrable 0 B.arcLength
    refine (continuous_star.comp B.continuous_outwardNormal).div
      ((continuous_star.comp B.continuous_param).sub continuous_const) fun s h0 ↦ ?_
    rw [← star_sub] at h0
    exact B.param_ne_of_mem hz s (sub_eq_zero.mp (star_injective (by simpa using h0)))
  rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [coe_doubleLayerKernel]
  ring

/-! ### Part 2: Carl Neumann Extension and Lemma 1 -/

/-- Boundary double-layer transform
$\mathcal{D}(\varphi, z) = \int_0^L \varphi(\sigma(s))\,\mu(\sigma(s), z)\,ds$. -/
noncomputable def boundaryDoubleLayer (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..B.arcLength,
    φ (B.param s) * (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ)

/-- Definitional expansion of `SmoothConvexBoundary.boundaryDoubleLayer`. -/
theorem boundaryDoubleLayer_def (φ : ℂ → ℂ) (z : ℂ) :
    B.boundaryDoubleLayer φ z =
      ∫ s in (0 : ℝ)..B.arcLength,
        φ (B.param s) * (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ) :=
  rfl

/-- Carl Neumann boundary-extended Cauchy transform of $\overline{f}$:
equals $C(\overline{f}, z)$ on $\Omega$ and
$\int_0^L \overline{f(\sigma(s))}\,\mu(\sigma(s), z)\,ds$ outside $\Omega$ (in particular on
$\partial \Omega$). -/
noncomputable def conjugateCauchyExtension (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  @ite _ (z ∈ Ω) (Classical.propDecidable (z ∈ Ω))
    (B.cauchyTransform (star ∘ f) z) (B.boundaryDoubleLayer (star ∘ f) z)

/-- Definitional expansion of `SmoothConvexBoundary.conjugateCauchyExtension`. -/
theorem conjugateCauchyExtension_def (f : ℂ → ℂ) (z : ℂ) :
    B.conjugateCauchyExtension f z =
      (@ite _ (z ∈ Ω) (Classical.propDecidable (z ∈ Ω))
        (B.cauchyTransform (star ∘ f) z) (B.boundaryDoubleLayer (star ∘ f) z)) :=
  rfl

@[simp, grind =]
theorem conjugateCauchyExtension_of_mem {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Ω) :
    B.conjugateCauchyExtension f z = B.cauchyTransform (star ∘ f) z := by
  simp only [conjugateCauchyExtension_def, hz, ↓reduceIte]

@[simp, grind =]
theorem conjugateCauchyExtension_of_notMem {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ Ω) :
    B.conjugateCauchyExtension f z = B.boundaryDoubleLayer (star ∘ f) z := by
  simp only [conjugateCauchyExtension_def, hz, ↓reduceIte]

/-- Boundary evaluation of `conjugateCauchyExtension` via `boundaryDoubleLayer`. -/
theorem conjugateCauchyExtension_of_mem_frontier {f : ℂ → ℂ} {σ₀ : ℂ} (hσ₀ : σ₀ ∈ frontier Ω) :
    B.conjugateCauchyExtension f σ₀ = B.boundaryDoubleLayer (star ∘ f) σ₀ := by
  have hfr := hσ₀
  rw [B.isOpen_domain.frontier_eq] at hfr
  exact B.conjugateCauchyExtension_of_notMem hfr.2

/-- Shifted-period centered decomposition of the double-layer integral for $z \in \overline{\Omega}$
with total kernel mass $m$. -/
private theorem shifted_doubleLayer_decomp {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω)
    (s₀ : ℝ) {z : ℂ} (hz : z ∈ closure Ω) {m : ℂ}
    (hmass : ∫ s in (0 : ℝ)..B.arcLength,
      doubleLayerKernel (B.param s) (B.outwardNormal s) z = m.re ∧ m.im = 0) :
    (∫ s in (0 : ℝ)..B.arcLength,
      star (f (B.param s)) * (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ)) =
      (∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2),
        (star (f (B.param s)) - star (f (B.param s₀))) *
          (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ)) +
        m * star (f (B.param s₀)) := by
  have hcont_cf : Continuous fun s ↦ star (f (B.param s)) :=
    continuous_star.comp (hf.continuousOn.comp_continuous B.continuous_param B.param_mem_closure)
  have hint_z : ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦ (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ)) volume a b :=
    fun a b ↦ clm_comp_intervalIntegrable Complex.ofRealCLM
      (B.intervalIntegrable_doubleLayerKernel_of_mem_closure hz a b)
  have hper_shift : ∀ g : ℝ → ℂ, Function.Periodic g B.arcLength →
      ∫ s in (0 : ℝ)..B.arcLength, g s =
        ∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2), g s := by
    intro g hg
    have h := hg.intervalIntegral_add_eq (s₀ - B.arcLength / 2) 0
    rw [zero_add, show s₀ - B.arcLength / 2 + B.arcLength = s₀ + B.arcLength / 2 by ring] at h
    exact h.symm
  have hmass_c : ∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2),
      (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ) = m := by
    rw [← hper_shift _ fun s ↦ by simp [B.periodic_param s, B.periodic_outwardNormal s] ]
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (B.intervalIntegrable_doubleLayerKernel_of_mem_closure hz 0 B.arcLength)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, hmass.1]
    exact Complex.ext rfl hmass.2.symm
  rw [hper_shift _ fun s ↦ by simp [B.periodic_param s, B.periodic_outwardNormal s] ]
  have hi1 : IntervalIntegrable
      (fun s ↦ star (f (B.param s)) *
        (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ))
      volume (s₀ - B.arcLength / 2) (s₀ + B.arcLength / 2) :=
    (hint_z _ _).continuousOn_mul hcont_cf.continuousOn
  have hi2 : IntervalIntegrable
      (fun s ↦ star (f (B.param s₀)) *
        (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ))
      volume (s₀ - B.arcLength / 2) (s₀ + B.arcLength / 2) :=
    (hint_z _ _).const_mul _
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hmass_c]
  ring

/-- Centered-difference representation of `conjugateCauchyExtension f z - conjugateCauchyExtension
f (B.param s₀)` for $z \in \overline{\Omega}$. -/
private theorem conjugateCauchyExtension_sub_frontier_eq {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω)
    (s₀ : ℝ) {z : ℂ} (hz : z ∈ closure Ω) :
    B.conjugateCauchyExtension f z - B.conjugateCauchyExtension f (B.param s₀) =
      (∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2),
        (star (f (B.param s)) - star (f (B.param s₀))) *
          ((doubleLayerKernel (B.param s) (B.outwardNormal s) z -
            doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀) : ℝ) : ℂ)) +
      (@ite _ (z ∈ Ω) (Classical.propDecidable (z ∈ Ω))
        (star (f (B.param s₀)) - star (f z)) 0) := by
  have hcont_diff : Continuous fun s ↦ star (f (B.param s)) - star (f (B.param s₀)) :=
    (continuous_star.comp
      (hf.continuousOn.comp_continuous B.continuous_param B.param_mem_closure)).sub
      continuous_const
  have hd1 : IntervalIntegrable
      (fun s ↦ (star (f (B.param s)) - star (f (B.param s₀))) *
        (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ))
      volume (s₀ - B.arcLength / 2) (s₀ + B.arcLength / 2) :=
    (clm_comp_intervalIntegrable Complex.ofRealCLM
      (B.intervalIntegrable_doubleLayerKernel_of_mem_closure hz _ _)).continuousOn_mul
      hcont_diff.continuousOn
  have hd0 : IntervalIntegrable
      (fun s ↦ (star (f (B.param s)) - star (f (B.param s₀))) *
        (doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀) : ℂ))
      volume (s₀ - B.arcLength / 2) (s₀ + B.arcLength / 2) :=
    (clm_comp_intervalIntegrable Complex.ofRealCLM
      (B.intervalIntegrable_doubleLayerKernel_of_mem_closure (B.param_mem_closure s₀) _
        _)).continuousOn_mul hcont_diff.continuousOn
  have hdiff_int : (∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2),
      (star (f (B.param s)) - star (f (B.param s₀))) *
        ((doubleLayerKernel (B.param s) (B.outwardNormal s) z -
          doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀) : ℝ) : ℂ)) =
      (∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2),
        (star (f (B.param s)) - star (f (B.param s₀))) *
          (doubleLayerKernel (B.param s) (B.outwardNormal s) z : ℂ)) -
      (∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2),
        (star (f (B.param s)) - star (f (B.param s₀))) *
          (doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀) : ℂ)) := by
    rw [← intervalIntegral.integral_sub hd1 hd0]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    push_cast; ring
  have h0_val := B.shifted_doubleLayer_decomp hf s₀ (B.param_mem_closure s₀) (m := 1)
    ⟨by simpa using B.integral_doubleLayerKernel_eq_one_of_mem_frontier (B.param_mem_frontier s₀),
     Complex.one_im⟩
  rw [B.conjugateCauchyExtension_of_mem_frontier (B.param_mem_frontier s₀),
    B.boundaryDoubleLayer_def]
  dsimp only [Function.comp_apply]
  rw [h0_val, hdiff_int]
  by_cases hz_in : z ∈ Ω
  · simp only [hz_in, ↓reduceIte]
    have hz_val := B.shifted_doubleLayer_decomp hf s₀ hz (m := 2)
      ⟨by simpa using B.integral_doubleLayerKernel_eq_two hz_in, by simp⟩
    rw [B.conjugateCauchyExtension_of_mem hz_in,
      B.cauchyTransform_conj_eq_doubleLayer_sub hf hz_in, hz_val]
    ring
  · simp only [hz_in, ↓reduceIte, add_zero]
    have hz_fr : z ∈ frontier Ω := by rw [B.isOpen_domain.frontier_eq]; exact ⟨hz, hz_in⟩
    have hz_val := B.shifted_doubleLayer_decomp hf s₀ hz (m := 1)
      ⟨by simpa using B.integral_doubleLayerKernel_eq_one_of_mem_frontier hz_fr, Complex.one_im⟩
    rw [B.conjugateCauchyExtension_of_notMem hz_in, B.boundaryDoubleLayer_def]
    dsimp only [Function.comp_apply]
    rw [hz_val]
    ring

/-- Near-arc estimate for `continuousOn_conjugateCauchyExtension`: if $\|\varphi_0(s)\| \le
\frac{\varepsilon}{12}$ on $[s_0 - \delta, s_0 + \delta]$, then the near-arc difference integral is
bounded by $\frac{\varepsilon}{4}$ for every $z \in \overline{\Omega}$. -/
private theorem norm_near_arc_doubleLayer_diff_le {φ₀ : ℝ → ℂ} (hφ₀_cont : Continuous φ₀)
    {s₀ δ ε : ℝ} (hδ_pos : 0 < δ) (hδ_L : δ ≤ B.arcLength / 4) (hε : 0 < ε)
    (hφ₀_near : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ‖φ₀ s‖ ≤ ε / 12) {z : ℂ} (hz_cl : z ∈ closure Ω) :
    ‖∫ s in (s₀ - δ)..(s₀ + δ),
      φ₀ s * ((doubleLayerKernel (B.param s) (B.outwardNormal s) z -
        doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀) : ℝ) : ℂ)‖ ≤ ε / 4 := by
  let dμ : ℝ → ℝ := fun s ↦
    doubleLayerKernel (B.param s) (B.outwardNormal s) z -
      doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀)
  let sum_μ : ℝ → ℝ := fun s ↦
    doubleLayerKernel (B.param s) (B.outwardNormal s) z +
      doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀)
  have hint_prod : IntervalIntegrable (fun s ↦ φ₀ s * (dμ s : ℂ)) volume (s₀ - δ) (s₀ + δ) :=
    (clm_comp_intervalIntegrable Complex.ofRealCLM
      ((B.intervalIntegrable_doubleLayerKernel_of_mem_closure hz_cl _ _).sub
        (B.intervalIntegrable_doubleLayerKernel_of_mem_closure (B.param_mem_closure s₀) _
          _))).continuousOn_mul hφ₀_cont.continuousOn
  have hsum_int : ∀ a b : ℝ, IntervalIntegrable sum_μ volume a b := fun a b ↦
    (B.intervalIntegrable_doubleLayerKernel_of_mem_closure hz_cl a b).add
      (B.intervalIntegrable_doubleLayerKernel_of_mem_closure (B.param_mem_closure s₀) a b)
  have hsum_nonneg : ∀ s : ℝ, 0 ≤ sum_μ s := fun s ↦
    add_nonneg (B.doubleLayerKernel_nonneg_of_mem_closure hz_cl s)
      (B.doubleLayerKernel_nonneg_of_mem_closure (B.param_mem_closure s₀) s)
  have hnorm_le : ‖∫ s in (s₀ - δ)..(s₀ + δ), φ₀ s * (dμ s : ℂ)‖ ≤
      (ε / 12) * ∫ s in (s₀ - δ)..(s₀ + δ), sum_μ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    refine intervalIntegral.integral_mono_on (by linarith) hint_prod.norm
      ((hsum_int _ _).const_mul _) fun s hs ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hdμ_le : |dμ s| ≤ sum_μ s := by
      dsimp only [dμ, sum_μ]
      have h1 := B.doubleLayerKernel_nonneg_of_mem_closure hz_cl s
      have h2 := B.doubleLayerKernel_nonneg_of_mem_closure (B.param_mem_closure s₀) s
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
    exact mul_le_mul (hφ₀_near s hs) hdμ_le (abs_nonneg _) (by positivity)
  have hsub_full : ∫ s in (s₀ - δ)..(s₀ + δ), sum_μ s ≤
      ∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2), sum_μ s := by
    have hsp : ∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2), sum_μ s =
        (∫ s in (s₀ - B.arcLength / 2)..(s₀ - δ), sum_μ s) +
        (∫ s in (s₀ - δ)..(s₀ + δ), sum_μ s) +
        (∫ s in (s₀ + δ)..(s₀ + B.arcLength / 2), sum_μ s) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hsum_int (s₀ - B.arcLength / 2) (s₀ - δ))
        (hsum_int (s₀ - δ) (s₀ + B.arcLength / 2))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hsum_int (s₀ - δ) (s₀ + δ))
        (hsum_int (s₀ + δ) (s₀ + B.arcLength / 2))
      linarith
    have hp1 : 0 ≤ ∫ s in (s₀ - B.arcLength / 2)..(s₀ - δ), sum_μ s :=
      intervalIntegral.integral_nonneg (by linarith [B.arcLength_pos]) fun s _ ↦ hsum_nonneg s
    have hp2 : 0 ≤ ∫ s in (s₀ + δ)..(s₀ + B.arcLength / 2), sum_μ s :=
      intervalIntegral.integral_nonneg (by linarith [B.arcLength_pos]) fun s _ ↦ hsum_nonneg s
    linarith
  have hfull_le_three : ∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2), sum_μ s ≤ 3 := by
    have hper_sum : Function.Periodic sum_μ B.arcLength := fun s ↦ by
      simp only [sum_μ, B.periodic_param s, B.periodic_outwardNormal s]
    have hsh := hper_sum.intervalIntegral_add_eq (s₀ - B.arcLength / 2) 0
    rw [zero_add, show s₀ - B.arcLength / 2 + B.arcLength = s₀ + B.arcLength / 2 by ring] at hsh
    rw [hsh, intervalIntegral.integral_add
      (B.intervalIntegrable_doubleLayerKernel_of_mem_closure hz_cl 0 B.arcLength)
      (B.intervalIntegrable_doubleLayerKernel_of_mem_closure (B.param_mem_closure s₀) 0
        B.arcLength),
      B.integral_doubleLayerKernel_eq_one_of_mem_frontier (B.param_mem_frontier s₀)]
    by_cases hz_in : z ∈ Ω
    · rw [B.integral_doubleLayerKernel_eq_two hz_in]; norm_num
    · have hz_fr : z ∈ frontier Ω := by rw [B.isOpen_domain.frontier_eq]; exact ⟨hz_cl, hz_in⟩
      rw [B.integral_doubleLayerKernel_eq_one_of_mem_frontier hz_fr]; norm_num
  calc ‖∫ s in (s₀ - δ)..(s₀ + δ), φ₀ s * (dμ s : ℂ)‖
      ≤ (ε / 12) * 3 :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left (hsub_full.trans hfull_le_three) (by positivity))
    _ = ε / 4 := by ring

/-- Global Carl Neumann continuity of `B.conjugateCauchyExtension f` on `closure Ω`. -/
theorem continuousOn_conjugateCauchyExtension {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    ContinuousOn (B.conjugateCauchyExtension f) (closure Ω) := by
  have hL : 0 < B.arcLength := B.arcLength_pos
  intro z₀ hz₀
  have hz₀_cases := hz₀
  rw [closure_eq_self_union_frontier] at hz₀_cases
  rcases hz₀_cases with hz₀_in | hz₀_fr
  · have hdiff : DifferentiableOn ℂ (B.cauchyTransform (star ∘ f)) Ω :=
      B.differentiableOn_cauchyTransform
        (continuous_star.comp_continuousOn (hf.continuousOn.mono frontier_subset_closure))
    have hcont_at : ContinuousAt (B.cauchyTransform (star ∘ f)) z₀ :=
      hdiff.continuousOn.continuousAt (B.isOpen_domain.mem_nhds hz₀_in)
    have hev : B.conjugateCauchyExtension f =ᶠ[𝓝 z₀] B.cauchyTransform (star ∘ f) := by
      filter_upwards [B.isOpen_domain.mem_nhds hz₀_in] with z hz
      exact B.conjugateCauchyExtension_of_mem hz
    exact (hcont_at.congr hev.symm).continuousWithinAt
  · rw [B.frontier_eq_range] at hz₀_fr
    obtain ⟨s₀, rfl⟩ := hz₀_fr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let φ₀ : ℝ → ℂ := fun s ↦ star (f (B.param s)) - star (f (B.param s₀))
    have hφ₀_cont : Continuous φ₀ :=
      (continuous_star.comp
        (hf.continuousOn.comp_continuous B.continuous_param B.param_mem_closure)).sub
        continuous_const
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hφ₀_cont.continuousAt (ε / 12)
      (by positivity)
    let δ : ℝ := min (δ₁ / 2) (B.arcLength / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (by positivity)
    have hδ_L4 : δ ≤ B.arcLength / 4 := min_le_right _ _
    let K_far : Set ℝ :=
      Icc (s₀ - B.arcLength / 2) (s₀ - δ) ∪ Icc (s₀ + δ) (s₀ + B.arcLength / 2)
    have hK_far_compact : IsCompact K_far := isCompact_Icc.union isCompact_Icc
    have hK_far_sep : ∀ s ∈ K_far, B.param s ≠ B.param s₀ := by
      intro s hs
      rcases hs with hs_lo | hs_hi
      · rw [← B.periodic_param s]
        exact B.param_ne_of_mem_Ioo s₀ ⟨by linarith [hs_lo.1], by linarith [hs_lo.2]⟩
      · exact B.param_ne_of_mem_Ioo s₀ ⟨by linarith [hs_hi.1], by linarith [hs_hi.2]⟩
    obtain ⟨s_min, hs_min_mem, hs_min_le⟩ :=
      hK_far_compact.exists_isMinOn ⟨s₀ + δ, Or.inr ⟨le_rfl, by linarith [hδ_L4]⟩⟩
        (continuous_norm.comp (B.continuous_param.sub continuous_const)).continuousOn
    let r₀ : ℝ := ‖B.param s_min - B.param s₀‖ / 2
    have hr₀_pos : 0 < r₀ :=
      half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hK_far_sep s_min hs_min_mem)))
    let K_prod : Set (ℝ × ℂ) := K_far ×ˢ Metric.closedBall (B.param s₀) r₀
    have hμ_cont_prod : ContinuousOn
        (fun p : ℝ × ℂ ↦ doubleLayerKernel (B.param p.1) (B.outwardNormal p.1) p.2) K_prod := by
      simp_rw [doubleLayerKernel_def]
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.div ?_ ?_ ?_)
      · exact (Complex.continuous_re.comp ((B.continuous_outwardNormal.comp continuous_fst).mul
          (continuous_star.comp ((B.continuous_param.comp continuous_fst).sub
            continuous_snd)))).continuousOn
      · exact ((continuous_norm.comp ((B.continuous_param.comp continuous_fst).sub
          continuous_snd)).pow 2).continuousOn
      · rintro ⟨s, z⟩ ⟨hs, hz_ball⟩
        dsimp only at hs hz_ball ⊢
        rw [mem_closedBall, dist_eq_norm] at hz_ball
        have hmin : ‖B.param s_min - B.param s₀‖ ≤ ‖B.param s - B.param s₀‖ :=
          isMinOn_iff.mp hs_min_le s hs
        have h2r : 2 * r₀ ≤ ‖B.param s - B.param s₀‖ := by dsimp only [r₀]; linarith
        intro hpow0
        have heq : B.param s = z :=
          sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0))
        rw [← heq] at hz_ball
        linarith
    obtain ⟨M_φ, hMφ_le⟩ :=
      (isCompact_Icc (a := s₀ - B.arcLength / 2)
        (b := s₀ + B.arcLength / 2)).exists_bound_of_continuousOn hφ₀_cont.continuousOn
    let Mφ1 : ℝ := max M_φ 1
    have hMφ1_pos : 0 < Mφ1 := lt_max_of_lt_right zero_lt_one
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp
      ((hK_far_compact.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
        hμ_cont_prod) (ε / (4 * Mφ1 * B.arcLength)) (div_pos hε (by positivity))
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousWithinAt_iff.mp
      (hf.continuousOn (B.param s₀) (B.param_mem_closure s₀)) (ε / 4) (by positivity)
    refine ⟨min r₀ (min η₁ η₂), lt_min hr₀_pos (lt_min hη₁_pos hη₂_pos), fun z hz_cl hz_dist ↦ ?_⟩
    have hz_r₀ : dist z (B.param s₀) < r₀ := hz_dist.trans_le (min_le_left _ _)
    have hz_η₁ : dist z (B.param s₀) < η₁ :=
      hz_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hz_η₂ : dist z (B.param s₀) < η₂ :=
      hz_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [dist_eq_norm, B.conjugateCauchyExtension_sub_frontier_eq hf s₀ hz_cl]
    let dμ : ℝ → ℝ := fun s ↦
      doubleLayerKernel (B.param s) (B.outwardNormal s) z -
        doubleLayerKernel (B.param s) (B.outwardNormal s) (B.param s₀)
    have hint_prod : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ φ₀ s * (dμ s : ℂ)) volume a b :=
      fun a b ↦ (clm_comp_intervalIntegrable Complex.ofRealCLM
        ((B.intervalIntegrable_doubleLayerKernel_of_mem_closure hz_cl a b).sub
          (B.intervalIntegrable_doubleLayerKernel_of_mem_closure (B.param_mem_closure s₀) a
            b))).continuousOn_mul hφ₀_cont.continuousOn
    have hfar_bound : ∀ s ∈ K_far,
        ‖φ₀ s * (dμ s : ℂ)‖ ≤ Mφ1 * (ε / (4 * Mφ1 * B.arcLength)) := by
      intro s hs
      have hs_Icc : s ∈ Icc (s₀ - B.arcLength / 2) (s₀ + B.arcLength / 2) := by
        rcases hs with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
      exact mul_le_mul ((hMφ_le s hs_Icc).trans (le_max_left _ _))
        (hη₁ (s, z) ⟨hs, mem_closedBall.mpr hz_r₀.le⟩ (s, B.param s₀)
          ⟨hs, mem_closedBall_self hr₀_pos.le⟩ (by simpa [Prod.dist_eq] using hz_η₁)).le
        dist_nonneg hMφ1_pos.le
    have hfar_arc : ∀ a b : ℝ, a ≤ b → b - a ≤ B.arcLength / 2 → Icc a b ⊆ K_far →
        ‖∫ s in a..b, φ₀ s * (dμ s : ℂ)‖ ≤ ε / 8 := by
      intro a b hab hlen hsub
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun s ↦ φ₀ s * (dμ s : ℂ)) (C := Mφ1 * (ε / (4 * Mφ1 * B.arcLength)))
        fun s hs ↦ by
          rw [uIoc_of_le hab] at hs
          exact hfar_bound s (hsub (Ioc_subset_Icc_self hs))
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
      calc ‖∫ s in a..b, φ₀ s * (dμ s : ℂ)‖
          ≤ (Mφ1 * (ε / (4 * Mφ1 * B.arcLength))) * (B.arcLength / 2) :=
            h.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
        _ = ε / 8 := by field_simp [hMφ1_pos.ne', hL.ne']; ring
    have hfar1 := hfar_arc (s₀ - B.arcLength / 2) (s₀ - δ) (by linarith [hδ_L4])
      (by linarith [hδ_pos]) subset_union_left
    have hfar2 := hfar_arc (s₀ + δ) (s₀ + B.arcLength / 2) (by linarith [hδ_L4])
      (by linarith [hδ_pos]) subset_union_right
    have hnear := B.norm_near_arc_doubleLayer_diff_le hφ₀_cont hδ_pos (min_le_right _ _) hε
      (fun s hs ↦ by
        have hs_dist : dist s s₀ < δ₁ := by
          rw [Real.dist_eq]
          have hle : |s - s₀| ≤ δ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact lt_of_le_of_lt hle ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
        simpa [φ₀, sub_self] using (hδ₁ hs_dist).le) hz_cl
    have hjump_lt : ‖@ite _ (z ∈ Ω) (Classical.propDecidable (z ∈ Ω))
        (star (f (B.param s₀)) - star (f z)) 0‖ < ε / 2 := by
      split_ifs with hz_in
      · rw [← star_sub, norm_star, norm_sub_rev, ← dist_eq_norm]
        exact (hη₂ hz_cl hz_η₂).trans (by linarith)
      · rw [norm_zero]; positivity
    change ‖(∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2), φ₀ s * (dμ s : ℂ)) + _‖ < ε
    have hsp_p : (∫ s in (s₀ - B.arcLength / 2)..(s₀ + B.arcLength / 2), φ₀ s * (dμ s : ℂ)) =
        (∫ s in (s₀ - B.arcLength / 2)..(s₀ - δ), φ₀ s * (dμ s : ℂ)) +
          ((∫ s in (s₀ - δ)..(s₀ + δ), φ₀ s * (dμ s : ℂ)) +
            (∫ s in (s₀ + δ)..(s₀ + B.arcLength / 2), φ₀ s * (dμ s : ℂ))) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_prod (s₀ - B.arcLength / 2) (s₀ - δ))
        (hint_prod (s₀ - δ) (s₀ + B.arcLength / 2))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_prod (s₀ - δ) (s₀ + δ))
        (hint_prod (s₀ + δ) (s₀ + B.arcLength / 2))
      rw [← ha1, ← ha2]
    rw [hsp_p]
    have htri1 := norm_add_le
      ((∫ s in (s₀ - B.arcLength / 2)..(s₀ - δ), φ₀ s * (dμ s : ℂ)) +
        ((∫ s in (s₀ - δ)..(s₀ + δ), φ₀ s * (dμ s : ℂ)) +
          (∫ s in (s₀ + δ)..(s₀ + B.arcLength / 2), φ₀ s * (dμ s : ℂ))))
      (@ite _ (z ∈ Ω) (Classical.propDecidable (z ∈ Ω))
        (star (f (B.param s₀)) - star (f z)) 0)
    have htri2 := norm_add_le
      (∫ s in (s₀ - B.arcLength / 2)..(s₀ - δ), φ₀ s * (dμ s : ℂ))
      ((∫ s in (s₀ - δ)..(s₀ + δ), φ₀ s * (dμ s : ℂ)) +
        (∫ s in (s₀ + δ)..(s₀ + B.arcLength / 2), φ₀ s * (dμ s : ℂ)))
    have htri3 := norm_add_le
      (∫ s in (s₀ - δ)..(s₀ + δ), φ₀ s * (dμ s : ℂ))
      (∫ s in (s₀ + δ)..(s₀ + B.arcLength / 2), φ₀ s * (dμ s : ℂ))
    linarith

/-- For every
$f \in \mathcal{A}(\Omega)$, the boundary-extended conjugate Cauchy transform
$g = B.\text{conjugateCauchyExtension } f$ belongs to $\mathcal{A}(\Omega)$ (`DiffContOnCl ℂ g
Ω`). -/
theorem diffContOnCl_conjugateCauchyExtension {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    DiffContOnCl ℂ (B.conjugateCauchyExtension f) Ω := by
  refine ⟨?_, B.continuousOn_conjugateCauchyExtension hf⟩
  have hdiff : DifferentiableOn ℂ (B.cauchyTransform (star ∘ f)) Ω :=
    B.differentiableOn_cauchyTransform
      (continuous_star.comp_continuousOn (hf.continuousOn.mono frontier_subset_closure))
  exact hdiff.congr fun z hz ↦ B.conjugateCauchyExtension_of_mem hz

/-- The boundary image
$g(\partial \Omega)$ of $g = B.\text{conjugateCauchyExtension } f$ is contained in
$\mathrm{conv}(\overline{f(\partial \Omega)})$. -/
theorem image_frontier_conjugateCauchyExtension_subset_convexHull {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f Ω) :
    B.conjugateCauchyExtension f '' frontier Ω ⊆
      convexHull ℝ ((star ∘ f) '' frontier Ω) := by
  rintro _ ⟨σ₀, hσ₀, rfl⟩
  rw [B.conjugateCauchyExtension_of_mem_frontier hσ₀, B.boundaryDoubleLayer_def]
  have hK_fr : IsCompact (frontier Ω) :=
    B.isBounded_domain.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  have hK_img : IsCompact ((star ∘ f) '' frontier Ω) :=
    hK_fr.image_of_continuousOn
      (continuous_star.comp_continuousOn (hf.continuousOn.mono frontier_subset_closure))
  have hψ_cont : Continuous (fun s ↦ (star ∘ f) (B.param s)) :=
    continuous_star.comp
      (hf.continuousOn.comp_continuous B.continuous_param B.param_mem_closure)
  exact probability_integral_mem_convexHull B.arcLength_pos hK_img hψ_cont
    (B.intervalIntegrable_doubleLayerKernel_of_mem_closure (frontier_subset_closure hσ₀) 0
      B.arcLength)
    (B.doubleLayerKernel_nonneg_of_mem_closure (frontier_subset_closure hσ₀))
    (B.integral_doubleLayerKernel_eq_one_of_mem_frontier hσ₀)
    fun s ↦ Set.mem_image_of_mem (star ∘ f) (B.param_mem_frontier s)

/-- For every
$f \in \mathcal{A}(\Omega)$, $\|g\|_\infty \le \|f\|_\infty$ on $\overline{\Omega}$. -/
theorem uniformNormOn_conjugateCauchyExtension_le {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    uniformNormOn (B.conjugateCauchyExtension f) (closure Ω) ≤ uniformNormOn f (closure Ω) := by
  have hg : DiffContOnCl ℂ (B.conjugateCauchyExtension f) Ω :=
    B.diffContOnCl_conjugateCauchyExtension hf
  rw [uniformNormOn_closure_eq_frontier B.isBounded_domain hg,
    uniformNormOn_closure_eq_frontier B.isBounded_domain hf]
  have hK_fr : IsCompact (frontier Ω) :=
    B.isBounded_domain.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  refine uniformNormOn_le_of_forall_le (uniformNormOn_nonneg f (frontier Ω)) fun σ₀ hσ₀ ↦ ?_
  rw [B.conjugateCauchyExtension_of_mem_frontier hσ₀, B.boundaryDoubleLayer_def]
  have hint_μ := B.intervalIntegrable_doubleLayerKernel_of_mem_closure
    (frontier_subset_closure hσ₀) 0 B.arcLength
  have hcont_cf : Continuous fun s ↦ star (f (B.param s)) :=
    continuous_star.comp
      (hf.continuousOn.comp_continuous B.continuous_param B.param_mem_closure)
  have hint_prod : IntervalIntegrable
      (fun s ↦ star (f (B.param s)) *
        (doubleLayerKernel (B.param s) (B.outwardNormal s) σ₀ : ℂ)) volume 0 B.arcLength :=
    (clm_comp_intervalIntegrable Complex.ofRealCLM hint_μ).continuousOn_mul hcont_cf.continuousOn
  calc ‖∫ s in (0 : ℝ)..B.arcLength,
        star (f (B.param s)) * (doubleLayerKernel (B.param s) (B.outwardNormal s) σ₀ : ℂ)‖
      ≤ ∫ s in (0 : ℝ)..B.arcLength,
          ‖star (f (B.param s)) *
            (doubleLayerKernel (B.param s) (B.outwardNormal s) σ₀ : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm B.arcLength_pos.le
    _ ≤ ∫ s in (0 : ℝ)..B.arcLength,
          uniformNormOn f (frontier Ω) *
            doubleLayerKernel (B.param s) (B.outwardNormal s) σ₀ := by
        refine intervalIntegral.integral_mono_on B.arcLength_pos.le hint_prod.norm
          (hint_μ.const_mul _) fun s _ ↦ ?_
        rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (B.doubleLayerKernel_nonneg_of_mem_closure (frontier_subset_closure hσ₀) s)]
        exact mul_le_mul_of_nonneg_right
          (norm_le_uniformNormOn_of_isCompact hK_fr (hf.continuousOn.mono frontier_subset_closure)
            (B.param_mem_frontier s))
          (B.doubleLayerKernel_nonneg_of_mem_closure (frontier_subset_closure hσ₀) s)
    _ = uniformNormOn f (frontier Ω) := by
        rw [intervalIntegral.integral_const_mul,
          B.integral_doubleLayerKernel_eq_one_of_mem_frontier hσ₀, mul_one]

/-- Interior supremum corollary of the conjugate Cauchy bound: $\sup_{z \in \Omega}
|C(\overline{f}, z)| \le
\sup_{z \in \overline{\Omega}} |f(z)|$. -/
theorem uniformNormOn_cauchyTransform_conj_le {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    uniformNormOn (B.cauchyTransform (star ∘ f)) Ω ≤ uniformNormOn f (closure Ω) := by
  have hg := B.diffContOnCl_conjugateCauchyExtension hf
  have hK_cl : IsCompact (closure Ω) := B.isBounded_domain.isCompact_closure
  refine uniformNormOn_le_of_forall_le (uniformNormOn_nonneg f (closure Ω)) fun z hz ↦ ?_
  rw [← B.conjugateCauchyExtension_of_mem hz]
  exact (norm_le_uniformNormOn_of_isCompact hK_cl hg.continuousOn (subset_closure hz)).trans
    (B.uniformNormOn_conjugateCauchyExtension_le hf)

end SmoothConvexBoundary

end Complex
