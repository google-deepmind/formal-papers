module

public import PaperLib.Analysis.PDE.PeriodicGrating.GratingBoundaryExtension
public import PaperLib.Analysis.PDE.PeriodicGrating.GratingTopTrace

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary Continuity and Averaged Collar Gradient Vanishing for Grating Solutions

Derives boundary regularity up to the grating profile `{y = f(x)}` for `α`-quasi-periodic
Helmholtz solutions `U` on `gratingSlab f h` belonging to `QuasiPeriodicGratingH1` on
`gratingCell f Λ h`:

1. **Continuous extension by zero across `{y = f(x)}`**
   (`PeriodicGrating.continuousOn_zeroExtension_of_quasiPeriodicGratingH1` and
   `PeriodicGrating.exists_continuousOn_zero_boundary_of_quasiPeriodicGratingH1`): starting from
   shear-flattened `W^{2,2}` regularity on `Ω_flat ∩ gratingShearBox Λ s₀`, localization to
   the upper half-space, tangential zero trace, odd reflection to `W^{2,2}(ℝ²)`, Sobolev
   embedding `W^{2,2}(ℝ²) ↪ C₀(ℝ²)`, and `α`-quasi-periodicity yield continuity of the extension
   by zero up to `{y = f(x)}`.
2. **Averaged collar gradient vanishing**
   (`PeriodicGrating.tendsto_inv_mul_collar_integral_shear_eq_zero`): a thin-strip half-space
   Poincaré estimate for `W^{1,2}_0` functions applied to both the flattened solution and its
   tangential `x`-derivative yields `δ⁻¹ ∫₀^δ ∫₀^Λ (‖∂_x (U ∘ Φ_f)‖² + ‖U ∘ Φ_f‖²) dx dε → 0`
   as `δ → 0⁺`.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open PaperLib.PeriodicGrating
open Bornology Complex Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace ZeroAtInfty

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev P₂ := WithLp 2 (ℝ × ℝ)

private lemma continuous_coord_gbr (j : Fin 2) : Continuous (fun p : E₂ ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma periodic_intCast_gbr {f : ℝ → ℝ} {Λ : ℝ} (hf_per : f.Periodic Λ) (k : ℤ)
    (x : ℝ) : f (x + (k : ℝ) * Λ) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hf_per, ih]
  | pred k ih =>
      rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ = (x - Λ) + ((-(k : ℤ) : ℤ) : ℝ) * Λ by
        push_cast; ring, ih (x - Λ)]
      simpa [sub_add_cancel] using (hf_per (x - Λ)).symm

private lemma exists_periodic_shift_mem_Icc_gbr {Λ : ℝ} (hΛ : 0 < Λ) (x : ℝ) :
    ∃ k : ℤ, x - (k : ℝ) * Λ ∈ Icc 0 Λ :=
  ⟨Int.floor (x / Λ), sub_nonneg.mpr ((le_div_iff₀ hΛ).mp (Int.floor_le (x / Λ))),
    by have := (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (x / Λ)); linarith⟩

private lemma quasiPeriodic_int_on_gbr {Λ α : ℝ} {S : Set E₂} {φ : E₂ → ℂ}
    (hS : ∀ (m : ℤ) (p : E₂), p ∈ S → Elasticity.planarRealVecMk (p 0 + (m : ℝ) * Λ) (p 1) ∈ S)
    (hqp : ∀ p ∈ S, φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p)
    (k : ℤ) {p : E₂} (hp : p ∈ S) :
    φ (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0) =
      Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) * φ p := by
  rw [show p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0 =
      Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1) from by
    apply Elasticity.euclideanRealFinTwo_ext <;> simp [Elasticity.planarBasis_apply]]
  induction k using Int.induction_on with
  | zero => simp [Elasticity.planarRealVecMk_eta]
  | succ k ih =>
      let q := Elasticity.planarRealVecMk (p 0 + ((k : ℤ) : ℝ) * Λ) (p 1)
      rw [show Elasticity.planarRealVecMk (p 0 + (((k : ℤ) + 1 : ℤ) : ℝ) * Λ) (p 1) =
          Elasticity.planarRealVecMk (q 0 + Λ) (q 1) from by
            apply Elasticity.euclideanRealFinTwo_ext <;> simp [q]; ring,
        hqp q (hS k p hp), ih, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  | pred k ih =>
      let q := Elasticity.planarRealVecMk (p 0 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ) (p 1)
      have h1 := hqp q (hS (-(k : ℤ) - 1) p hp)
      rw [show Elasticity.planarRealVecMk (q 0 + Λ) (q 1) =
          Elasticity.planarRealVecMk (p 0 + ((-(k : ℤ) : ℤ) : ℝ) * Λ) (p 1) from by
            apply Elasticity.euclideanRealFinTwo_ext <;> simp [q]; ring, ih] at h1
      have h2 := congrArg (Complex.exp (-Complex.I * ((α * Λ : ℝ) : ℂ)) * ·) h1
      simp only [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
        one_mul] at h2
      change φ q = _; rw [← h2]; congr 2; push_cast; ring

private lemma isCompact_box_gbr (x₁ x₂ y₁ y₂ : ℝ) :
    IsCompact {p : E₂ | x₁ ≤ p 0 ∧ p 0 ≤ x₂ ∧ y₁ ≤ p 1 ∧ p 1 ≤ y₂} := by
  have hcl : IsClosed {p : E₂ | x₁ ≤ p 0 ∧ p 0 ≤ x₂ ∧ y₁ ≤ p 1 ∧ p 1 ≤ y₂} := by
    convert ((isClosed_Icc (a := x₁) (b := x₂)).preimage (continuous_coord_gbr 0)).inter
      ((isClosed_Icc (a := y₁) (b := y₂)).preimage (continuous_coord_gbr 1)) using 1
    ext p; simp [and_assoc]
  have hbd : IsBounded {p : E₂ | x₁ ≤ p 0 ∧ p 0 ≤ x₂ ∧ y₁ ≤ p 1 ∧ p 1 ≤ y₂} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max |x₁| |x₂| + max |y₁| |y₂| + 1, fun p hp ↦ ?_⟩
    have hp0 : |p 0| ≤ max |x₁| |x₂| := abs_le.mpr
      ⟨by linarith [neg_abs_le x₁, le_max_left |x₁| |x₂|, hp.1],
        by linarith [le_abs_self x₂, le_max_right |x₁| |x₂|, hp.2.1]⟩
    have hp1 : |p 1| ≤ max |y₁| |y₂| := abs_le.mpr
      ⟨by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|, hp.2.2.1],
        by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|, hp.2.2.2]⟩
    rw [← Elasticity.planarRealVecMk_eta p]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [Elasticity.norm_sq_planarRealVecMk, ← sq_abs (p 0), ← sq_abs (p 1)]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), le_max_left |x₁| |x₂|, le_max_left |y₁| |y₂|]
  rw [← hcl.closure_eq]
  exact hbd.isCompact_closure

private lemma contDiff_gratingShearFwd_gbr {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (gratingShearFwd f) := by
  rw [show gratingShearFwd f = fun q : E₂ ↦ (q 0) • Elasticity.planarBasis 0 +
      (q 1 + f (q 0)) • Elasticity.planarBasis 1 from funext fun q ↦ by
    ext i; fin_cases i <;> simp [gratingShearFwd_apply, Elasticity.planarBasis_apply]]
  have h0 : ContDiff ℝ n (fun q : E₂ ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ n (fun q : E₂ ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff
  exact (h0.smul contDiff_const).add ((h1.add (hf.comp h0)).smul contDiff_const)

private lemma contDiff_gratingShearInv_gbr {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (gratingShearInv f) := by
  rw [show gratingShearInv f = fun p : E₂ ↦ (p 0) • Elasticity.planarBasis 0 +
      (p 1 - f (p 0)) • Elasticity.planarBasis 1 from funext fun p ↦ by
    ext i; fin_cases i <;> simp [gratingShearInv_apply, Elasticity.planarBasis_apply]]
  have h0 : ContDiff ℝ n (fun p : E₂ ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ n (fun p : E₂ ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff
  exact (h0.smul contDiff_const).add ((h1.sub (hf.comp h0)).smul contDiff_const)

private def swapLinearEquiv : P₂ ≃ₗ[ℝ] E₂ where
  toFun z := Elasticity.planarRealVecMk z.snd z.fst
  invFun p := WithLp.toLp 2 (p 1, p 0)
  left_inv z := by cases z; rfl
  right_inv p := Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
  map_add' z₁ z₂ := Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
  map_smul' c z := Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)

private def swapEquiv : P₂ ≃ₗᵢ[ℝ] E₂ :=
  { swapLinearEquiv with
    norm_map' := fun z ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖Elasticity.planarRealVecMk z.snd z.fst‖ ^ 2 = ‖z‖ ^ 2
      rw [Elasticity.norm_sq_planarRealVecMk, WithLp.prod_norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]; ring }

@[simp]
private lemma swapEquiv_apply (z : P₂) :
    swapEquiv z = Elasticity.planarRealVecMk z.snd z.fst := rfl

@[simp]
private lemma swapEquiv_symm_apply (p : E₂) :
    swapEquiv.symm p = WithLp.toLp 2 (p 1, p 0) := rfl

private lemma swapEquiv_tau :
    swapEquiv (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) = Elasticity.planarBasis 0 := by
  apply Elasticity.euclideanRealFinTwo_ext <;> simp [Elasticity.planarBasis_apply]

private lemma finrank_p2_lt : Module.finrank ℝ P₂ < 2 * 2 := by
  have heq : Module.finrank ℝ P₂ = Module.finrank ℝ (ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.finrank_eq
  rw [heq, Module.finrank_prod, Module.finrank_self]; norm_num

private lemma eqOn_of_ae_eq_of_isOpen {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {S : Set E} (hS : IsOpen S) {f g : E → Y}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hae : f =ᵐ[μ.restrict S] g) :
    EqOn f g S := by
  intro x hx
  by_contra hne
  have hfa : ContinuousAt f x := hf.continuousAt (hS.mem_nhds hx)
  have hga : ContinuousAt g x := hg.continuousAt (hS.mem_nhds hx)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ S ∧ f y ≠ g y :=
    Filter.Eventually.and (hS.mem_nhds hx) ((hfa.ne_iff_eventually_ne hga).1 hne)
  obtain ⟨U, hUS_mem, hU_open, hxU⟩ := _root_.eventually_nhds_iff.mp hev
  have hpos : 0 < μ U := hU_open.measure_pos μ ⟨x, hxU⟩
  have hnull : μ U = 0 := by
    have h0 : μ.restrict S U = 0 := measure_mono_null (fun y hy ↦ (hUS_mem y hy).2) (ae_iff.mp hae)
    rwa [Measure.restrict_apply' hS.measurableSet,
      inter_eq_left.mpr fun y hy ↦ (hUS_mem y hy).1] at h0
  exact hpos.ne' hnull

private lemma isOpen_fst_Ioo_p2 (a b : ℝ) : IsOpen {z : P₂ | a < z.fst ∧ z.fst < b} :=
  (isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).inter
    (isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst continuous_const)

private lemma isOpen_box_p2 (a₁ b₁ a₂ b₂ : ℝ) :
    IsOpen {z : P₂ | a₁ < z.fst ∧ z.fst < b₁ ∧ a₂ < z.snd ∧ z.snd < b₂} := by
  rw [show {z : P₂ | a₁ < z.fst ∧ z.fst < b₁ ∧ a₂ < z.snd ∧ z.snd < b₂} =
      {z : P₂ | a₁ < z.fst ∧ z.fst < b₁} ∩
        ({z : P₂ | a₂ < z.snd} ∩ {z : P₂ | z.snd < b₂}) from by ext z; simp [and_assoc]]
  exact (isOpen_fst_Ioo_p2 a₁ b₁).inter
    ((isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd).inter
      (isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd continuous_const))

private lemma value_lineDeriv_ae_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} (W : TauCeti.Wkp volume Ω 2 2) {d : TauCeti.W1p volume Ω 2} (v : E)
    (hd : TauCeti.HasWeakLineDerivOn volume Ω (TauCeti.Wkp.value 2 W) (TauCeti.W1p.value d) v) :
    TauCeti.W1p.value d =ᵐ[volume.restrict (Ω : Set E)]
      fun q ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) q, v⟫_ℝ := by
  have hwf := (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder 1 W)).hasWeakLineDerivOn v
  rw [TauCeti.Wkp.value_firstOrder] at hwf
  exact hd.ae_eq (hwf.congr_ae_deriv (Eventually.of_forall fun q ↦ innerSL_apply_apply _ _ _))

/-! ### 1. Cutoff, Half-Space Localization, `W^{2,2}`, and Tangential Zero Trace -/

private lemma exists_shear_cutoff {Λ s₀ : ℝ} (hΛ : 0 < Λ) (hs₀ : 0 < s₀) :
    ∃ (χ : E₂ → ℝ) (M : ℝ), ContDiff ℝ ∞ χ ∧
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧
      (∀ q, -Λ / 2 ≤ q 0 → q 0 ≤ 3 * Λ / 2 → -s₀ / 2 ≤ q 1 → q 1 ≤ s₀ / 2 → χ q = 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ gratingThreeCellShearBox Λ s₀ ∧
      0 ≤ M ∧ (∀ q, |χ q| ≤ M) ∧ (∀ q, ‖∇ χ q‖ ≤ M) := by
  let K : Set E₂ := {q : E₂ | -Λ / 2 ≤ q 0 ∧ q 0 ≤ 3 * Λ / 2 ∧ -s₀ / 2 ≤ q 1 ∧ q 1 ≤ s₀ / 2}
  have hK_cpt : IsCompact K := isCompact_box_gbr (-Λ / 2) (3 * Λ / 2) (-s₀ / 2) (s₀ / 2)
  have hK_sub : K ⊆ gratingThreeCellShearBox Λ s₀ := fun q hq ↦
    (mem_gratingThreeCellShearBox_iff).mpr ⟨by linarith [hq.1], by linarith [hq.2.1],
      by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩
  obtain ⟨χ, M, hχ, hχ_ran, hχ_one, hχ_cpt, hχ_ts, hM, hχM, hgradχM⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds (isOpen_gratingShearBox (-Λ) (2 * Λ) s₀) hK_sub
  refine ⟨χ, M, hχ, fun q ↦ hχ_ran (mem_range_self q), fun q h1 h2 h3 h4 ↦ ?_,
    hχ_cpt, hχ_ts, hM, hχM, hgradχM⟩
  exact interior_subset (hχ_one ⟨h1, h2, h3, h4⟩)

private def upperHalfE2 : Opens E₂ :=
  ⟨{q : E₂ | 0 < q 1}, isOpen_lt continuous_const (continuous_coord_gbr 1)⟩

@[simp]
private lemma mem_upperHalfE2_iff {q : E₂} : q ∈ upperHalfE2 ↔ 0 < q 1 := Iff.rfl

private abbrev halfSpaceP2 : Opens P₂ := TauCeti.normalHalfSpace (E := ℝ) 0

private lemma halfSpaceP2_eq_preimage_swapEquiv :
    (halfSpaceP2 : Set P₂) = swapEquiv ⁻¹' (upperHalfE2 : Set E₂) := by
  ext z; simp [TauCeti.mem_normalHalfSpace]

private lemma shearBoxDom_le_upperHalfE2 {f : ℝ → ℝ} (hf : Continuous f) (Λ h s₀ : ℝ) :
    gratingFiveFlatDomainOpens hf Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀ ≤ upperHalfE2 := by
  intro q hq
  exact (mem_gratingFlatDomain_iff.mp
    ((mem_gratingFlatDomainOpens_iff hf Λ h (-2) 3).mp hq.1)).2.2.1

private lemma upperHalfE2_inter_tsupport_subset {f : ℝ → ℝ} {Λ h s₀ : ℝ} (hΛ : 0 < Λ)
    (hf : Continuous f) (hs₀ : 0 < s₀) (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x)
    {χ : E₂ → ℝ} (hχ_ts : tsupport χ ⊆ gratingThreeCellShearBox Λ s₀) :
    (upperHalfE2 : Set E₂) ∩ tsupport χ ⊆
      ((gratingFiveFlatDomainOpens hf Λ h ⊓
        gratingThreeCellShearBoxOpens Λ s₀ : Opens E₂) : Set E₂) := by
  intro q ⟨hqH, hqχ⟩
  have hqb : q ∈ gratingThreeCellShearBox Λ s₀ := hχ_ts hqχ
  rw [mem_gratingThreeCellShearBox_iff] at hqb
  rw [Opens.coe_inf, mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe,
    mem_gratingFlatDomainOpens_iff, mem_gratingShearBoxOpens_iff, mem_gratingFiveFlatDomain_iff,
    mem_gratingThreeCellShearBox_iff]
  refine ⟨⟨by linarith [hqb.1], by linarith [hqb.2.1], hqH,
    by linarith [hqb.2.2.2, hhs₀ (q 0)]⟩, hqb⟩

private lemma exists_halfSpace_wkp2_of_shearBox
    {f : ℝ → ℝ} {Λ h s₀ : ℝ} (hΛ : 0 < Λ) (hf : Continuous f) (hs₀ : 0 < s₀)
    (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x) {χ : E₂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_ts : tsupport χ ⊆ gratingThreeCellShearBox Λ s₀)
    {M : ℝ} (hM : 0 ≤ M) (hχM : ∀ x, |χ x| ≤ M) (hgradχM : ∀ x, ‖∇ χ x‖ ≤ M)
    (W : TauCeti.Wkp volume
      (gratingFiveFlatDomainOpens hf Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀) 2 2)
    (hW_zero : TauCeti.W1p.contDiffSMul χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)
      (TauCeti.Wkp.lowerOrder 1 W) ∈ TauCeti.w1p0Submodule volume
        (gratingFiveFlatDomainOpens hf Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀) 2) :
    ∃ W_half : TauCeti.Wkp volume halfSpaceP2 2 2,
      TauCeti.Wkp.firstOrder 1 W_half ∈ TauCeti.w1p0Submodule volume halfSpaceP2 2 ∧
      TauCeti.Wkp.value 2 W_half =ᵐ[volume.restrict halfSpaceP2] fun z ↦
        ((gratingFiveFlatDomainOpens hf Λ h ⊓
          gratingThreeCellShearBoxOpens Λ s₀ : Opens E₂) : Set E₂).indicator
          (fun q ↦ χ q * TauCeti.Wkp.value 2 W q) (swapEquiv z) := by
  let Ω_box := gratingFiveFlatDomainOpens hf Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀
  have hΩ_H₀ : Ω_box ≤ upperHalfE2 := shearBoxDom_le_upperHalfE2 hf Λ h s₀
  have hts_sub : (upperHalfE2 : Set E₂) ∩ tsupport χ ⊆ (Ω_box : Set E₂) :=
    upperHalfE2_inter_tsupport_subset hΛ hf hs₀ hhs₀ hχ_ts
  let w_box : TauCeti.W1p volume Ω_box 2 := TauCeti.Wkp.firstOrder 1 W
  have hw_box_eq : w_box = TauCeti.Wkp.lowerOrder 1 W := TauCeti.Wkp.firstOrder_one W
  have hχM' : ∀ x ∈ Ω_box, |χ x| ≤ M := fun x _ ↦ hχM x
  have hgradχM' : ∀ x ∈ Ω_box, ‖∇ χ x‖ ≤ M := fun x _ ↦ hgradχM x
  have hw_box_zero : TauCeti.W1p.contDiffSMul χ hχ hM hχM' hgradχM' w_box ∈
      TauCeti.w1p0Submodule volume Ω_box 2 := by
    simpa only [hw_box_eq] using hW_zero
  let w_H : TauCeti.W1p volume upperHalfE2 2 :=
    TauCeti.W1p.localizeL hΩ_H₀ χ hχ hM hχM' hgradχM' hts_sub w_box
  have hw_H_0 : w_H ∈ TauCeti.w1p0Submodule volume upperHalfE2 2 := by
    let z₀ : TauCeti.W1p0 volume upperHalfE2 2 := TauCeti.W1p0.extendByZeroL hΩ_H₀ ⟨_, hw_box_zero⟩
    have heq : (z₀ : TauCeti.W1p volume upperHalfE2 2) = w_H := Subtype.ext <| by
      rw [TauCeti.W1p0.coe_extendByZeroL, TauCeti.W1p.coe_localizeL]
    exact heq ▸ z₀.property
  obtain ⟨W_H, hW_H⟩ : ∃ W_H : TauCeti.Wkp volume upperHalfE2 2 2,
      TauCeti.Wkp.lowerOrder 1 W_H = w_H := by
    refine TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn w_H
      (stdOrthonormalBasis ℝ E₂) fun i j ↦ ?_
    let v := stdOrthonormalBasis ℝ E₂ j
    obtain ⟨d_v, hd_v_deriv, -⟩ :=
      TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq W v
    have hd_v_val := value_lineDeriv_ae_eq_inner_gradient W v hd_v_deriv
    let ψ_v : E₂ → ℝ := fun q ↦ fderiv ℝ χ q v
    have hψv : ContDiff ℝ ∞ ψ_v := (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hψv_cpt : HasCompactSupport ψ_v := hχ_cpt.fderiv_apply (𝕜 := ℝ) v
    have hψv_ts : (upperHalfE2 : Set E₂) ∩ tsupport ψ_v ⊆ (Ω_box : Set E₂) :=
      fun q ⟨hqH, hqt⟩ ↦ hts_sub ⟨hqH, tsupport_fderiv_apply_subset ℝ v hqt⟩
    obtain ⟨Mv, hMv, hψvM, hgradvM⟩ :=
      (hψv.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψv_cpt
    let g_v : TauCeti.W1p volume upperHalfE2 2 :=
      TauCeti.W1p.localizeL hΩ_H₀ χ hχ hM hχM' hgradχM' hts_sub d_v +
        TauCeti.W1p.localizeL hΩ_H₀ ψ_v hψv hMv (fun x _ ↦ hψvM x) (fun x _ ↦ hgradvM x)
          hψv_ts w_box
    have hg_v_val : TauCeti.W1p.value g_v =ᵐ[volume.restrict (upperHalfE2 : Set E₂)]
        fun q ↦ ⟪TauCeti.W1p.gradient w_H q, v⟫_ℝ := by
      have hind_dv : (Ω_box : Set E₂).indicator (TauCeti.W1p.value d_v)
          =ᵐ[volume.restrict (upperHalfE2 : Set E₂)] (Ω_box : Set E₂).indicator
            (fun q ↦ ⟪TauCeti.W1p.gradient w_box q, v⟫_ℝ) :=
        ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq Ω_box.isOpen.measurableSet).mp
          hd_v_val)
      filter_upwards [TauCeti.W1p.value_add_ae
          (TauCeti.W1p.localizeL hΩ_H₀ χ hχ hM hχM' hgradχM' hts_sub d_v)
          (TauCeti.W1p.localizeL hΩ_H₀ ψ_v hψv hMv (fun x _ ↦ hψvM x) (fun x _ ↦ hgradvM x)
            hψv_ts w_box),
        TauCeti.W1p.value_localizeL_ae hΩ_H₀ hχ hM hχM' hgradχM' hts_sub d_v,
        TauCeti.W1p.value_localizeL_ae hΩ_H₀ hψv hMv (fun x _ ↦ hψvM x) (fun x _ ↦ hgradvM x)
          hψv_ts w_box,
        TauCeti.W1p.gradient_localizeL_ae hΩ_H₀ hχ hM hχM' hgradχM' hts_sub w_box,
        hind_dv] with q hadd hl1 hl2 hgrad hdv
      rw [hadd, Pi.add_apply, hl1, hl2, hgrad]
      by_cases hq : q ∈ (Ω_box : Set E₂)
      · rw [indicator_of_mem hq, indicator_of_mem hq] at hdv
        rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq]
        simp only [smul_eq_mul, inner_add_left, real_inner_smul_left, hdv]
        rw [inner_gradient_left]
        change χ q * ⟪TauCeti.W1p.gradient w_box q, v⟫_ℝ +
          fderiv ℝ χ q v * TauCeti.W1p.value w_box q = _
        ring
      · simp [indicator_of_notMem hq]
    let bi := stdOrthonormalBasis ℝ E₂ i
    refine ⟨(innerSL ℝ bi).compLp (TauCeti.W1p.gradient g_v), ?_⟩
    refine (((TauCeti.W1p.hasWeakFDerivOn g_v).hasWeakLineDerivOn bi).congr_ae
      hg_v_val).congr_ae_deriv ?_
    filter_upwards [(innerSL ℝ bi).coeFn_compLp (TauCeti.W1p.gradient g_v)] with q hq
    rw [hq]
    simp only [innerSL_apply_apply]
    exact real_inner_comm _ _
  have hW_H_first : TauCeti.Wkp.firstOrder 1 W_H = w_H :=
    (TauCeti.Wkp.firstOrder_one W_H).trans hW_H
  let e := swapEquiv.toAffineIsometryEquiv
  let w_half : TauCeti.W1p volume halfSpaceP2 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e halfSpaceP2_eq_preimage_swapEquiv
      (TauCeti.Wkp.firstOrder 1 W_H)
  have hw_half_0 : w_half ∈ TauCeti.w1p0Submodule volume halfSpaceP2 2 :=
    TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule e halfSpaceP2_eq_preimage_swapEquiv
      (hW_H_first ▸ hw_H_0)
  have hmp_res : MeasurePreserving e (volume.restrict (halfSpaceP2 : Set P₂))
      (volume.restrict (upperHalfE2 : Set E₂)) := by
    have h1 := e.measurePreserving.restrict_preimage upperHalfE2.isOpen.measurableSet
    have hpre : (e ⁻¹' (upperHalfE2 : Set E₂)) = (halfSpaceP2 : Set P₂) :=
      halfSpaceP2_eq_preimage_swapEquiv.symm
    rwa [hpre] at h1
  obtain ⟨W_half, hW_half⟩ : ∃ W_half : TauCeti.Wkp volume halfSpaceP2 2 2,
      TauCeti.Wkp.lowerOrder 1 W_half = w_half := by
    refine TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn w_half
      (stdOrthonormalBasis ℝ P₂) fun i j ↦ ?_
    let v₂ := stdOrthonormalBasis ℝ P₂ j
    let v₁ := stdOrthonormalBasis ℝ P₂ i
    obtain ⟨d_H, hd_H_deriv, -⟩ :=
      TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq W_H (swapEquiv v₂)
    have hd_H_val := value_lineDeriv_ae_eq_inner_gradient W_H (swapEquiv v₂) hd_H_deriv
    let d_half : TauCeti.W1p volume halfSpaceP2 2 :=
      TauCeti.W1p.compAffineIsometryEquivL e halfSpaceP2_eq_preimage_swapEquiv d_H
    have hd_half_val : TauCeti.W1p.value d_half =ᵐ[volume.restrict (halfSpaceP2 : Set P₂)]
        fun z ↦ ⟪TauCeti.W1p.gradient w_half z, v₂⟫_ℝ := by
      filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae e
          halfSpaceP2_eq_preimage_swapEquiv d_H,
        hmp_res.quasiMeasurePreserving.ae hd_H_val,
        TauCeti.W1p.gradient_compAffineIsometryEquivL_ae e halfSpaceP2_eq_preimage_swapEquiv
          (TauCeti.Wkp.firstOrder 1 W_H)] with z h1 h2 h3
      rw [h1, h2, h3]
      change ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W_H) (swapEquiv z), swapEquiv v₂⟫_ℝ =
        ⟪swapEquiv.symm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W_H) (swapEquiv z)),
          v₂⟫_ℝ
      rw [← swapEquiv.inner_map_map _ v₂, swapEquiv.apply_symm_apply]
    refine ⟨(innerSL ℝ v₁).compLp (TauCeti.W1p.gradient d_half), ?_⟩
    refine (((TauCeti.W1p.hasWeakFDerivOn d_half).hasWeakLineDerivOn v₁).congr_ae
      hd_half_val).congr_ae_deriv ?_
    filter_upwards [(innerSL ℝ v₁).coeFn_compLp (TauCeti.W1p.gradient d_half)] with z hz
    rw [hz]
    simp only [innerSL_apply_apply]
    exact real_inner_comm _ _
  have hW_half_first : TauCeti.Wkp.firstOrder 1 W_half = w_half :=
    (TauCeti.Wkp.firstOrder_one W_half).trans hW_half
  refine ⟨W_half, hW_half_first.symm ▸ hw_half_0, ?_⟩
  rw [← TauCeti.Wkp.value_firstOrder 1 W_half, hW_half_first]
  have hw_H_val : TauCeti.W1p.value w_H =ᵐ[volume.restrict (upperHalfE2 : Set E₂)]
      (Ω_box : Set E₂).indicator (fun q ↦ χ q * TauCeti.Wkp.value 2 W q) := by
    filter_upwards [TauCeti.W1p.value_localizeL_ae hΩ_H₀ hχ hM hχM' hgradχM' hts_sub w_box]
      with q hq
    rw [hq]
    simp only [w_box, TauCeti.Wkp.value_firstOrder, smul_eq_mul]
  filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae e
      halfSpaceP2_eq_preimage_swapEquiv (TauCeti.Wkp.firstOrder 1 W_H),
    hmp_res.quasiMeasurePreserving.ae hw_H_val] with z h1 h2
  rw [h1, hW_H_first]
  exact h2

private lemma integrable_test_mul_and_inner
    (g : TauCeti.W1p volume halfSpaceP2 2) (η : 𝓓((⊤ : Opens P₂), ℝ)) (v : P₂) :
    Integrable (fun z ↦ fderiv ℝ (η : P₂ → ℝ) z v * TauCeti.W1p.value g z)
        (volume.restrict halfSpaceP2) ∧
      Integrable (fun z ↦ (η : P₂ → ℝ) z * ⟪v, TauCeti.W1p.gradient g z⟫_ℝ)
        (volume.restrict halfSpaceP2) := by
  have hη : ContDiff ℝ 1 (η : P₂ → ℝ) := η.contDiff.of_le (by simp)
  have hd : MemLp (fun z ↦ fderiv ℝ (η : P₂ → ℝ) z v) 2 (volume.restrict halfSpaceP2) :=
    (((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (η.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)).restrict _
  have hηm : MemLp (η : P₂ → ℝ) 2 (volume.restrict halfSpaceP2) :=
    (η.continuous.memLp_of_hasCompactSupport η.hasCompactSupport).restrict _
  have hg_in : MemLp (fun z ↦ ⟪v, TauCeti.W1p.gradient g z⟫_ℝ) 2 (volume.restrict halfSpaceP2) :=
    (Lp.memLp ((innerSL ℝ v).compLp (TauCeti.W1p.gradient g))).ae_eq
      (by
        filter_upwards [(innerSL ℝ v).coeFn_compLp (TauCeti.W1p.gradient g)] with z hz
        rw [hz, innerSL_apply_apply])
  exact ⟨hd.integrable_mul (Lp.memLp (TauCeti.W1p.value g)), hηm.integrable_mul hg_in⟩

private lemma tangential_lineDeriv_mem_w1p0Submodule
    (W_half : TauCeti.Wkp volume halfSpaceP2 2 2)
    (hw0 : TauCeti.Wkp.firstOrder 1 W_half ∈ TauCeti.w1p0Submodule volume halfSpaceP2 2) :
    let τ : P₂ := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
    ∃ d_tan d_ν : TauCeti.W1p volume halfSpaceP2 2,
      TauCeti.HasWeakLineDerivOn volume halfSpaceP2 (TauCeti.Wkp.value 2 W_half)
        (TauCeti.W1p.value d_tan) τ ∧
      d_tan ∈ TauCeti.w1p0Submodule volume halfSpaceP2 2 ∧
      TauCeti.HasWeakLineDerivOn volume halfSpaceP2 (TauCeti.Wkp.value 2 W_half)
        (TauCeti.W1p.value d_ν) (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) := by
  let τ : P₂ := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  let ν : P₂ := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  obtain ⟨d_tan, hd_tan_deriv, hd_tan_grad⟩ :=
    TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq W_half τ
  obtain ⟨d_ν, hd_ν_deriv, hd_ν_grad⟩ :=
    TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq W_half ν
  let w_half := TauCeti.Wkp.firstOrder 1 W_half
  have hdtan_val : TauCeti.W1p.value d_tan =ᵐ[volume.restrict (halfSpaceP2 : Set P₂)]
      fun z ↦ ⟪τ, TauCeti.W1p.gradient w_half z⟫_ℝ :=
    (value_lineDeriv_ae_eq_inner_gradient W_half τ hd_tan_deriv).mono fun _ h ↦
      h.trans (real_inner_comm _ _)
  have hdν_val : TauCeti.W1p.value d_ν =ᵐ[volume.restrict (halfSpaceP2 : Set P₂)]
      fun z ↦ ⟪ν, TauCeti.W1p.gradient w_half z⟫_ℝ :=
    (value_lineDeriv_ae_eq_inner_gradient W_half ν hd_ν_deriv).mono fun _ h ↦
      h.trans (real_inner_comm _ _)
  have hmixed : (fun z ↦ ⟪ν, TauCeti.W1p.gradient d_tan z⟫_ℝ) =ᵐ[volume.restrict
      (halfSpaceP2 : Set P₂)] fun z ↦ ⟪τ, TauCeti.W1p.gradient d_ν z⟫_ℝ := by
    filter_upwards [hd_tan_grad ν, hd_ν_grad τ,
      TauCeti.Wkp.inner_iteratedGradient_one_apply_ae_eq W_half ν τ] with z h1 h2 hsym
    exact (real_inner_comm _ _).trans (h1.trans (hsym.trans (h2.symm.trans (real_inner_comm _ _))))
  have hibp_zero (φ : 𝓓((⊤ : Opens P₂), ℝ)) :
      ∫ z in (halfSpaceP2 : Set P₂), (fderiv ℝ (φ : P₂ → ℝ) z ν * TauCeti.W1p.value d_tan z +
        (φ : P₂ → ℝ) z * ⟪ν, TauCeti.W1p.gradient d_tan z⟫_ℝ) = 0 := by
    let ψ₁ : 𝓓((⊤ : Opens P₂), ℝ) := TestFunction.lineDerivCLM ℝ ν φ
    let ψ₂ : 𝓓((⊤ : Opens P₂), ℝ) := TestFunction.lineDerivCLM ℝ τ φ
    have hψ₁_coe (z : P₂) : (ψ₁ : P₂ → ℝ) z = fderiv ℝ (φ : P₂ → ℝ) z ν := by
      simp only [ψ₁, ← TestFunction.lineDerivOp_eq_lineDerivCLM]
      exact TestFunction.lineDerivOp_apply_eq_fderiv φ ν z
    have hψ₂_coe (z : P₂) : (ψ₂ : P₂ → ℝ) z = fderiv ℝ (φ : P₂ → ℝ) z τ := by
      simp only [ψ₂, ← TestFunction.lineDerivOp_eq_lineDerivCLM]
      exact TestFunction.lineDerivOp_apply_eq_fderiv φ τ z
    have hcomm (z : P₂) : fderiv ℝ (ψ₁ : P₂ → ℝ) z τ = fderiv ℝ (ψ₂ : P₂ → ℝ) z ν := by
      have hd1 := (ψ₁.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv (v := τ)
      have hd2 := (ψ₂.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv (v := ν)
      rw [← hd1, ← hd2]
      dsimp only [ψ₁, ψ₂]
      simp only [← TestFunction.lineDerivOp_eq_lineDerivCLM]
      exact TestFunction.lineDeriv_lineDerivOp_comm φ ν τ z
    have h1 := TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top
      0 w_half (ψ₁.contDiff.of_le (by simp)) ψ₁.hasCompactSupport τ
    have h2 := TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top
      0 d_ν (φ.contDiff.of_le (by simp)) φ.hasCompactSupport τ
    have h3 := TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top
      0 w_half (ψ₂.contDiff.of_le (by simp)) ψ₂.hasCompactSupport ν
    simp only [τ, WithLp.toLp_fst, zero_mul, neg_zero] at h1 h2
    have htr0 : TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w_half = 0 :=
      TauCeti.W1p.halfSpaceTrace_eq_zero_of_w1p0 ENNReal.ofNat_ne_top 0 ⟨w_half, hw0⟩
    have h3_0 : ∫ z in (halfSpaceP2 : Set P₂),
        (fderiv ℝ (ψ₂ : P₂ → ℝ) z ν * TauCeti.W1p.value w_half z +
          (ψ₂ : P₂ → ℝ) z * ⟪ν, TauCeti.W1p.gradient w_half z⟫_ℝ) = 0 := by
      rw [h3, htr0]; simp
    have hi1 := integrable_test_mul_and_inner w_half ψ₁ τ
    have hi2 := integrable_test_mul_and_inner d_ν φ τ
    have hi3 := integrable_test_mul_and_inner w_half ψ₂ ν
    have h1' : Integrable (fun z ↦ fderiv ℝ (ψ₁ : P₂ → ℝ) z τ * TauCeti.W1p.value w_half z +
        (ψ₁ : P₂ → ℝ) z * ⟪τ, TauCeti.W1p.gradient w_half z⟫_ℝ)
        (volume.restrict (halfSpaceP2 : Set P₂)) := hi1.1.add hi1.2
    have h2' : Integrable (fun z ↦ fderiv ℝ (φ : P₂ → ℝ) z τ * TauCeti.W1p.value d_ν z +
        (φ : P₂ → ℝ) z * ⟪τ, TauCeti.W1p.gradient d_ν z⟫_ℝ)
        (volume.restrict (halfSpaceP2 : Set P₂)) := hi2.1.add hi2.2
    have h3' : Integrable (fun z ↦ fderiv ℝ (ψ₂ : P₂ → ℝ) z ν * TauCeti.W1p.value w_half z +
        (ψ₂ : P₂ → ℝ) z * ⟪ν, TauCeti.W1p.gradient w_half z⟫_ℝ)
        (volume.restrict (halfSpaceP2 : Set P₂)) := hi3.1.add hi3.2
    have h12_add := integral_add h1' h2'
    have hcomb := integral_sub (h1'.add h2') h3'
    simp only [Pi.add_apply] at h12_add hcomb
    rw [h12_add, h1, h2, h3_0, zero_add, sub_zero] at hcomb
    rw [← hcomb]
    refine integral_congr_ae ?_
    filter_upwards [hdtan_val, hdν_val, hmixed] with z hdt hdν hm
    rw [hdt, hm, ← hψ₁_coe z, hdν, ← hψ₂_coe z, hcomm z]
    ring
  have htr_tan : TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 d_tan = 0 := by
    have hζ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
        ∫ y : ℝ, ζ y • TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 d_tan y = 0 := by
      let η : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
      have hfst : ContDiff ℝ ∞ (fun z : P₂ ↦ z.fst) :=
        contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
      have hsnd : ContDiff ℝ ∞ (fun z : P₂ ↦ z.snd) :=
        contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
      have hc : HasCompactSupport (fun z : P₂ ↦ η z.fst * ζ z.snd) := by
        refine HasCompactSupport.intro ((WithLp.homeomorphProd 2 ℝ ℝ).isCompact_preimage.2
          (η.hasCompactSupport.isCompact.prod hζc.isCompact)) fun z hz ↦ ?_
        simp only [mem_preimage, mem_prod, not_and_or] at hz
        rcases hz with hz | hz
        · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _
        · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hz)
      let φ : 𝓓((⊤ : Opens P₂), ℝ) :=
        ⟨fun z ↦ η z.fst * ζ z.snd, (η.contDiff.comp hfst).mul (hζ.comp hsnd), hc,
          fun _ _ ↦ trivial⟩
      have hgg := TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
        ENNReal.ofNat_ne_top 0 d_tan (φ.contDiff.of_le (by simp)) φ.hasCompactSupport ν
      have hη : η 0 = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
      have hφ0 (y : ℝ) : (φ : P₂ → ℝ) (WithLp.toLp 2 (0, y)) = ζ y := by
        have hcoe : (φ : P₂ → ℝ) = fun z ↦ η z.fst * ζ z.snd := TestFunction.coe_mk
        simp only [hcoe, WithLp.toLp_fst, WithLp.toLp_snd, hη, one_mul]
      rw [hibp_zero φ] at hgg
      simp only [ν, WithLp.toLp_fst, one_mul] at hgg
      have hgg' : ∫ y : ℝ, TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 d_tan y *
          (φ : P₂ → ℝ) (WithLp.toLp 2 (0, y)) = 0 := by linarith
      refine Eq.trans ?_ hgg'
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [hφ0, smul_eq_mul, mul_comm]
    have hloc :
        LocallyIntegrable (TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 d_tan) volume :=
      (Lp.memLp _).locallyIntegrable one_le_two
    apply Lp.ext
    filter_upwards [ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hζ,
      Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y hy h0
    rw [hy, h0, Pi.zero_apply]
  have hd_tan_mem : d_tan ∈ TauCeti.w1p0Submodule volume halfSpaceP2 2 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero ENNReal.ofNat_ne_top 0 d_tan).mpr
      htr_tan
  exact ⟨d_tan, d_ν, hd_tan_deriv, hd_tan_mem, hd_ν_deriv⟩

/-! ### 2. Step D: Odd Reflection, `W^{2,2}(ℝ²)` Embedding, and Boundary Continuity -/

private lemma exists_odd_wkp2_and_zeroAtInfty
    (W_half : TauCeti.Wkp volume halfSpaceP2 2 2)
    (hw0 : TauCeti.Wkp.firstOrder 1 W_half ∈ TauCeti.w1p0Submodule volume halfSpaceP2 2)
    (d_tan d_ν : TauCeti.W1p volume halfSpaceP2 2)
    (hd_tan : TauCeti.HasWeakLineDerivOn volume halfSpaceP2 (TauCeti.Wkp.value 2 W_half)
      (TauCeti.W1p.value d_tan) (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))))
    (hd_tan0 : d_tan ∈ TauCeti.w1p0Submodule volume halfSpaceP2 2)
    (hd_ν : TauCeti.HasWeakLineDerivOn volume halfSpaceP2 (TauCeti.Wkp.value 2 W_half)
      (TauCeti.W1p.value d_ν) (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))) :
    ∃ g : C₀(P₂, ℝ),
      (∀ z : P₂, g (TauCeti.normalReflection ℝ 0 z) = -g z) ∧
      (g : P₂ → ℝ) =ᵐ[volume.restrict (halfSpaceP2 : Set P₂)] TauCeti.Wkp.value 2 W_half := by
  let ρ := TauCeti.normalReflection ℝ (0 : ℝ)
  let R := TauCeti.normalLinearReflection ℝ
  let R_clm : P₂ →L[ℝ] P₂ := R.toContinuousLinearEquiv.toContinuousLinearMap
  let τ : P₂ := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  let ν : P₂ := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  let w_half := TauCeti.Wkp.firstOrder 1 W_half
  let w₀ : TauCeti.W1p volume ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : halfSpaceP2 ≤ ⊤) ⟨w_half, hw0⟩).val
  let dt₀ : TauCeti.W1p volume ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : halfSpaceP2 ≤ ⊤) ⟨d_tan, hd_tan0⟩).val
  let w_odd_Fun : P₂ → ℝ := fun z ↦ TauCeti.W1p.value w₀ z - TauCeti.W1p.value w₀ (ρ z)
  have hw₀_memLp : MemLp (TauCeti.W1p.value w₀) 2 volume := TauCeti.W1p.memLp_value w₀
  have hw_odd_memLp : MemLp w_odd_Fun 2 volume :=
    hw₀_memLp.sub (hw₀_memLp.comp_measurePreserving (TauCeti.measurePreserving_normalReflection 0))
  let dt_odd_Fun : P₂ → ℝ := fun z ↦ TauCeti.W1p.value dt₀ z - TauCeti.W1p.value dt₀ (ρ z)
  have hdt₀_memLp : MemLp (TauCeti.W1p.value dt₀) 2 volume := TauCeti.W1p.memLp_value dt₀
  have hdt_odd_memLp : MemLp dt_odd_Fun 2 volume := hdt₀_memLp.sub
    (hdt₀_memLp.comp_measurePreserving (TauCeti.measurePreserving_normalReflection 0))
  have hdt_grad_memLp : MemLp
      (fun z ↦ TauCeti.W1p.gradient dt₀ z - R (TauCeti.W1p.gradient dt₀ (ρ z))) 2 volume := by
    have hg0 : MemLp (TauCeti.W1p.gradient dt₀ : P₂ → P₂) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient dt₀)
    have hR : MemLp (fun z ↦ R (TauCeti.W1p.gradient dt₀ (ρ z))) 2 volume :=
      (hg0.comp_measurePreserving
        (TauCeti.measurePreserving_normalReflection 0)).continuousLinearMap_comp R_clm
    exact hg0.sub hR
  have hdt_D_memLp : MemLp (fun z ↦ innerSL ℝ
      (TauCeti.W1p.gradient dt₀ z - R (TauCeti.W1p.gradient dt₀ (ρ z)))) 2
      (volume.restrict (⊤ : Opens P₂)) :=
    (hdt_grad_memLp.continuousLinearMap_comp (innerSL ℝ (E := P₂))).restrict _
  have hdt_weak : TauCeti.HasWeakFDerivOn volume ⊤ dt_odd_Fun
      (fun z ↦ innerSL ℝ
        (TauCeti.W1p.gradient dt₀ z - R (TauCeti.W1p.gradient dt₀ (ρ z)))) := by
    have h_sub := (TauCeti.W1p.hasWeakFDerivOn dt₀).sub
      ((TauCeti.W1p.hasWeakFDerivOn dt₀).comp_normalReflection (a := 0))
    convert h_sub using 1
    funext z
    exact (innerSL ℝ (E := P₂)).map_sub _ _
  obtain ⟨D_τ, hD_τ_val, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (by simpa [Opens.coe_top] using hdt_odd_memLp) hdt_D_memLp hdt_weak
  let Hset : Set P₂ := (halfSpaceP2 : Set P₂)
  let w_ν : P₂ → ℝ := Hset.indicator (TauCeti.W1p.value d_ν)
  let G_ν : P₂ → P₂ := Hset.indicator (TauCeti.W1p.gradient d_ν)
  have hw_ν_memLp : MemLp w_ν 2 volume :=
    (memLp_indicator_iff_restrict halfSpaceP2.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp (TauCeti.W1p.value d_ν))
  have hG_ν_memLp : MemLp G_ν 2 volume :=
    (memLp_indicator_iff_restrict halfSpaceP2.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp (TauCeti.W1p.gradient d_ν))
  have hw_ν_weak :
      TauCeti.HasWeakFDerivOn volume halfSpaceP2 w_ν (fun z ↦ innerSL ℝ (G_ν z)) :=
    ((TauCeti.W1p.hasWeakFDerivOn d_ν).indicator).congr_ae_deriv
      (Eventually.of_forall fun z ↦ by
        dsimp only [G_ν, Hset]
        by_cases hz : z ∈ (halfSpaceP2 : Set P₂)
        · simp [indicator_of_mem, hz]
        · simp [indicator_of_notMem, hz])
  let dν_even_Fun : P₂ → ℝ := fun z ↦ w_ν z + w_ν (ρ z)
  have hdν_even_memLp : MemLp dν_even_Fun 2 volume := hw_ν_memLp.add
    (hw_ν_memLp.comp_measurePreserving (TauCeti.measurePreserving_normalReflection 0))
  have hdν_grad_memLp : MemLp (fun z ↦ G_ν z + R (G_ν (ρ z))) 2 volume :=
    hG_ν_memLp.add
      ((hG_ν_memLp.comp_measurePreserving
        (TauCeti.measurePreserving_normalReflection 0)).continuousLinearMap_comp R_clm)
  have hdν_D_memLp : MemLp (fun z ↦ innerSL ℝ (G_ν z + R (G_ν (ρ z)))) 2
      (volume.restrict (⊤ : Opens P₂)) :=
    (hdν_grad_memLp.continuousLinearMap_comp (innerSL ℝ (E := P₂))).restrict _
  have hdν_weak : TauCeti.HasWeakFDerivOn volume ⊤ dν_even_Fun
      (fun z ↦ innerSL ℝ (G_ν z + R (G_ν (ρ z)))) :=
    hw_ν_weak.add_comp_normalReflection (hw_ν_memLp.locallyIntegrable one_le_two)
      (hG_ν_memLp.locallyIntegrable one_le_two)
      (fun _ hx ↦ indicator_of_notMem hx _) (fun _ hx ↦ indicator_of_notMem hx _)
  obtain ⟨D_ν, hD_ν_val, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (by simpa [Opens.coe_top] using hdν_even_memLp) hdν_D_memLp hdν_weak
  have hw₀_grad_ae : (TauCeti.W1p.gradient w₀ : P₂ → P₂) =ᵐ[volume]
      Hset.indicator (TauCeti.W1p.gradient w_half) := by
    have h2 := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ halfSpaceP2.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : halfSpaceP2 ≤ ⊤)) (TauCeti.W1p.gradient w_half)
    dsimp only [w₀]
    rw [TauCeti.W1p0.gradient_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using h2
  have hdt₀_val_ae : (TauCeti.W1p.value dt₀ : P₂ → ℝ) =ᵐ[volume]
      Hset.indicator (TauCeti.W1p.value d_tan) := by
    have h2 := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ halfSpaceP2.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : halfSpaceP2 ≤ ⊤)) (TauCeti.W1p.value d_tan)
    dsimp only [dt₀]
    rw [TauCeti.W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using h2
  have hw_tan_line :
      TauCeti.HasWeakLineDerivOn volume ⊤ w_odd_Fun (TauCeti.W1p.value D_τ) τ := by
    have hdt_eq : (fun z ↦ ⟪TauCeti.W1p.gradient w_half z, τ⟫_ℝ) =ᵐ[volume.restrict Hset]
        TauCeti.W1p.value d_tan :=
      (value_lineDeriv_ae_eq_inner_gradient W_half τ hd_tan).symm
    have hdt_ind : Hset.indicator (fun z ↦ ⟪TauCeti.W1p.gradient w_half z, τ⟫_ℝ) =ᵐ[volume]
        Hset.indicator (TauCeti.W1p.value d_tan) :=
      (ae_eq_restrict_iff_indicator_ae_eq halfSpaceP2.isOpen.measurableSet).1 hdt_eq
    have hraw := ((TauCeti.W1p.hasWeakFDerivOn w₀).sub
      ((TauCeti.W1p.hasWeakFDerivOn w₀).comp_normalReflection (a := 0))).hasWeakLineDerivOn τ
    refine hraw.congr_ae_deriv ?_
    filter_upwards [ae_restrict_of_ae hw₀_grad_ae,
      ae_restrict_of_ae ((TauCeti.measurePreserving_normalReflection 0).quasiMeasurePreserving.ae
        hw₀_grad_ae),
      ae_restrict_of_ae hdt₀_val_ae,
      ae_restrict_of_ae ((TauCeti.measurePreserving_normalReflection 0).quasiMeasurePreserving.ae
        hdt₀_val_ae),
      ae_restrict_of_ae hdt_ind,
      ae_restrict_of_ae ((TauCeti.measurePreserving_normalReflection 0).quasiMeasurePreserving.ae
        hdt_ind),
      hD_τ_val] with z hg hgρ hdt hdtρ hi hiρ hD
    rw [hD]
    dsimp only [dt_odd_Fun]
    rw [hdt, hdtρ, ← hi, ← hiρ]
    simp only [Pi.sub_apply, _root_.sub_apply, innerSL_apply_apply]
    dsimp only [τ]
    rw [TauCeti.inner_normalLinearReflection_left_eq_right,
      TauCeti.normalLinearReflection_toLp_zero, hg, hgρ]
    by_cases hz : z ∈ Hset <;> by_cases hzρ : TauCeti.normalReflection ℝ 0 z ∈ Hset <;>
      simp only [hz, hzρ, indicator_of_mem, indicator_of_notMem, not_false_eq_true,
        inner_zero_left]
  have hw_nu_line :
      TauCeti.HasWeakLineDerivOn volume ⊤ w_odd_Fun (TauCeti.W1p.value D_ν) ν := by
    have hdν_eq : (fun z ↦ ⟪TauCeti.W1p.gradient w_half z, ν⟫_ℝ) =ᵐ[volume.restrict Hset]
        TauCeti.W1p.value d_ν :=
      (value_lineDeriv_ae_eq_inner_gradient W_half ν hd_ν).symm
    have hdν_ind : Hset.indicator (fun z ↦ ⟪TauCeti.W1p.gradient w_half z, ν⟫_ℝ) =ᵐ[volume] w_ν :=
      (ae_eq_restrict_iff_indicator_ae_eq halfSpaceP2.isOpen.measurableSet).1 hdν_eq
    have hraw := ((TauCeti.W1p.hasWeakFDerivOn w₀).sub
      ((TauCeti.W1p.hasWeakFDerivOn w₀).comp_normalReflection (a := 0))).hasWeakLineDerivOn ν
    refine hraw.congr_ae_deriv ?_
    filter_upwards [ae_restrict_of_ae hw₀_grad_ae,
      ae_restrict_of_ae ((TauCeti.measurePreserving_normalReflection 0).quasiMeasurePreserving.ae
        hw₀_grad_ae),
      ae_restrict_of_ae hdν_ind,
      ae_restrict_of_ae ((TauCeti.measurePreserving_normalReflection 0).quasiMeasurePreserving.ae
        hdν_ind),
      hD_ν_val] with z hg hgρ hi hiρ hD
    rw [hD]
    dsimp only [dν_even_Fun]
    rw [← hi, ← hiρ]
    simp only [Pi.sub_apply, _root_.sub_apply, innerSL_apply_apply]
    dsimp only [ν]
    rw [TauCeti.inner_normalLinearReflection_left_eq_right,
      TauCeti.normalLinearReflection_toLp_one_zero, inner_neg_right, sub_neg_eq_add, hg, hgρ]
    by_cases hz : z ∈ Hset <;> by_cases hzρ : TauCeti.normalReflection ℝ 0 z ∈ Hset <;>
      simp only [hz, hzρ, indicator_of_mem, indicator_of_notMem, not_false_eq_true,
        inner_zero_left]
  let D_ν₁ : TauCeti.Wkp volume ⊤ 2 1 := D_ν
  let D_τ₁ : TauCeti.Wkp volume ⊤ 2 1 := D_τ
  have hd_all (v : P₂) : TauCeti.HasWeakLineDerivOn volume ⊤ w_odd_Fun
      (TauCeti.Wkp.value 1 (v.fst • D_ν₁ + v.snd • D_τ₁)) v := by
    have hv : v = v.fst • ν + v.snd • τ := by
      cases v; simp [ν, τ, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    have hadd := (hw_nu_line.smul_direction v.fst).add_direction (hw_tan_line.smul_direction v.snd)
    rw [← hv] at hadd
    refine hadd.congr_ae_deriv ?_
    rw [TauCeti.Wkp.value_add, TauCeti.Wkp.value_smul, TauCeti.Wkp.value_smul,
      TauCeti.Wkp.value_one D_ν₁, TauCeti.Wkp.value_one D_τ₁]
    dsimp only [D_ν₁, D_τ₁]
    filter_upwards [Lp.coeFn_add (v.fst • TauCeti.W1p.value D_ν) (v.snd • TauCeti.W1p.value D_τ),
      Lp.coeFn_smul v.fst (TauCeti.W1p.value D_ν),
      Lp.coeFn_smul v.snd (TauCeti.W1p.value D_τ)] with z hadd_z hsm1 hsm2
    simp only [hadd_z, hsm1, hsm2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨W_odd, hW_odd⟩ := TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn 1
    (by simpa [Opens.coe_top] using hw_odd_memLp)
    (fun v : P₂ ↦ v.fst • D_ν₁ + v.snd • D_τ₁) hd_all
  let g : C₀(P₂, ℝ) := TauCeti.Wkp.toZeroAtInfty finrank_p2_lt W_odd
  have hg_ae : (g : P₂ → ℝ) =ᵐ[volume] w_odd_Fun :=
    (TauCeti.Wkp.value_ae_eq_toZeroAtInfty finrank_p2_lt W_odd).symm.trans (by
      simpa [Opens.coe_top] using hW_odd)
  have hg_odd : ∀ z : P₂, g (ρ z) = -g z := by
    have hae_odd : (fun z ↦ g (ρ z)) =ᵐ[volume] fun z ↦ -g z := by
      filter_upwards [(TauCeti.measurePreserving_normalReflection 0).quasiMeasurePreserving.ae
        hg_ae, hg_ae] with z hzρ hz
      rw [hzρ, hz]
      dsimp only [w_odd_Fun]
      rw [TauCeti.normalReflection_normalReflection]; ring
    exact fun z ↦ congrFun
      (((g.continuous.comp (TauCeti.normalReflection ℝ 0).continuous).ae_eq_iff_eq
        volume g.continuous.neg).mp hae_odd) z
  have hg_half :
      (g : P₂ → ℝ) =ᵐ[volume.restrict (halfSpaceP2 : Set P₂)] TauCeti.Wkp.value 2 W_half := by
    have hw₀_val_H : (TauCeti.W1p.value w₀ : P₂ → ℝ) =ᵐ[volume.restrict (halfSpaceP2 : Set P₂)]
        TauCeti.Wkp.value 2 W_half := by
      have h2 := TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ
        halfSpaceP2.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : halfSpaceP2 ≤ ⊤)) (TauCeti.W1p.value w_half)
      dsimp only [w₀]
      rw [TauCeti.W1p0.value_extendByZeroL, ← TauCeti.Wkp.value_firstOrder 1 W_half]
      exact h2
    have hw₀_compl : ∀ᵐ z ∂volume, z ∉ (halfSpaceP2 : Set P₂) → TauCeti.W1p.value w₀ z = 0 :=
      TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl ⟨w_half, hw0⟩
    have hw₀_ρ_0 :
        (fun z ↦ TauCeti.W1p.value w₀ (ρ z)) =ᵐ[volume.restrict (halfSpaceP2 : Set P₂)] 0 := by
      have h1 := (TauCeti.measurePreserving_normalReflection 0).quasiMeasurePreserving.ae hw₀_compl
      filter_upwards [ae_restrict_of_ae h1,
        ae_restrict_mem halfSpaceP2.isOpen.measurableSet] with z hzρ hzH
      exact hzρ (by
        rw [SetLike.mem_coe, TauCeti.normalReflection_mem_normalHalfSpace_iff, not_lt]
        exact ((TauCeti.mem_normalHalfSpace 0 z).1 hzH).le)
    filter_upwards [ae_restrict_of_ae hg_ae, hw₀_val_H, hw₀_ρ_0] with z hgz hwz hρz
    rw [hgz]; dsimp only [w_odd_Fun]; rw [hwz, hρz, Pi.zero_apply, sub_zero]
  exact ⟨g, hg_odd, hg_half⟩

private lemma exists_halfSpace_component_regularity
    {f : ℝ → ℝ} {Λ h s₀ : ℝ} (hΛ : 0 < Λ) (hf : ContDiff ℝ 2 f) (hs₀ : 0 < s₀)
    (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x) {U : E₂ → ℂ} (hU_cd : ContDiffOn ℝ 2 U (gratingSlab f h))
    (ℓ : ℂ →L[ℝ] ℝ)
    {χ : E₂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_ts : tsupport χ ⊆ gratingThreeCellShearBox Λ s₀)
    (hχ_one : ∀ q, -Λ / 2 ≤ q 0 → q 0 ≤ 3 * Λ / 2 → -s₀ / 2 ≤ q 1 → q 1 ≤ s₀ / 2 → χ q = 1)
    {M : ℝ} (hM : 0 ≤ M) (hχM : ∀ x, |χ x| ≤ M) (hgradχM : ∀ x, ‖∇ χ x‖ ≤ M)
    (W : TauCeti.Wkp volume
      (gratingFiveFlatDomainOpens hf.continuous Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀) 2 2)
    (hW_val : TauCeti.Wkp.value 2 W =ᵐ[volume.restrict
        ((gratingFiveFlatDomainOpens hf.continuous Λ h ⊓
          gratingThreeCellShearBoxOpens Λ s₀ : Opens E₂) : Set E₂)]
        fun q ↦ ℓ (U (gratingShearFwd f q)))
    (hW_zero : TauCeti.W1p.contDiffSMul χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)
      (TauCeti.Wkp.lowerOrder 1 W) ∈
      TauCeti.w1p0Submodule volume
        (gratingFiveFlatDomainOpens hf.continuous Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀) 2) :
    let S_core : Set P₂ :=
      {z : P₂ | 0 < z.fst ∧ z.fst < s₀ / 2 ∧ -Λ / 2 < z.snd ∧ z.snd < 3 * Λ / 2}
    ∃ (w_half d_tan : TauCeti.W1p0 volume halfSpaceP2 2) (g : C₀(P₂, ℝ)),
      (∀ z : P₂, g (TauCeti.normalReflection ℝ 0 z) = -g z) ∧
      (∀ z ∈ S_core, g z = ℓ (U (gratingShearFwd f (swapEquiv z)))) ∧
      (TauCeti.W1p.value (w_half : TauCeti.W1p volume halfSpaceP2 2) =ᵐ[volume.restrict S_core]
        fun z ↦ ℓ (U (gratingShearFwd f (swapEquiv z)))) ∧
      (TauCeti.W1p.value (d_tan : TauCeti.W1p volume halfSpaceP2 2) =ᵐ[volume.restrict S_core]
        fun z ↦
          ℓ (Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q)) (swapEquiv z))) := by
  let Ω_box := gratingFiveFlatDomainOpens hf.continuous Λ h ⊓ gratingThreeCellShearBoxOpens Λ s₀
  obtain ⟨W_half, hw0, hW_half_val⟩ := exists_halfSpace_wkp2_of_shearBox hΛ hf.continuous hs₀ hhs₀
    hχ hχ_cpt hχ_ts hM hχM hgradχM W hW_zero
  obtain ⟨d_tan, d_ν, hd_tan_deriv, hd_tan0, hd_ν_deriv⟩ :=
    tangential_lineDeriv_mem_w1p0Submodule W_half hw0
  obtain ⟨g, hg_odd, hg_half⟩ :=
    exists_odd_wkp2_and_zeroAtInfty W_half hw0 d_tan d_ν hd_tan_deriv hd_tan0 hd_ν_deriv
  let S_core : Set P₂ :=
    {z : P₂ | 0 < z.fst ∧ z.fst < s₀ / 2 ∧ -Λ / 2 < z.snd ∧ z.snd < 3 * Λ / 2}
  have hS_open : IsOpen S_core := isOpen_box_p2 0 (s₀ / 2) (-Λ / 2) (3 * Λ / 2)
  let S_core_opens : Opens P₂ := ⟨S_core, hS_open⟩
  have hS_H : S_core_opens ≤ halfSpaceP2 := fun z hz ↦ (TauCeti.mem_normalHalfSpace 0 z).mpr hz.1
  have hswap_box : ∀ z ∈ S_core, swapEquiv z ∈ (Ω_box : Set E₂) := fun z hz ↦ by
    change swapEquiv z ∈ (gratingFiveFlatDomainOpens hf.continuous Λ h : Set E₂) ∩
      (gratingThreeCellShearBoxOpens Λ s₀ : Set E₂)
    rw [mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe,
      mem_gratingFlatDomainOpens_iff, mem_gratingShearBoxOpens_iff, mem_gratingFiveFlatDomain_iff,
      mem_gratingThreeCellShearBox_iff]
    simp only [swapEquiv_apply, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
    refine ⟨⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2], hz.1,
      by linarith [hz.2.1, hhs₀ z.snd]⟩,
      ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2], by linarith [hz.1], by linarith [hz.2.1]⟩⟩
  have hswap_slab : ∀ z ∈ S_core,
      gratingShearFwd f (swapEquiv z) ∈ gratingSlab f h := fun z hz ↦ by
    have hb := hswap_box z hz
    change swapEquiv z ∈ (gratingFiveFlatDomainOpens hf.continuous Λ h : Set E₂) ∩
      (gratingThreeCellShearBoxOpens Λ s₀ : Set E₂) at hb
    rw [mem_inter_iff, SetLike.mem_coe, mem_gratingFlatDomainOpens_iff,
      mem_gratingFiveFlatDomain_iff] at hb
    simp only [mem_gratingSlab_iff, gratingShearFwd_apply, swapEquiv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply] at hb ⊢
    exact ⟨by linarith [hb.1.2.2.1], by linarith [hb.1.2.2.2]⟩
  have hχ_core : ∀ z ∈ S_core, χ (swapEquiv z) = 1 := fun z hz ↦
    hχ_one (swapEquiv z) (by simp [hz.2.2.1.le]) (by simp [hz.2.2.2.le])
      (by simp; linarith [hz.1]) (by simp [hz.2.1.le])
  have hmp_core : MeasurePreserving swapEquiv (volume.restrict S_core)
      (volume.restrict (swapEquiv '' S_core)) := by
    have hpre : swapEquiv ⁻¹' (swapEquiv '' S_core) = S_core :=
      swapEquiv.toEquiv.preimage_image S_core
    have hm_im : MeasurableSet (swapEquiv '' S_core) :=
      (swapEquiv.toHomeomorph.isOpenMap S_core hS_open).measurableSet
    have h1 := swapEquiv.measurePreserving.restrict_preimage hm_im
    rwa [hpre] at h1
  have hU_val_ae : TauCeti.Wkp.value 2 W_half =ᵐ[volume.restrict S_core]
      fun z ↦ ℓ (U (gratingShearFwd f (swapEquiv z))) := by
    have hsub_im : swapEquiv '' S_core ⊆ (Ω_box : Set E₂) := by
      rintro _ ⟨z, hz, rfl⟩; exact hswap_box z hz
    have hW_core := hmp_core.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hsub_im hW_val)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_H hW_half_val, hW_core,
      ae_restrict_mem hS_open.measurableSet] with z hw1 hw2 hz
    rw [hw1, indicator_of_mem (hswap_box z hz), hχ_core z hz, one_mul, hw2]
  have hg_ae_core : (g : P₂ → ℝ) =ᵐ[volume.restrict S_core]
      fun z ↦ ℓ (U (gratingShearFwd f (swapEquiv z))) :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hS_H) hg_half) hU_val_ae
  have hφ_cont :
      ContinuousOn (fun z : P₂ ↦ ℓ (U (gratingShearFwd f (swapEquiv z)))) S_core :=
    ℓ.continuous.comp_continuousOn (hU_cd.continuousOn.comp
      ((contDiff_gratingShearFwd_gbr hf).continuous.comp swapEquiv.continuous).continuousOn
      (fun z hz ↦ hswap_slab z hz))
  have hg_eq_core :
      EqOn (g : P₂ → ℝ) (fun z ↦ ℓ (U (gratingShearFwd f (swapEquiv z)))) S_core :=
    eqOn_of_ae_eq_of_isOpen hS_open g.continuous.continuousOn hφ_cont hg_ae_core
  have hφ_cd1 :
      ContDiffOn ℝ 1 (fun z : P₂ ↦ ℓ (U (gratingShearFwd f (swapEquiv z)))) S_core_opens :=
    (ℓ.contDiff.contDiffOn (s := Set.univ)).comp
      ((hU_cd.of_le (by norm_num)).comp
        ((contDiff_gratingShearFwd_gbr (hf.of_le (by norm_num))).comp
          swapEquiv.toContinuousLinearEquiv.contDiff).contDiffOn
        fun z hz ↦ hswap_slab z hz)
      (fun _ _ ↦ Set.mem_univ _)
  let τ : P₂ := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  have hweak_φ : TauCeti.HasWeakLineDerivOn volume S_core_opens
      (fun z ↦ ℓ (U (gratingShearFwd f (swapEquiv z))))
      (fun z ↦ ℓ (Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q)) (swapEquiv z)))
      τ := by
    have hwf := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      hφ_cd1).hasWeakLineDerivOn τ
    refine hwf.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem hS_open.measurableSet] with z hz
    rw [innerSL_apply_apply, inner_gradient_left]
    have hUΦ_cd : ContDiffOn ℝ 1 (fun q ↦ U (gratingShearFwd f q))
        (swapEquiv '' S_core) :=
      (hU_cd.of_le (by norm_num)).comp
        (contDiff_gratingShearFwd_gbr (hf.of_le (by norm_num))).contDiffOn
        (by rintro _ ⟨w, hw, rfl⟩; exact hswap_slab w hw)
    have hUΦ_open : IsOpen (swapEquiv '' S_core) := swapEquiv.toHomeomorph.isOpenMap _ hS_open
    have hUΦ_diff : DifferentiableAt ℝ (fun q ↦ U (gratingShearFwd f q)) (swapEquiv z) :=
      (hUΦ_cd.contDiffAt (hUΦ_open.mem_nhds ⟨z, hz, rfl⟩)).differentiableAt one_ne_zero
    have hev : (fun y ↦ ℓ (U (gratingShearFwd f (swapEquiv y)))) =
        (ℓ ∘ (fun q ↦ U (gratingShearFwd f q))) ∘ swapEquiv := rfl
    rw [hev, ((ℓ.hasFDerivAt.comp (swapEquiv z) hUΦ_diff.hasFDerivAt).comp z
      swapEquiv.toContinuousLinearEquiv.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    dsimp only [τ]
    rw [swapEquiv_tau, ← Elasticity.planarPartial_def]
  have hdtan_core : TauCeti.W1p.value d_tan =ᵐ[volume.restrict S_core]
      fun z ↦ ℓ (Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q)) (swapEquiv z)) :=
    ((hd_tan_deriv.mono hS_H).congr_ae hU_val_ae).ae_eq hweak_φ
  refine ⟨⟨TauCeti.Wkp.firstOrder 1 W_half, hw0⟩, ⟨d_tan, hd_tan0⟩, g, hg_odd, hg_eq_core,
    ?_, hdtan_core⟩
  simpa only [TauCeti.Wkp.value_firstOrder] using hU_val_ae

/-- **Boundary continuity of the zero extension across the grating profile.**
Let `f` be `C²` and `Λ`-periodic (`Λ > 0`) with `f(x) < h` for all `x`, and let `U` be continuous
on the upper strip `gratingUpperStrip f`, `C²` and Helmholtz `α`-quasi-periodic on
`gratingSlab f h`, and agree a.e. on `gratingCell f Λ h` with `u ∈ QuasiPeriodicGratingH1`.
Then the extension by zero `p ↦ if f (p 0) < p 1 then U p else 0` is continuous on the closed
upper region `{p | f (p 0) ≤ p 1}`. -/
theorem continuousOn_zeroExtension_of_quasiPeriodicGratingH1
    {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ)
    (hfh : ∀ x, f x < h) (α κ : ℝ) (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    {U : EuclideanSpace ℝ (Fin 2) → ℂ} (hU_cd : ContDiffOn ℝ 2 U (gratingSlab f h))
    (hU_cont : ContinuousOn U (gratingUpperStrip f))
    (hU_pde : ∀ p ∈ gratingSlab f h,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingSlab f h,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ if f (p 0) < p 1 then U p else 0)
      {p : EuclideanSpace ℝ (Fin 2) | f (p 0) ≤ p 1} := by
  obtain ⟨s₀, hs₀, hhs₀⟩ := exists_gratingGap_pos hΛ hf.continuous hf_per hfh
  obtain ⟨W_re, W_im, hW_re_val, hW_im_val, hW_zero⟩ :=
    exists_wkp2_shear_fiveCell_of_quasiPeriodicGratingH1 hΛ hf hf_per hs₀ hhs₀ α κ u hU_cd
      hU_pde hU_qp hU_eq
  obtain ⟨χ, M, hχ, -, hχ_one, hχ_cpt, hχ_ts, hM, hχM, hgradχM⟩ := exists_shear_cutoff hΛ hs₀
  obtain ⟨_, _, g_re, hg_re_odd, hg_re_core, -, -⟩ :=
    exists_halfSpace_component_regularity hΛ hf hs₀ hhs₀ hU_cd Complex.reCLM hχ hχ_cpt hχ_ts
      hχ_one hM hχM hgradχM W_re hW_re_val (hW_zero χ hχ hχ_cpt hχ_ts hM
        (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)).1
  obtain ⟨_, _, g_im, hg_im_odd, hg_im_core, -, -⟩ :=
    exists_halfSpace_component_regularity hΛ hf hs₀ hhs₀ hU_cd Complex.imCLM hχ hχ_cpt hχ_ts
      hχ_one hM hχM hgradχM W_im hW_im_val (hW_zero χ hχ hχ_cpt hχ_ts hM
        (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)).2
  let G : P₂ → ℂ := fun z ↦ (g_re z : ℂ) + Complex.I * (g_im z : ℂ)
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp g_re.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp g_im.continuous))
  have hG_zero (x : ℝ) : G (WithLp.toLp 2 ((0 : ℝ), x)) = 0 := by
    have h1 := hg_re_odd (WithLp.toLp 2 ((0 : ℝ), x))
    have h2 := hg_im_odd (WithLp.toLp 2 ((0 : ℝ), x))
    have hρ : TauCeti.normalReflection ℝ 0 (WithLp.toLp 2 ((0 : ℝ), x)) =
        WithLp.toLp 2 ((0 : ℝ), x) :=
      (TauCeti.normalReflection_eq_self_iff 0 _).2 rfl
    rw [hρ] at h1 h2
    have hr0 : g_re (WithLp.toLp 2 ((0 : ℝ), x)) = 0 := by linarith
    have hi0 : g_im (WithLp.toLp 2 ((0 : ℝ), x)) = 0 := by linarith
    simp [G, hr0, hi0]
  have hG_core : ∀ z ∈
      {z : P₂ | 0 < z.fst ∧ z.fst < s₀ / 2 ∧ -Λ / 2 < z.snd ∧ z.snd < 3 * Λ / 2},
      G z = U (gratingShearFwd f (swapEquiv z)) := fun z hz ↦ by
    dsimp only [G]
    rw [hg_re_core z hz, hg_im_core z hz, Complex.reCLM_apply, Complex.imCLM_apply,
      mul_comm Complex.I, Complex.re_add_im]
  let U_ext : E₂ → ℂ := fun p ↦ if f (p 0) < p 1 then U p else 0
  have hU_ext_core : ∀ r : E₂, f (r 0) ≤ r 1 → -Λ / 2 < r 0 → r 0 < 3 * Λ / 2 →
      r 1 - f (r 0) < s₀ / 2 → U_ext r = G (swapEquiv.symm (gratingShearInv f r)) := by
    intro r hr_le hr0_lo hr0_hi hr_s
    have hinv_mk : gratingShearInv f r = Elasticity.planarRealVecMk (r 0) (r 1 - f (r 0)) := by
      ext i; fin_cases i <;> simp [gratingShearInv_apply]
    rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
    · have hz : swapEquiv.symm (gratingShearInv f r) ∈
          {z : P₂ | 0 < z.fst ∧ z.fst < s₀ / 2 ∧ -Λ / 2 < z.snd ∧ z.snd < 3 * Λ / 2} := by
        rw [hinv_mk]
        exact ⟨by simp [hr_lt], by simp [hr_s], by simp [hr0_lo], by simp [hr0_hi]⟩
      rw [hG_core _ hz, swapEquiv.apply_symm_apply, gratingShearFwd_gratingShearInv]
      dsimp only [U_ext]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hr_lt)
    · have h0 : swapEquiv.symm (gratingShearInv f r) = WithLp.toLp 2 ((0 : ℝ), r 0) := by
        rw [hinv_mk]; simp [hr_eq]
      rw [h0, hG_zero]
      dsimp only [U_ext]
      exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (hr_eq.not_lt hlt)
  have hU_qp_int := quasiPeriodic_int_on_gbr (α := α) (S := gratingSlab f h) (fun m q hq ↦ by
    rw [mem_gratingSlab_iff] at hq ⊢; simpa [periodic_intCast_gbr hf_per m (q 0)] using hq) hU_qp
  intro p hp
  rw [Set.mem_ofPred_eq] at hp
  rcases lt_or_eq_of_le hp with hp_lt | hp_eq
  · have hca : ContinuousAt U p :=
      hU_cont.continuousAt ((isOpen_gratingUpperStrip hf.continuous).mem_nhds
        ((mem_gratingUpperStrip_iff).mpr hp_lt))
    have hev : U_ext =ᶠ[𝓝 p] U :=
      Filter.eventually_of_mem ((isOpen_gratingUpperStrip hf.continuous).mem_nhds
        ((mem_gratingUpperStrip_iff).mpr hp_lt))
        fun q hq ↦ ite_eq_left_iff.mpr fun hnot ↦
          False.elim (hnot ((mem_gratingUpperStrip_iff).mp hq))
    exact (hca.congr hev.symm).continuousWithinAt
  · obtain ⟨k, hk⟩ := exists_periodic_shift_mem_Icc_gbr hΛ (p 0)
    let N_p : Set E₂ :=
      {q : E₂ | -Λ / 2 < q 0 - (k : ℝ) * Λ ∧ q 0 - (k : ℝ) * Λ < 3 * Λ / 2 ∧
        q 1 - f (q 0) < s₀ / 2}
    have hNp_open : IsOpen N_p := by
      have h1 := isOpen_lt (continuous_const (y := -Λ / 2))
        ((continuous_coord_gbr 0).sub (continuous_const (y := (k : ℝ) * Λ)))
      have h2 := isOpen_lt ((continuous_coord_gbr 0).sub (continuous_const (y := (k : ℝ) * Λ)))
        (continuous_const (y := 3 * Λ / 2))
      have h3 := isOpen_lt
        ((continuous_coord_gbr 1).sub (hf.continuous.comp (continuous_coord_gbr 0)))
        (continuous_const (y := s₀ / 2))
      convert (h1.inter h2).inter h3 using 1
      ext q; simp [N_p, and_assoc]
    have hpNp : p ∈ N_p := ⟨by linarith [hk.1], by linarith [hk.2], by linarith [hp_eq]⟩
    let c_k : ℂ := Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ))
    let shift : E₂ → E₂ := fun q ↦ q - ((k : ℝ) * Λ) • Elasticity.planarBasis 0
    have hshift_cont : Continuous shift := continuous_id.sub continuous_const
    let Ψ : E₂ → ℂ := fun q ↦ c_k * G (swapEquiv.symm (gratingShearInv f (shift q)))
    have hΨ_cont : Continuous Ψ :=
      continuous_const.mul (hG_cont.comp (swapEquiv.symm.continuous.comp
        ((contDiff_gratingShearInv_gbr hf).continuous.comp hshift_cont)))
    have hEq_nhd : ∀ q ∈ N_p ∩ {q : E₂ | f (q 0) ≤ q 1}, U_ext q = Ψ q := by
      intro q ⟨hqN, hq_le⟩
      rw [Set.mem_ofPred_eq] at hq_le
      let q' : E₂ := shift q
      have hq'0 : q' 0 = q 0 - (k : ℝ) * Λ := by simp [q', shift, Elasticity.planarBasis_apply]
      have hq'1 : q' 1 = q 1 := by simp [q', shift, Elasticity.planarBasis_apply]
      have hfq' : f (q' 0) = f (q 0) := by
        rw [hq'0, ← periodic_intCast_gbr hf_per k (q 0 - (k : ℝ) * Λ), sub_add_cancel]
      have hq'_ext : U_ext q' = G (swapEquiv.symm (gratingShearInv f q')) :=
        hU_ext_core q' (by rw [hfq', hq'1]; exact hq_le)
          (by rw [hq'0]; exact hqN.1) (by rw [hq'0]; exact hqN.2.1)
          (by rw [hfq', hq'1]; exact hqN.2.2)
      dsimp only [Ψ]
      change U_ext q = c_k * G (swapEquiv.symm (gratingShearInv f q'))
      rw [← hq'_ext]
      rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
      · have hq'_slab : q' ∈ gratingSlab f h := (mem_gratingSlab_iff).mpr
          ⟨by rw [hfq', hq'1]; exact hq_lt, by rw [hq'1]; linarith [hqN.2.2, hhs₀ (q 0)]⟩
        have hqp_eq := hU_qp_int k hq'_slab
        rw [show q' + ((k : ℝ) * Λ) • Elasticity.planarBasis 0 = q from sub_add_cancel _ _]
          at hqp_eq
        dsimp only [U_ext]
        rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hq_lt),
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (by rw [hfq', hq'1]; exact hq_lt)), hqp_eq]
      · simp [U_ext, hq_eq, hfq', hq'1]
    have hev_within : U_ext =ᶠ[𝓝[{q : E₂ | f (q 0) ≤ q 1}] p] Ψ :=
      eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem (hNp_open.mem_nhds hpNp)
        fun q hqN hq_le ↦ hEq_nhd q ⟨hqN, hq_le⟩)
    exact (hΨ_cont.continuousWithinAt).congr_of_eventuallyEq hev_within (hEq_nhd p ⟨hpNp, hp⟩)

/-- **Continuous zero-boundary extension on the closed upper grating region.**
Any `C²` `α`-quasi-periodic Helmholtz solution `U` on `gratingUpperStrip f` agreeing a.e. on
`gratingCell f Λ h` with `u ∈ QuasiPeriodicGratingH1` extends continuously by zero to `{y ≥ f(x)}`.
-/
theorem exists_continuousOn_zero_boundary_of_quasiPeriodicGratingH1
    {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ)
    (hfh : ∀ x, f x < h) (α κ : ℝ) (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    {U : EuclideanSpace ℝ (Fin 2) → ℂ} (hU_cd : ContDiffOn ℝ 2 U (gratingUpperStrip f))
    (hU_pde : ∀ p ∈ gratingUpperStrip f,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingUpperStrip f,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p) :
    ∃ U_ext : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContinuousOn U_ext {p : EuclideanSpace ℝ (Fin 2) | f (p 0) ≤ p 1} ∧
      (∀ p ∈ gratingUpperStrip f, U_ext p = U p) ∧
      (∀ x : ℝ, U_ext (Elasticity.planarRealVecMk x (f x)) = 0) := by
  have hsub : gratingSlab f h ⊆ gratingUpperStrip f :=
    fun _ hp ↦ (mem_gratingUpperStrip_iff).mpr (mem_gratingSlab_iff.mp hp).1
  refine ⟨fun p ↦ if f (p 0) < p 1 then U p else 0,
    continuousOn_zeroExtension_of_quasiPeriodicGratingH1 hΛ hf hf_per hfh α κ u
      (hU_cd.mono hsub) hU_cd.continuousOn (fun p hp ↦ hU_pde p (hsub hp))
      (fun p hp ↦ hU_qp p (hsub hp)) hU_eq,
    fun p hp ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ((mem_gratingUpperStrip_iff).mp hp)),
    fun x ↦ ite_eq_right_iff.mpr fun hlt ↦ by simp at hlt⟩

/-! ### 3. Step E: Thin-Strip Poincaré Lemma and Collar Gradient Vanishing -/

private lemma one_dim_poincare_zero_left_gbr {δ : ℝ} {g : ℝ → ℝ} (hδ : 0 ≤ δ)
    (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) :
    ∫ s in Ioo 0 δ, (g s) ^ 2 ≤ δ ^ 2 * ∫ t in Ioo 0 δ, (deriv g t) ^ 2 := by
  have hcd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hint_0δ : IntegrableOn (fun t ↦ (deriv g t) ^ 2) (Ioo 0 δ) volume :=
    (hcd.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ s ∈ Ioo 0 δ, (g s) ^ 2 ≤ δ * ∫ t in Ioo 0 δ, (deriv g t) ^ 2 := fun s hs ↦ by
    have h0s : 0 < s := hs.1
    have hftc : ∫ t in (0 : ℝ)..s, deriv g t = g s := by
      simpa [hg0] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt) (hcd.intervalIntegrable 0 s)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..s, (s * deriv g t - g s) ^ 2 :=
      intervalIntegral.integral_nonneg h0s.le fun _ _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (s * deriv g t - g s) ^ 2) = fun t ↦
        s ^ 2 * (deriv g t) ^ 2 + (-(2 * s * g s) * deriv g t + (g s) ^ 2) := by ext t; ring
    have hi1 : IntervalIntegrable (fun t ↦ s ^ 2 * (deriv g t) ^ 2) volume 0 s :=
      ((hcd.pow 2).intervalIntegrable 0 s).const_mul (s ^ 2)
    have hi2 : IntervalIntegrable (fun t ↦ -(2 * s * g s) * deriv g t) volume 0 s :=
      (hcd.intervalIntegrable 0 s).const_mul (-(2 * s * g s))
    rw [hexp, intervalIntegral.integral_add hi1
        (hi2.add (intervalIntegrable_const (μ := volume))),
      intervalIntegral.integral_add hi2 (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hftc] at hnn
    have hle1 : (g s) ^ 2 ≤ s * ∫ t in (0 : ℝ)..s, (deriv g t) ^ 2 := by nlinarith
    have hmono : ∫ t in (0 : ℝ)..s, (deriv g t) ^ 2 ≤ ∫ t in Ioo 0 δ, (deriv g t) ^ 2 := by
      rw [intervalIntegral.integral_of_le h0s.le]
      exact integral_mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioo_right hs.2) le_rfl)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_0δ
    have hnn_int : 0 ≤ ∫ t in Ioo 0 δ, (deriv g t) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    exact hle1.trans ((mul_le_mul_of_nonneg_left hmono h0s.le).trans
      (mul_le_mul_of_nonneg_right hs.2.le hnn_int))
  have : IsFiniteMeasure (volume.restrict (Ioo 0 δ)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint_le := setIntegral_mono_on
    ((hg.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (integrable_const (μ := volume.restrict (Ioo 0 δ)) _) measurableSet_Ioo hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hδ, sub_zero] at hint_le
  exact hint_le.trans_eq (by ring)

private lemma setIntegral_p2_prod_swap (f : P₂ → ℝ) (S : Set P₂) (A B : Set ℝ)
    (hpre : WithLp.toLp 2 ⁻¹' S = A ×ˢ B)
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f (WithLp.toLp 2 p)) (A ×ˢ B) (volume.prod volume)) :
    ∫ z in S, f z = ∫ x in B, ∫ s in A, f (WithLp.toLp 2 (s, x)) := by
  have h1 := ((WithLp.volume_preserving_toLp ℝ ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding f S).symm
  rw [Measure.volume_eq_prod, hpre] at h1
  have hf_swap : IntegrableOn (fun p : ℝ × ℝ ↦ f (WithLp.toLp 2 p.swap)) (B ×ˢ A)
      (volume.prod volume) := by
    have hmp := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).integrableOn_comp_preimage
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
        (f := fun p : ℝ × ℝ ↦ f (WithLp.toLp 2 p)) (s := A ×ˢ B)
    rw [show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from by ext ⟨x, s⟩; simp [and_comm]] at hmp
    exact hmp.mpr hf
  rw [h1, ← setIntegral_prod_swap A B, setIntegral_prod _ hf_swap]
  rfl

private lemma setIntegral_p2_prod (f : P₂ → ℝ) (S : Set P₂) (A B : Set ℝ)
    (hpre : WithLp.toLp 2 ⁻¹' S = A ×ˢ B)
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f (WithLp.toLp 2 p)) (A ×ˢ B) (volume.prod volume)) :
    ∫ z in S, f z = ∫ s in A, ∫ x in B, f (WithLp.toLp 2 (s, x)) := by
  have h1 := ((WithLp.volume_preserving_toLp ℝ ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding f S).symm
  rw [Measure.volume_eq_prod, hpre] at h1
  exact h1.trans (setIntegral_prod _ hf)

private lemma setIntegral_sq_le_sq_mul_norm_gradient_sq_of_mem_w1p0
    {v : TauCeti.W1p volume halfSpaceP2 2} (hv : v ∈ TauCeti.w1p0Submodule volume halfSpaceP2 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ z in {z : P₂ | 0 < z.fst ∧ z.fst < δ}, (TauCeti.W1p.value v z) ^ 2 ≤
      δ ^ 2 * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
  let S_δ : Set P₂ := {z : P₂ | 0 < z.fst ∧ z.fst < δ}
  have hS_sub : S_δ ⊆ (halfSpaceP2 : Set P₂) :=
    fun z hz ↦ (TauCeti.mem_normalHalfSpace 0 z).mpr hz.1
  have hmeas_le : volume.restrict S_δ ≤ (1 : ENNReal) • volume.restrict (halfSpaceP2 : Set P₂) := by
    rw [one_smul]; exact Measure.restrict_mono hS_sub le_rfl
  let resL := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) (by simp) hmeas_le
  have hval_norm (u : TauCeti.W1p volume halfSpaceP2 2) :
      ∫ z in S_δ, (TauCeti.W1p.value u z) ^ 2 = ‖resL (TauCeti.W1p.value u)‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (by simp) hmeas_le
      (TauCeti.W1p.value u)] with z hz
    rw [hz, Real.norm_eq_abs, sq_abs]
  have hs_closed : IsClosed {u : TauCeti.W1p volume halfSpaceP2 2 |
      ∫ z in S_δ, (TauCeti.W1p.value u z) ^ 2 ≤ δ ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2} := by
    simp_rw [hval_norm]
    have hc1 : Continuous fun u : TauCeti.W1p volume halfSpaceP2 2 ↦
        ‖resL (TauCeti.W1p.value u)‖ ^ 2 :=
      (continuous_pow 2).comp (resL.comp TauCeti.W1p.value).continuous.norm
    have hc2 : Continuous fun u : TauCeti.W1p volume halfSpaceP2 2 ↦
        δ ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 :=
      continuous_const.mul ((continuous_pow 2).comp TauCeti.W1p.gradient.continuous.norm)
    exact isClosed_le hc1 hc2
  refine TauCeti.w1p0Submodule_subset_of_isClosed hs_closed (fun φ ↦ ?_) hv
  let u := TauCeti.W1p.ofTestFunctionₗ volume halfSpaceP2 2 φ
  have hu_val : ∫ z in S_δ, (TauCeti.W1p.value u z) ^ 2 = ∫ z in S_δ, ((φ : P₂ → ℝ) z) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub
      (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := halfSpaceP2) (p := 2) φ)]
      with z hz
    rw [hz]
  have hu_grad : ‖TauCeti.W1p.gradient u‖ ^ 2 =
      ∫ z in halfSpaceP2, ‖∇ (φ : P₂ → ℝ) z‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae ?_
    have hgt := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := halfSpaceP2) 2 φ
    filter_upwards [hgt] with z hz
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hz]
  rw [Set.mem_ofPred_eq, hu_val, hu_grad]
  have he : IsClosedEmbedding (fun p : ℝ × ℝ ↦ WithLp.toLp 2 p) :=
    (WithLp.homeomorphProd 2 ℝ ℝ).symm.isClosedEmbedding
  have hφ_int_prod : Integrable (fun p : ℝ × ℝ ↦ (φ (WithLp.toLp 2 p)) ^ 2)
      (volume.prod volume) :=
    ((φ.continuous.pow 2).comp he.continuous).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)).comp_isClosedEmbedding he)
  have hgrad_cpt : HasCompactSupport (fun z : P₂ ↦ ‖∇ (φ : P₂ → ℝ) z‖ ^ 2) :=
    φ.hasCompactSupport.gradient.comp_left (g := fun w : P₂ ↦ ‖w‖ ^ 2) (by simp)
  have hgrad_int_prod : Integrable (fun p : ℝ × ℝ ↦ ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 p)‖ ^ 2)
      (volume.prod volume) := by
    have hcont : Continuous (fun z : P₂ ↦ ‖∇ (φ : P₂ → ℝ) z‖ ^ 2) :=
      ((φ.contDiff.of_le (by simp)).continuous_gradient one_ne_zero).norm.pow 2
    exact (hcont.comp he.continuous).integrable_of_hasCompactSupport
      (hgrad_cpt.comp_isClosedEmbedding he)
  have hlhs_fub : ∫ z in S_δ, ((φ : P₂ → ℝ) z) ^ 2 =
      ∫ x : ℝ, ∫ s in Ioo 0 δ, ((φ : P₂ → ℝ) (WithLp.toLp 2 (s, x))) ^ 2 := by
    simpa only [Measure.restrict_univ] using setIntegral_p2_prod_swap
      (fun z ↦ ((φ : P₂ → ℝ) z) ^ 2) S_δ (Ioo 0 δ) univ (by ext ⟨s, x⟩; simp [S_δ])
      hφ_int_prod.integrableOn
  have hrhs_fub : ∫ z in halfSpaceP2, ‖∇ (φ : P₂ → ℝ) z‖ ^ 2 =
      ∫ x : ℝ, ∫ t in Ioi 0, ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2 := by
    simpa only [Measure.restrict_univ] using setIntegral_p2_prod_swap
      (fun z ↦ ‖∇ (φ : P₂ → ℝ) z‖ ^ 2) (halfSpaceP2 : Set P₂) (Ioi 0) univ
      (by ext ⟨t, x⟩; simp [TauCeti.mem_normalHalfSpace]) hgrad_int_prod.integrableOn
  rw [hlhs_fub, hrhs_fub, ← integral_const_mul]
  have hpt_x : ∀ x : ℝ, ∫ s in Ioo 0 δ, ((φ : P₂ → ℝ) (WithLp.toLp 2 (s, x))) ^ 2 ≤
      δ ^ 2 * ∫ t in Ioi 0, ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2 := fun x ↦ by
    have hpath : ContDiff ℝ 1 (fun s : ℝ ↦ WithLp.toLp 2 (s, x)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff).comp
        (contDiff_id.prodMk contDiff_const)
    have hgx : ContDiff ℝ 1 (fun s : ℝ ↦ (φ : P₂ → ℝ) (WithLp.toLp 2 (s, x))) :=
      (φ.contDiff.of_le (by simp)).comp hpath
    have hg0 : (φ : P₂ → ℝ) (WithLp.toLp 2 (0, x)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hts ↦
        (TauCeti.mem_normalHalfSpace 0 _).not.2 (lt_irrefl 0) (φ.tsupport_subset hts)
    have hp1 := one_dim_poincare_zero_left_gbr hδ.le hgx hg0
    have hderiv_le : ∀ t : ℝ,
        (deriv (fun s : ℝ ↦ (φ : P₂ → ℝ) (WithLp.toLp 2 (s, x))) t) ^ 2 ≤
          ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2 := fun t ↦ by
      have hp_deriv : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, x))
          (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) t :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      have hd_eq : deriv (fun s : ℝ ↦ (φ : P₂ → ℝ) (WithLp.toLp 2 (s, x))) t =
          ⟪∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x)), WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))⟫_ℝ := by
        have hd' := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt
          |>.comp_hasDerivAt t hp_deriv
        change deriv (⇑φ ∘ fun s : ℝ ↦ WithLp.toLp 2 (s, x)) t = _
        rw [hd'.deriv, inner_gradient_left]
      rw [hd_eq]
      have hν_norm : ‖(WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) : P₂)‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]; norm_num
      have hcs := abs_real_inner_le_norm (∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x)))
        (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
      rw [hν_norm, mul_one] at hcs
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hint_Ioi : IntegrableOn (fun t : ℝ ↦ ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2)
        (Ioi 0) volume := by
      have hc : Continuous (fun t : ℝ ↦ ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2) :=
        (((φ.contDiff.of_le (by simp)).continuous_gradient one_ne_zero).comp
          hpath.continuous).norm.pow 2
      have hex : IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, x)) := he.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft x) (isClosedMap_prodMk_right x))
      exact (hc.integrable_of_hasCompactSupport
        (hgrad_cpt.comp_isClosedEmbedding hex)).integrableOn
    have hstep1 : ∫ t in Ioo 0 δ, (deriv (fun s ↦ (φ : P₂ → ℝ) (WithLp.toLp 2 (s, x))) t) ^ 2 ≤
        ∫ t in Ioo 0 δ, ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2 :=
      setIntegral_mono_on
        (((hgx.continuous_deriv le_rfl).pow 2).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
        (hint_Ioi.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun t _ ↦ hderiv_le t
    have hstep2 : ∫ t in Ioo 0 δ, ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2 ≤
        ∫ t in Ioi 0, ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2 :=
      setIntegral_mono_set hint_Ioi (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ ht ↦ ht.1)
    exact hp1.trans (mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (sq_nonneg δ))
  have hiL : Integrable (fun p : ℝ × ℝ ↦ ((φ : P₂ → ℝ) (WithLp.toLp 2 p)) ^ 2)
      ((volume.restrict (Ioo 0 δ)).prod volume) := by
    have hmp : (volume.restrict (Ioo 0 δ)).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioo 0 δ ×ˢ univ) := by
      rw [← Measure.prod_restrict (Ioo 0 δ) (univ : Set ℝ), Measure.restrict_univ]
    rw [hmp]
    exact hφ_int_prod.integrableOn
  have hiR : Integrable (fun p : ℝ × ℝ ↦ ‖∇ (φ : P₂ → ℝ) (WithLp.toLp 2 p)‖ ^ 2)
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hmp : (volume.restrict (Ioi 0)).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi 0 ×ˢ univ) := by
      rw [← Measure.prod_restrict (Ioi 0) (univ : Set ℝ), Measure.restrict_univ]
    rw [hmp]
    exact hgrad_int_prod.integrableOn
  exact integral_mono hiL.integral_prod_right (hiR.integral_prod_right.const_mul (δ ^ 2)) hpt_x

/-- **Averaged collar gradient vanishing in shear coordinates.**
Let `f` be `C²` and `Λ`-periodic (`Λ > 0`) with `f(x) < h` for all `x`, and let `U` be a `C²`
`α`-quasi-periodic Helmholtz solution on `gratingSlab f h` agreeing a.e. on `gratingCell f Λ h`
with `u ∈ QuasiPeriodicGratingH1`. Then
`δ⁻¹ ∫₀^δ ∫₀^Λ (‖∂_x (U ∘ Φ_f)(x, ε)‖² + ‖U(x, ε + f(x))‖²) dx dε → 0` as `δ → 0⁺`. -/
theorem tendsto_inv_mul_collar_integral_shear_eq_zero
    {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ)
    (hfh : ∀ x, f x < h) (α κ : ℝ) (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    {U : EuclideanSpace ℝ (Fin 2) → ℂ} (hU_cd : ContDiffOn ℝ 2 U (gratingSlab f h))
    (hU_pde : ∀ p ∈ gratingSlab f h,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingSlab f h,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p) :
    Filter.Tendsto
      (fun δ : ℝ ↦ δ⁻¹ * ∫ ε in Set.Ioo 0 δ, ∫ x in Set.Ioo 0 Λ,
        (‖Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q))
            (Elasticity.planarRealVecMk x ε)‖ ^ 2 +
          ‖U (Elasticity.planarRealVecMk x (ε + f x))‖ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨s₀, hs₀, hhs₀⟩ := exists_gratingGap_pos hΛ hf.continuous hf_per hfh
  obtain ⟨W_re, W_im, hW_re_val, hW_im_val, hW_zero⟩ :=
    exists_wkp2_shear_fiveCell_of_quasiPeriodicGratingH1 hΛ hf hf_per hs₀ hhs₀ α κ u hU_cd
      hU_pde hU_qp hU_eq
  obtain ⟨χ, M, hχ, -, hχ_one, hχ_cpt, hχ_ts, hM, hχM, hgradχM⟩ := exists_shear_cutoff hΛ hs₀
  obtain ⟨w_re, dt_re, _, _, _, hw_re_ae, hdt_re_ae⟩ :=
    exists_halfSpace_component_regularity hΛ hf hs₀ hhs₀ hU_cd Complex.reCLM hχ hχ_cpt hχ_ts
      hχ_one hM hχM hgradχM W_re hW_re_val (hW_zero χ hχ hχ_cpt hχ_ts hM
        (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)).1
  obtain ⟨w_im, dt_im, _, _, _, hw_im_ae, hdt_im_ae⟩ :=
    exists_halfSpace_component_regularity hΛ hf hs₀ hhs₀ hU_cd Complex.imCLM hχ hχ_cpt hχ_ts
      hχ_one hM hχM hgradχM W_im hW_im_val (hW_zero χ hχ hχ_cpt hχ_ts hM
        (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)).2
  let C : ℝ := ‖TauCeti.W1p.gradient (w_re : TauCeti.W1p volume halfSpaceP2 2)‖ ^ 2 +
    ‖TauCeti.W1p.gradient (w_im : TauCeti.W1p volume halfSpaceP2 2)‖ ^ 2 +
    ‖TauCeti.W1p.gradient (dt_re : TauCeti.W1p volume halfSpaceP2 2)‖ ^ 2 +
    ‖TauCeti.W1p.gradient (dt_im : TauCeti.W1p volume halfSpaceP2 2)‖ ^ 2
  let S_core : Set P₂ :=
    {z : P₂ | 0 < z.fst ∧ z.fst < s₀ / 2 ∧ -Λ / 2 < z.snd ∧ z.snd < 3 * Λ / 2}
  let G_int : P₂ → ℝ := fun z ↦
    ‖Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q)) (swapEquiv z)‖ ^ 2 +
      ‖U (gratingShearFwd f (swapEquiv z))‖ ^ 2
  let H_val : P₂ → ℝ := fun z ↦
    (TauCeti.W1p.value (dt_re : TauCeti.W1p volume halfSpaceP2 2) z) ^ 2 +
    (TauCeti.W1p.value (dt_im : TauCeti.W1p volume halfSpaceP2 2) z) ^ 2 +
    (TauCeti.W1p.value (w_re : TauCeti.W1p volume halfSpaceP2 2) z) ^ 2 +
    (TauCeti.W1p.value (w_im : TauCeti.W1p volume halfSpaceP2 2) z) ^ 2
  have hGH_core : G_int =ᵐ[volume.restrict S_core] H_val := by
    filter_upwards [hw_re_ae, hw_im_ae, hdt_re_ae, hdt_im_ae] with z hr hi htr hti
    dsimp only [G_int, H_val]
    rw [hr, hi, htr, hti, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have hH_int_half : Integrable H_val (volume.restrict halfSpaceP2) := by
    have hi_sq (v : TauCeti.W1p volume halfSpaceP2 2) :
        Integrable (fun z ↦ (TauCeti.W1p.value v z) ^ 2) (volume.restrict halfSpaceP2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.value v)).integrable_sq
    exact (((hi_sq dt_re).add (hi_sq dt_im)).add (hi_sq w_re)).add (hi_sq w_im)
  have hbound : ∀ δ ∈ Ioo 0 (s₀ / 2),
      0 ≤ δ⁻¹ * ∫ ε in Set.Ioo 0 δ, ∫ x in Set.Ioo 0 Λ,
          (‖Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q))
              (Elasticity.planarRealVecMk x ε)‖ ^ 2 +
            ‖U (Elasticity.planarRealVecMk x (ε + f x))‖ ^ 2) ∧
      δ⁻¹ * ∫ ε in Set.Ioo 0 δ, ∫ x in Set.Ioo 0 Λ,
          (‖Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q))
              (Elasticity.planarRealVecMk x ε)‖ ^ 2 +
            ‖U (Elasticity.planarRealVecMk x (ε + f x))‖ ^ 2) ≤ C * δ := by
    intro δ ⟨hδ_pos, hδ_lt⟩
    let S_δΛ : Set P₂ := {z : P₂ | 0 < z.fst ∧ z.fst < δ ∧ 0 < z.snd ∧ z.snd < Λ}
    let S_δ : Set P₂ := {z : P₂ | 0 < z.fst ∧ z.fst < δ}
    have hS_δΛ_core : S_δΛ ⊆ S_core := fun z hz ↦
      ⟨hz.1, hz.2.1.trans hδ_lt, by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
    have hS_δΛ_δ : S_δΛ ⊆ S_δ := fun z hz ↦ ⟨hz.1, hz.2.1⟩
    have hS_δ_H : S_δ ⊆ (halfSpaceP2 : Set P₂) :=
      fun z hz ↦ (TauCeti.mem_normalHalfSpace 0 z).mpr hz.1
    have hG_int_δΛ : IntegrableOn G_int S_δΛ volume :=
      (IntegrableOn.mono_set hH_int_half (hS_δΛ_δ.trans hS_δ_H)).congr_fun_ae
        (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hS_δΛ_core hGH_core))
    have hpre_δΛ : WithLp.toLp 2 ⁻¹' S_δΛ = Ioo 0 δ ×ˢ Ioo 0 Λ := by
      ext ⟨ε, x⟩; simp [S_δΛ, and_assoc]
    have hG_prod : IntegrableOn (fun p : ℝ × ℝ ↦ G_int (WithLp.toLp 2 p))
        (Ioo 0 δ ×ˢ Ioo 0 Λ) (volume.prod volume) := by
      have hi := (WithLp.volume_preserving_toLp ℝ ℝ).integrableOn_comp_preimage
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding (f := G_int) (s := S_δΛ)
      rw [Measure.volume_eq_prod, hpre_δΛ] at hi
      exact hi.mpr hG_int_δΛ
    have hiter : ∫ z in S_δΛ, G_int z = ∫ ε in Ioo 0 δ, ∫ x in Ioo 0 Λ,
        (‖Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q))
            (Elasticity.planarRealVecMk x ε)‖ ^ 2 +
          ‖U (Elasticity.planarRealVecMk x (ε + f x))‖ ^ 2) := by
      rw [setIntegral_p2_prod G_int S_δΛ (Ioo 0 δ) (Ioo 0 Λ) hpre_δΛ hG_prod]
      refine setIntegral_congr_fun measurableSet_Ioo fun ε _ ↦
        setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      have hvec : gratingShearFwd f (Elasticity.planarRealVecMk x ε) =
          Elasticity.planarRealVecMk x (ε + f x) := by
        ext i; fin_cases i <;> simp [gratingShearFwd_apply]
      simp [G_int, -gratingShearFwd_apply, hvec]
    have h_le_H : ∫ z in S_δΛ, G_int z ≤ ∫ z in S_δ, H_val z := by
      rw [setIntegral_congr_ae (isOpen_box_p2 0 δ 0 Λ).measurableSet
        ((ae_restrict_iff' (isOpen_box_p2 0 δ 0 Λ).measurableSet).mp
          (ae_restrict_of_ae_restrict_of_subset hS_δΛ_core hGH_core))]
      exact setIntegral_mono_set (IntegrableOn.mono_set hH_int_half hS_δ_H)
        (Eventually.of_forall fun z ↦ by dsimp only [H_val]; positivity)
        (Eventually.of_forall hS_δΛ_δ)
    have hS_δ_split : ∫ z in S_δ, H_val z =
        (∫ z in S_δ, (TauCeti.W1p.value (dt_re : TauCeti.W1p volume halfSpaceP2 2) z) ^ 2) +
        (∫ z in S_δ, (TauCeti.W1p.value (dt_im : TauCeti.W1p volume halfSpaceP2 2) z) ^ 2) +
        (∫ z in S_δ, (TauCeti.W1p.value (w_re : TauCeti.W1p volume halfSpaceP2 2) z) ^ 2) +
        (∫ z in S_δ, (TauCeti.W1p.value (w_im : TauCeti.W1p volume halfSpaceP2 2) z) ^ 2) := by
      have hi_δ (v : TauCeti.W1p volume halfSpaceP2 2) :
          IntegrableOn (fun z ↦ (TauCeti.W1p.value v z) ^ 2) S_δ volume := by
        have hi : Integrable (fun z ↦ (TauCeti.W1p.value v z) ^ 2)
            (volume.restrict (halfSpaceP2 : Set P₂)) := by
          simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (TauCeti.W1p.value v)).integrable_sq
        exact IntegrableOn.mono_set hi hS_δ_H
      have h12 := (hi_δ dt_re).add (hi_δ dt_im)
      have h123 := h12.add (hi_δ w_re)
      have ha1 := integral_add h123 (hi_δ w_im)
      have ha2 := integral_add h12 (hi_δ w_re)
      have ha3 := integral_add (hi_δ dt_re) (hi_δ dt_im)
      simp only [Pi.add_apply] at ha1 ha2 ha3
      dsimp only [H_val]
      linarith
    have hpoinc : ∫ z in S_δ, H_val z ≤ C * δ ^ 2 := by
      rw [hS_δ_split]
      have p1 := setIntegral_sq_le_sq_mul_norm_gradient_sq_of_mem_w1p0 dt_re.property hδ_pos
      have p2 := setIntegral_sq_le_sq_mul_norm_gradient_sq_of_mem_w1p0 dt_im.property hδ_pos
      have p3 := setIntegral_sq_le_sq_mul_norm_gradient_sq_of_mem_w1p0 w_re.property hδ_pos
      have p4 := setIntegral_sq_le_sq_mul_norm_gradient_sq_of_mem_w1p0 w_im.property hδ_pos
      dsimp only [C]; linarith
    have hnn_int : 0 ≤ ∫ ε in Set.Ioo 0 δ, ∫ x in Set.Ioo 0 Λ,
        (‖Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q))
            (Elasticity.planarRealVecMk x ε)‖ ^ 2 +
          ‖U (Elasticity.planarRealVecMk x (ε + f x))‖ ^ 2) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
    refine ⟨mul_nonneg (inv_nonneg.mpr hδ_pos.le) hnn_int, ?_⟩
    rw [← hiter]
    have hle1 := mul_le_mul_of_nonneg_left (h_le_H.trans hpoinc) (inv_nonneg.mpr hδ_pos.le)
    refine hle1.trans_eq ?_
    field_simp [hδ_pos.ne']
  have hev_mem : Ioo 0 (s₀ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun δ : ℝ ↦ C * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) from by
      simpa using ((tendsto_const_nhds (x := C)).mul (continuous_id.tendsto (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (Filter.eventually_of_mem hev_mem fun δ hδ ↦ (hbound δ hδ).1)
    (Filter.eventually_of_mem hev_mem fun δ hδ ↦ (hbound δ hδ).2)

end PeriodicGrating

end
