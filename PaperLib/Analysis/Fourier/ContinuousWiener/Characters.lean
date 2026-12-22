module

public import PaperLib.Analysis.Fourier.ContinuousWiener.Algebra
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
public import TauCeti.Analysis.Normed.Algebra.Unitization.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

/-!
# Characters and Holomorphic Functional Calculus for Continuous $L^1(V)$ Convolution Algebras

For any finite-dimensional real inner-product space `V`, this module classifies all complex algebra
homomorphisms (Gelfand characters) of the unital Banach algebra
`WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))`, proves automatic $\star$-preservation and
injectivity of the Fourier character embedding, identifies the Banach-algebra spectrum
`spectrum ℂ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a)` with
`Set.range (Real.fourierTransformC₀ a) ∪ {0}`, and deduces the $0$-preserving holomorphic
Wiener--Lévy theorem in the continuous Wiener algebra `Real.wienerSubalgebra V`.

## Main declarations

* `Real.unitizationInfChar`, `Real.unitizationFourierChar`,
  `Real.unitizationFourierChar_injective`: the character at infinity and Fourier characters on
  `WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))`.
* `Real.continuous_add_character_eq_fourierChar`: characterization of continuous bounded additive
  characters on `V` as inner-product Fourier characters `x ↦ 𝐞 (-⟪x, ξ⟫)`.
* `Real.existsUnique_unitization_algHom`, `Real.existsUnique_l1Conv_nonUnitalAlgHom`,
  `Real.unitization_algHom_map_star`: complete Gelfand character classification on
  `WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))` and automatic involution preservation.
* `Real.spectrum_unitizationInrL`, `Real.isClosed_range_fourierTransformC₀_union_zero`:
  characterization of the unitization spectrum as `Set.range (Real.fourierTransformC₀ a) ∪ {0}`.
* `Real.exists_l1Conv_fourierTransformC₀_comp_of_holomorphic`,
  `Real.exists_mem_wienerSubalgebra_holomorphic_comp`, `Real.wienerSubalgebra_holomorphicCalculus`:
  the $0$-preserving continuous Wiener--Lévy theorem for `W₀(V)`.
* `Real.expNegNormSqL1`, `Real.fourierTransformC₀_expNegNormSqL1`,
  `Real.expNegNormSqL1_fourier_pos`, `Real.expNegNormSq_inv_sub_one_mem_wienerSubalgebra`:
  explicit positive witness of a holomorphic inverse transform in `W₀(V)`.

## References

* E. Liflyand, A. Mirotin, *Algebras of Hausdorff Operators on the Real Line*, arXiv:2306.14000
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace ZeroAtInfty

namespace Real

open MeasureTheory

section UnitizationCharacters

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem norm_algHom_le_of_unitization
    {φ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ}
    (u : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))) : ‖φ u‖ ≤ ‖u‖ :=
  by simpa [Metric.mem_closedBall] using
    spectrum.subset_closedBall_norm u (AlgHom.apply_mem_spectrum φ u)

variable (V) in
/-- The character at infinity on `WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))`, mapping
`(c, a) ↦ c` and annihilating `L1ConvStarAlgebra V`. -/
def unitizationInfChar : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ where
  toFun u := (WithLp.ofLp u).fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem unitizationInfChar_apply (u : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))) :
    unitizationInfChar V u = (WithLp.ofLp u).fst := (rfl)

theorem unitizationInfChar_unitizationInrL (a : L1ConvStarAlgebra V) :
    unitizationInfChar V (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a) = 0 := by
  rw [unitizationInfChar_apply, WithLp.unitizationInrL_apply]
  rfl

/-- Continuity of `Real.unitizationInfChar V`. -/
@[continuity]
theorem continuous_unitizationInfChar : Continuous (unitizationInfChar V) :=
  AddMonoidHomClass.continuous_of_bound (unitizationInfChar V) 1 fun u ↦ by
    simpa only [one_mul] using norm_algHom_le_of_unitization (φ := unitizationInfChar V) u

/-- `Real.unitizationInfChar V` preserves the unitized involution. -/
theorem unitizationInfChar_star (u : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))) :
    unitizationInfChar V (WithLp.toLp 1 (star (WithLp.ofLp u))) =
      star (unitizationInfChar V u) := by
  simp [unitizationInfChar_apply, Unitization.fst_star]

/-- The Fourier character at `ξ : V` on `WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))`, sending
`(c, a) ↦ c + fourierTransformC₀ a ξ`. -/
def unitizationFourierChar (ξ : V) : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ where
  toFun u := (WithLp.ofLp u).fst + fourierTransformC₀ (WithLp.ofLp u).snd ξ
  map_one' := by simp
  map_mul' u v := by
    have hsmul1 :
        fourierTransformC₀ ((WithLp.ofLp u).fst • (WithLp.ofLp v).snd) ξ =
          (WithLp.ofLp u).fst * fourierTransformC₀ (WithLp.ofLp v).snd ξ := by
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hsmul2 :
        fourierTransformC₀ ((WithLp.ofLp v).fst • (WithLp.ofLp u).snd) ξ =
          (WithLp.ofLp v).fst * fourierTransformC₀ (WithLp.ofLp u).snd ξ := by
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [WithLp.unitization_mul, Unitization.fst_mul, Unitization.snd_mul, map_add, map_mul,
      FunLike.coe_add, Pi.add_apply, _root_.mul_apply, hsmul1, hsmul2]
    ring
  map_zero' := by simp
  map_add' u v := by
    simp only [WithLp.ofLp_add, Unitization.fst_add, Unitization.snd_add, map_add,
      FunLike.coe_add, Pi.add_apply]
    ring
  commutes' c := by
    simp only [WithLp.unitization_algebraMap, Unitization.algebraMap_eq_inl,
      Unitization.fst_inl, Unitization.snd_inl, map_zero, zero_apply, add_zero,
      Algebra.algebraMap_self_apply]

@[simp]
theorem unitizationFourierChar_apply (ξ : V)
    (u : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))) :
    unitizationFourierChar ξ u = (WithLp.ofLp u).fst + fourierTransformC₀ (WithLp.ofLp u).snd ξ :=
  (rfl)

theorem unitizationFourierChar_unitizationInrL (ξ : V) (a : L1ConvStarAlgebra V) :
    unitizationFourierChar ξ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a) =
      fourierTransformC₀ a ξ := by
  simp [WithLp.unitizationInrL_apply]

/-- Continuity of `Real.unitizationFourierChar ξ`. -/
@[continuity]
theorem continuous_unitizationFourierChar (ξ : V) : Continuous (unitizationFourierChar ξ) :=
  AddMonoidHomClass.continuous_of_bound (unitizationFourierChar ξ) 1 fun u ↦ by
    simpa only [one_mul] using norm_algHom_le_of_unitization (φ := unitizationFourierChar ξ) u

/-- `Real.unitizationFourierChar ξ` preserves the unitized involution. -/
theorem unitizationFourierChar_star (ξ : V) (u : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))) :
    unitizationFourierChar ξ (WithLp.toLp 1 (star (WithLp.ofLp u))) =
      star (unitizationFourierChar ξ u) := by
  simp [Unitization.fst_star, Unitization.snd_star, map_star]

/-- Every Fourier character `unitizationFourierChar ξ` differs from `unitizationInfChar V`. -/
theorem unitizationFourierChar_ne_unitizationInfChar (ξ : V) :
    unitizationFourierChar ξ ≠ unitizationInfChar V := by
  intro heq
  let gFun : V → ℂ := fun v ↦ (𝐞 ⟪v, ξ⟫ : ℂ) * Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2)
  have hgInt : Integrable gFun := by
    have hg0 : Integrable (fun v : V ↦ Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2)) :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (1 : ℂ)) (by simp) 0 (0 : V)).congr
        (ae_of_all _ fun v ↦ by simp)
    refine hg0.mono (AEStronglyMeasurable.mul
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).subtypeVal
        |>.aestronglyMeasurable) hg0.aestronglyMeasurable) ?_
    refine ae_of_all _ fun v ↦ ?_
    rw [norm_mul, Circle.norm_coe, one_mul]
  let g : L1ConvStarAlgebra V := L1ConvStarAlgebra.ofIntegrable gFun hgInt
  have hval := congrArg (fun φ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ ↦
    φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) g)) heq
  rw [unitizationFourierChar_unitizationInrL, unitizationInfChar_unitizationInrL,
    fourierTransformC₀_ofIntegrable_apply] at hval
  have hFT : 𝓕 gFun ξ = ∫ v : V, Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [gFun, Circle.smul_def, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  have hgauss : ∫ v : V, Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2) =
      (Real.pi : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) := by
    have h0 := fourier_gaussian_innerProductSpace (b := (1 : ℂ)) (V := V) (by simp) 0
    simpa [Real.fourier_eq] using h0
  rw [hFT, hgauss] at hval
  have hne : ((Real.pi : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  exact hne hval

/-- The Fourier characters `unitizationFourierChar ξ` separate points of `V`. -/
theorem unitizationFourierChar_injective :
    Function.Injective (unitizationFourierChar (V := V)) := by
  intro ξ₁ ξ₂ heq
  by_contra hne
  let gFun : V → ℂ := fun v ↦ (𝐞 ⟪v, ξ₁⟫ : ℂ) * Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2)
  have hgInt : Integrable gFun := by
    have hg0 : Integrable (fun v : V ↦ Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2)) :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (1 : ℂ)) (by simp) 0 (0 : V)).congr
        (ae_of_all _ fun v ↦ by simp)
    refine hg0.mono (AEStronglyMeasurable.mul
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).subtypeVal
        |>.aestronglyMeasurable) hg0.aestronglyMeasurable) ?_
    refine ae_of_all _ fun v ↦ ?_
    rw [norm_mul, Circle.norm_coe, one_mul]
  let g : L1ConvStarAlgebra V := L1ConvStarAlgebra.ofIntegrable gFun hgInt
  have hval := congrArg (fun φ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ ↦
    φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) g)) heq
  rw [unitizationFourierChar_unitizationInrL, unitizationFourierChar_unitizationInrL,
    fourierTransformC₀_ofIntegrable_apply, fourierTransformC₀_ofIntegrable_apply] at hval
  have hshift (ξ : V) :
      𝓕 gFun ξ = 𝓕 (fun v : V ↦ Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2)) (ξ - ξ₁) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hadd : -⟪v, ξ⟫ + ⟪v, ξ₁⟫ = -⟪v, ξ - ξ₁⟫ := by
      rw [inner_sub_right]
      ring
    simp only [gFun, Circle.smul_def, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, hadd]
  rw [hshift ξ₁, hshift ξ₂, sub_self,
    fourier_gaussian_innerProductSpace (b := (1 : ℂ)) (by simp) 0,
    fourier_gaussian_innerProductSpace (b := (1 : ℂ)) (by simp) (ξ₂ - ξ₁)] at hval
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hval
  simp only [div_one, norm_mul, Complex.norm_exp] at hnorm
  have hpos_norm : 0 < ‖(Real.pi : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2)‖ :=
    norm_pos_iff.2 (Complex.cpow_ne_zero_iff.2
      (Or.inl (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)))
  have hexp0 : (-Real.pi ^ 2 * (‖(0 : V)‖ : ℂ) ^ 2).re = 0 := by simp
  have hexp_eq : (-Real.pi ^ 2 * (‖ξ₂ - ξ₁‖ : ℂ) ^ 2).re = 0 := by
    have h1 := mul_left_cancel₀ hpos_norm.ne' hnorm
    rw [hexp0, Real.exp_zero] at h1
    simpa only [div_one, Real.exp_eq_one_iff] using h1.symm
  have hre : (-Real.pi ^ 2 * (‖ξ₂ - ξ₁‖ : ℂ) ^ 2).re = -(Real.pi ^ 2 * ‖ξ₂ - ξ₁‖ ^ 2) := by
    have heq' : (-Real.pi ^ 2 * (‖ξ₂ - ξ₁‖ : ℂ) ^ 2) =
        ((-(Real.pi ^ 2 * ‖ξ₂ - ξ₁‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq', Complex.ofReal_re]
  rw [hre] at hexp_eq
  have hdist : 0 < ‖ξ₂ - ξ₁‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  nlinarith [sq_pos_of_pos Real.pi_pos, sq_pos_of_pos hdist]

end UnitizationCharacters

section AdditiveCharacters

private theorem continuous_real_add_character_eq_fourierChar {χ : ℝ → ℂ} (hcont : Continuous χ)
    (h0 : χ 0 = 1) (hadd : ∀ x y : ℝ, χ (x + y) = χ x * χ y) (hnorm : ∀ x : ℝ, ‖χ x‖ = 1) :
    ∃ s : ℝ, ∀ x : ℝ, χ x = (𝐞 (-x * s) : ℂ) := by
  have hball : ∀ᶠ t : ℝ in 𝓝 0, χ t ∈ Metric.ball (1 : ℂ) (1 / 2) :=
    hcont.continuousAt.tendsto (h0 ▸ Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hball
  let r : ℝ := min (δ / 2) (1 / 2)
  have hrpos : 0 < r := lt_min (half_pos hδpos) (by norm_num)
  have hre_ge : ∀ t ∈ Set.Icc 0 r, (1 / 2 : ℝ) ≤ (χ t).re := by
    intro t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos))
    have hχt : ‖χ t - 1‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hδball hdist
    have hre_diff : 1 - (χ t).re ≤ ‖χ t - 1‖ := by
      calc
        1 - (χ t).re = (1 - χ t).re := by simp
        _ ≤ |(1 - χ t).re| := le_abs_self _
        _ ≤ ‖1 - χ t‖ := Complex.abs_re_le_norm _
        _ = ‖χ t - 1‖ := norm_sub_rev _ _
    linarith
  let I : ℂ := ∫ t in (0 : ℝ)..r, χ t
  have hIre : 0 < I.re := by
    have hint_chi : IntervalIntegrable χ volume 0 r := hcont.intervalIntegrable 0 r
    have hre_int : I.re = ∫ t in (0 : ℝ)..r, (χ t).re := by
      simpa only [I, Function.comp_def, Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm hint_chi).symm
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 r :=
      continuous_const.intervalIntegrable 0 r
    have hmono := intervalIntegral.integral_mono_on hrpos.le hconst_int
      (Complex.continuous_re.comp hcont |>.intervalIntegrable 0 r) hre_ge
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hpos : 0 < r * (1 / 2) := mul_pos hrpos (by norm_num)
    change r * (1 / 2) ≤ ∫ t in (0 : ℝ)..r, (χ t).re at hmono
    linarith [hmono, hre_int]
  have hIne : I ≠ 0 := fun hI0 ↦ by simp [hI0] at hIre
  let c : ℂ := (χ r - 1) / I
  have hderiv : ∀ x : ℝ, HasDerivAt χ (c * χ x) x := by
    intro x
    let F : ℝ → ℂ := fun y ↦ ∫ u in (0 : ℝ)..y, χ u
    have hF : ∀ y : ℝ, HasDerivAt F (χ y) y := fun y ↦
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hFr : HasDerivAt (fun y : ℝ ↦ F (y + r) - F y) (χ (x + r) - χ x) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y + r) 1 x := (hasDerivAt_id' x).add_const r
      have h1 : HasDerivAt (fun y : ℝ ↦ F (y + r)) (χ (x + r)) x := by
        simpa only [Function.comp_def, one_smul] using (hF (x + r)).scomp x hlin
      exact h1.sub (hF x)
    have hFeq : (fun y : ℝ ↦ F (y + r) - F y) = fun y : ℝ ↦ I * χ y := by
      ext y
      have hsub := intervalIntegral.integral_interval_sub_left
        (μ := volume) (a := (0 : ℝ)) (b := y + r) (c := y) (f := χ)
        (hcont.intervalIntegrable 0 (y + r)) (hcont.intervalIntegrable 0 y)
      have hshift : ∫ u in y..(y + r), χ u = ∫ t in (0 : ℝ)..r, χ (t + y) := by
        simp [zero_add, add_comm r y]
      rw [show F (y + r) - F y = ∫ u in y..(y + r), χ u from hsub, hshift]
      calc
        ∫ t in (0 : ℝ)..r, χ (t + y) = ∫ t in (0 : ℝ)..r, χ t * χ y :=
          intervalIntegral.integral_congr fun t _ ↦ hadd t y
        _ = (∫ t in (0 : ℝ)..r, χ t) * χ y := intervalIntegral.integral_mul_const _ _
        _ = I * χ y := rfl
    rw [hFeq] at hFr
    have hmul : HasDerivAt χ (I⁻¹ * (χ (x + r) - χ x)) x :=
      (hFr.const_mul I⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ hIne, one_mul])
    refine hmul.congr_deriv ?_
    rw [hadd x r, mul_comm (χ x) (χ r)]
    have : χ r * χ x - χ x = (χ r - 1) * χ x := by ring
    dsimp only [c]
    rw [this, div_eq_mul_inv]
    ring
  let g : ℝ → ℂ := fun x ↦ χ x * Complex.exp (-c * (x : ℂ))
  have hexpDeriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ)))
        ((-c) * Complex.exp (-c * (x : ℂ))) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -c * (t : ℂ)) (-c) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (-c))
    simpa [mul_comm] using hlin.cexp
  have hgderiv : ∀ x : ℝ, deriv g x = 0 := fun x ↦ by
    have hg' := (hderiv x).mul (hexpDeriv x)
    refine hg'.deriv.trans ?_
    ring
  have hgdiff : Differentiable ℝ g := fun x ↦ ((hderiv x).mul (hexpDeriv x)).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hgdiff hgderiv
  have hχeq : ∀ x : ℝ, χ x = Complex.exp (c * (x : ℂ)) := fun x ↦ by
    have hgx := hconst x 0
    simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h0, mul_one] at hgx
    have hmul := congrArg (· * Complex.exp (c * (x : ℂ))) hgx
    simpa [mul_assoc, ← Complex.exp_add] using hmul
  have hcre : c.re = 0 := by
    have hn1 := hnorm 1
    rw [hχeq 1, Complex.ofReal_one, mul_one, Complex.norm_exp, Real.exp_eq_one_iff] at hn1
    exact hn1
  have hc_eq : c = (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hcre]
  refine ⟨-c.im / (2 * Real.pi), fun x ↦ ?_⟩
  rw [hχeq x, Real.fourierChar_apply]
  congr 1
  calc
    c * (x : ℂ) = ((c.im : ℂ) * Complex.I) * (x : ℂ) := by
      conv_lhs => rw [hc_eq]
    _ = ((c.im * x : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul]
      ring
    _ = ((2 * Real.pi * (-x * (-c.im / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I := by
      congr 2
      field_simp [Real.pi_ne_zero]

private theorem circle_coe_prod {ι : Type*} (S : Finset ι) (f : ι → Circle) :
    (∏ i ∈ S, (f i : ℂ)) = ((∏ i ∈ S, f i : Circle) : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, Circle.coe_mul]

private theorem fourierChar_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    𝐞 (∑ i ∈ S, f i) = ∏ i ∈ S, 𝐞 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every continuous bounded additive character `χ : V → ℂ` (satisfying `χ 0 = 1`,
`χ (x + y) = χ x * χ y`, and `∀ x, ‖χ x‖ = 1`) is given by `x ↦ 𝐞 (-⟪x, ξ⟫)` for a unique
frequency `ξ : V`. -/
theorem continuous_add_character_eq_fourierChar {χ : V → ℂ} (hcont : Continuous χ)
    (h0 : χ 0 = 1) (hadd : ∀ x y : V, χ (x + y) = χ x * χ y) (hnorm : ∀ x : V, ‖χ x‖ = 1) :
    ∃! ξ : V, ∀ x : V, χ x = (𝐞 (-⟪x, ξ⟫) : ℂ) := by
  let b := stdOrthonormalBasis ℝ V
  have hcoord : ∀ i : Fin (Module.finrank ℝ V),
      ∃ s : ℝ, ∀ t : ℝ, χ (t • b i) = (𝐞 (-t * s) : ℂ) := fun i ↦
    continuous_real_add_character_eq_fourierChar
      (hcont.comp (continuous_id.smul continuous_const)) (by simp [h0])
      (fun t₁ t₂ ↦ by rw [add_smul, hadd]) (fun t ↦ hnorm _)
  choose s hs using hcoord
  let ξ : V := ∑ i : Fin (Module.finrank ℝ V), s i • b i
  have hsum_χ : ∀ (S : Finset (Fin (Module.finrank ℝ V))) (f : Fin (Module.finrank ℝ V) → V),
      χ (∑ i ∈ S, f i) = ∏ i ∈ S, χ (f i) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | insert i S hi ih => rw [Finset.sum_insert hi, hadd, ih, Finset.prod_insert hi]
  have hchi_eq (x : V) : χ x = (𝐞 (-⟪x, ξ⟫) : ℂ) := by
    have hrepr : ∑ i : Fin (Module.finrank ℝ V), ⟪x, b i⟫ • b i = x := by
      simpa only [real_inner_comm] using b.sum_repr' x
    calc
      χ x = χ (∑ i : Fin (Module.finrank ℝ V), ⟪x, b i⟫ • b i) := by rw [hrepr]
      _ = ∏ i : Fin (Module.finrank ℝ V), χ (⟪x, b i⟫ • b i) :=
          hsum_χ Finset.univ (fun i ↦ ⟪x, b i⟫ • b i)
      _ = ∏ i : Fin (Module.finrank ℝ V), (𝐞 (-⟪x, b i⟫ * s i) : ℂ) :=
          Finset.prod_congr rfl fun i _ ↦ hs i ⟪x, b i⟫
      _ = ((∏ i : Fin (Module.finrank ℝ V), 𝐞 (-⟪x, b i⟫ * s i) : Circle) : ℂ) :=
          circle_coe_prod Finset.univ _
      _ = (𝐞 (∑ i : Fin (Module.finrank ℝ V), (-⟪x, b i⟫ * s i)) : ℂ) := by
          rw [fourierChar_sum]
      _ = (𝐞 (-⟪x, ξ⟫) : ℂ) := by
          congr 2
          simp only [ξ, inner_sum, inner_smul_right]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  refine ⟨ξ, hchi_eq, fun ξ' hξ' ↦ ?_⟩
  have hline : ∀ t : ℝ,
      Complex.exp ((2 * Real.pi * (-t * ‖ξ - ξ'‖ ^ 2)) * Complex.I) = 1 := fun t ↦ by
    have h1 := hξ' (t • (ξ - ξ'))
    have hsame : χ (t • (ξ - ξ')) = (𝐞 (-⟪t • (ξ - ξ'), ξ⟫) : ℂ) := hchi_eq _
    have heq : (𝐞 (-⟪t • (ξ - ξ'), ξ⟫) : ℂ) = (𝐞 (-⟪t • (ξ - ξ'), ξ'⟫) : ℂ) :=
      hsame.symm.trans h1
    have hdiff : -⟪t • (ξ - ξ'), ξ⟫ + ⟪t • (ξ - ξ'), ξ'⟫ = -t * ‖ξ - ξ'‖ ^ 2 := by
      calc
        -⟪t • (ξ - ξ'), ξ⟫ + ⟪t • (ξ - ξ'), ξ'⟫
            = -(⟪t • (ξ - ξ'), ξ⟫ - ⟪t • (ξ - ξ'), ξ'⟫) := by ring
        _ = -⟪t • (ξ - ξ'), ξ - ξ'⟫ := by rw [inner_sub_right]
        _ = -(t * ⟪ξ - ξ', ξ - ξ'⟫) := by rw [real_inner_smul_left]
        _ = -t * ‖ξ - ξ'‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
    have heq_exp : (𝐞 (-⟪t • (ξ - ξ'), ξ⟫) : ℂ) * (𝐞 ⟪t • (ξ - ξ'), ξ'⟫ : ℂ) =
        Complex.exp ((2 * Real.pi * (-t * ‖ξ - ξ'‖ ^ 2)) * Complex.I) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, hdiff, Real.fourierChar_apply]
      congr 1
      push_cast
      rfl
    calc
      Complex.exp ((2 * Real.pi * (-t * ‖ξ - ξ'‖ ^ 2)) * Complex.I)
          = (𝐞 (-⟪t • (ξ - ξ'), ξ⟫) : ℂ) * (𝐞 ⟪t • (ξ - ξ'), ξ'⟫ : ℂ) := heq_exp.symm
      _ = (𝐞 (-⟪t • (ξ - ξ'), ξ'⟫) : ℂ) * (𝐞 ⟪t • (ξ - ξ'), ξ'⟫ : ℂ) := by rw [heq]
      _ = (𝐞 (-⟪t • (ξ - ξ'), ξ'⟫ + ⟪t • (ξ - ξ'), ξ'⟫) : ℂ) := by
          rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      _ = 1 := by simp
  have hderiv0 :
      HasDerivAt (fun t : ℝ ↦ Complex.exp ((2 * Real.pi * (-t * ‖ξ - ξ'‖ ^ 2)) * Complex.I))
        (((-2 * (Real.pi : ℂ) * ‖ξ - ξ'‖ ^ 2) * Complex.I) * 1) 0 := by
    have harg : HasDerivAt
        (fun t : ℝ ↦ (2 * (Real.pi : ℂ) * (-(t : ℂ) * (‖ξ - ξ'‖ : ℂ) ^ 2)) * Complex.I)
        ((-2 * (Real.pi : ℂ) * (‖ξ - ξ'‖ : ℂ) ^ 2) * Complex.I) 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
      have hlin := ((hid.const_mul (-(2 * (Real.pi : ℂ) * (‖ξ - ξ'‖ : ℂ) ^ 2))).mul_const
        Complex.I)
      convert hlin using 1
      · funext t
        ring
      · ring
    simpa [mul_one] using harg.cexp
  have hconst0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) 0 0 := hasDerivAt_const 0 1
  have hderiv_eq :=
    (hderiv0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hline t).symm)).unique hconst0
  have hnorm0 : ‖ξ - ξ'‖ = 0 := by
    have hre_cast : ((-2 * (Real.pi : ℂ) * (‖ξ - ξ'‖ : ℂ) ^ 2) * Complex.I * 1).im =
        -2 * Real.pi * ‖ξ - ξ'‖ ^ 2 := by
      have hc : (-2 * (Real.pi : ℂ) * (‖ξ - ξ'‖ : ℂ) ^ 2) =
          ((-2 * Real.pi * ‖ξ - ξ'‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [mul_one, hc, Complex.mul_I_im, Complex.ofReal_re]
    have him : -2 * Real.pi * ‖ξ - ξ'‖ ^ 2 = 0 := by
      simpa only [hre_cast, Complex.zero_im] using congrArg Complex.im hderiv_eq
    by_contra hnz
    have hpos : 0 < ‖ξ - ξ'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz)
    nlinarith [Real.pi_pos, sq_pos_of_pos hpos]
  exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm

end AdditiveCharacters

section GelfandClassification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private def translateConv (y : V) (a : L1ConvStarAlgebra V) : L1ConvStarAlgebra V :=
  (L1ConvStarAlgebra.linearIsometryEquiv V).symm (volume.translateLp 1 (-y) a.ofConv)

private theorem ofConv_translateConv (y : V) (a : L1ConvStarAlgebra V) :
    (translateConv y a).ofConv = volume.translateLp 1 (-y) a.ofConv := by
  rw [translateConv, L1ConvStarAlgebra.linearIsometryEquiv_symm_apply,
    L1ConvStarAlgebra.ofConv_toConv]

private theorem norm_translateConv (y : V) (a : L1ConvStarAlgebra V) :
    ‖translateConv y a‖ = ‖a‖ := by
  rw [translateConv, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    L1ConvStarAlgebra.norm_ofConv]

private theorem continuous_translateConv (a : L1ConvStarAlgebra V) :
    Continuous (fun y : V ↦ translateConv y a) := by
  have htr : Continuous (fun y : V ↦ volume.translateLp (F := ℂ) 1 (-y) a.ofConv) :=
    (Measure.continuous_translateLp ENNReal.one_ne_top a.ofConv).comp continuous_neg
  exact (L1ConvStarAlgebra.linearIsometryEquiv V).symm.continuous.comp htr

private theorem translateConv_zero (a : L1ConvStarAlgebra V) : translateConv 0 a = a := by
  ext1
  simp [ofConv_translateConv, Measure.translateLp_zero]

private theorem translateConv_add (y₁ y₂ : V) (a : L1ConvStarAlgebra V) :
    translateConv (y₁ + y₂) a = translateConv y₁ (translateConv y₂ a) := by
  ext1
  simp only [ofConv_translateConv, neg_add]
  rw [Measure.translateLp_add, LinearIsometryEquiv.trans_apply]

private theorem translateConv_mul_right (y : V) (a b : L1ConvStarAlgebra V) :
    translateConv y (a * b) = a * translateConv y b := by
  ext1
  refine Lp.ext ?_
  have h1 : ((translateConv y (a * b)).ofConv : V → ℂ) =ᵐ[volume]
      fun x ↦ (a * b).ofConv (x - y) := by
    rw [ofConv_translateConv]
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure V)) (-y) (a * b).ofConv]
      with x hx
    simpa [sub_eq_add_neg] using hx
  have h2 : ((translateConv y b).ofConv : V → ℂ) =ᵐ[volume] fun x ↦ b.ofConv (x - y) := by
    rw [ofConv_translateConv]
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure V)) (-y) b.ofConv]
      with x hx
    simpa [sub_eq_add_neg] using hx
  have h3 : ((a * b).ofConv ∘ (· - y)) =ᵐ[volume]
      ((a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] b.ofConv) ∘ (· - y)) :=
    (L1ConvStarAlgebra.coeFn_mul a b).comp_tendsto
      (measurePreserving_sub_right volume y).quasiMeasurePreserving.tendsto_ae
  have h4 : (a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] (translateConv y b).ofConv) =
      (a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x ↦ b.ofConv (x - y))) :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl h2
  filter_upwards [h1, h3, L1ConvStarAlgebra.coeFn_mul a (translateConv y b)] with x hx1 hx3 hxmul
  simp only [Function.comp_apply] at hx3
  rw [hx1, hx3, hxmul, h4]
  change (∫ t : V, a.ofConv t * b.ofConv ((x - y) - t)) =
    ∫ t : V, a.ofConv t * b.ofConv ((x - t) - y)
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [sub_right_comm]

private theorem translateConv_mul_left (y : V) (a b : L1ConvStarAlgebra V) :
    translateConv y (a * b) = translateConv y a * b := by
  rw [mul_comm a b, translateConv_mul_right, mul_comm]

private theorem mul_eq_integral_smul_translateConv (a b : L1ConvStarAlgebra V) :
    a * b = ∫ y : V, a.ofConv y • translateConv y b ∂volume := by
  let k₁ : V → ℝ := fun y ↦ (a.ofConv y).re
  let k₂ : V → ℝ := fun y ↦ (a.ofConv y).im
  have hk₁ : Integrable k₁ := Complex.reCLM.integrable_comp a.integrable_ofConv
  have hk₂ : Integrable k₂ := Complex.imCLM.integrable_comp a.integrable_ofConv
  have hconv_lp :
      TauCeti.convolutionLp (F := ℂ) ENNReal.one_ne_top k₁ volume b.ofConv +
        Complex.I • TauCeti.convolutionLp (F := ℂ) ENNReal.one_ne_top k₂ volume b.ofConv =
          (a * b).ofConv := by
    refine Lp.ext ?_
    have htoLp : (Lp.memLp b.ofConv).toLp b.ofConv = b.ofConv :=
      Lp.ext (Lp.memLp b.ofConv).coeFn_toLp
    have hconv1 :=
      TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top hk₁ (Lp.memLp b.ofConv)
    have hconv2 :=
      TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top hk₂ (Lp.memLp b.ofConv)
    rw [htoLp] at hconv1 hconv2
    have hex : ∀ᵐ x ∂(volume : Measure V),
        ConvolutionExistsAt a.ofConv b.ofConv x (ContinuousLinearMap.mul ℂ ℂ) volume :=
      a.integrable_ofConv.ae_convolution_exists _ b.integrable_ofConv
    filter_upwards
      [Lp.coeFn_add (TauCeti.convolutionLp (F := ℂ) ENNReal.one_ne_top k₁ volume b.ofConv)
        (Complex.I • TauCeti.convolutionLp (F := ℂ) ENNReal.one_ne_top k₂ volume b.ofConv),
       Lp.coeFn_smul Complex.I
        (TauCeti.convolutionLp (F := ℂ) ENNReal.one_ne_top k₂ volume b.ofConv),
       hconv1, hconv2, L1ConvStarAlgebra.coeFn_mul a b, hex] with x hadd hsmul hc1 hc2 hmul hx
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hc1, hc2, hmul]
    change (∫ y : V, (k₁ y : ℂ) * b.ofConv (x - y)) +
        Complex.I * (∫ y : V, (k₂ y : ℂ) * b.ofConv (x - y)) =
      ∫ y : V, a.ofConv y * b.ofConv (x - y)
    have hbsub : AEStronglyMeasurable (fun y : V ↦ b.ofConv (x - y)) volume :=
      b.integrable_ofConv.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    have hix1 : Integrable (fun y : V ↦ (k₁ y : ℂ) * b.ofConv (x - y)) := by
      refine hx.integrable.mono (AEStronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hk₁.aestronglyMeasurable) hbsub)
        (ae_of_all _ fun y ↦ ?_)
      rw [ContinuousLinearMap.mul_apply', norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (a.ofConv y)) (norm_nonneg _)
    have hix2 : Integrable (fun y : V ↦ (k₂ y : ℂ) * b.ofConv (x - y)) := by
      refine hx.integrable.mono (AEStronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hk₂.aestronglyMeasurable) hbsub)
        (ae_of_all _ fun y ↦ ?_)
      rw [ContinuousLinearMap.mul_apply', norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (a.ofConv y)) (norm_nonneg _)
    rw [← integral_const_mul, ← integral_add hix1 (hix2.const_mul Complex.I)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    calc
      (k₁ y : ℂ) * b.ofConv (x - y) + Complex.I * ((k₂ y : ℂ) * b.ofConv (x - y))
          = ((k₁ y : ℂ) + (k₂ y : ℂ) * Complex.I) * b.ofConv (x - y) := by ring
      _ = a.ofConv y * b.ofConv (x - y) := by rw [Complex.re_add_im]
  have hint1 := TauCeti.integrable_smul_translateLp ENNReal.one_ne_top hk₁ b.ofConv
  have hint2 := TauCeti.integrable_smul_translateLp ENNReal.one_ne_top hk₂ b.ofConv
  refine L1ConvStarAlgebra.ofConv_injective ?_
  rw [← hconv_lp, TauCeti.convolutionLp_apply _ hk₁, TauCeti.convolutionLp_apply _ hk₂,
    ← L1ConvStarAlgebra.linearIsometryEquiv_apply (V := V)
      (∫ y : V, a.ofConv y • translateConv y b ∂volume),
    ← LinearIsometryEquiv.coe_toLinearIsometry,
    ← (L1ConvStarAlgebra.linearIsometryEquiv V).toLinearIsometry.integral_comp_comm
      (fun y : V ↦ a.ofConv y • translateConv y b)]
  simp_rw [LinearIsometryEquiv.coe_toLinearIsometry, map_smul,
    L1ConvStarAlgebra.linearIsometryEquiv_apply, ofConv_translateConv]
  rw [← integral_smul, ← integral_add hint1 (hint2.fun_smul Complex.I)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change k₁ y • volume.translateLp 1 (-y) b.ofConv +
      Complex.I • (k₂ y • volume.translateLp 1 (-y) b.ofConv) =
    a.ofConv y • volume.translateLp 1 (-y) b.ofConv
  have hr1 : k₁ y • volume.translateLp 1 (-y) b.ofConv =
      (k₁ y : ℂ) • volume.translateLp 1 (-y) b.ofConv :=
    (algebraMap_smul ℂ (k₁ y) (volume.translateLp 1 (-y) b.ofConv)).symm
  have hr2 : k₂ y • volume.translateLp 1 (-y) b.ofConv =
      (k₂ y : ℂ) • volume.translateLp 1 (-y) b.ofConv :=
    (algebraMap_smul ℂ (k₂ y) (volume.translateLp 1 (-y) b.ofConv)).symm
  rw [hr1, hr2, smul_smul, ← add_smul, mul_comm Complex.I, Complex.re_add_im]

/-- Complete classification of Gelfand characters of the `ℓ¹` unitization
`WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))`: every complex algebra homomorphism is either
`Real.unitizationInfChar V` or `Real.unitizationFourierChar ξ` for a unique `ξ : V`. -/
theorem existsUnique_unitization_algHom
    (φ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ) :
    (φ = unitizationInfChar V) ∨ ∃! ξ : V, φ = unitizationFourierChar ξ := by
  by_cases hall : ∀ a : L1ConvStarAlgebra V,
      φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a) = 0
  · left
    ext1 u
    have hdecomp : u = (WithLp.ofLp u).fst • 1 +
        WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) (WithLp.ofLp u).snd := by
      simpa only [← WithLp.unitizationInrL_apply] using
        WithLp.unitization_eq_fst_smul_one_add_inr u
    calc
      φ u = φ ((WithLp.ofLp u).fst • 1 +
          WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) (WithLp.ofLp u).snd) :=
        congrArg φ hdecomp
      _ = (WithLp.ofLp u).fst := by
        rw [map_add, map_smul, map_one, hall, smul_eq_mul, mul_one, add_zero]
      _ = unitizationInfChar V u := rfl
  · right
    push Not at hall
    obtain ⟨g, hg⟩ := hall
    have hφ₀_norm_pre (a : L1ConvStarAlgebra V) :
        ‖φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a)‖ ≤ ‖a‖ := by
      refine (norm_algHom_le_of_unitization _).trans_eq ?_
      rw [WithLp.unitizationInrL_apply, WithLp.unitization_norm_inr]
    let φ₀L : L1ConvStarAlgebra V →ₗ[ℂ] ℂ :=
      { toFun a := φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a)
        map_add' a b := by simp only [map_add]
        map_smul' c a := by simp only [map_smul, RingHom.id_apply] }
    let φ₀ : L1ConvStarAlgebra V →L[ℂ] ℂ :=
      φ₀L.mkContinuous 1 fun a ↦ by
        change ‖φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a)‖ ≤ 1 * ‖a‖
        simpa only [one_mul] using hφ₀_norm_pre a
    have hφ₀_apply (a : L1ConvStarAlgebra V) :
        φ₀ a = φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a) :=
      LinearMap.mkContinuous_apply φ₀L _ _ a
    have hφ₀_mul (a b : L1ConvStarAlgebra V) : φ₀ (a * b) = φ₀ a * φ₀ b := by
      simp only [hφ₀_apply, WithLp.unitizationInrL_mul, map_mul]
    have hφ₀_norm (a : L1ConvStarAlgebra V) : ‖φ₀ a‖ ≤ ‖a‖ := by
      rw [hφ₀_apply]
      exact hφ₀_norm_pre a
    let c₀ : ℂ := φ₀ g
    have hc₀ : c₀ ≠ 0 := by simpa only [c₀, hφ₀_apply] using hg
    let χ : V → ℂ := fun y ↦ φ₀ (translateConv y g) / c₀
    have hχ_cont : Continuous χ :=
      (φ₀.continuous.comp (continuous_translateConv g)).div_const c₀
    have hχ_zero : χ 0 = 1 := by
      dsimp only [χ, c₀]
      rw [translateConv_zero, div_self hc₀]
    have hχ_add : ∀ x y : V, χ (x + y) = χ x * χ y := by
      intro x y
      have hconv_id : g * translateConv (x + y) g = translateConv x g * translateConv y g := by
        calc
          g * translateConv (x + y) g = translateConv (x + y) (g * g) :=
            (translateConv_mul_right (x + y) g g).symm
          _ = translateConv x (translateConv y (g * g)) := translateConv_add x y (g * g)
          _ = translateConv x (g * translateConv y g) := by
              rw [translateConv_mul_right]
          _ = translateConv x g * translateConv y g :=
              translateConv_mul_left x g (translateConv y g)
      have hphi := congrArg φ₀ hconv_id
      rw [hφ₀_mul, hφ₀_mul] at hphi
      have hmul_c : c₀ * φ₀ (translateConv (x + y) g) =
          φ₀ (translateConv x g) * φ₀ (translateConv y g) := hphi
      simp only [χ, div_mul_div_comm]
      rw [← hmul_c, mul_comm c₀, mul_div_mul_right _ _ hc₀]
    have hχ_norm : ∀ y : V, ‖χ y‖ = 1 := by
      have hle_const : ∀ z : V, ‖χ z‖ ≤ ‖g‖ / ‖c₀‖ := fun z ↦ by
        simp only [χ, norm_div]
        gcongr
        exact (hφ₀_norm _).trans_eq (norm_translateConv z g)
      have hpow_mul : ∀ (n : ℕ) (z : V), χ ((n : ℝ) • z) = χ z ^ n := by
        intro n z
        induction n with
        | zero => simp [hχ_zero]
        | succ n ih =>
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, hχ_add, ih, pow_succ]
      have hle_one : ∀ z : V, ‖χ z‖ ≤ 1 := by
        intro z
        by_contra hgt
        push Not at hgt
        obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop
          (‖g‖ / ‖c₀‖) |>.exists
        have hle : ‖χ z‖ ^ n ≤ ‖g‖ / ‖c₀‖ := by
          simpa only [← norm_pow, ← hpow_mul n z] using hle_const ((n : ℝ) • z)
        linarith
      intro y
      have hy_inv : χ y * χ (-y) = 1 := by rw [← hχ_add, add_neg_cancel, hχ_zero]
      have hnorm_prod : ‖χ y‖ * ‖χ (-y)‖ = 1 := by
        rw [← norm_mul, hy_inv, norm_one]
      have hne_neg : 0 < ‖χ (-y)‖ := by
        by_contra h0
        have hle0 : ‖χ (-y)‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
        rw [hle0, mul_zero] at hnorm_prod
        exact zero_ne_one hnorm_prod
      have hge1 : 1 ≤ ‖χ y‖ := by
        calc
          1 = ‖χ y‖ * ‖χ (-y)‖ := hnorm_prod.symm
          _ ≤ ‖χ y‖ * 1 := mul_le_mul_of_nonneg_left (hle_one (-y)) (norm_nonneg _)
          _ = ‖χ y‖ := mul_one _
      exact le_antisymm (hle_one y) hge1
    obtain ⟨ξ, hξ, _⟩ := continuous_add_character_eq_fourierChar hχ_cont hχ_zero hχ_add hχ_norm
    have hφ_eq : φ = unitizationFourierChar ξ := by
      have hφ₀_eq : ∀ a : L1ConvStarAlgebra V, φ₀ a = fourierTransformC₀ a ξ := by
        intro a
        have hmul := congrArg φ₀ (mul_eq_integral_smul_translateConv a g)
        have hint : Integrable (fun y : V ↦ a.ofConv y • translateConv y g) volume :=
          a.integrable_ofConv.smul_of_top_left <| memLp_top_of_bound
            (continuous_translateConv g).aestronglyMeasurable ‖g‖
            (ae_of_all _ fun y ↦ (norm_translateConv y g).le)
        rw [hφ₀_mul, ← φ₀.integral_comp_comm hint] at hmul
        have hrhs : ∫ y : V, φ₀ (a.ofConv y • translateConv y g) ∂volume =
            fourierTransformC₀ a ξ * c₀ := by
          have hcongr : (fun y : V ↦ φ₀ (a.ofConv y • translateConv y g)) =
              fun y : V ↦ ((𝐞 (-⟪y, ξ⟫) : ℂ) * a.ofConv y) * c₀ := by
            ext y
            have htrans : φ₀ (translateConv y g) = (𝐞 (-⟪y, ξ⟫) : ℂ) * c₀ := by
              have hy := congrArg (· * c₀) (hξ y)
              simpa [χ, div_mul_cancel₀ _ hc₀] using hy
            rw [map_smul, smul_eq_mul, htrans]
            ring
          rw [hcongr, integral_mul_const, fourierTransformC₀_apply, Real.fourier_eq]
          simp [Circle.smul_def, smul_eq_mul]
        rw [hrhs] at hmul
        exact mul_right_cancel₀ hc₀ hmul
      ext1 u
      have hdu : u = (WithLp.ofLp u).fst • 1 +
          WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) (WithLp.ofLp u).snd := by
        simpa only [← WithLp.unitizationInrL_apply] using
          WithLp.unitization_eq_fst_smul_one_add_inr u
      calc
        φ u = φ ((WithLp.ofLp u).fst • 1 +
            WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) (WithLp.ofLp u).snd) :=
          congrArg φ hdu
        _ = (WithLp.ofLp u).fst + φ₀ (WithLp.ofLp u).snd := by
          rw [map_add, map_smul, map_one, hφ₀_apply, smul_eq_mul, mul_one]
        _ = unitizationFourierChar ξ u := by
          rw [hφ₀_eq]
          rfl
    exact ⟨ξ, hφ_eq, fun ξ' hξ' ↦ unitizationFourierChar_injective (hξ'.symm.trans hφ_eq)⟩

/-- Every nonzero non-unital `ℂ`-algebra homomorphism `L1ConvStarAlgebra V →ₙₐ[ℂ] ℂ` is evaluation
of `Real.fourierTransformC₀` at a unique frequency `ξ : V`. -/
theorem existsUnique_l1Conv_nonUnitalAlgHom (φ₀ : L1ConvStarAlgebra V →ₙₐ[ℂ] ℂ) (hne : φ₀ ≠ 0) :
    ∃! ξ : V, ∀ a : L1ConvStarAlgebra V, φ₀ a = fourierTransformC₀ a ξ := by
  let φ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ :=
    { toFun u := (WithLp.ofLp u).fst + φ₀ (WithLp.ofLp u).snd
      map_one' := by simp
      map_mul' u v := by
        simp only [WithLp.unitization_mul, Unitization.fst_mul, Unitization.snd_mul,
          map_add, map_mul, map_smul, smul_eq_mul]
        ring
      map_zero' := by simp
      map_add' u v := by
        simp only [WithLp.ofLp_add, Unitization.fst_add, Unitization.snd_add, map_add]
        ring
      commutes' c := by
        simp only [WithLp.unitization_algebraMap, Unitization.algebraMap_eq_inl,
          Unitization.fst_inl, Unitization.snd_inl, map_zero, add_zero,
          Algebra.algebraMap_self_apply] }
  rcases existsUnique_unitization_algHom φ with hinf | ⟨ξ, hξ, huniq⟩
  · exfalso
    apply hne
    ext a
    have hval := congrArg (fun ψ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ ↦
      ψ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a)) hinf
    simpa [φ] using hval
  · refine ⟨ξ, fun a ↦ ?_, fun ξ' hξ' ↦ ?_⟩
    · have hval := congrArg (fun ψ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ ↦
        ψ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a)) hξ
      simpa [φ] using hval
    · apply huniq ξ'
      ext1 u
      change (WithLp.ofLp u).fst + φ₀ (WithLp.ofLp u).snd =
        (WithLp.ofLp u).fst + fourierTransformC₀ (WithLp.ofLp u).snd ξ'
      rw [hξ']

/-- Every unital complex algebra homomorphism of `WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))`
preserves the unitized involution. -/
theorem unitization_algHom_map_star
    (φ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ)
    (u : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))) :
    φ (WithLp.toLp 1 (star (WithLp.ofLp u))) = star (φ u) := by
  rcases existsUnique_unitization_algHom φ with rfl | ⟨ξ, rfl, _⟩
  · exact unitizationInfChar_star u
  · exact unitizationFourierChar_star ξ u

end GelfandClassification

section SpectrumAndWienerLevy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- In the unital Banach algebra `WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V))`, the spectrum of
an element `a : L1ConvStarAlgebra V` is `Set.range (Real.fourierTransformC₀ a) ∪ {0}`. -/
theorem spectrum_unitizationInrL (a : L1ConvStarAlgebra V) :
    spectrum ℂ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a) =
      Set.range (fourierTransformC₀ a) ∪ {0} := by
  ext z
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
  constructor
  · rintro ⟨ψ, rfl⟩
    let φ : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) →ₐ[ℂ] ℂ :=
      WeakDual.CharacterSpace.equivAlgHom ψ
    rcases existsUnique_unitization_algHom φ with hinf | ⟨ξ, hξ, _⟩
    · right
      have h0 : φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a) = 0 := by
        rw [hinf, unitizationInfChar_unitizationInrL]
      simpa [φ] using h0
    · left
      refine ⟨ξ, ?_⟩
      have hval : φ (WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a) =
          fourierTransformC₀ a ξ := by
        rw [hξ, unitizationFourierChar_unitizationInrL]
      simpa [φ] using hval.symm
  · rintro (⟨ξ, rfl⟩ | rfl)
    · refine ⟨WeakDual.CharacterSpace.equivAlgHom.symm (unitizationFourierChar ξ), ?_⟩
      simp
    · refine ⟨WeakDual.CharacterSpace.equivAlgHom.symm (unitizationInfChar V), ?_⟩
      simp

/-- The set `Set.range (Real.fourierTransformC₀ a) ∪ {0}` is compact for any
`a : L1ConvStarAlgebra V`. -/
theorem isCompact_range_fourierTransformC₀_union_zero (a : L1ConvStarAlgebra V) :
    IsCompact (Set.range (fourierTransformC₀ a) ∪ {0}) := by
  rw [← spectrum_unitizationInrL a]
  exact spectrum.isCompact ℂ _

/-- The set `Set.range (Real.fourierTransformC₀ a) ∪ {0}` is closed for any
`a : L1ConvStarAlgebra V`. -/
theorem isClosed_range_fourierTransformC₀_union_zero (a : L1ConvStarAlgebra V) :
    IsClosed (Set.range (fourierTransformC₀ a) ∪ {0}) :=
  (isCompact_range_fourierTransformC₀_union_zero a).isClosed

/-- **$0$-preserving continuous Wiener--Lévy theorem (in `L1ConvStarAlgebra V`)**: if `F` is
holomorphic on an open neighborhood `U` of `Set.range (Real.fourierTransformC₀ a) ∪ {0}` with
`F 0 = 0`, then `ξ ↦ F (fourierTransformC₀ a ξ)` is the Fourier transform of a unique
`b : L1ConvStarAlgebra V`. -/
theorem exists_l1Conv_fourierTransformC₀_comp_of_holomorphic
    (a : L1ConvStarAlgebra V) {U : Opens ℂ}
    (hU : Set.range (fourierTransformC₀ a) ∪ {0} ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hU (Or.inr rfl)⟩ = 0) :
    ∃! b : L1ConvStarAlgebra V, ∀ ξ : V,
      fourierTransformC₀ b ξ = F.val ⟨fourierTransformC₀ a ξ, hU (Or.inl ⟨ξ, rfl⟩)⟩ := by
  let u : WithLp 1 (Unitization ℂ (L1ConvStarAlgebra V)) :=
    WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) a
  have hu : spectrum ℂ u ⊆ (U : Set ℂ) := by
    rw [spectrum_unitizationInrL a]
    exact hU
  let v := TauCeti.holomorphicCalculusOn u U hu F
  let b : L1ConvStarAlgebra V := WithLp.unitizationSndL ℂ (L1ConvStarAlgebra V) v
  have hvfst : (WithLp.ofLp v).fst = 0 := by
    have hinf := AlgHom.map_holomorphicCalculusOn (unitizationInfChar V)
      continuous_unitizationInfChar u U hu F
    rw [TauCeti.holomorphicCalculusOn_complex, unitizationInfChar_apply] at hinf
    simpa [u, v, hF0] using hinf
  have hv_eq : v = WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) b := by
    have hdecomp :
        v = (WithLp.ofLp v).fst • 1 +
          WithLp.unitizationInrL ℂ (L1ConvStarAlgebra V) (WithLp.ofLp v).snd := by
      simpa only [← WithLp.unitizationInrL_apply] using
        WithLp.unitization_eq_fst_smul_one_add_inr v
    rw [hvfst, zero_smul, zero_add,
      ← WithLp.unitizationSndL_apply ℂ (L1ConvStarAlgebra V) v] at hdecomp
    exact hdecomp
  have hb : ∀ ξ : V,
      fourierTransformC₀ b ξ = F.val ⟨fourierTransformC₀ a ξ, hU (Or.inl ⟨ξ, rfl⟩)⟩ := by
    intro ξ
    have hcomm := AlgHom.map_holomorphicCalculusOn (unitizationFourierChar ξ)
      (continuous_unitizationFourierChar ξ) u U hu F
    rw [TauCeti.holomorphicCalculusOn_complex] at hcomm
    rw [← unitizationFourierChar_unitizationInrL ξ b, ← hv_eq]
    simpa [u, v, unitizationFourierChar_unitizationInrL] using hcomm
  refine ⟨b, hb, fun b' hb' ↦ fourierTransformC₀_injective (by
    ext ξ
    exact (hb' ξ).trans (hb ξ).symm)⟩

/-- **$0$-preserving continuous Wiener--Lévy theorem (existence in `W₀(V)`)**: if `f ∈ W₀(V)` and
`F` is holomorphic on an open neighborhood `U` of `Set.range (f : V → ℂ) ∪ {0}` with `F 0 = 0`,
there exists `g ∈ Real.wienerSubalgebra V` agreeing with `ξ ↦ F (f ξ)` everywhere on `V`. -/
theorem exists_mem_wienerSubalgebra_holomorphic_comp
    {f : C₀(V, ℂ)} (hf : f ∈ wienerSubalgebra V) {U : Opens ℂ}
    (hU : Set.range f ∪ {0} ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hU (Or.inr rfl)⟩ = 0) :
    ∃ g ∈ wienerSubalgebra V, ∀ ξ : V,
      g ξ = F.val ⟨f ξ, hU (Or.inl ⟨ξ, rfl⟩)⟩ := by
  obtain ⟨a, rfl⟩ := (mem_wienerSubalgebra_iff f).1 hf
  obtain ⟨b, hb, _⟩ := exists_l1Conv_fourierTransformC₀_comp_of_holomorphic a hU F hF0
  exact ⟨fourierTransformC₀ b, fourierTransformC₀_mem_wienerSubalgebra b, hb⟩

/-- **$0$-preserving continuous Wiener--Lévy theorem (`W₀(V)` closure)**: any `g : C₀(V, ℂ)`
agreeing pointwise with `ξ ↦ F (f ξ)` belongs to `Real.wienerSubalgebra V`. -/
theorem wienerSubalgebra_holomorphicCalculus
    {f : C₀(V, ℂ)} (hf : f ∈ wienerSubalgebra V) {U : Opens ℂ}
    (hU : Set.range f ∪ {0} ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hU (Or.inr rfl)⟩ = 0)
    {g : C₀(V, ℂ)} (hg : ∀ ξ : V, g ξ = F.val ⟨f ξ, hU (Or.inl ⟨ξ, rfl⟩)⟩) :
    g ∈ wienerSubalgebra V := by
  obtain ⟨g₀, hg₀, hEq⟩ := exists_mem_wienerSubalgebra_holomorphic_comp hf hU F hF0
  have hge : g = g₀ := by
    ext ξ
    exact (hg ξ).trans (hEq ξ).symm
  rwa [hge]

end SpectrumAndWienerLevy

section Witnesses

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem integrable_expNegNormSq :
    Integrable (fun v : V ↦ Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2)) :=
  (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (1 : ℂ)) (by simp) 0 (0 : V)).congr
    (ae_of_all _ fun v ↦ by simp)

/-- The unit Gaussian `v ↦ exp (-‖v‖²)` as an element of `L1ConvStarAlgebra V`. -/
def expNegNormSqL1 : L1ConvStarAlgebra V :=
  L1ConvStarAlgebra.ofIntegrable (fun v : V ↦ Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2))
    (integrable_expNegNormSq V)

variable {V}

/-- Explicit Fourier transform of `Real.expNegNormSqL1 V`. -/
theorem fourierTransformC₀_expNegNormSqL1 (ξ : V) :
    fourierTransformC₀ (expNegNormSqL1 V) ξ =
      (Real.pi : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) *
        Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
  rw [expNegNormSqL1, fourierTransformC₀_ofIntegrable_apply]
  simpa using fourier_gaussian_innerProductSpace (b := (1 : ℂ)) (V := V) (by simp) ξ

/-- The Fourier transform of `Real.expNegNormSqL1 V` is strictly positive everywhere on `V`. -/
theorem expNegNormSqL1_fourier_pos (ξ : V) :
    0 < (fourierTransformC₀ (expNegNormSqL1 V) ξ).re ∧
      (fourierTransformC₀ (expNegNormSqL1 V) ξ).im = 0 := by
  rw [fourierTransformC₀_expNegNormSqL1]
  have hval : (Real.pi : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) *
      Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) =
      ((Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    have hpow : (Real.pi : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) =
        ((Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow Real.pi_pos.le]
      push_cast
      rfl
    have hexp : Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2) =
        ((Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [show (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2) =
          ((-(Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      congr 2
      ring
    rw [hpow, hexp, Complex.ofReal_mul]
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _), rfl⟩

/-- Concrete holomorphic Wiener--Lévy witness: for `g = 𝓕(exp(-‖·‖²))`, the $0$-preserving
holomorphic transform `ξ ↦ g(ξ) / (1 + g(ξ))` lies in `Real.wienerSubalgebra V`. -/
theorem expNegNormSq_inv_sub_one_mem_wienerSubalgebra :
    ∃ g ∈ wienerSubalgebra V, ∀ ξ : V,
      g ξ = fourierTransformC₀ (expNegNormSqL1 V) ξ /
        (1 + fourierTransformC₀ (expNegNormSqL1 V) ξ) := by
  let U : Opens ℂ := ⟨{z : ℂ | -1 < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  have hU : Set.range (fourierTransformC₀ (expNegNormSqL1 V)) ∪ {0} ⊆ (U : Set ℂ) := by
    rintro z (⟨ξ, rfl⟩ | rfl)
    · have hpos := (expNegNormSqL1_fourier_pos ξ).1
      change (-1 : ℝ) < (fourierTransformC₀ (expNegNormSqL1 V) ξ).re
      linarith
    · change (-1 : ℝ) < (0 : ℂ).re
      norm_num
  have hne : ∀ z ∈ (U : Set ℂ), 1 + z ≠ 0 := by
    intro z hz h0
    have hre : (1 + z).re = 0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re] at hre
    have hgt : (-1 : ℝ) < z.re := hz
    linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z / (1 + z)) U :=
    DifferentiableOn.div differentiableOn_id
      ((differentiableOn_const 1).add differentiableOn_id) hne
  let F : TauCeti.holomorphicFunctions U := TauCeti.HolomorphicFunctions.of U _ hdiff
  have hF0 : F.val ⟨0, hU (Or.inr rfl)⟩ = 0 := by
    simp [F]
  obtain ⟨g, hg, hEq⟩ := exists_mem_wienerSubalgebra_holomorphic_comp
    (fourierTransformC₀_mem_wienerSubalgebra (expNegNormSqL1 V)) hU F hF0
  refine ⟨g, hg, fun ξ ↦ ?_⟩
  simpa [F] using hEq ξ

end Witnesses

end Real


