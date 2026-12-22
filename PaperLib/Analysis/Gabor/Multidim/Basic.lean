module

public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import PaperLib.Analysis.Gabor.Basic

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Multidimensional Time-Frequency Shifts and Gabor Orthonormal Bases

Time-frequency shift operators and Gabor orthonormal bases on
$L^2(\mathbb{R}^d, \mathbb{C})$ (`EuclideanSpace ℝ (Fin d)`), together with their
one-dimensional $\mathbb{R}$ bridge, Fourier duality, uniform discreteness, and
uniform unit-cube cardinality bounds.

## Main declarations

- Time-frequency shifts (`Gabor`): `euclidTranslateFun`, `euclidModulateFun`,
  `euclidTimeFreqShiftFun`, `euclidTranslateLp`, `euclidModulateLp`, `euclidTimeFreqShiftLp`,
  `tendsto_euclidTranslateLp`, `euclidTranslateLp_euclidModulateLp_comm`,
  `fourierTransform_euclidTimeFreqShiftLp`.
- Gabor orthonormal bases & duality (`Gabor`): `gaborSetSystemLp`,
  `IsGaborOrthonormalBasisLp`, `IsGaborOrthonormalBasisLp.hilbertBasis`,
  `IsGaborOrthonormalBasis`, `realEquivEuclideanFinOne`,
  `measurePreserving_realEquivEuclideanFinOne`,
  `measurePreserving_realEquivEuclideanFinOne_symm`, `lpRealEquivEuclideanFinOne`,
  `coeFn_lpRealEquivEuclideanFinOne`, `lpRealEquivEuclideanFinOne_toLp_comp`,
  `isGaborOrthonormalBasisLp_real_iff`, `isGaborOrthonormalBasisLp_fourier_iff`,
  `IsGaborOrthonormalBasisLp.norm_eq_one`, `IsGaborOrthonormalBasisLp.nonempty_left`,
  `IsGaborOrthonormalBasisLp.nonempty_right`, `IsGaborOrthonormalBasisLp.countable_left`,
  `IsGaborOrthonormalBasisLp.countable_right`,
  `IsGaborOrthonormalBasisLp.exists_pos_le_norm_sub_left`,
  `IsGaborOrthonormalBasisLp.exists_pos_le_norm_sub_right`,
  `IsGaborOrthonormalBasisLp.exists_unit_cube_card_bound_left`,
  `IsGaborOrthonormalBasisLp.exists_unit_cube_card_bound_right`.

## References

* Gianluca Garello, Alessandro Morando, *Pseudodifferential operators on time-frequency
  invariant Banach spaces and applications to Gabor Frames*, arXiv:2405.01370 (2024) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Pointwise RealInnerProductSpace

namespace Gabor

/-! ### 1. Multidimensional time-frequency shifts on `L²(ℝᵈ, ℂ)` -/

section MultidimTimeFreqShift

variable {d : ℕ}

private lemma norm_exp_inner (s x : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (⟪s, x⟫_ℝ : ℂ) =
      ((2 * Real.pi * ⟪s, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Pointwise translation `(T_t g)(x) = g (x - t)` on `EuclideanSpace ℝ (Fin d) → ℂ`. -/
def euclidTranslateFun (t : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ g (x - t)

theorem euclidTranslateFun_def (t : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclidTranslateFun t g = fun x ↦ g (x - t) := by rfl

@[simp, grind =] theorem euclidTranslateFun_apply (t : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidTranslateFun t g x = g (x - t) := by rfl

/-- Pointwise modulation `(M_s g)(x) = exp (2πi ⟪s, x⟫) * g x` on
`EuclideanSpace ℝ (Fin d) → ℂ`. -/
def euclidModulateFun (s : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) * g x

theorem euclidModulateFun_def (s : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclidModulateFun s g =
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) * g x := by rfl

@[simp, grind =] theorem euclidModulateFun_apply (s : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidModulateFun s g x =
      Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) * g x := by rfl

/-- Pointwise time-frequency shift `(M_s T_t g)(x) = exp (2πi ⟪s, x⟫) * g (x - t)` on
`EuclideanSpace ℝ (Fin d) → ℂ`. -/
def euclidTimeFreqShiftFun (t s : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ := euclidModulateFun s (euclidTranslateFun t g)

theorem euclidTimeFreqShiftFun_def (t s : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclidTimeFreqShiftFun t s g = euclidModulateFun s (euclidTranslateFun t g) := by rfl

@[simp, grind =] theorem euclidTimeFreqShiftFun_apply (t s : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidTimeFreqShiftFun t s g x =
      Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) * g (x - t) := by rfl

private lemma memLp_top_exp_inner (s : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ))) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  memLp_top_of_bound (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ))).aestronglyMeasurable
    1 (.of_forall fun x ↦ (norm_exp_inner s x).le)

private def euclidModSymbol (s : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_top_exp_inner s).toLp
    (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)))

private lemma coeFn_euclidModSymbol (s : EuclideanSpace ℝ (Fin d)) :
    (⇑(euclidModSymbol s) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) :=
  (memLp_top_exp_inner s).coeFn_toLp

private lemma euclidModSymbol_comp_cancel (s₁ s₂ : EuclideanSpace ℝ (Fin d)) (h : s₁ + s₂ = 0) :
    Lp.multiplicationOperator (E := ℂ) (p := 2) (euclidModSymbol s₁) ∘L
      Lp.multiplicationOperator (E := ℂ) (p := 2) (euclidModSymbol s₂) =
        ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(euclidModSymbol s₁ * euclidModSymbol s₂) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (euclidModSymbol s₁) (euclidModSymbol s₂),
      coeFn_euclidModSymbol s₁, coeFn_euclidModSymbol s₂] with x hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      ← inner_add_left, h, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

/-- Unitary translation `T_t : L²(ℝᵈ, ℂ) ≃ₗᵢ[ℂ] L²(ℝᵈ, ℂ)` acting a.e. by `f ↦ f (· - t)`. -/
def euclidTranslateLp (t : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume t)
    (measurePreserving_sub_right volume (-t)) (.of_eq (funext fun x ↦ by simp))

/-- Almost-everywhere evaluation formula for `Gabor.euclidTranslateLp`. -/
theorem coeFn_euclidTranslateLp (t : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(euclidTranslateLp t f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      euclidTranslateFun t f := by
  simpa only [euclidTranslateLp, euclidTranslateFun_def, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume t)
      (measurePreserving_sub_right volume (-t)) (.of_eq (funext fun x ↦ by simp)) f

/-- Almost-everywhere evaluation of `euclidTranslateLp t` on `hg.toLp g`. -/
theorem coeFn_euclidTranslateLp_toLp (t : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g 2 volume) :
    (⇑(euclidTranslateLp t (hg.toLp g)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      euclidTranslateFun t g :=
  (coeFn_euclidTranslateLp t (hg.toLp g)).trans
    ((measurePreserving_sub_right volume t).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)

@[simp, grind =] theorem euclidTranslateLp_zero
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidTranslateLp 0 f = f := Lp.ext ((coeFn_euclidTranslateLp 0 f).mono fun _ hx ↦ by
  simpa only [euclidTranslateFun_apply, sub_zero] using hx)

/-- Group law `T_{t₁ + t₂} = T_{t₁} ∘ T_{t₂}` on `L²(ℝᵈ, ℂ)`. -/
theorem euclidTranslateLp_add (t₁ t₂ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidTranslateLp (t₁ + t₂) f = euclidTranslateLp t₁ (euclidTranslateLp t₂ f) := Lp.ext (by
  filter_upwards [coeFn_euclidTranslateLp (t₁ + t₂) f,
    coeFn_euclidTranslateLp t₁ (euclidTranslateLp t₂ f),
    (measurePreserving_sub_right volume t₁).quasiMeasurePreserving.ae_eq_comp
      (coeFn_euclidTranslateLp t₂ f)] with x h12 h1 h2
  simp only [Function.comp_apply, euclidTranslateFun_apply] at h12 h1 h2
  rw [h12, h1, h2, sub_add_eq_sub_sub])

@[simp, grind =] theorem euclidTranslateLp_symm (t : EuclideanSpace ℝ (Fin d)) :
    (euclidTranslateLp t).symm = euclidTranslateLp (-t) :=
  LinearIsometryEquiv.ext fun f ↦ (euclidTranslateLp t).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← euclidTranslateLp_add, add_neg_cancel,
      euclidTranslateLp_zero])

/-- Strong continuity of translations at `0` on `L²(ℝᵈ, ℂ)`: `T_h f → f` as `h → 0`. -/
theorem tendsto_euclidTranslateLp (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ euclidTranslateLp h f) (𝓝 0) (𝓝 f) := by
  have heq : (fun h : EuclideanSpace ℝ (Fin d) ↦ euclidTranslateLp h f) =
      fun h ↦ Measure.translateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 (-h) f :=
    funext fun h ↦ Lp.ext (by
      filter_upwards [coeFn_euclidTranslateLp h f,
        Measure.coeFn_translateLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (p := 2) (-h) f] with x h1 h2
      simpa only [euclidTranslateFun_apply, Function.comp_apply, sub_eq_add_neg] using
        h1.trans h2.symm)
  rw [heq]
  have hcont : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦
      Measure.translateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 (-h) f) :=
    (Measure.continuous_translateLp (by simp : (2 : ℝ≥0∞) ≠ ∞) f).comp continuous_neg
  simpa using (hcont.continuousAt (x := 0)).tendsto

/-- Unitary modulation `M_s : L²(ℝᵈ, ℂ) ≃ₗᵢ[ℂ] L²(ℝᵈ, ℂ)` acting a.e. by
`f ↦ fun x ↦ exp (2πi ⟪s, x⟫) * f x`. -/
def euclidModulateLp (s : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) (euclidModSymbol s)).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        ((coeFn_euclidModSymbol s).mono fun x hx ↦ by rw [hx, norm_exp_inner]) }
    (Lp.multiplicationOperator (E := ℂ) (euclidModSymbol (-s))).toLinearMap
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (euclidModSymbol_comp_cancel s (-s) (add_neg_cancel s))) f)
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (euclidModSymbol_comp_cancel (-s) s (neg_add_cancel s))) f)

/-- Almost-everywhere evaluation formula for `Gabor.euclidModulateLp`. -/
theorem coeFn_euclidModulateLp (s : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(euclidModulateLp s f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      euclidModulateFun s f := by
  filter_upwards [Lp.multiplicationOperator_ae (euclidModSymbol s) f,
    coeFn_euclidModSymbol s] with x hx hu
  simpa only [euclidModulateLp, LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, ContinuousLinearMap.coe_coe, euclidModulateFun_apply, smul_eq_mul, hu]
    using hx

/-- Almost-everywhere evaluation of `euclidModulateLp s` on `hg.toLp g`. -/
theorem coeFn_euclidModulateLp_toLp (s : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g 2 volume) :
    (⇑(euclidModulateLp s (hg.toLp g)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      euclidModulateFun s g := by
  filter_upwards [coeFn_euclidModulateLp s (hg.toLp g), hg.coeFn_toLp] with x hx hg'
  simp only [euclidModulateFun_apply] at hx ⊢; rw [hx, hg']

@[simp, grind =] theorem euclidModulateLp_zero
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidModulateLp 0 f = f := Lp.ext ((coeFn_euclidModulateLp 0 f).mono fun _ hx ↦ by
  simpa only [euclidModulateFun_apply, inner_zero_left, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul] using hx)

/-- Group law `M_{s₁ + s₂} = M_{s₁} ∘ M_{s₂}` on `L²(ℝᵈ, ℂ)`. -/
theorem euclidModulateLp_add (s₁ s₂ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidModulateLp (s₁ + s₂) f = euclidModulateLp s₁ (euclidModulateLp s₂ f) := Lp.ext (by
  filter_upwards [coeFn_euclidModulateLp (s₁ + s₂) f,
    coeFn_euclidModulateLp s₁ (euclidModulateLp s₂ f),
    coeFn_euclidModulateLp s₂ f] with x h12 h1 h2
  simp only [euclidModulateFun_apply] at h12 h1 h2
  rw [h12, h1, h2, ← mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
    ← inner_add_left])

@[simp, grind =] theorem euclidModulateLp_symm (s : EuclideanSpace ℝ (Fin d)) :
    (euclidModulateLp s).symm = euclidModulateLp (-s) :=
  LinearIsometryEquiv.ext fun f ↦ (euclidModulateLp s).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← euclidModulateLp_add, add_neg_cancel,
      euclidModulateLp_zero])

/-- Unitary multidimensional time-frequency shift `M_s T_t : L²(ℝᵈ, ℂ) ≃ₗᵢ[ℂ] L²(ℝᵈ, ℂ)`. -/
def euclidTimeFreqShiftLp (t s : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (euclidTranslateLp t).trans (euclidModulateLp s)

theorem euclidTimeFreqShiftLp_def (t s : EuclideanSpace ℝ (Fin d)) :
    euclidTimeFreqShiftLp t s = (euclidTranslateLp t).trans (euclidModulateLp s) := by rfl

@[simp, grind =] theorem euclidTimeFreqShiftLp_apply (t s : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidTimeFreqShiftLp t s f = euclidModulateLp s (euclidTranslateLp t f) := by rfl

/-- Almost-everywhere evaluation formula for `Gabor.euclidTimeFreqShiftLp`. -/
theorem coeFn_euclidTimeFreqShiftLp (t s : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(euclidTimeFreqShiftLp t s f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      euclidTimeFreqShiftFun t s f := by
  filter_upwards [coeFn_euclidModulateLp s (euclidTranslateLp t f),
    coeFn_euclidTranslateLp t f] with x hm ht
  simp only [euclidTimeFreqShiftLp_apply, euclidModulateFun_apply, euclidTranslateFun_apply,
    euclidTimeFreqShiftFun_apply] at hm ht ⊢; rw [hm, ht]

/-- Almost-everywhere evaluation of `euclidTimeFreqShiftLp t s` on `hg.toLp g`. -/
theorem coeFn_euclidTimeFreqShiftLp_toLp (t s : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g 2 volume) :
    (⇑(euclidTimeFreqShiftLp t s (hg.toLp g)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      euclidTimeFreqShiftFun t s g := by
  filter_upwards [coeFn_euclidModulateLp s (euclidTranslateLp t (hg.toLp g)),
    coeFn_euclidTranslateLp_toLp t hg] with x hm ht
  simp only [euclidTimeFreqShiftLp_apply, euclidModulateFun_apply, euclidTranslateFun_apply,
    euclidTimeFreqShiftFun_apply] at hm ht ⊢; rw [hm, ht]

/-- Evaluating `euclidTimeFreqShiftLp` at `(0, 0)` acts as the identity on `L²(ℝᵈ, ℂ)`. -/
@[grind =] theorem euclidTimeFreqShiftLp_zero_zero
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidTimeFreqShiftLp 0 0 f = f := by simp [euclidTimeFreqShiftLp_apply]

/-- Weyl commutation relation `T_t M_s = exp (-2πi ⟪s, t⟫) • M_s T_t` on `L²(ℝᵈ, ℂ)`. -/
theorem euclidTranslateLp_euclidModulateLp_comm (t s : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidTranslateLp t (euclidModulateLp s f) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪s, t⟫_ℝ : ℂ))) •
        euclidTimeFreqShiftLp t s f := Lp.ext (by
  filter_upwards [coeFn_euclidTranslateLp t (euclidModulateLp s f),
    (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae_eq_comp
      (coeFn_euclidModulateLp s f),
    Lp.coeFn_smul (Complex.exp (-(2 * Real.pi * Complex.I * (⟪s, t⟫_ℝ : ℂ))))
      (euclidTimeFreqShiftLp t s f),
    coeFn_euclidTimeFreqShiftLp t s f] with x htr hmod hsmul htfs
  simp only [Function.comp_apply, euclidTranslateFun_apply, euclidModulateFun_apply,
    Pi.smul_apply, smul_eq_mul, euclidTimeFreqShiftFun_apply] at htr hmod hsmul htfs
  rw [htr, hmod, hsmul, htfs, ← mul_assoc, ← Complex.exp_add, inner_sub_right,
    Complex.ofReal_sub]; congr 2; ring)

private lemma fourier_euclidTimeFreqShiftFun (t s : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (euclidTimeFreqShiftFun t s f) ξ =
      Complex.exp (2 * Real.pi * Complex.I * (⟪s, t⟫_ℝ : ℂ)) *
        euclidTimeFreqShiftFun s (-t) (𝓕 f) ξ := by
  simp only [Real.fourier_eq', euclidTimeFreqShiftFun_apply, smul_eq_mul]
  rw [← integral_add_right_eq_self _ t, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_); simp only [add_sub_cancel_right]
  rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  have h1 : ⟪y + t, ξ⟫_ℝ = ⟪y, ξ⟫_ℝ + ⟪t, ξ⟫_ℝ := inner_add_left y t ξ
  have h2 : ⟪s, y + t⟫_ℝ = ⟪s, y⟫_ℝ + ⟪s, t⟫_ℝ := inner_add_right s y t
  have h3 : ⟪-t, ξ⟫_ℝ = -⟪t, ξ⟫_ℝ := inner_neg_left t ξ
  have h4 : ⟪y, ξ - s⟫_ℝ = ⟪y, ξ⟫_ℝ - ⟪s, y⟫_ℝ := by rw [inner_sub_right, real_inner_comm y s]
  rw [h1, h2, h3, h4]; push_cast; ring

/-- Multidimensional Fourier intertwining on `L²(ℝᵈ, ℂ)`:
`𝓕 (M_s T_t f) = exp (2πi ⟪s, t⟫) • M_{-t} T_s (𝓕 f)`. -/
theorem fourierTransform_euclidTimeFreqShiftLp (t s : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidTimeFreqShiftLp t s f) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪s, t⟫_ℝ : ℂ)) •
        euclidTimeFreqShiftLp s (-t)
          (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidTimeFreqShiftLp t s g) =
        Complex.exp (2 * Real.pi * Complex.I * (⟪s, t⟫_ℝ : ℂ)) •
          euclidTimeFreqShiftLp s (-t) (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top) f (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : EuclideanSpace ℝ (Fin d) → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have htr2 : MemLp (euclidTranslateFun t φ) 2 volume :=
    hφ2.comp_measurePreserving (measurePreserving_sub_right volume t)
  have htfs_int : Integrable (euclidTimeFreqShiftFun t s φ) volume :=
    (hφ1.comp_sub_right t).norm.mono'
      ((memLp_top_exp_inner s).aestronglyMeasurable.mul
        (hφ1.comp_sub_right t).aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [norm_exp_inner])
  have htfs_mem : MemLp (euclidTimeFreqShiftFun t s φ) 2 volume :=
    htr2.norm.mono'
      ((memLp_top_exp_inner s).aestronglyMeasurable.mul htr2.aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [norm_exp_inner])
  apply Lp.ext
  rw [show φ.toLp 2 volume = hφ2.toLp φ from φ.toLp_of_ne_zero two_ne_zero,
    Lp.ext ((coeFn_euclidTimeFreqShiftLp_toLp t s hφ2).trans htfs_mem.coeFn_toLp.symm),
    show Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hφ2.toLp φ) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ)) from
      Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm)]
  filter_upwards [htfs_int.coeFn_fourier_toLp htfs_mem,
    Lp.coeFn_smul (Complex.exp (2 * Real.pi * Complex.I * (⟪s, t⟫_ℝ : ℂ)))
      (euclidTimeFreqShiftLp s (-t)
        ((hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ)))),
    coeFn_euclidTimeFreqShiftLp_toLp s (-t) (hφ1.memLp_fourier_two hφ2)] with ξ hξ1 hξ2 hξ3
  simp only [Pi.smul_apply, smul_eq_mul] at hξ2
  change ⇑(𝓕 (htfs_mem.toLp (euclidTimeFreqShiftFun t s φ)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ = _
  rw [hξ1, hξ2, hξ3]; exact fourier_euclidTimeFreqShiftFun t s φ ξ

end MultidimTimeFreqShift

/-! ### 2. Gabor orthonormal bases, 1D bridge, Fourier duality, and uniform discreteness -/

section GaborOrthonormalBasis

variable {d : ℕ}

/-- The multidimensional Gabor system `{M_s T_t g}_{(t, s) ∈ T × S}` in `L²(ℝᵈ, ℂ)`. -/
def gaborSetSystemLp (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (T S : Set (EuclideanSpace ℝ (Fin d))) :
    ↥T × ↥S → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  fun ts ↦ euclidTimeFreqShiftLp ts.1.val ts.2.val g

theorem gaborSetSystemLp_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (T S : Set (EuclideanSpace ℝ (Fin d))) :
    gaborSetSystemLp g T S = fun ts ↦ euclidTimeFreqShiftLp ts.1.val ts.2.val g := by rfl

@[simp, grind =] theorem gaborSetSystemLp_apply
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (T S : Set (EuclideanSpace ℝ (Fin d))) (ts : ↥T × ↥S) :
    gaborSetSystemLp g T S ts = euclidTimeFreqShiftLp ts.1.val ts.2.val g := by rfl

/-- Predicate that `{M_s T_t g}_{(t, s) ∈ T × S}` is an orthonormal basis of `L²(ℝᵈ, ℂ)`. -/
def IsGaborOrthonormalBasisLp (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (T S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Orthonormal ℂ (gaborSetSystemLp g T S) ∧
    (Submodule.span ℂ (Set.range (gaborSetSystemLp g T S))).topologicalClosure = ⊤

theorem isGaborOrthonormalBasisLp_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (T S : Set (EuclideanSpace ℝ (Fin d))) :
    IsGaborOrthonormalBasisLp g T S =
      (Orthonormal ℂ (gaborSetSystemLp g T S) ∧
        (Submodule.span ℂ (Set.range (gaborSetSystemLp g T S))).topologicalClosure = ⊤) := by rfl

@[simp, grind =] theorem isGaborOrthonormalBasisLp_iff
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} :
    IsGaborOrthonormalBasisLp g T S ↔
      Orthonormal ℂ (gaborSetSystemLp g T S) ∧
        (Submodule.span ℂ (Set.range (gaborSetSystemLp g T S))).topologicalClosure = ⊤ := by rfl

/-- The `HilbertBasis` bundled from `IsGaborOrthonormalBasisLp g T S`. -/
def IsGaborOrthonormalBasisLp.hilbertBasis
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) :
    HilbertBasis (↥T × ↥S) ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  HilbertBasis.mk h.1 h.2.ge

@[simp, grind =] theorem IsGaborOrthonormalBasisLp.hilbertBasis_apply
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S)
    (ts : ↥T × ↥S) : h.hilbertBasis ts = gaborSetSystemLp g T S ts := by
  rw [IsGaborOrthonormalBasisLp.hilbertBasis, HilbertBasis.coe_mk]

/-- Predicate that `g : ℝᵈ → ℂ` lies in `L²(ℝᵈ, ℂ)` and generates a Gabor orthonormal basis
over `(T, S)`. -/
def IsGaborOrthonormalBasis (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (T S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ hg : MemLp g 2 volume, IsGaborOrthonormalBasisLp (hg.toLp g) T S

theorem isGaborOrthonormalBasis_def (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (T S : Set (EuclideanSpace ℝ (Fin d))) :
    IsGaborOrthonormalBasis g T S =
      ∃ hg : MemLp g 2 volume, IsGaborOrthonormalBasisLp (hg.toLp g) T S := by rfl

@[simp, grind =] theorem isGaborOrthonormalBasis_iff {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {T S : Set (EuclideanSpace ℝ (Fin d))} :
    IsGaborOrthonormalBasis g T S ↔
      ∃ hg : MemLp g 2 volume, IsGaborOrthonormalBasisLp (hg.toLp g) T S := by rfl

/-- Every Gabor orthonormal basis window belongs to `L²(ℝᵈ, ℂ)`. -/
theorem IsGaborOrthonormalBasis.memLp_two {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasis g T S) :
    MemLp g 2 volume := h.1

/-- Almost-everywhere equal windows have identical Gabor orthonormal basis properties. -/
theorem isGaborOrthonormalBasis_congr_ae {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hae : g₁ =ᵐ[volume] g₂) (T S : Set (EuclideanSpace ℝ (Fin d))) :
    IsGaborOrthonormalBasis g₁ T S ↔ IsGaborOrthonormalBasis g₂ T S :=
  ⟨fun ⟨hg₁, hb⟩ ↦ ⟨hg₁.ae_eq hae, by rwa [← MemLp.toLp_congr hg₁ (hg₁.ae_eq hae) hae]⟩,
    fun ⟨hg₂, hb⟩ ↦ ⟨hg₂.ae_eq hae.symm, by rwa [MemLp.toLp_congr (hg₂.ae_eq hae.symm) hg₂ hae]⟩⟩

/-- Canonical linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
def realEquivEuclideanFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' x := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

@[simp, grind =] theorem realEquivEuclideanFinOne_apply (x : ℝ) (i : Fin 1) :
    realEquivEuclideanFinOne x i = x := by rfl

@[simp, grind =] theorem realEquivEuclideanFinOne_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    realEquivEuclideanFinOne.symm v = v 0 := by rfl

/-- `Gabor.realEquivEuclideanFinOne` preserves Lebesgue measure from `ℝ` to
`EuclideanSpace ℝ (Fin 1)`. -/
theorem measurePreserving_realEquivEuclideanFinOne :
    MeasurePreserving realEquivEuclideanFinOne (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ))

/-- `Gabor.realEquivEuclideanFinOne.symm` preserves Lebesgue measure from
`EuclideanSpace ℝ (Fin 1)` to `ℝ`. -/
theorem measurePreserving_realEquivEuclideanFinOne_symm :
    MeasurePreserving realEquivEuclideanFinOne.symm
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- Canonical unitary equivalence `L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(EuclideanSpace ℝ (Fin 1), ℂ)`. -/
def lpRealEquivEuclideanFinOne :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_realEquivEuclideanFinOne_symm
    measurePreserving_realEquivEuclideanFinOne
    (.of_eq (funext fun _ ↦ rfl))

/-- Pointwise a.e. action of `lpRealEquivEuclideanFinOne`. -/
theorem coeFn_lpRealEquivEuclideanFinOne (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(lpRealEquivEuclideanFinOne f) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
      ⇑f ∘ realEquivEuclideanFinOne.symm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_realEquivEuclideanFinOne_symm
    measurePreserving_realEquivEuclideanFinOne (.of_eq (funext fun _ ↦ rfl)) f

/-- Transport of `MemLp.toLp` under `lpRealEquivEuclideanFinOne`. -/
theorem lpRealEquivEuclideanFinOne_toLp_comp {g : ℝ → ℂ} (hg : MemLp g 2 (volume : Measure ℝ))
    (hg1 : MemLp (g ∘ realEquivEuclideanFinOne.symm) 2
      (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    lpRealEquivEuclideanFinOne (hg.toLp g) = hg1.toLp (g ∘ realEquivEuclideanFinOne.symm) :=
  Lp.ext ((coeFn_lpRealEquivEuclideanFinOne (hg.toLp g)).trans
    ((measurePreserving_realEquivEuclideanFinOne_symm.quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp).trans hg1.coeFn_toLp.symm))

/-- Intertwining of 1D and `EuclideanSpace ℝ (Fin 1)` time-frequency shifts under
`lpRealEquivEuclideanFinOne`. -/
theorem lpRealEquivEuclideanFinOne_timeFreqShiftLp (a b : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    lpRealEquivEuclideanFinOne (timeFreqShiftLp a b f) =
      euclidTimeFreqShiftLp (realEquivEuclideanFinOne a) (realEquivEuclideanFinOne b)
        (lpRealEquivEuclideanFinOne f) := Lp.ext (by
  have h1 := coeFn_lpRealEquivEuclideanFinOne (timeFreqShiftLp a b f)
  have h2 := measurePreserving_realEquivEuclideanFinOne_symm.quasiMeasurePreserving.ae_eq_comp
    (coeFn_timeFreqShiftLp a b f)
  have h3 := coeFn_euclidTimeFreqShiftLp (realEquivEuclideanFinOne a)
    (realEquivEuclideanFinOne b) (lpRealEquivEuclideanFinOne f)
  have h4 := (measurePreserving_sub_right
    (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    (realEquivEuclideanFinOne a)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_lpRealEquivEuclideanFinOne f)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx3]
  simp only [Function.comp_apply, timeFreqShiftFun_apply, euclidTimeFreqShiftFun_apply,
    realEquivEuclideanFinOne_symm_apply] at hx2 hx4 ⊢
  rw [hx2, hx4]
  have hinner : ⟪realEquivEuclideanFinOne b, x⟫_ℝ = b * x 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [mul_comm]
  rw [hinner, PiLp.sub_apply, realEquivEuclideanFinOne_apply, Complex.ofReal_mul]
  congr 2; ring)

private lemma orthonormal_and_dense_map_linearIsometryEquiv_iff {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (v : ι → H₁) :
    (Orthonormal ℂ (fun i ↦ U (v i)) ∧
        (Submodule.span ℂ (Set.range fun i ↦ U (v i))).topologicalClosure = ⊤) ↔
      (Orthonormal ℂ v ∧ (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) := by
  classical
  have horth : Orthonormal ℂ (fun i ↦ U (v i)) ↔ Orthonormal ℂ v := by
    simp only [orthonormal_iff_ite, U.inner_map_map]
  have hspan : Submodule.span ℂ (Set.range fun i ↦ U (v i)) =
      (Submodule.span ℂ (Set.range v)).map U.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hcl : (Submodule.span ℂ (Set.range fun i ↦ U (v i))).topologicalClosure = ⊤ ↔
      (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
    rw [hspan]
    constructor <;> intro h
    · rw [eq_top_iff]; intro x _
      have hx : U x ∈ ((Submodule.span ℂ (Set.range v)).map U.toLinearMap).topologicalClosure := by
        rw [h]; trivial
      have hpre := image_closure_subset_closure_image U.symm.continuous
        (Set.mem_image_of_mem U.symm hx)
      rw [LinearIsometryEquiv.symm_apply_apply] at hpre
      have heq : (U.symm '' (((Submodule.span ℂ (Set.range v)).map U.toLinearMap) : Set H₂)) =
          (Submodule.span ℂ (Set.range v) : Set H₁) := by
        ext y; simp [LinearIsometryEquiv.symm_apply_eq]
      change x ∈ closure (Submodule.span ℂ (Set.range v) : Set H₁)
      rw [← heq]; exact hpre
    · rw [eq_top_iff]; intro y _
      have hy : U.symm y ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
        rw [h]; trivial
      have hmem := image_closure_subset_closure_image U.continuous (Set.mem_image_of_mem U hy)
      rw [LinearIsometryEquiv.apply_symm_apply] at hmem
      exact hmem
  exact and_congr horth hcl

private lemma orthonormal_and_dense_unit_smul_iff {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ι → H} {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    (Orthonormal ℂ (fun i ↦ u i • v i) ∧
        (Submodule.span ℂ (Set.range fun i ↦ u i • v i)).topologicalClosure = ⊤) ↔
      (Orthonormal ℂ v ∧ (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) := by
  classical
  have hne : ∀ i, u i ≠ 0 := fun i h0 ↦ by
    have := hu i; rw [h0, norm_zero] at this; norm_num at this
  have horth : Orthonormal ℂ (fun i ↦ u i • v i) ↔ Orthonormal ℂ v := by
    simp only [orthonormal_iff_ite, inner_smul_left, inner_smul_right]
    refine forall₂_congr fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hsq : u i * starRingEnd ℂ (u i) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu i]; norm_num
      simp only [↓reduceIte, ← mul_assoc, hsq, one_mul]
    · simp only [hij, ↓reduceIte, mul_eq_zero, map_eq_zero, hne i, hne j, false_or]
  have hspan : Submodule.span ℂ (Set.range fun i ↦ u i • v i) =
      Submodule.span ℂ (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ (u i) (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      have hmem := Submodule.smul_mem _ (u i)⁻¹ (Submodule.subset_span ⟨i, rfl⟩ :
        u i • v i ∈ Submodule.span ℂ (Set.range fun j ↦ u j • v j))
      simpa [smul_smul, inv_mul_cancel₀ (hne i)] using hmem
  rw [hspan]; exact and_congr_left fun _ ↦ horth

private lemma orthonormal_and_dense_comp_equiv_iff {ι₁ ι₂ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ι₂ → H) (σ : ι₁ ≃ ι₂) :
    (Orthonormal ℂ (v ∘ σ) ∧ (Submodule.span ℂ (Set.range (v ∘ σ))).topologicalClosure = ⊤) ↔
      (Orthonormal ℂ v ∧ (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) := by
  rw [σ.surjective.range_comp]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ by simpa [Function.comp_def] using h.comp σ.symm σ.symm.injective,
      fun h ↦ h.comp σ σ.injective⟩

/-- One-dimensional bridge: `{M_b T_a g}_{(a, b) ∈ T × S}` is an orthonormal basis of `L²(ℝ, ℂ)`
if and only if its image under `lpRealEquivEuclideanFinOne` satisfies
`IsGaborOrthonormalBasisLp` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isGaborOrthonormalBasisLp_real_iff (g : Lp ℂ 2 (volume : Measure ℝ)) (T S : Set ℝ) :
    (Orthonormal ℂ (fun ts : ↥T × ↥S ↦ timeFreqShiftLp ts.1.val ts.2.val g) ∧
      (Submodule.span ℂ (Set.range fun ts : ↥T × ↥S ↦
        timeFreqShiftLp ts.1.val ts.2.val g)).topologicalClosure = ⊤) ↔
    IsGaborOrthonormalBasisLp (lpRealEquivEuclideanFinOne g)
      (realEquivEuclideanFinOne '' T) (realEquivEuclideanFinOne '' S) := by
  let eT : ↥T ≃ ↥(realEquivEuclideanFinOne '' T) :=
    Equiv.Set.image _ T realEquivEuclideanFinOne.injective
  let eS : ↥S ≃ ↥(realEquivEuclideanFinOne '' S) :=
    Equiv.Set.image _ S realEquivEuclideanFinOne.injective
  let σ : ↥T × ↥S ≃ ↥(realEquivEuclideanFinOne '' T) × ↥(realEquivEuclideanFinOne '' S) :=
    Equiv.prodCongr eT eS
  rw [← orthonormal_and_dense_map_linearIsometryEquiv_iff lpRealEquivEuclideanFinOne]
  have hcomp : (fun ts : ↥T × ↥S ↦ lpRealEquivEuclideanFinOne
      (timeFreqShiftLp ts.1.val ts.2.val g)) =
      gaborSetSystemLp (lpRealEquivEuclideanFinOne g)
        (realEquivEuclideanFinOne '' T) (realEquivEuclideanFinOne '' S) ∘ σ :=
    funext fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
      simp only [Function.comp_apply, gaborSetSystemLp_apply, σ, Equiv.prodCongr_apply,
        Prod.map_apply, eT, eS, Equiv.Set.image_apply]
      exact lpRealEquivEuclideanFinOne_timeFreqShiftLp a b g
  rw [hcomp, orthonormal_and_dense_comp_equiv_iff, isGaborOrthonormalBasisLp_iff]

/-- **Fourier duality** for multidimensional Gabor orthonormal bases:
`IsGaborOrthonormalBasisLp g T S ↔ IsGaborOrthonormalBasisLp (𝓕 g) S (-T)`. -/
theorem isGaborOrthonormalBasisLp_fourier_iff
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (T S : Set (EuclideanSpace ℝ (Fin d))) :
    IsGaborOrthonormalBasisLp g T S ↔
      IsGaborOrthonormalBasisLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g) S (-T) := by
  let σ : ↥T × ↥S ≃ ↥S × ↥(-T) :=
    { toFun := fun ts ↦ ⟨ts.2, ⟨-ts.1.val, Set.neg_mem_neg.mpr ts.1.property⟩⟩
      invFun := fun st ↦ ⟨⟨-st.2.val, Set.mem_neg.mp st.2.property⟩, st.1⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp }
  let u : ↥T × ↥S → ℂ :=
      fun ts ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ts.2.val, ts.1.val⟫_ℝ : ℂ))
  have hu : ∀ ts, ‖u ts‖ = 1 := fun ts ↦ norm_exp_inner ts.2.val ts.1.val
  have hmap : (fun ts : ↥T × ↥S ↦
      Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (gaborSetSystemLp g T S ts)) =
      fun ts ↦ u ts • (gaborSetSystemLp
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g) S (-T) ∘ σ) ts :=
    funext fun ⟨⟨t, _⟩, ⟨s, _⟩⟩ ↦ by
      simp only [gaborSetSystemLp_apply, Function.comp_apply, σ, Equiv.coe_fn_mk, u]
      exact fourierTransform_euclidTimeFreqShiftLp t s g
  rw [isGaborOrthonormalBasisLp_iff, isGaborOrthonormalBasisLp_iff,
    ← orthonormal_and_dense_map_linearIsometryEquiv_iff
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ),
    hmap, orthonormal_and_dense_unit_smul_iff hu, orthonormal_and_dense_comp_equiv_iff]

private def unitCubeIndicatorLp (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  indicatorConstLp 2 (measurableSet_unitCubeIco d) (by simp) (1 : ℂ)

private lemma norm_unitCubeIndicatorLp (d : ℕ) : ‖unitCubeIndicatorLp d‖ = 1 := by
  rw [unitCubeIndicatorLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real]

/-- The translation set `T` of a Gabor orthonormal basis is nonempty. -/
theorem IsGaborOrthonormalBasisLp.nonempty_left
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) : T.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
  have hrange : Set.range (gaborSetSystemLp g ∅ S) = ∅ := by
    ext x; simp
  have htop := h.2
  rw [hrange, Submodule.span_empty] at htop
  have hmem : unitCubeIndicatorLp d ∈
      (⊥ : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))).topologicalClosure :=
    by rw [htop]; trivial
  have hcl : unitCubeIndicatorLp d ∈
      closure ({0} : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := hmem
  rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl
  have h1 := norm_unitCubeIndicatorLp d; rw [hcl, norm_zero] at h1; exact zero_ne_one h1

/-- The modulation set `S` of a Gabor orthonormal basis is nonempty. -/
theorem IsGaborOrthonormalBasisLp.nonempty_right
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) : S.Nonempty :=
  ((isGaborOrthonormalBasisLp_fourier_iff g T S).mp h).nonempty_left

/-- The window `g` of a Gabor orthonormal basis has unit `L²` norm. -/
theorem IsGaborOrthonormalBasisLp.norm_eq_one
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) : ‖g‖ = 1 := by
  obtain ⟨t, ht⟩ := h.nonempty_left
  obtain ⟨s, hs⟩ := h.nonempty_right
  have h1 := h.1.1 (⟨t, ht⟩, ⟨s, hs⟩)
  simpa [gaborSetSystemLp_apply] using h1

/-- **Uniform discreteness** of the translation set `T` of a Gabor orthonormal basis. -/
theorem IsGaborOrthonormalBasisLp.exists_pos_le_norm_sub_left
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) :
    ∃ δ > 0, ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → δ ≤ ‖t₁ - t₂‖ := by
  obtain ⟨s₀, hs₀⟩ := h.nonempty_right
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_euclidTranslateLp g) 1 zero_lt_one
  refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hclose : ‖euclidTranslateLp (t₁ - t₂) g - g‖ < 1 := by
    simpa [dist_eq_norm] using hball (by simpa [dist_zero_right] using hlt)
  have horth : ⟪euclidTranslateLp (t₁ - t₂) g, g⟫_ℂ = 0 := by
    have h0 : ⟪gaborSetSystemLp g T S (⟨t₁, ht₁⟩, ⟨s₀, hs₀⟩),
        gaborSetSystemLp g T S (⟨t₂, ht₂⟩, ⟨s₀, hs₀⟩)⟫_ℂ = 0 :=
      h.1.2 (fun heq ↦ hne (congrArg (fun p : ↥T × ↥S ↦ p.1.val) heq))
    simp only [gaborSetSystemLp_apply, euclidTimeFreqShiftLp_apply,
      LinearIsometryEquiv.inner_map_map] at h0
    have hinv : ⟪(euclidTranslateLp t₂).symm (euclidTranslateLp t₁ g), g⟫_ℂ = 0 := by
      simpa [LinearIsometryEquiv.inner_map_eq_flip] using h0
    rwa [euclidTranslateLp_symm, ← euclidTranslateLp_add, neg_add_eq_sub] at hinv
  have hnorm_sq : ‖euclidTranslateLp (t₁ - t₂) g - g‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero,
      LinearIsometryEquiv.norm_map, h.norm_eq_one]; norm_num
  have hlt1 : ‖euclidTranslateLp (t₁ - t₂) g - g‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (euclidTranslateLp (t₁ - t₂) g - g)]
  linarith

/-- **Uniform discreteness** of the modulation set `S` of a Gabor orthonormal basis. -/
theorem IsGaborOrthonormalBasisLp.exists_pos_le_norm_sub_right
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) :
    ∃ δ > 0, ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → δ ≤ ‖s₁ - s₂‖ :=
  ((isGaborOrthonormalBasisLp_fourier_iff g T S).mp h).exists_pos_le_norm_sub_left

private lemma countable_of_uniformly_discrete {A : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → δ ≤ ‖a₁ - a₂‖) : A.Countable := by
  have : DiscreteTopology A := by
    rw [discreteTopology_iff_isOpen_singleton]; intro a
    have heq : ({a} : Set A) = Metric.ball a δ := by
      ext x; refine ⟨by rintro rfl; simpa using hδ, fun hx ↦ ?_⟩
      by_contra hne
      have hdist := hsep x.val x.property a.val a.property (fun hv ↦ hne (Subtype.ext hv))
      rw [← dist_eq_norm] at hdist
      exact not_lt_of_ge hdist hx
    rw [heq]; exact Metric.isOpen_ball
  exact (TopologicalSpace.separableSpace_iff_countable (α := A)).mp inferInstance

/-- The translation set `T` of a Gabor orthonormal basis is countable. -/
theorem IsGaborOrthonormalBasisLp.countable_left
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) : T.Countable :=
  let ⟨_, hδ, hsep⟩ := h.exists_pos_le_norm_sub_left
  countable_of_uniformly_discrete hδ hsep

/-- The modulation set `S` of a Gabor orthonormal basis is countable. -/
theorem IsGaborOrthonormalBasisLp.countable_right
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) : S.Countable :=
  let ⟨_, hδ, hsep⟩ := h.exists_pos_le_norm_sub_right
  countable_of_uniformly_discrete hδ hsep

private lemma finite_and_ncard_box_le_of_uniformly_discrete {A : Set (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → δ ≤ ‖a₁ - a₂‖)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (A ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + r)}).Finite ∧
      (A ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + r)}).ncard ≤
        (⌊r / (δ / (2 * Real.sqrt d + 1))⌋₊ + 1) ^ d := by
  let h : ℝ := δ / (2 * Real.sqrt d + 1)
  have hh : 0 < h := div_pos hδ (by positivity)
  let N : ℕ := ⌊r / h⌋₊ + 1
  let B : Set (EuclideanSpace ℝ (Fin d)) := A ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + r)}
  let f : EuclideanSpace ℝ (Fin d) → (Fin d → Fin N) := fun y i ↦
    ⟨min (⌊(y i - x i) / h⌋₊) (N - 1), by omega⟩
  have hinj : Set.InjOn f B := by
    intro y₁ hy₁ y₂ hy₂ hfeq
    by_contra hne
    have hnorm : δ ≤ ‖y₁ - y₂‖ := hsep y₁ hy₁.1 y₂ hy₂.1 hne
    have hcoord : ∀ i : Fin d, |y₁ i - y₂ i| ≤ h := fun i ↦ by
      have h1 := hy₁.2 i; have h2 := hy₂.2 i
      have hle1 : ⌊(y₁ i - x i) / h⌋₊ ≤ N - 1 := by
        simpa [N] using Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [h1.2]) hh.le)
      have hle2 : ⌊(y₂ i - x i) / h⌋₊ ≤ N - 1 := by
        simpa [N] using Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [h2.2]) hh.le)
      have hfl : ⌊(y₁ i - x i) / h⌋₊ = ⌊(y₂ i - x i) / h⌋₊ := by
        have hv := congrArg (fun g : Fin d → Fin N ↦ (g i).val) hfeq
        simpa [f, min_eq_left hle1, min_eq_left hle2] using hv
      have hnn1 : 0 ≤ (y₁ i - x i) / h := div_nonneg (by linarith [h1.1]) hh.le
      have hnn2 : 0 ≤ (y₂ i - x i) / h := div_nonneg (by linarith [h2.1]) hh.le
      have hlt1 := Nat.lt_floor_add_one ((y₁ i - x i) / h)
      have hlt2 := Nat.lt_floor_add_one ((y₂ i - x i) / h)
      have hge1 := Nat.floor_le hnn1
      have hge2 := Nat.floor_le hnn2
      rw [hfl] at hlt1 hge1
      have hdiff : |(y₁ i - x i) / h - (y₂ i - x i) / h| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hh, div_le_one hh] at hdiff
      exact hdiff
    have hsq : ‖y₁ - y₂‖ ^ 2 ≤ (h * Real.sqrt d) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖(y₁ - y₂) i‖ ^ 2
          ≤ ∑ _i : Fin d, h ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos hh]; exact hcoord i
        _ = h ^ 2 * d := by simp [mul_comm]
    have hle : ‖y₁ - y₂‖ ≤ h * Real.sqrt d := le_of_sq_le_sq hsq (by positivity)
    have hlt : h * Real.sqrt d < δ := by
      have hden : (0 : ℝ) < 2 * Real.sqrt d + 1 := by positivity
      rw [show h * Real.sqrt d = δ * (Real.sqrt d / (2 * Real.sqrt d + 1)) by
        dsimp only [h]; ring]
      have hfrac : Real.sqrt d / (2 * Real.sqrt d + 1) < 1 := by
        rw [div_lt_one hden]; linarith [Real.sqrt_nonneg d]
      nlinarith
    linarith
  have hfin : B.Finite := Set.Finite.of_finite_image (Set.toFinite (f '' B)) hinj
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card B hfin]
  calc hfin.toFinset.card ≤ (Finset.univ : Finset (Fin d → Fin N)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb hab ↦ hinj (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) hab)
    _ = N ^ d := by simp

/-- Uniform finite unit-cube count bound for the translation set `T` of a Gabor ONB. -/
theorem IsGaborOrthonormalBasisLp.exists_unit_cube_card_bound_left
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) :
    ∃ K : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      (T ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + 1)}).Finite ∧
        (T ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + 1)}).ncard ≤ K := by
  obtain ⟨δ, hδ, hsep⟩ := h.exists_pos_le_norm_sub_left
  exact ⟨(⌊(1 : ℝ) / (δ / (2 * Real.sqrt d + 1))⌋₊ + 1) ^ d,
    fun x ↦ finite_and_ncard_box_le_of_uniformly_discrete hδ hsep 1 x⟩

/-- Uniform finite unit-cube count bound for the modulation set `S` of a Gabor ONB. -/
theorem IsGaborOrthonormalBasisLp.exists_unit_cube_card_bound_right
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) :
    ∃ K : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      (S ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + 1)}).Finite ∧
        (S ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + 1)}).ncard ≤ K :=
  ((isGaborOrthonormalBasisLp_fourier_iff g T S).mp h).exists_unit_cube_card_bound_left

end GaborOrthonormalBasis

end Gabor
