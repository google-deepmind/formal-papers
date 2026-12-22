module

public import PaperLib.Analysis.Sobolev.CircleReal.Basic
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Rotation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Operators on Real-Valued `2π`-Periodic Sobolev Spaces

This module develops the fundamental bounded linear and bilinear operators on the real Sobolev
spaces `Sobolev.CircleRealSobolev s`:

* Compactness of Sobolev embeddings (`isCompactOperator_inclusion`) and Ehrling's interpolation
  inequality (`exists_norm_inclusion_le`).
* The differentiation operator `derivative : CircleRealSobolev t →L[ℝ] CircleRealSobolev s` for
  `s + 1 ≤ t`, Sobolev elliptic regularity (`exists_inclusion_eq_and_derivative_eq`),
  differentiability of continuous representatives (`hasDerivAt_toRealContinuousMap`), and
  integration by parts (`inner_derivative_eq_neg`, `inner_derivative_self_eq_zero`).
* The circle reflection isometric equivalence `reflect : CircleRealSobolev s ≃ₗᵢ[ℝ]
  CircleRealSobolev s` (`φ(x) ↦ φ(-x)`).
* The circle shift isometric equivalence `shift θ : CircleRealSobolev s ≃ₗᵢ[ℝ]
  CircleRealSobolev s` (`φ(x) ↦ φ(x + θ)`), strong continuity and differentiability of its orbits,
  and the operator-norm `C^{1,1}` calculus for `shiftInclusionCLM` and `shiftDerivCLM`.
* Pointwise multiplication `mul` and the commutative Banach algebra structure on
  `CircleRealSobolev s` for `1 / 2 < s`, together with the Leibniz rule `derivative_mul`.
* Real Fourier multiplier operators `realMultiplier` between spaces of arbitrary real orders.

## Main definitions

* `Sobolev.CircleRealSobolev.derivative`: continuous real-linear derivative `H^t →L[ℝ] H^s` for
  `s + 1 ≤ t`.
* `Sobolev.CircleRealSobolev.reflect`: linear isometric equivalence `φ(x) ↦ φ(-x)` on `H^s`.
* `Sobolev.CircleRealSobolev.shift`: linear isometric equivalence `φ(x) ↦ φ(x + θ)` on `H^s`.
* `Sobolev.CircleRealSobolev.shiftCLM`, `Sobolev.CircleRealSobolev.shiftInclusionCLM`,
  `Sobolev.CircleRealSobolev.shiftDerivCLM`: operator-valued shift families `H^s →L[ℝ] H^r`.
* `Sobolev.CircleRealSobolev.mul`: continuous bilinear product `H^s →L[ℝ] H^s →L[ℝ] H^s` for
  `1 / 2 < s`.
* `Sobolev.CircleRealSobolev.realMultiplier`: continuous real-linear Fourier multiplier
  `H^t →L[ℝ] H^s`.

## Main statements

* `Sobolev.CircleRealSobolev.isCompactOperator_inclusion`: Rellich compactness of `H^s → H^t` for
  `t < s`.
* `Sobolev.CircleRealSobolev.exists_norm_inclusion_le`: Ehrling's inequality for `r ≤ t < s`.
* `Sobolev.CircleRealSobolev.exists_inclusion_eq_and_derivative_eq`: characterization of `H^(s+1)`
  as elements of `H^s` whose formal derivative lies in `H^s`.
* `Sobolev.CircleRealSobolev.inner_derivative_eq_neg`: integration by parts in `H^s`.
* `Sobolev.CircleRealSobolev.norm_shiftInclusionCLM_taylor_le`,
  `Sobolev.CircleRealSobolev.hasDerivAt_shiftInclusionCLM`,
  `Sobolev.CircleRealSobolev.norm_shiftDerivCLM_sub_le`,
  `Sobolev.CircleRealSobolev.contDiff_shiftInclusionCLM`: operator-norm `C^{1,1}` shift calculus.
* `Sobolev.CircleRealSobolev.derivative_mul`: Leibniz rule for `1 / 2 < s` and `s + 1 ≤ t`.

## References

* M. E. Taylor, *Partial Differential Equations I*, Chapter 3 (Sobolev spaces on the torus).
* Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright, *Small-amplitude periodic traveling
  waves in dimer Fermi-Pasta-Ulam-Tsingou lattices*, arXiv:2412.17733 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real TauCeti Topology
open scoped InnerProductSpace Sobolev.CircleRealSobolev

namespace Sobolev.CircleRealSobolev

variable {r s t : ℝ}

/-! ### Inclusions, compactness, and Ehrling's inequality -/

/-- The operator norm of `inclusion h` is at most `1`. -/
theorem opNorm_inclusion_le (h : t ≤ s) :
    ‖(inclusion h : CircleRealSobolev s →L[ℝ] CircleRealSobolev t)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]
    exact norm_inclusion_le h u

/-- Composition of Sobolev inclusions is the inclusion for the transitive inequality. -/
@[simp]
theorem inclusion_comp_inclusion (h₁ : r ≤ t) (h₂ : t ≤ s) :
    (inclusion h₁).comp (inclusion h₂) = inclusion (h₁.trans h₂) :=
  ContinuousLinearMap.ext fun u ↦ inclusion_inclusion h₁ h₂ u

/-- The self-inclusion `inclusion le_rfl` is the identity operator. -/
theorem inclusion_id :
    (inclusion (le_rfl : s ≤ s) : CircleRealSobolev s →L[ℝ] CircleRealSobolev s) =
      ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext inclusion_refl

private theorem isClosedEmbedding_toComplex (s : ℝ) :
    Topology.IsClosedEmbedding (toComplex : CircleRealSobolev s → CircleSobolev s ℂ) :=
  { toIsInducing := isometry_toComplex.isUniformInducing.isInducing
    injective := isometry_toComplex.injective
    isClosed_range :=
      ((completeSpace_iff_isComplete_range isometry_toComplex.isUniformInducing).1
        inferInstance).isClosed }

/-- **Rellich's theorem** on `CircleRealSobolev`: for `t < s`, the Sobolev inclusion
`inclusion h.le : CircleRealSobolev s →L[ℝ] CircleRealSobolev t` is a compact operator. -/
theorem isCompactOperator_inclusion (h : t < s) :
    IsCompactOperator (inclusion (t := t) (s := s) h.le) := by
  let T : CircleRealSobolev s →L[ℝ] CircleSobolev t ℂ :=
    ((CircleSobolev.inclusion (E := ℂ) h.le).restrictScalars ℝ).comp (toComplexCLM (s := s))
  have hcomp : IsCompactOperator T :=
    (CircleSobolev.isCompactOperator_inclusion (E := ℂ) h).comp_clm (toComplexCLM (s := s))
  obtain ⟨K, hK, hKf⟩ := hcomp.image_ball_subset_compact 1
  refine (isCompactOperator_iff_image_ball_subset_compact (inclusion h.le).toLinearMap one_pos).2
    ⟨toComplex ⁻¹' K, (isClosedEmbedding_toComplex t).isCompact_preimage hK, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hKf ⟨u, hu, rfl⟩

/-- **Ehrling's inequality** on `CircleRealSobolev`: for `r ≤ t < s` and `ε > 0`, there exists
`C ≥ 0` such that `‖inclusion hts.le u‖ ≤ ε * ‖u‖ + C * ‖inclusion (hrt.trans hts.le) u‖`. -/
theorem exists_norm_inclusion_le (hrt : r ≤ t) (hts : t < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : CircleRealSobolev s,
      ‖inclusion hts.le u‖ ≤ ε * ‖u‖ + C * ‖inclusion (hrt.trans hts.le) u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    CircleSobolev.exists_norm_inclusion_le (E := ℂ) (hrt.trans hts.le) hts hε
  exact ⟨C, hC0, fun u ↦ hC u.toComplex⟩

/-! ### The derivative operator -/

private theorem derivFactor_two_pi (n : ℤ) :
    (2 * π * I * n / ((2 * π : ℝ) : ℂ) : ℂ) = I * n := by
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  rw [Complex.ofReal_mul]
  field_simp [h2pi]
  push_cast
  ring

/-- The continuous real-linear differentiation operator `H^t →L[ℝ] H^s` for `s + 1 ≤ t`,
multiplying the `n`-th Fourier coefficient by `I * n`. -/
def derivative (h : s + 1 ≤ t) : CircleRealSobolev t →L[ℝ] CircleRealSobolev s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨CircleSobolev.derivative (2 * π) h u.toComplex, fun n ↦ by
          have hfac : (2 * (π : ℂ) * I * ((-n : ℤ) : ℂ) / ((2 * π : ℝ) : ℂ)) =
              -(I * (n : ℂ)) := by
            have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
            push_cast
            field_simp [h2pi]
          have hfac' : (2 * (π : ℂ) * I * (n : ℂ) / ((2 * π : ℝ) : ℂ)) = I * (n : ℂ) := by
            have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
            push_cast
            field_simp [h2pi]
          simp only [CircleSobolev.coeff_derivative, smul_eq_mul, toComplex_coeff]
          rw [hfac, hfac', u.coeff_neg_eq, star_def, map_mul, map_mul, Complex.conj_I,
            map_intCast]
          ring⟩
      map_add' := fun u v ↦
        CircleRealSobolev.ext (map_add (CircleSobolev.derivative (2 * π) h) _ _)
      map_smul' := fun c u ↦ by
        refine CircleRealSobolev.ext ?_
        change CircleSobolev.derivative (2 * π) h (c • u.toComplex) =
          c • CircleSobolev.derivative (2 * π) h u.toComplex
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul] }
    1 fun u ↦ by
      rw [one_mul, norm_def]
      have h1 := CircleSobolev.norm_derivative_le (2 * π) h u.toComplex
      simpa [div_self Real.two_pi_pos.ne'] using h1

@[simp]
theorem toComplex_derivative (h : s + 1 ≤ t) (u : CircleRealSobolev t) :
    (derivative h u).toComplex = CircleSobolev.derivative (2 * π) h u.toComplex :=
  rfl

@[simp]
theorem coeff_derivative (h : s + 1 ≤ t) (u : CircleRealSobolev t) (n : ℤ) :
    (derivative h u).coeff n = (I * n : ℂ) * u.coeff n := by
  rw [← toComplex_coeff, toComplex_derivative, CircleSobolev.coeff_derivative, smul_eq_mul,
    derivFactor_two_pi]
  rfl

/-- Differentiation is contractive from `H^t` to `H^s` when `s + 1 ≤ t`:
`‖derivative h u‖ ≤ ‖u‖`. -/
theorem norm_derivative_le (h : s + 1 ≤ t) (u : CircleRealSobolev t) :
    ‖derivative h u‖ ≤ ‖u‖ := by
  rw [norm_def, toComplex_derivative]
  have h1 := CircleSobolev.norm_derivative_le (2 * π) h u.toComplex
  simpa [div_self Real.two_pi_pos.ne'] using h1

/-- The operator norm of `derivative h` is at most `1`. -/
theorem opNorm_derivative_le (h : s + 1 ≤ t) :
    ‖(derivative h : CircleRealSobolev t →L[ℝ] CircleRealSobolev s)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]
    exact norm_derivative_le h u

/-- For `t = s + 1`, the `H^t` norm squared is controlled by the `H^s` norms squared of `u` and
`derivative h.le u`. -/
theorem norm_sq_le_of_derivative (h : s + 1 = t) (u : CircleRealSobolev t) :
    ‖u‖ ^ 2 ≤ 2 * ‖inclusion (show s ≤ t by linarith) u‖ ^ 2 + 2 * ‖derivative h.le u‖ ^ 2 := by
  have h1 := CircleSobolev.norm_sq_le_of_derivative (2 * π) h u.toComplex
  simp only [div_self Real.two_pi_pos.ne', one_pow, mul_one] at h1
  rw [norm_def, norm_def, norm_def, toComplex_inclusion, toComplex_derivative]
  exact h1

/-- The complex Sobolev representative of `constMode v` is `CircleSobolev.single 0 (v : ℂ)`. -/
theorem toComplex_constMode (v : ℝ) :
    (constMode (s := s) v).toComplex = CircleSobolev.single 0 (v : ℂ) :=
  CircleSobolev.ext (funext fun n ↦ by simp)

/-- The derivative of a cosine mode `v * cos (k x)` is `-k • sinMode k v`. -/
@[simp]
theorem derivative_cosMode (h : s + 1 ≤ t) (k : ℤ) (v : ℝ) :
    derivative h (cosMode k v) = -(k • sinMode k v) := by
  refine toComplex_injective ?_
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  have hcos : (cosMode (s := t) k v).toComplex =
      CircleSobolev.single k ((v : ℂ) / 2) + CircleSobolev.single (-k) ((v : ℂ) / 2) := rfl
  have hsin : (sinMode (s := s) k v).toComplex =
      CircleSobolev.single k (-(v : ℂ) * I / 2) +
        CircleSobolev.single (-k) ((v : ℂ) * I / 2) := rfl
  rw [toComplex_derivative, hcos, map_add, CircleSobolev.derivative_single,
    CircleSobolev.derivative_single, toComplex_neg, toComplex_zsmul, hsin,
    ← Int.cast_smul_eq_zsmul ℂ k, smul_add, neg_add, ← map_smul, ← map_smul,
    ← map_neg, ← map_neg]
  congr 1 <;> congr 1 <;>
  · simp only [smul_eq_mul, Int.cast_neg]
    push_cast
    field_simp [h2pi]

/-- The derivative of a sine mode `v * sin (k x)` is `k • cosMode k v`. -/
@[simp]
theorem derivative_sinMode (h : s + 1 ≤ t) (k : ℤ) (v : ℝ) :
    derivative h (sinMode k v) = k • cosMode k v := by
  refine toComplex_injective ?_
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  have hcos : (cosMode (s := s) k v).toComplex =
      CircleSobolev.single k ((v : ℂ) / 2) + CircleSobolev.single (-k) ((v : ℂ) / 2) := rfl
  have hsin : (sinMode (s := t) k v).toComplex =
      CircleSobolev.single k (-(v : ℂ) * I / 2) +
        CircleSobolev.single (-k) ((v : ℂ) * I / 2) := rfl
  rw [toComplex_derivative, hsin, map_add, CircleSobolev.derivative_single,
    CircleSobolev.derivative_single, toComplex_zsmul, hcos, ← Int.cast_smul_eq_zsmul ℂ k,
    smul_add, ← map_smul, ← map_smul]
  congr 1 <;> congr 1 <;>
  · simp only [smul_eq_mul, Int.cast_neg]
    push_cast
    field_simp [h2pi]
    linear_combination -(v : ℂ) * (k : ℂ) * Complex.I_sq

/-- The derivative of a constant mode is zero. -/
@[simp]
theorem derivative_constMode (h : s + 1 ≤ t) (v : ℝ) :
    derivative h (constMode v) = 0 :=
  ext_coeff fun n ↦ by
    simp only [coeff_derivative, coeff_constMode, coeff_zero, Pi.single_apply]
    split_ifs with hn
    · subst hn; simp
    · simp

@[simp]
theorem derivative_inclusion {u : ℝ} (h : s + 1 ≤ t) (htu : t ≤ u) (a : CircleRealSobolev u) :
    derivative h (inclusion htu a) = derivative (h.trans htu) a :=
  ext_coeff fun n ↦ by simp

@[simp]
theorem inclusion_derivative (hrs : r ≤ s) (h : s + 1 ≤ t) (a : CircleRealSobolev t) :
    inclusion hrs (derivative h a) = derivative (by linarith) a :=
  ext_coeff fun n ↦ by simp

/-- The kernel of `derivative h` consists exactly of the constant modes. -/
theorem derivative_eq_zero_iff (h : s + 1 ≤ t) (u : CircleRealSobolev t) :
    derivative h u = 0 ↔ u = constMode (u.coeff 0).re := by
  have hu0 : ((u.coeff 0).re : ℂ) = u.coeff 0 :=
    Complex.ext rfl (im_coeff_zero u).symm
  rw [← toComplex_injective.eq_iff, toComplex_derivative, toComplex_zero,
    CircleSobolev.derivative_eq_zero_iff (2 * π) h, ← toComplex_injective.eq_iff,
    toComplex_constMode, hu0]
  rfl

/-- An element `u ∈ H^s` whose formal derivative `(I * n) * u.coeff n` belongs to `H^s`
comes from an element `w ∈ H^(s + 1)` with `derivative le_rfl w = v`. -/
theorem exists_inclusion_eq_and_derivative_eq (u v : CircleRealSobolev s)
    (hv : ∀ n : ℤ, v.coeff n = (I * n : ℂ) * u.coeff n) :
    ∃ w : CircleRealSobolev (s + 1), inclusion (by linarith) w = u ∧ derivative le_rfl w = v := by
  obtain ⟨c, hcu, hcv⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq (2 * π) u.toComplex v.toComplex fun n ↦ by
      rw [toComplex_coeff, toComplex_coeff, smul_eq_mul, derivFactor_two_pi, hv n]
  have hc_neg (n : ℤ) : c.coeff (-n) = star (c.coeff n) := by
    have h1 := congrArg (fun a : CircleSobolev s ℂ ↦ a.coeff (-n)) hcu
    have h2 := congrArg (fun a : CircleSobolev s ℂ ↦ a.coeff n) hcu
    simp only [CircleSobolev.coeff_inclusion, toComplex_coeff] at h1 h2
    rw [h1, h2, u.coeff_neg_eq]
  refine ⟨⟨c, hc_neg⟩, toComplex_injective hcu, toComplex_injective ?_⟩
  simpa only [toComplex_derivative] using hcv

/-- For `1 / 2 < s` and `s + 1 ≤ t`, the continuous representative of `u : CircleRealSobolev t` is
classically differentiable on `ℝ` with derivative equal to the continuous representative of
`derivative h u`. -/
theorem hasDerivAt_toRealContinuousMap (hs : 1 / 2 < s) (h : s + 1 ≤ t)
    (u : CircleRealSobolev t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ toRealContinuousMap (by linarith) u y)
      (toRealContinuousMap hs (derivative h u) x) x := by
  have hc := CircleSobolev.hasDerivAt_toContinuousMap (2 * π) hs h u.toComplex x
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv (by
    simp only [Complex.reCLM_apply, toRealContinuousMap_apply, toComplex_derivative])

/-- Integration by parts in `CircleRealSobolev s`: `derivative h` is skew-adjoint against
`inclusion h'` for all `s + 1 ≤ t` and `s ≤ t`. -/
theorem inner_derivative_eq_neg (h : s + 1 ≤ t) (h' : s ≤ t) (u v : CircleRealSobolev t) :
    inner ℝ (derivative h u) (inclusion h' v) = -inner ℝ (inclusion h' u) (derivative h v) := by
  have hu := hasSum_inner (derivative h u) (inclusion h' v)
  have hv := (hasSum_inner (inclusion h' u) (derivative h v)).neg
  refine hu.unique (hv.congr_fun fun n ↦ ?_)
  simp only [coeff_derivative, coeff_inclusion, Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

/-- Skew-symmetry vanishes on the diagonal: `⟪derivative h u, inclusion h' u⟫ = 0`. -/
theorem inner_derivative_self_eq_zero (h : s + 1 ≤ t) (h' : s ≤ t) (u : CircleRealSobolev t) :
    inner ℝ (derivative h u) (inclusion h' u) = 0 := by
  have h1 := inner_derivative_eq_neg h h' u u
  rw [real_inner_comm (derivative h u) (inclusion h' u)] at h1
  linarith

/-- Symmetric form of `inner_derivative_self_eq_zero` with `inclusion` on the left. -/
theorem inner_inclusion_derivative_self_eq_zero (h : s + 1 ≤ t) (h' : s ≤ t)
    (u : CircleRealSobolev t) :
    inner ℝ (inclusion h' u) (derivative h u) = 0 := by
  rw [real_inner_comm]
  exact inner_derivative_self_eq_zero h h' u

/-! ### Reflection operator -/

/-- The reflection `R φ(x) = φ(-x)` on `CircleRealSobolev s`, reversing Fourier indices
`n ↦ -n`. -/
def reflect : CircleRealSobolev s ≃ₗᵢ[ℝ] CircleRealSobolev s where
  toFun u :=
    ⟨CircleSobolev.reflect u.toComplex, fun n ↦ by
      simp only [CircleSobolev.coeff_reflect, neg_neg, toComplex_coeff, u.coeff_neg_eq,
        star_star]⟩
  invFun u :=
    ⟨CircleSobolev.reflect u.toComplex, fun n ↦ by
      simp only [CircleSobolev.coeff_reflect, neg_neg, toComplex_coeff, u.coeff_neg_eq,
        star_star]⟩
  map_add' u v := CircleRealSobolev.ext (map_add CircleSobolev.reflect _ _)
  map_smul' c u := by
    refine CircleRealSobolev.ext ?_
    change CircleSobolev.reflect (c • u.toComplex) = c • CircleSobolev.reflect u.toComplex
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  left_inv u := ext_coeff fun n ↦ by
    change (CircleSobolev.reflect (CircleSobolev.reflect u.toComplex)).coeff n = u.coeff n
    simp
  right_inv u := ext_coeff fun n ↦ by
    change (CircleSobolev.reflect (CircleSobolev.reflect u.toComplex)).coeff n = u.coeff n
    simp
  norm_map' u := (CircleSobolev.reflect : CircleSobolev s ℂ ≃ₗᵢ[ℂ] _).norm_map u.toComplex

@[simp]
theorem toComplex_reflect (u : CircleRealSobolev s) :
    (reflect u).toComplex = CircleSobolev.reflect u.toComplex :=
  rfl

@[simp]
theorem coeff_reflect (u : CircleRealSobolev s) (n : ℤ) :
    (reflect u).coeff n = u.coeff (-n) := by
  rw [← toComplex_coeff, toComplex_reflect, CircleSobolev.coeff_reflect]
  rfl

/-- Reflecting Fourier indices equals complex conjugation of each coefficient. -/
theorem coeff_reflect_eq_star (u : CircleRealSobolev s) (n : ℤ) :
    (reflect u).coeff n = star (u.coeff n) := by
  rw [coeff_reflect, u.coeff_neg_eq]

@[simp]
theorem reflect_symm :
    (reflect : CircleRealSobolev s ≃ₗᵢ[ℝ] CircleRealSobolev s).symm = reflect :=
  rfl

@[simp]
theorem reflect_reflect (u : CircleRealSobolev s) : reflect (reflect u) = u :=
  ext_coeff fun n ↦ by simp

/-- For `1 / 2 < s`, the continuous representative of `reflect u` at `x` is `u (-x)`. -/
@[simp]
theorem toRealContinuousMap_reflect (hs : 1 / 2 < s) (u : CircleRealSobolev s)
    (x : AddCircle (2 * π)) :
    toRealContinuousMap hs (reflect u) x = toRealContinuousMap hs u (-x) := by
  rw [← Complex.ofReal_inj, ofReal_toRealContinuousMap_apply, ofReal_toRealContinuousMap_apply,
    toComplex_reflect, CircleSobolev.toContinuousMap_apply, CircleSobolev.toContinuousMap_apply,
    ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, CircleSobolev.coeff_reflect, neg_neg, toComplex_coeff]
  congr 1
  simp [neg_smul, smul_neg]

@[simp]
theorem reflect_cosMode (k : ℤ) (v : ℝ) :
    reflect (cosMode (s := s) k v) = cosMode k v := by
  refine toComplex_injective ?_
  have hsingle (m : ℤ) (x : ℂ) :
      CircleSobolev.reflect (CircleSobolev.single (s := s) m x) =
        CircleSobolev.single (-m) x :=
    CircleSobolev.ext (funext fun p ↦ by simp [Pi.single_apply, neg_eq_iff_eq_neg])
  have hcos : (cosMode (s := s) k v).toComplex =
      CircleSobolev.single k ((v : ℂ) / 2) + CircleSobolev.single (-k) ((v : ℂ) / 2) := rfl
  rw [toComplex_reflect, hcos, map_add, hsingle, hsingle, neg_neg, add_comm]

@[simp]
theorem reflect_sinMode (k : ℤ) (v : ℝ) :
    reflect (sinMode (s := s) k v) = -sinMode k v := by
  refine toComplex_injective ?_
  have hsingle (m : ℤ) (x : ℂ) :
      CircleSobolev.reflect (CircleSobolev.single (s := s) m x) =
        CircleSobolev.single (-m) x :=
    CircleSobolev.ext (funext fun p ↦ by simp [Pi.single_apply, neg_eq_iff_eq_neg])
  have hsin : (sinMode (s := s) k v).toComplex =
      CircleSobolev.single k (-(v : ℂ) * I / 2) +
        CircleSobolev.single (-k) ((v : ℂ) * I / 2) := rfl
  rw [toComplex_reflect, toComplex_neg, hsin, map_add, hsingle, hsingle, neg_neg, neg_add,
    ← map_neg, ← map_neg, add_comm]
  congr 2 <;> ring

@[simp]
theorem reflect_constMode (v : ℝ) :
    reflect (constMode (s := s) v) = constMode v :=
  reflect_cosMode 0 v

@[simp]
theorem inclusion_reflect (h : t ≤ s) (u : CircleRealSobolev s) :
    inclusion h (reflect u) = reflect (inclusion h u) :=
  ext_coeff fun n ↦ by simp

@[simp]
theorem derivative_reflect (h : s + 1 ≤ t) (u : CircleRealSobolev t) :
    derivative h (reflect u) = -reflect (derivative h u) :=
  ext_coeff fun n ↦ by
    simp only [coeff_derivative, coeff_reflect, coeff_neg_apply, Int.cast_neg]
    ring

/-- Reflection preserves the real Sobolev inner product. -/
theorem inner_reflect (u v : CircleRealSobolev s) :
    inner ℝ (reflect u) (reflect v) = inner ℝ u v :=
  reflect.inner_map_map u v

/-- Reflection is self-adjoint in `CircleRealSobolev s`:
`⟪reflect u, v⟫ = ⟪u, reflect v⟫`. -/
theorem inner_reflect_left (u v : CircleRealSobolev s) :
    inner ℝ (reflect u) v = inner ℝ u (reflect v) := by
  calc
    inner ℝ (reflect u) v = inner ℝ (reflect (reflect u)) (reflect v) :=
      (inner_reflect (reflect u) v).symm
    _ = inner ℝ u (reflect v) := by rw [reflect_reflect]

/-! ### Shift operator and `C^{1,1}` shift calculus -/

/-- The `2π`-periodic Fourier monomial `AddCircle.fourier (T := 2 * π) n` evaluated at a real
number `θ` equals `Complex.exp (I * n * θ)`. -/
private theorem fourier_two_pi_coe_eq_cexp (n : ℤ) (θ : ℝ) :
    AddCircle.fourier (T := 2 * π) n (θ : AddCircle (2 * π)) = Complex.exp (I * n * θ) := by
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp [h2pi]

/-- The shift (rotation) `S^θ φ(x) = φ(x + θ)` on `CircleRealSobolev s`, as a real linear
isometric equivalence. -/
def shift (θ : ℝ) : CircleRealSobolev s ≃ₗᵢ[ℝ] CircleRealSobolev s where
  toFun u :=
    ⟨CircleSobolev.rotate (θ : AddCircle (2 * π)) u.toComplex, fun n ↦ by
      simp only [CircleSobolev.coeff_rotate, smul_eq_mul, fourier_two_pi_coe_eq_cexp,
        toComplex_coeff, u.coeff_neg_eq, Int.cast_neg]
      rw [star_mul', star_def, ← Complex.exp_conj]
      simp⟩
  invFun u :=
    ⟨CircleSobolev.rotate ((-θ : ℝ) : AddCircle (2 * π)) u.toComplex, fun n ↦ by
      simp only [CircleSobolev.coeff_rotate, smul_eq_mul, fourier_two_pi_coe_eq_cexp,
        toComplex_coeff, u.coeff_neg_eq, Int.cast_neg, Complex.ofReal_neg]
      rw [star_mul', star_def, ← Complex.exp_conj]
      simp⟩
  map_add' u v := CircleRealSobolev.ext (map_add (CircleSobolev.rotate _) _ _)
  map_smul' c u := by
    refine CircleRealSobolev.ext ?_
    change CircleSobolev.rotate (θ : AddCircle (2 * π)) (c • u.toComplex) =
      c • CircleSobolev.rotate (θ : AddCircle (2 * π)) u.toComplex
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  left_inv u := ext_coeff fun n ↦ by
    change (CircleSobolev.rotate ((-θ : ℝ) : AddCircle (2 * π))
      (CircleSobolev.rotate (θ : AddCircle (2 * π)) u.toComplex)).coeff n = u.coeff n
    rw [← CircleSobolev.rotate_add, ← AddCircle.coe_add, neg_add_cancel, AddCircle.coe_zero,
      CircleSobolev.rotate_zero]
    rfl
  right_inv u := ext_coeff fun n ↦ by
    change (CircleSobolev.rotate (θ : AddCircle (2 * π))
      (CircleSobolev.rotate ((-θ : ℝ) : AddCircle (2 * π)) u.toComplex)).coeff n = u.coeff n
    rw [← CircleSobolev.rotate_add, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero,
      CircleSobolev.rotate_zero]
    rfl
  norm_map' u :=
    (CircleSobolev.rotate (θ : AddCircle (2 * π)) : CircleSobolev s ℂ ≃ₗᵢ[ℂ] _).norm_map
      u.toComplex

@[simp]
theorem toComplex_shift (θ : ℝ) (u : CircleRealSobolev s) :
    (shift θ u).toComplex = CircleSobolev.rotate (θ : AddCircle (2 * π)) u.toComplex :=
  rfl

@[simp]
theorem coeff_shift (θ : ℝ) (u : CircleRealSobolev s) (n : ℤ) :
    (shift θ u).coeff n = Complex.exp (I * n * θ) * u.coeff n := by
  rw [← toComplex_coeff, toComplex_shift, CircleSobolev.coeff_rotate, smul_eq_mul,
    fourier_two_pi_coe_eq_cexp]
  rfl

/-- Shift coefficients expressed directly via `AddCircle.fourier (T := 2 * π)`. -/
theorem coeff_shift_eq_fourier (θ : ℝ) (u : CircleRealSobolev s) (n : ℤ) :
    (shift θ u).coeff n =
      AddCircle.fourier (T := 2 * π) n (θ : AddCircle (2 * π)) * u.coeff n := by
  rw [coeff_shift, fourier_two_pi_coe_eq_cexp]

@[simp]
theorem shift_zero (u : CircleRealSobolev s) : shift 0 u = u :=
  ext_coeff fun n ↦ by simp

theorem shift_add (θ₁ θ₂ : ℝ) (u : CircleRealSobolev s) :
    shift (θ₁ + θ₂) u = shift θ₁ (shift θ₂ u) :=
  ext_coeff fun n ↦ by
    simp only [coeff_shift, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring

@[simp]
theorem shift_symm (θ : ℝ) :
    (shift (s := s) θ).symm = shift (-θ) :=
  LinearIsometryEquiv.ext fun _ ↦ toComplex_injective rfl

@[simp]
theorem inclusion_shift (h : t ≤ s) (θ : ℝ) (u : CircleRealSobolev s) :
    inclusion h (shift θ u) = shift θ (inclusion h u) :=
  ext_coeff fun n ↦ by simp

@[simp]
theorem derivative_shift (h : s + 1 ≤ t) (θ : ℝ) (u : CircleRealSobolev t) :
    derivative h (shift θ u) = shift θ (derivative h u) :=
  ext_coeff fun n ↦ by
    simp only [coeff_derivative, coeff_shift]
    ring

/-- Commutation relation between shift and reflection: `S^θ ∘ R = R ∘ S^{-θ}`. -/
theorem shift_reflect (θ : ℝ) (u : CircleRealSobolev s) :
    shift θ (reflect u) = reflect (shift (-θ) u) :=
  ext_coeff fun n ↦ by
    simp only [coeff_shift, coeff_reflect, Int.cast_neg, Complex.ofReal_neg, mul_neg, neg_mul,
      neg_neg]

/-- For `1 / 2 < s`, shifting in `CircleRealSobolev s` shifts the continuous representative by
`+ θ`. -/
@[simp]
theorem toRealContinuousMap_shift (hs : 1 / 2 < s) (θ : ℝ) (u : CircleRealSobolev s)
    (x : AddCircle (2 * π)) :
    toRealContinuousMap hs (shift θ u) x =
      toRealContinuousMap hs u (x + (θ : AddCircle (2 * π))) := by
  rw [← Complex.ofReal_inj, ofReal_toRealContinuousMap_apply, ofReal_toRealContinuousMap_apply,
    toComplex_shift, CircleSobolev.toContinuousMap_rotate]

@[simp]
theorem shift_constMode (θ : ℝ) (v : ℝ) :
    shift θ (constMode (s := s) v) = constMode v :=
  ext_coeff fun n ↦ by
    simp only [coeff_shift, coeff_constMode, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp

theorem shift_cosMode (θ : ℝ) (k : ℤ) (v : ℝ) :
    shift θ (cosMode (s := s) k v) =
      Real.cos (k * θ) • cosMode k v - Real.sin (k * θ) • sinMode k v := by
  refine toComplex_injective ?_
  have hcos : (cosMode (s := s) k v).toComplex =
      CircleSobolev.single k ((v : ℂ) / 2) + CircleSobolev.single (-k) ((v : ℂ) / 2) := rfl
  have hsin : (sinMode (s := s) k v).toComplex =
      CircleSobolev.single k (-(v : ℂ) * I / 2) +
        CircleSobolev.single (-k) ((v : ℂ) * I / 2) := rfl
  have hexp (m : ℤ) : Complex.exp (I * m * θ) =
      (Real.cos (m * θ) : ℂ) + (Real.sin (m * θ) : ℂ) * I := by
    rw [show (I * m * θ : ℂ) = ((m * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [toComplex_shift, hcos, map_add, CircleSobolev.rotate_single, CircleSobolev.rotate_single,
    toComplex_sub, toComplex_smul, toComplex_smul, hcos, hsin, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_add, smul_add, sub_eq_add_neg, neg_add, add_add_add_comm,
    ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_neg, ← map_neg,
    ← map_add, ← map_add]
  congr 1
  · congr 1
    rw [fourier_two_pi_coe_eq_cexp, hexp]
    apply Complex.ext <;> simp <;> ring
  · congr 1
    rw [fourier_two_pi_coe_eq_cexp, hexp]
    apply Complex.ext <;> simp <;> ring

theorem shift_sinMode (θ : ℝ) (k : ℤ) (v : ℝ) :
    shift θ (sinMode (s := s) k v) =
      Real.sin (k * θ) • cosMode k v + Real.cos (k * θ) • sinMode k v := by
  refine toComplex_injective ?_
  have hcos : (cosMode (s := s) k v).toComplex =
      CircleSobolev.single k ((v : ℂ) / 2) + CircleSobolev.single (-k) ((v : ℂ) / 2) := rfl
  have hsin : (sinMode (s := s) k v).toComplex =
      CircleSobolev.single k (-(v : ℂ) * I / 2) +
        CircleSobolev.single (-k) ((v : ℂ) * I / 2) := rfl
  have hexp (m : ℤ) : Complex.exp (I * m * θ) =
      (Real.cos (m * θ) : ℂ) + (Real.sin (m * θ) : ℂ) * I := by
    rw [show (I * m * θ : ℂ) = ((m * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [toComplex_shift, hsin, map_add, CircleSobolev.rotate_single, CircleSobolev.rotate_single,
    toComplex_add, toComplex_smul, toComplex_smul, hcos, hsin, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_add, smul_add, add_add_add_comm,
    ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  · congr 1
    rw [fourier_two_pi_coe_eq_cexp, hexp]
    apply Complex.ext <;> simp <;> ring
  · congr 1
    rw [fourier_two_pi_coe_eq_cexp, hexp]
    apply Complex.ext <;> simp <;> ring

/-- Shift adjointness in `CircleRealSobolev s`:
`⟪shift θ u, v⟫ = ⟪u, shift (-θ) v⟫`. -/
theorem inner_shift (θ : ℝ) (u v : CircleRealSobolev s) :
    inner ℝ (shift θ u) v = inner ℝ u (shift (-θ) v) := by
  calc
    inner ℝ (shift θ u) v
      = inner ℝ (shift θ u) (shift θ (shift (-θ) v)) := by
        rw [← shift_add, add_neg_cancel, shift_zero]
    _ = inner ℝ u (shift (-θ) v) := (shift θ).inner_map_map u (shift (-θ) v)

/-- Shifting both arguments preserves the inner product. -/
theorem inner_shift_shift (θ : ℝ) (u v : CircleRealSobolev s) :
    inner ℝ (shift θ u) (shift θ v) = inner ℝ u v :=
  (shift θ).inner_map_map u v

/-- Strong continuity of `θ ↦ shift θ u` on `CircleRealSobolev s`. -/
theorem continuous_shift_apply (u : CircleRealSobolev s) :
    Continuous fun θ : ℝ ↦ shift θ u := by
  rw [isometry_toComplex.isUniformInducing.isInducing.continuous_iff]
  exact (CircleSobolev.continuous_rotate_apply u.toComplex).comp (AddCircle.continuous_mk' (2 * π))

/-- Joint continuity of `(θ, u) ↦ shift θ u` on `ℝ × CircleRealSobolev s`. -/
theorem continuous_shift :
    Continuous fun p : ℝ × CircleRealSobolev s ↦ shift p.1 p.2 := by
  rw [isometry_toComplex.isUniformInducing.isInducing.continuous_iff]
  exact CircleSobolev.continuous_rotate.comp
    ((AddCircle.continuous_mk' (2 * π)).prodMap isometry_toComplex.continuous)

/-- Lipschitz bound on shift orbits for `s + 1 ≤ t`:
`‖shift φ (inclusion _ u) - shift ψ (inclusion _ u)‖ ≤ |φ - ψ| * ‖derivative h u‖`. -/
theorem norm_shift_sub_shift_le (h : s + 1 ≤ t) (u : CircleRealSobolev t) (φ ψ : ℝ) :
    ‖shift φ (inclusion (by linarith : s ≤ t) u) -
        shift ψ (inclusion (by linarith : s ≤ t) u)‖ ≤
      |φ - ψ| * ‖derivative h u‖ :=
  CircleSobolev.norm_rotate_sub_rotate_le (T := 2 * π) h u.toComplex φ ψ

/-- Strong differentiability of shift orbits: for `s + 1 ≤ t` and `u : CircleRealSobolev t`,
`φ ↦ shift φ (inclusion _ u)` has derivative `shift θ (derivative h u)` at `θ`. -/
theorem hasDerivAt_shift (h : s + 1 ≤ t) (u : CircleRealSobolev t) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ shift φ (inclusion (by linarith : s ≤ t) u))
      (shift θ (derivative h u)) θ := by
  have hc := CircleSobolev.hasDerivAt_rotate (T := 2 * π) h u.toComplex θ
  rw [hasDerivAt_iff_tendsto_slope_zero] at hc ⊢
  rw [isometry_toComplex.isUniformInducing.isInducing.tendsto_nhds_iff]
  simpa [Function.comp_def, toComplex_sub, toComplex_smul, toComplex_shift, toComplex_inclusion,
    toComplex_derivative] using hc

/-! #### Operator-valued shift maps and `C^{1,1}` calculus -/

/-- The shift `S^r(θ)` as a bounded linear operator
`CircleRealSobolev r →L[ℝ] CircleRealSobolev r`. -/
def shiftCLM (r : ℝ) (θ : ℝ) : CircleRealSobolev r →L[ℝ] CircleRealSobolev r :=
  (shift (s := r) θ).toLinearIsometry.toContinuousLinearMap

@[simp]
theorem shiftCLM_apply (r : ℝ) (θ : ℝ) (u : CircleRealSobolev r) :
    shiftCLM r θ u = shift θ u :=
  rfl

theorem coeff_shiftCLM (r : ℝ) (θ : ℝ) (u : CircleRealSobolev r) (n : ℤ) :
    (shiftCLM r θ u).coeff n = Complex.exp (I * n * θ) * u.coeff n :=
  coeff_shift θ u n

theorem norm_shiftCLM_apply (r : ℝ) (θ : ℝ) (u : CircleRealSobolev r) :
    ‖shiftCLM r θ u‖ = ‖u‖ :=
  (shift θ).norm_map u

theorem opNorm_shiftCLM_le (r : ℝ) (θ : ℝ) :
    ‖shiftCLM r θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, norm_shiftCLM_apply]

/-- The shifted Sobolev inclusion `S^θ ∘ ι : H^s →L[ℝ] H^r` for `r ≤ s`. -/
def shiftInclusionCLM {r s : ℝ} (h : r ≤ s) (θ : ℝ) :
    CircleRealSobolev s →L[ℝ] CircleRealSobolev r :=
  (shift (s := r) θ).toLinearIsometry.toContinuousLinearMap.comp (inclusion h)

@[simp]
theorem shiftInclusionCLM_apply {r s : ℝ} (h : r ≤ s) (θ : ℝ) (u : CircleRealSobolev s) :
    shiftInclusionCLM h θ u = shift θ (inclusion h u) :=
  rfl

theorem coeff_shiftInclusionCLM {r s : ℝ} (h : r ≤ s) (θ : ℝ) (u : CircleRealSobolev s)
    (n : ℤ) :
    (shiftInclusionCLM h θ u).coeff n = Complex.exp (I * n * θ) * u.coeff n := by
  simp

theorem opNorm_shiftInclusionCLM_le {r s : ℝ} (h : r ≤ s) (θ : ℝ) :
    ‖shiftInclusionCLM h θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, shiftInclusionCLM_apply, (shift θ).norm_map]
    exact norm_inclusion_le h u

/-- The shifted Sobolev derivative `S^θ ∘ ∂ : H^s →L[ℝ] H^r` for `r + 1 ≤ s`. -/
def shiftDerivCLM {r s : ℝ} (h : r + 1 ≤ s) (θ : ℝ) :
    CircleRealSobolev s →L[ℝ] CircleRealSobolev r :=
  (shift (s := r) θ).toLinearIsometry.toContinuousLinearMap.comp (derivative h)

@[simp]
theorem shiftDerivCLM_apply {r s : ℝ} (h : r + 1 ≤ s) (θ : ℝ) (u : CircleRealSobolev s) :
    shiftDerivCLM h θ u = shift θ (derivative h u) :=
  rfl

theorem coeff_shiftDerivCLM {r s : ℝ} (h : r + 1 ≤ s) (θ : ℝ) (u : CircleRealSobolev s)
    (n : ℤ) :
    (shiftDerivCLM h θ u).coeff n = Complex.exp (I * n * θ) * ((I * n : ℂ) * u.coeff n) := by
  simp

theorem opNorm_shiftDerivCLM_le {r s : ℝ} (h : r + 1 ≤ s) (θ : ℝ) :
    ‖shiftDerivCLM h θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, shiftDerivCLM_apply, (shift θ).norm_map]
    exact norm_derivative_le h u

/-- For `r + 1 ≤ s`, `θ ↦ shiftInclusionCLM _ θ` is `1`-Lipschitz in operator norm. -/
theorem norm_shiftInclusionCLM_sub_le (h : r + 1 ≤ s) (θ₁ θ₂ : ℝ) :
    ‖shiftInclusionCLM (by linarith : r ≤ s) θ₁ - shiftInclusionCLM (by linarith) θ₂‖ ≤
      |θ₁ - θ₂| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun u ↦ ?_
  have hsub :
      (shiftInclusionCLM (by linarith : r ≤ s) θ₁ -
          shiftInclusionCLM (by linarith : r ≤ s) θ₂) u =
        shift θ₁ (inclusion (by linarith : r ≤ s) u) -
          shift θ₂ (inclusion (by linarith : r ≤ s) u) := rfl
  rw [hsub]
  calc
    ‖shift θ₁ (inclusion (by linarith : r ≤ s) u) -
        shift θ₂ (inclusion (by linarith : r ≤ s) u)‖
      ≤ |θ₁ - θ₂| * ‖derivative h u‖ := norm_shift_sub_shift_le h u θ₁ θ₂
    _ ≤ |θ₁ - θ₂| * ‖u‖ :=
        mul_le_mul_of_nonneg_left (norm_derivative_le h u) (abs_nonneg _)

/-- For `s + 1 ≤ t`, `(θ, u) ↦ shift θ (inclusion _ u)` is `C¹` from `ℝ × H^t` to `H^s`. -/
theorem contDiff_shift (h : s + 1 ≤ t) :
    ContDiff ℝ 1 fun p : ℝ × CircleRealSobolev t ↦
      (shift p.1 (inclusion (by linarith) p.2) : CircleRealSobolev s) := by
  have hst : s ≤ t := by linarith
  let f : ℝ → CircleRealSobolev t → CircleRealSobolev s :=
    fun φ u ↦ shift φ (inclusion hst u)
  let f₁ : ℝ → CircleRealSobolev t → ℝ →L[ℝ] CircleRealSobolev s :=
    fun φ u ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (shift φ (derivative h u))
  let f₂ : ℝ → CircleRealSobolev t → CircleRealSobolev t →L[ℝ] CircleRealSobolev s :=
    fun φ _ ↦ shiftInclusionCLM hst φ
  have df₁ (φ : ℝ) (u : CircleRealSobolev t) : HasFDerivAt (f · u) (f₁ φ u) φ :=
    (hasDerivAt_shift h u φ).hasFDerivAt
  have df₂ (φ : ℝ) (u : CircleRealSobolev t) : HasFDerivAt (f φ ·) (f₂ φ u) u :=
    (f₂ φ u).hasFDerivAt
  have cf₁ : Continuous ↿f₁ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (CircleRealSobolev s) 1).continuous.comp <|
      continuous_shift.comp <| continuous_fst.prodMk ((derivative h).continuous.comp continuous_snd)
  have cf₂ : Continuous ↿f₂ := by
    have hcont : Continuous (fun φ : ℝ ↦ shiftInclusionCLM hst φ) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun θ₁ θ₂ ↦ ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      exact norm_shiftInclusionCLM_sub_le h θ₁ θ₂
    exact hcont.comp continuous_fst
  refine contDiff_one_iff_hasFDerivAt.2 ⟨fun p ↦ (↿f₁ p).coprod (↿f₂ p),
    (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp (cf₁.prodMk cf₂), fun p ↦ ?_⟩
  exact (hasStrictFDerivAt_uncurry_coprod (Eventually.of_forall fun q ↦ df₁ q.1 q.2)
    (Eventually.of_forall fun q ↦ df₂ q.1 q.2) cf₁.continuousAt cf₂.continuousAt).hasFDerivAt

private theorem norm_cexp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (I * t) - 1‖ ≤ |t| := by
  have hderiv (y : ℝ) :
      HasDerivAt (fun x : ℝ ↦ Complex.exp (I * x)) (I * Complex.exp (I * y)) y := by
    have hd := (((hasDerivAt_id y).ofReal_comp).const_mul I).cexp
    simpa [mul_comm] using hd
  have hle := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ ↦ Complex.exp (I * x)) (s := Set.univ)
    (fun y _ ↦ (hderiv y).hasDerivWithinAt)
    (fun y _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I])
    (Set.mem_univ 0) (Set.mem_univ t)
  simpa [Real.norm_eq_abs] using hle

private theorem norm_cexp_I_mul_sub_one_sub_nonneg (t : ℝ) (ht : 0 ≤ t) :
    ‖Complex.exp (I * t) - 1 - I * t‖ ≤ (1 / 2) * t ^ 2 := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (I * x) - 1 - I * x
  let g' : ℝ → ℂ := fun x ↦ I * (Complex.exp (I * x) - 1)
  have hderiv (x : ℝ) : HasDerivAt g (g' x) x := by
    have h1 := (((hasDerivAt_id x).ofReal_comp).const_mul I).cexp
    have h2 := ((hasDerivAt_id x).ofReal_comp).const_mul I
    have h3 := (h1.sub_const (1 : ℂ)).sub h2
    refine h3.congr_deriv ?_
    simp only [id_eq, Complex.ofReal_one, g']
    ring
  have hcont : Continuous g' := by
    change Continuous fun x : ℝ ↦ I * (Complex.exp (I * x) - 1)
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ ↦ hderiv x) (hcont.intervalIntegrable 0 t)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hint
  have hint_id : ∫ x in (0 : ℝ)..t, x = (1 / 2) * t ^ 2 := by
    have hq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (f' := id)
      (fun x _ ↦ by
        have h := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring)
      (continuous_id.intervalIntegrable 0 t)
    simpa using hq
  change ‖g t‖ ≤ (1 / 2) * t ^ 2
  calc
    ‖g t‖
      = ‖∫ x in (0 : ℝ)..t, g' x‖ := by rw [← hint]
    _ ≤ ∫ x in (0 : ℝ)..t, ‖g' x‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ x in (0 : ℝ)..t, x := by
        refine intervalIntegral.integral_mono_on ht (hcont.norm.intervalIntegrable 0 t)
          (continuous_id.intervalIntegrable 0 t) fun x hx ↦ ?_
        have hnorm : ‖g' x‖ = ‖Complex.exp (I * x) - 1‖ := by
          simp [g']
        rw [hnorm]
        exact (norm_cexp_I_mul_sub_one_le x).trans_eq (abs_of_nonneg hx.1)
    _ = (1 / 2) * t ^ 2 := hint_id

private theorem norm_cexp_I_mul_sub_one_sub_le (t : ℝ) :
    ‖Complex.exp (I * t) - 1 - I * t‖ ≤ (1 / 2) * t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · exact norm_cexp_I_mul_sub_one_sub_nonneg t ht
  · have hconj :
        starRingEnd ℂ (Complex.exp (I * ((-t : ℝ) : ℂ)) - 1 - I * ((-t : ℝ) : ℂ)) =
          Complex.exp (I * (t : ℂ)) - 1 - I * (t : ℂ) := by
      rw [Complex.ofReal_neg]
      simp only [map_sub, map_one, map_mul, map_neg, Complex.conj_I, ← Complex.exp_conj,
        Complex.conj_ofReal]
      ring_nf
    rw [← hconj, Complex.norm_conj]
    simpa [neg_sq] using norm_cexp_I_mul_sub_one_sub_nonneg (-t) (neg_nonneg.2 ht)

/-- Second-order operator-norm Taylor remainder for `shiftInclusionCLM`:
for `r + 2 ≤ s`,
`‖S^r(θ + τ) ∘ ι - S^r(θ) ∘ ι - τ • (S^r(θ) ∘ ∂)‖_{B(H^s, H^r)} ≤ (1 / 2) * τ ^ 2`. -/
theorem norm_shiftInclusionCLM_taylor_le (h : r + 2 ≤ s) (θ τ : ℝ) :
    ‖shiftInclusionCLM (by linarith : r ≤ s) (θ + τ) -
        shiftInclusionCLM (by linarith) θ -
        τ • shiftDerivCLM (by linarith : r + 1 ≤ s) θ‖ ≤ (1 / 2) * τ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  let E : CircleRealSobolev s →L[ℝ] CircleRealSobolev r :=
    shiftInclusionCLM (by linarith : r ≤ s) (θ + τ) -
      shiftInclusionCLM (by linarith : r ≤ s) θ -
      τ • shiftDerivCLM (by linarith : r + 1 ≤ s) θ
  change ‖E u‖ ≤ (1 / 2) * τ ^ 2 * ‖u‖
  refine norm_le_of_forall_le fun n ↦ ?_
  have hcoeff :
      (E u).coeff n =
        Complex.exp (I * ((n : ℝ) * θ : ℝ)) *
          (Complex.exp (I * ((n : ℝ) * τ : ℝ)) - 1 - I * ((n : ℝ) * τ : ℝ)) *
          u.coeff n := by
    simp only [E, sub_apply, smul_apply, coeff_sub, coeff_smul, coeff_shiftInclusionCLM,
      coeff_shiftDerivCLM, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    have hexp :
        Complex.exp (I * (n : ℂ) * ((θ : ℂ) + τ)) =
          Complex.exp (I * (n : ℂ) * θ) * Complex.exp (I * (n : ℂ) * τ) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp, show I * ((n : ℂ) * θ) = I * n * θ by ring,
      show I * ((n : ℂ) * τ) = I * n * τ by ring]
    ring
  have hnorm_exp : ‖Complex.exp (I * ((n : ℝ) * θ : ℝ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hw2 : (n : ℝ) ^ 2 * CircleSobolev.weight r n ≤ CircleSobolev.weight s n := by
    have hsq : (n : ℝ) ^ 2 ≤ CircleSobolev.weight 2 n := by
      rw [CircleSobolev.weight_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← sq_abs (n : ℝ)]
      have habs : 0 ≤ |(n : ℝ)| := abs_nonneg _
      nlinarith
    calc
      (n : ℝ) ^ 2 * CircleSobolev.weight r n
        ≤ CircleSobolev.weight 2 n * CircleSobolev.weight r n :=
          mul_le_mul_of_nonneg_right hsq (CircleSobolev.weight_nonneg r n)
      _ = CircleSobolev.weight (r + 2) n := by
          rw [← CircleSobolev.weight_add, add_comm]
      _ ≤ CircleSobolev.weight s n := CircleSobolev.weight_le_weight h n
  calc
    CircleSobolev.weight r n * ‖(E u).coeff n‖
      = CircleSobolev.weight r n *
          (‖Complex.exp (I * ((n : ℝ) * τ : ℝ)) - 1 - I * ((n : ℝ) * τ : ℝ)‖ *
            ‖u.coeff n‖) := by
          rw [hcoeff, norm_mul, norm_mul, hnorm_exp, one_mul]
    _ ≤ CircleSobolev.weight r n * (((1 / 2) * ((n : ℝ) * τ) ^ 2) * ‖u.coeff n‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_cexp_I_mul_sub_one_sub_le ((n : ℝ) * τ))
              (norm_nonneg _))
            (CircleSobolev.weight_nonneg r n)
    _ = ((1 / 2) * τ ^ 2) * ((n : ℝ) ^ 2 * CircleSobolev.weight r n * ‖u.coeff n‖) := by ring
    _ ≤ ((1 / 2) * τ ^ 2) * (CircleSobolev.weight s n * ‖u.coeff n‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hw2 (norm_nonneg _))
            (by positivity)

/-- Operator-norm differentiability of `ω ↦ shiftInclusionCLM _ ω` from `H^s` to `H^r` when
`r + 2 ≤ s`. -/
theorem hasDerivAt_shiftInclusionCLM (h : r + 2 ≤ s) (θ : ℝ) :
    HasDerivAt (fun ω ↦ shiftInclusionCLM (by linarith : r ≤ s) ω)
      (shiftDerivCLM (by linarith : r + 1 ≤ s) θ) θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hcont_lim : Continuous fun τ : ℝ ↦ (1 / 2 : ℝ) * |τ| := by fun_prop
  have hlim : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) * |τ|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hcont_lim.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
  have heq :
      τ⁻¹ • (shiftInclusionCLM (by linarith : r ≤ s) (θ + τ) -
          shiftInclusionCLM (by linarith) θ) -
        shiftDerivCLM (by linarith : r + 1 ≤ s) θ =
      τ⁻¹ • (shiftInclusionCLM (by linarith : r ≤ s) (θ + τ) -
          shiftInclusionCLM (by linarith) θ -
          τ • shiftDerivCLM (by linarith : r + 1 ≤ s) θ) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hτ, one_smul]
  calc
    ‖τ⁻¹ • (shiftInclusionCLM (by linarith : r ≤ s) (θ + τ) -
          shiftInclusionCLM (by linarith) θ) -
        shiftDerivCLM (by linarith : r + 1 ≤ s) θ‖
      = ‖τ⁻¹ • (shiftInclusionCLM (by linarith : r ≤ s) (θ + τ) -
            shiftInclusionCLM (by linarith) θ -
            τ • shiftDerivCLM (by linarith : r + 1 ≤ s) θ)‖ := by rw [heq]
    _ = |τ|⁻¹ * ‖shiftInclusionCLM (by linarith : r ≤ s) (θ + τ) -
            shiftInclusionCLM (by linarith) θ -
            τ • shiftDerivCLM (by linarith : r + 1 ≤ s) θ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |τ|⁻¹ * ((1 / 2) * τ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_shiftInclusionCLM_taylor_le h θ τ) (by positivity)
    _ = (1 / 2) * |τ| := by
          rw [← sq_abs τ, sq]
          field_simp [abs_ne_zero.2 hτ]

/-- Pointwise evaluation form of `hasDerivAt_shiftInclusionCLM` (valid already for `r + 1 ≤ s`). -/
theorem hasDerivAt_shiftInclusionCLM_apply (h : r + 1 ≤ s) (θ : ℝ) (u : CircleRealSobolev s) :
    HasDerivAt (fun ω ↦ shiftInclusionCLM (by linarith : r ≤ s) ω u)
      (shiftDerivCLM h θ u) θ :=
  hasDerivAt_shift h u θ

/-- For `r + 2 ≤ s`, the operator-valued derivative `ω ↦ shiftDerivCLM _ ω` is `1`-Lipschitz
in operator norm `B(H^s, H^r)`. -/
theorem norm_shiftDerivCLM_sub_le (h : r + 2 ≤ s) (θ₁ θ₂ : ℝ) :
    ‖shiftDerivCLM (by linarith : r + 1 ≤ s) θ₁ -
        shiftDerivCLM (by linarith) θ₂‖ ≤ |θ₁ - θ₂| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun u ↦ ?_
  have hd1 : (r + 1) + 1 ≤ s := by linarith
  have hrr : r ≤ r + 1 := by linarith
  have hderiv :
      derivative (by linarith : r + 1 ≤ s) u = inclusion hrr (derivative hd1 u) :=
    (inclusion_derivative hrr hd1 u).symm
  have hsub :
      (shiftDerivCLM (by linarith : r + 1 ≤ s) θ₁ -
          shiftDerivCLM (by linarith : r + 1 ≤ s) θ₂) u =
        shift θ₁ (inclusion hrr (derivative hd1 u)) -
          shift θ₂ (inclusion hrr (derivative hd1 u)) := by
    simp only [sub_apply, shiftDerivCLM_apply, hderiv]
  rw [hsub]
  calc
    ‖shift θ₁ (inclusion hrr (derivative hd1 u)) -
        shift θ₂ (inclusion hrr (derivative hd1 u))‖
      ≤ |θ₁ - θ₂| * ‖derivative (le_rfl : r + 1 ≤ r + 1) (derivative hd1 u)‖ :=
          norm_shift_sub_shift_le le_rfl (derivative hd1 u) θ₁ θ₂
    _ ≤ |θ₁ - θ₂| * ‖derivative hd1 u‖ :=
          mul_le_mul_of_nonneg_left (norm_derivative_le le_rfl _) (abs_nonneg _)
    _ ≤ |θ₁ - θ₂| * ‖u‖ :=
          mul_le_mul_of_nonneg_left (norm_derivative_le hd1 u) (abs_nonneg _)

/-- Operator-norm `C¹` regularity of `ω ↦ shiftInclusionCLM _ ω` for `r + 2 ≤ s` (in fact
`C^{1,1}` via `norm_shiftDerivCLM_sub_le`). -/
theorem contDiff_shiftInclusionCLM (h : r + 2 ≤ s) :
    ContDiff ℝ 1 (fun ω ↦ shiftInclusionCLM (by linarith : r ≤ s) ω) := by
  let D : ℝ → ℝ →L[ℝ] (CircleRealSobolev s →L[ℝ] CircleRealSobolev r) :=
    fun ω ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (shiftDerivCLM (by linarith : r + 1 ≤ s) ω)
  have hcont_shift :
      Continuous fun ω : ℝ ↦ shiftDerivCLM (by linarith : r + 1 ≤ s) ω := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun θ₁ θ₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    exact norm_shiftDerivCLM_sub_le h θ₁ θ₂
  have hcontD : Continuous D :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ
      (CircleRealSobolev s →L[ℝ] CircleRealSobolev r) 1).continuous.comp hcont_shift
  refine contDiff_one_iff_hasFDerivAt.2 ⟨D, hcontD, fun ω ↦ ?_⟩
  exact (hasDerivAt_shiftInclusionCLM h ω).hasFDerivAt

/-! ### Multiplication and algebra structure for `1 / 2 < s` -/

/-- Pointwise multiplication `H^s →L[ℝ] H^s →L[ℝ] H^s` for `1 / 2 < s`, defined via discrete
convolution of Fourier coefficients. -/
def mul (hs : 1 / 2 < s) :
    CircleRealSobolev s →L[ℝ] CircleRealSobolev s →L[ℝ] CircleRealSobolev s :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u v ↦
        ⟨CircleSobolev.convolution hs (.mul ℂ ℂ) u.toComplex v.toComplex, by
          intro n
          have hsum := CircleSobolev.hasSum_coeff_convolution hs (.mul ℂ ℂ)
            u.toComplex v.toComplex n
          have hconj := Complex.conjCLE.toContinuousLinearMap.hasSum hsum
          have hconj' : HasSum
              (fun m : ℤ ↦ ContinuousLinearMap.mul ℂ ℂ (u.coeff ((-n) - m)) (v.coeff m))
              (star ((CircleSobolev.convolution hs (.mul ℂ ℂ)
                u.toComplex v.toComplex).coeff n)) := by
            refine (Equiv.neg ℤ).hasSum_iff.1 (hconj.congr_fun fun m ↦ ?_)
            change u.coeff (-n - -m) * v.coeff (-m) =
              starRingEnd ℂ (u.coeff (n - m) * v.coeff m)
            rw [map_mul, ← star_def, ← u.coeff_neg_eq, ← v.coeff_neg_eq]
            congr 2
            ring
          exact (CircleSobolev.hasSum_coeff_convolution hs (.mul ℂ ℂ)
            u.toComplex v.toComplex (-n)).unique hconj'⟩)
      (fun u₁ u₂ v ↦ CircleRealSobolev.ext <| by
        simp only [toComplex_add, map_add, add_apply])
      (fun c u v ↦ CircleRealSobolev.ext <| by
        simp only [toComplex_smul, ← Complex.coe_smul, map_smul, smul_apply])
      (fun u v₁ v₂ ↦ CircleRealSobolev.ext <| by
        simp only [toComplex_add, map_add])
      (fun c u v ↦ CircleRealSobolev.ext <| by
        simp only [toComplex_smul, ← Complex.coe_smul, map_smul]))
    (2 ^ (s + 1) * √(∑' n, CircleSobolev.weight (-(2 * s)) n))
    fun u v ↦ by
      have hconv := CircleSobolev.norm_convolution_le hs (.mul ℂ ℂ) u.toComplex v.toComplex
      have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℂ ℂ
      calc
        ‖CircleSobolev.convolution hs (.mul ℂ ℂ) u.toComplex v.toComplex‖
          ≤ 2 ^ (s + 1) * √(∑' n, CircleSobolev.weight (-(2 * s)) n) *
              ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖u.toComplex‖ * ‖v.toComplex‖ := hconv
        _ ≤ 2 ^ (s + 1) * √(∑' n, CircleSobolev.weight (-(2 * s)) n) * 1 * ‖u‖ * ‖v‖ := by
              rw [norm_toComplex, norm_toComplex]
              gcongr
        _ = 2 ^ (s + 1) * √(∑' n, CircleSobolev.weight (-(2 * s)) n) * ‖u‖ * ‖v‖ := by
              rw [mul_one]

@[simp]
theorem toComplex_mul (hs : 1 / 2 < s) (u v : CircleRealSobolev s) :
    (mul hs u v).toComplex = CircleSobolev.convolution hs (.mul ℂ ℂ) u.toComplex v.toComplex :=
  rfl

/-- The Fourier coefficients of `mul hs u v` are the discrete convolution
`∑' m, u.coeff (n - m) * v.coeff m`. -/
theorem coeff_mul (hs : 1 / 2 < s) (u v : CircleRealSobolev s) (n : ℤ) :
    (mul hs u v).coeff n = ∑' m : ℤ, u.coeff (n - m) * v.coeff m := by
  rw [← toComplex_coeff, toComplex_mul, CircleSobolev.coeff_convolution_apply]
  simp

/-- The convolution series defining `(mul hs u v).coeff n` converges. -/
theorem hasSum_coeff_mul (hs : 1 / 2 < s) (u v : CircleRealSobolev s) (n : ℤ) :
    HasSum (fun m : ℤ ↦ u.coeff (n - m) * v.coeff m) ((mul hs u v).coeff n) :=
  CircleSobolev.hasSum_coeff_convolution hs (.mul ℂ ℂ) u.toComplex v.toComplex n

/-- Sobolev algebra estimate for `1 / 2 < s`:
`‖mul hs u v‖ ≤ 2 ^ (s + 1) * √(∑' n, weight (-(2 * s)) n) * ‖u‖ * ‖v‖`. -/
theorem norm_mul_le (hs : 1 / 2 < s) (u v : CircleRealSobolev s) :
    ‖mul hs u v‖ ≤ 2 ^ (s + 1) * √(∑' n, CircleSobolev.weight (-(2 * s)) n) * ‖u‖ * ‖v‖ := by
  have hle := (mul hs).le_opNorm₂ u v
  have hop : ‖mul (s := s) hs‖ ≤ 2 ^ (s + 1) * √(∑' n, CircleSobolev.weight (-(2 * s)) n) :=
    LinearMap.mkContinuous₂_norm_le _ (by positivity) _
  exact hle.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hop (norm_nonneg u)) (norm_nonneg v))

/-- Operator-norm bound for `mul hs`. -/
theorem opNorm_mul_le (hs : 1 / 2 < s) :
    ‖mul (s := s) hs‖ ≤ 2 ^ (s + 1) * √(∑' n, CircleSobolev.weight (-(2 * s)) n) :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- For `1 / 2 < s`, multiplication in `CircleRealSobolev s` is pointwise on continuous
representatives. -/
@[simp]
theorem toRealContinuousMap_mul (hs : 1 / 2 < s) (u v : CircleRealSobolev s) :
    toRealContinuousMap hs (mul hs u v) = toRealContinuousMap hs u * toRealContinuousMap hs v := by
  ext x
  rw [← Complex.ofReal_inj, mul_apply, Complex.ofReal_mul,
    ofReal_toRealContinuousMap_apply, ofReal_toRealContinuousMap_apply,
    ofReal_toRealContinuousMap_apply, toComplex_mul,
    CircleSobolev.toContinuousMap_convolution_apply]
  rfl

/-- Commutativity of `mul` for `1 / 2 < s`. -/
theorem mul_comm (hs : 1 / 2 < s) (u v : CircleRealSobolev s) :
    mul hs u v = mul hs v u :=
  toRealContinuousMap_injective hs (by
    ext x
    simp [_root_.mul_comm])

/-- Associativity of `mul` for `1 / 2 < s`. -/
theorem mul_assoc (hs : 1 / 2 < s) (u v w : CircleRealSobolev s) :
    mul hs (mul hs u v) w = mul hs u (mul hs v w) :=
  toRealContinuousMap_injective hs (by
    ext x
    simp [_root_.mul_assoc])

/-- Right multiplicative identity `constMode 1` for `mul`. -/
theorem mul_one (hs : 1 / 2 < s) (u : CircleRealSobolev s) :
    mul hs u (constMode 1) = u :=
  toRealContinuousMap_injective hs (by
    ext x
    simp)

/-- Left multiplicative identity `constMode 1` for `mul`. -/
theorem one_mul (hs : 1 / 2 < s) (u : CircleRealSobolev s) :
    mul hs (constMode 1) u = u :=
  toRealContinuousMap_injective hs (by
    ext x
    simp)

/-- Compatibility of `mul` with Sobolev inclusions `H^s → H^t` for `1 / 2 < t ≤ s`. -/
theorem inclusion_mul (ht : 1 / 2 < t) (h : t ≤ s) (u v : CircleRealSobolev s) :
    inclusion h (mul (ht.trans_le h) u v) = mul ht (inclusion h u) (inclusion h v) :=
  toRealContinuousMap_injective ht (by
    ext x
    simp)

/-- **Leibniz rule** on `CircleRealSobolev`: for `1 / 2 < s` and `s + 1 ≤ t`,
`(u * v)' = u' * v + u * v'` in `CircleRealSobolev s`. -/
theorem derivative_mul (hs : 1 / 2 < s) (h : s + 1 ≤ t) (u v : CircleRealSobolev t) :
    derivative h (mul (by linarith) u v) =
      mul hs (derivative h u) (inclusion (by linarith) v) +
        mul hs (inclusion (by linarith) u) (derivative h v) := by
  refine toRealContinuousMap_injective hs (ContinuousMap.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have ht : 1 / 2 < t := by linarith
  have h1 := hasDerivAt_toRealContinuousMap hs h (mul ht u v) x
  have h2 := (hasDerivAt_toRealContinuousMap hs h u x).mul
    (hasDerivAt_toRealContinuousMap hs h v x)
  have hfun : (fun z : ℝ ↦ toRealContinuousMap ht (mul ht u v) z) =
      fun z : ℝ ↦ toRealContinuousMap ht u z * toRealContinuousMap ht v z := by
    ext z
    simp
  rw [hfun] at h1
  have heq := h1.unique h2
  simpa using heq

/-- Shifting distributes over `mul`: `S^θ (u * v) = S^θ u * S^θ v`. -/
@[simp]
theorem shift_mul (hs : 1 / 2 < s) (θ : ℝ) (u v : CircleRealSobolev s) :
    shift θ (mul hs u v) = mul hs (shift θ u) (shift θ v) :=
  toRealContinuousMap_injective hs (by
    ext x
    simp)

/-- Reflection distributes over `mul`: `R (u * v) = R u * R v`. -/
@[simp]
theorem reflect_mul (hs : 1 / 2 < s) (u v : CircleRealSobolev s) :
    reflect (mul hs u v) = mul hs (reflect u) (reflect v) :=
  toRealContinuousMap_injective hs (by
    ext x
    simp)

/-- The unit `1` of `CircleRealSobolev s` is the constant mode `constMode 1`. -/
instance : One (CircleRealSobolev s) :=
  ⟨constMode 1⟩

theorem one_def : (1 : CircleRealSobolev s) = constMode 1 :=
  rfl

@[simp]
theorem coeff_one (n : ℤ) : (1 : CircleRealSobolev s).coeff n = (Pi.single 0 (1 : ℂ) : ℤ → ℂ) n :=
  coeff_constMode 1 n

section Algebra

instance {s : ℝ} [hs : Fact (1 / 2 < s)] : Mul (CircleRealSobolev s) :=
  ⟨fun u v ↦ mul hs.out u v⟩

theorem mul_def (s : ℝ) [hs : Fact (1 / 2 < s)] (u v : CircleRealSobolev s) :
    u * v = mul hs.out u v :=
  rfl

@[simp]
theorem toRealContinuousMap_one (s : ℝ) [hs : Fact (1 / 2 < s)] :
    toRealContinuousMap hs.out (1 : CircleRealSobolev s) = 1 := by
  ext x
  simp [one_def]

@[simp]
theorem toRealContinuousMap_hmul (s : ℝ) [hs : Fact (1 / 2 < s)] (u v : CircleRealSobolev s) :
    toRealContinuousMap hs.out (u * v) =
      toRealContinuousMap hs.out u * toRealContinuousMap hs.out v :=
  toRealContinuousMap_mul hs.out u v

instance {s : ℝ} [hs : Fact (1 / 2 < s)] : CommRing (CircleRealSobolev s) where
  mul_assoc u v w := CircleRealSobolev.mul_assoc hs.out u v w
  one_mul u := CircleRealSobolev.one_mul hs.out u
  mul_one u := CircleRealSobolev.mul_one hs.out u
  left_distrib u v w := (mul hs.out u).map_add v w
  right_distrib u v w := by simp only [mul_def, map_add, add_apply]
  zero_mul u := by simp only [mul_def, map_zero, zero_apply]
  mul_zero u := (mul hs.out u).map_zero
  mul_comm u v := CircleRealSobolev.mul_comm hs.out u v
  __ := (inferInstance : AddCommGroup (CircleRealSobolev s))

instance {s : ℝ} [hs : Fact (1 / 2 < s)] : Algebra ℝ (CircleRealSobolev s) :=
  Algebra.ofModule
    (fun c u v ↦ by simp only [mul_def, map_smul, smul_apply])
    (fun c u v ↦ (mul hs.out u).map_smul c v)

instance {s : ℝ} [hs : Fact (1 / 2 < s)] : IsTopologicalRing (CircleRealSobolev s) where
  continuous_mul := (mul hs.out).continuous₂

/-- For `1 / 2 < s`, `toRealContinuousMap` is an `ℝ`-algebra homomorphism
`CircleRealSobolev s →ₐ[ℝ] C(AddCircle (2 * π), ℝ)`. -/
def toRealContinuousMapAlgHom (s : ℝ) [hs : Fact (1 / 2 < s)] :
    CircleRealSobolev s →ₐ[ℝ] C(AddCircle (2 * π), ℝ) :=
  AlgHom.ofLinearMap (toRealContinuousMap hs.out).toLinearMap
    (toRealContinuousMap_one s) (toRealContinuousMap_hmul s)

@[simp]
theorem coe_toRealContinuousMapAlgHom (s : ℝ) [hs : Fact (1 / 2 < s)] :
    ⇑(toRealContinuousMapAlgHom s) = toRealContinuousMap hs.out :=
  rfl

end Algebra

/-! ### Real Fourier multipliers -/

/-- Real Fourier multiplier operator `H^t →L[ℝ] H^s` associated to a conjugate-symmetric symbol
`m : ℤ → ℂ` satisfying `weight (s - t) n * ‖m n‖ ≤ C`. -/
def realMultiplier (m : ℤ → ℂ) (hm_neg : ∀ n, m (-n) = star (m n))
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m n‖ ≤ C) :
    CircleRealSobolev t →L[ℝ] CircleRealSobolev s :=
  let toFun : CircleRealSobolev t → CircleRealSobolev s := fun u ↦
    ⟨⟨fun n ↦ m n * u.coeff n,
        CircleSobolev.memℓp_of_forall_le (a := u.toComplex) (C := C) fun n ↦ by
          have hwt : CircleSobolev.weight s n =
              CircleSobolev.weight (s - t) n * CircleSobolev.weight t n := by
            rw [← CircleSobolev.weight_add, sub_add_cancel]
          rw [hwt, norm_mul]
          calc
            CircleSobolev.weight (s - t) n * CircleSobolev.weight t n *
                (‖m n‖ * ‖u.coeff n‖)
              = (CircleSobolev.weight (s - t) n * ‖m n‖) *
                  (CircleSobolev.weight t n * ‖u.coeff n‖) := by ring
            _ ≤ C * (CircleSobolev.weight t n * ‖u.toComplex.coeff n‖) :=
                  mul_le_mul_of_nonneg_right (hm_bound n)
                    (mul_nonneg (CircleSobolev.weight_nonneg t n) (norm_nonneg _))⟩,
      fun n ↦ by
        simp only [hm_neg, u.coeff_neg_eq, star_mul']⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ ext_coeff fun n ↦ by
        change m n * (u.coeff n + v.coeff n) = m n * u.coeff n + m n * v.coeff n
        exact mul_add _ _ _
      map_smul' := fun c u ↦ ext_coeff fun n ↦ by
        change m n * ((c : ℂ) * u.coeff n) = (c : ℂ) * (m n * u.coeff n)
        ring }
    C fun u ↦ by
      have hsq : ‖toFun u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow, norm_sq_eq_tsum, norm_sq_eq_tsum, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_)
          (toFun u).toComplex.hasSum_norm_sq.summable
          (u.toComplex.hasSum_norm_sq.summable.mul_left (C ^ 2))
        have hwt : CircleSobolev.weight (2 * s) n =
            CircleSobolev.weight (s - t) n ^ 2 * CircleSobolev.weight (2 * t) n := by
          rw [sq, ← CircleSobolev.weight_add, ← CircleSobolev.weight_add]
          congr 1
          ring
        have hpt : (CircleSobolev.weight (s - t) n * ‖m n‖) ^ 2 ≤ C ^ 2 :=
          pow_le_pow_left₀
            (mul_nonneg (CircleSobolev.weight_nonneg _ n) (norm_nonneg _)) (hm_bound n) 2
        calc
          CircleSobolev.weight (2 * s) n * ‖(toFun u).coeff n‖ ^ 2
            = (CircleSobolev.weight (s - t) n * ‖m n‖) ^ 2 *
                (CircleSobolev.weight (2 * t) n * ‖u.coeff n‖ ^ 2) := by
                change CircleSobolev.weight (2 * s) n * ‖m n * u.coeff n‖ ^ 2 = _
                rw [hwt, norm_mul, mul_pow]
                ring
          _ ≤ C ^ 2 * (CircleSobolev.weight (2 * t) n * ‖u.coeff n‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hpt
                  (mul_nonneg (CircleSobolev.weight_nonneg (2 * t) n) (sq_nonneg _))
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg u))).1 hsq

@[simp]
theorem coeff_realMultiplier (m : ℤ → ℂ) (hm_neg : ∀ n, m (-n) = star (m n))
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m n‖ ≤ C)
    (u : CircleRealSobolev t) (n : ℤ) :
    (realMultiplier m hm_neg hC hm_bound u).coeff n = m n * u.coeff n :=
  rfl

/-- Pointwise norm bound for `realMultiplier`. -/
theorem norm_realMultiplier_le (m : ℤ → ℂ) (hm_neg : ∀ n, m (-n) = star (m n))
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m n‖ ≤ C)
    (u : CircleRealSobolev t) :
    ‖realMultiplier m hm_neg hC hm_bound u‖ ≤ C * ‖u‖ := by
  refine norm_le_of_forall_le fun n ↦ ?_
  have hwt : CircleSobolev.weight s n =
      CircleSobolev.weight (s - t) n * CircleSobolev.weight t n := by
    rw [← CircleSobolev.weight_add, sub_add_cancel]
  rw [coeff_realMultiplier, hwt, norm_mul]
  calc
    CircleSobolev.weight (s - t) n * CircleSobolev.weight t n * (‖m n‖ * ‖u.coeff n‖)
      = (CircleSobolev.weight (s - t) n * ‖m n‖) *
          (CircleSobolev.weight t n * ‖u.coeff n‖) := by ring
    _ ≤ C * (CircleSobolev.weight t n * ‖u.coeff n‖) :=
          mul_le_mul_of_nonneg_right (hm_bound n)
            (mul_nonneg (CircleSobolev.weight_nonneg t n) (norm_nonneg _))

/-- Operator-norm bound for `realMultiplier`. -/
theorem opNorm_realMultiplier_le (m : ℤ → ℂ) (hm_neg : ∀ n, m (-n) = star (m n))
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m n‖ ≤ C) :
    ‖realMultiplier (s := s) (t := t) m hm_neg hC hm_bound‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_realMultiplier_le m hm_neg hC hm_bound)

/-- Extensionality for `realMultiplier`: two multipliers with pointwise equal symbols define the
same operator regardless of the bounding constants. -/
theorem realMultiplier_congr {m₁ m₂ : ℤ → ℂ} (hm : ∀ n, m₁ n = m₂ n)
    (hm₁_neg : ∀ n, m₁ (-n) = star (m₁ n)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hm₁_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m₁ n‖ ≤ C₁)
    (hm₂_neg : ∀ n, m₂ (-n) = star (m₂ n)) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hm₂_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m₂ n‖ ≤ C₂) :
    realMultiplier m₁ hm₁_neg hC₁ hm₁_bound = realMultiplier m₂ hm₂_neg hC₂ hm₂_bound :=
  ContinuousLinearMap.ext fun u ↦ ext_coeff fun n ↦ by simp [hm n]

/-- Composition of real Fourier multipliers multiplies their symbols. -/
theorem realMultiplier_comp
    (m₁ : ℤ → ℂ) (hm₁_neg : ∀ n, m₁ (-n) = star (m₁ n)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hm₁_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m₁ n‖ ≤ C₁)
    (m₂ : ℤ → ℂ) (hm₂_neg : ∀ n, m₂ (-n) = star (m₂ n)) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hm₂_bound : ∀ n, CircleSobolev.weight (t - r) n * ‖m₂ n‖ ≤ C₂) :
    (realMultiplier m₁ hm₁_neg hC₁ hm₁_bound).comp
        (realMultiplier m₂ hm₂_neg hC₂ hm₂_bound) =
      realMultiplier (fun n ↦ m₁ n * m₂ n)
        (fun n ↦ by simp only [hm₁_neg, hm₂_neg, star_mul'])
        (mul_nonneg hC₁ hC₂)
        (fun n ↦ by
          rw [show s - r = (s - t) + (t - r) by ring, CircleSobolev.weight_add, norm_mul]
          calc
            CircleSobolev.weight (s - t) n * CircleSobolev.weight (t - r) n *
                (‖m₁ n‖ * ‖m₂ n‖)
              = (CircleSobolev.weight (s - t) n * ‖m₁ n‖) *
                  (CircleSobolev.weight (t - r) n * ‖m₂ n‖) := by ring
            _ ≤ C₁ * C₂ := mul_le_mul (hm₁_bound n) (hm₂_bound n)
                  (mul_nonneg (CircleSobolev.weight_nonneg (t - r) n) (norm_nonneg _)) hC₁) :=
  ContinuousLinearMap.ext fun u ↦ ext_coeff fun n ↦ by
    simp [_root_.mul_assoc]

/-- Composition of real Fourier multipliers targeting any valid bound `C` for `m₁ * m₂`. -/
theorem realMultiplier_comp_of_bound
    (m₁ : ℤ → ℂ) (hm₁_neg : ∀ n, m₁ (-n) = star (m₁ n)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hm₁_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m₁ n‖ ≤ C₁)
    (m₂ : ℤ → ℂ) (hm₂_neg : ∀ n, m₂ (-n) = star (m₂ n)) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hm₂_bound : ∀ n, CircleSobolev.weight (t - r) n * ‖m₂ n‖ ≤ C₂)
    (hm_neg : ∀ n, m₁ (-n) * m₂ (-n) = star (m₁ n * m₂ n))
    {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ n, CircleSobolev.weight (s - r) n * ‖m₁ n * m₂ n‖ ≤ C) :
    (realMultiplier m₁ hm₁_neg hC₁ hm₁_bound).comp
        (realMultiplier m₂ hm₂_neg hC₂ hm₂_bound) =
      realMultiplier (fun n ↦ m₁ n * m₂ n) hm_neg hC hm_bound :=
  ContinuousLinearMap.ext fun u ↦ ext_coeff fun n ↦ by
    simp [_root_.mul_assoc]

/-- Real Fourier multipliers commute with `shift`. -/
@[simp]
theorem shift_realMultiplier (m : ℤ → ℂ) (hm_neg : ∀ n, m (-n) = star (m n))
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ n, CircleSobolev.weight (s - t) n * ‖m n‖ ≤ C)
    (θ : ℝ) (u : CircleRealSobolev t) :
    shift θ (realMultiplier m hm_neg hC hm_bound u) =
      realMultiplier m hm_neg hC hm_bound (shift θ u) :=
  ext_coeff fun n ↦ by
    simp only [coeff_shift, coeff_realMultiplier]
    ring

/-- Adjoint of a real Fourier multiplier `H^s →L[ℝ] H^s`:
`⟪realMultiplier m ... u, v⟫ = ⟪u, realMultiplier (star ∘ m) ... v⟫`. -/
theorem inner_realMultiplier (m : ℤ → ℂ) (hm_neg : ∀ n, m (-n) = star (m n))
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ n, CircleSobolev.weight (s - s) n * ‖m n‖ ≤ C)
    (u v : CircleRealSobolev s) :
    inner ℝ (realMultiplier m hm_neg hC hm_bound u) v =
      inner ℝ u
        (realMultiplier (fun n ↦ star (m n))
          (fun n ↦ by simp [hm_neg]) hC (fun n ↦ by simpa using hm_bound n) v) := by
  have hu := hasSum_inner (realMultiplier m hm_neg hC hm_bound u) v
  have hv := hasSum_inner u
    (realMultiplier (fun n ↦ star (m n)) (fun n ↦ by simp [hm_neg]) hC
      (fun n ↦ by simpa using hm_bound n) v)
  refine hu.unique (hv.congr_fun fun n ↦ ?_)
  simp only [coeff_realMultiplier, Complex.inner, star_def, map_mul]
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im]
  ring

/-- `L²` (`H⁰`) adjoint of a real Fourier multiplier `H⁰ →L[ℝ] H⁰`. -/
theorem inner_realMultiplier_zero (m : ℤ → ℂ) (hm_neg : ∀ n, m (-n) = star (m n))
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ n, CircleSobolev.weight (0 - 0) n * ‖m n‖ ≤ C)
    (u v : CircleRealSobolev 0) :
    inner ℝ (realMultiplier m hm_neg hC hm_bound u) v =
      inner ℝ u
        (realMultiplier (fun n ↦ star (m n))
          (fun n ↦ by simp [hm_neg]) hC (fun n ↦ by simpa using hm_bound n) v) :=
  inner_realMultiplier m hm_neg hC hm_bound u v

end Sobolev.CircleRealSobolev
