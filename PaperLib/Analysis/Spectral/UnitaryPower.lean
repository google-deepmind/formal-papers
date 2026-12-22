module

public import PaperLib.Analysis.Spectral.UnitaryCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Principal-Branch Fractional Powers of Unitary Operators

For a unitary operator `U : H →L[ℂ] H` on a complex Hilbert space `H`, this module defines the
principal-branch Borel functional calculus symbol `circlePowSymbol α` on `Circle` (`z ↦ z ^ (α : ℂ)`
via `Complex.arg ∈ (-π, π]`) and the unitary fractional power operator
`ContinuousLinearMap.circlePow U hU α : H →L[ℂ] H` obtained by integrating `circlePowSymbol α`
against `U.circleSpectralPVM hU`. We prove the group-homomorphism, adjoint, unitarity,
operator-norm Lipschitz continuity, eigenvector/Hilbert-basis diagonalization, and unitary
conjugation laws, together with concrete non-vacuity witnesses on `Circle.mulZUnitary` and a
`EuclideanSpace ℂ (Fin 2)` rotation.

## Main declarations

- `ContinuousLinearMap.circlePowSymbol`, `ContinuousLinearMap.circlePowSymbol_def`,
  `ContinuousLinearMap.circlePowSymbol_apply`,
  `ContinuousLinearMap.circlePowSymbol_apply_eq_cpow`,
  `ContinuousLinearMap.circlePowSymbol_zero`, `ContinuousLinearMap.circlePowSymbol_one`,
  `ContinuousLinearMap.circlePowSymbol_add`, `ContinuousLinearMap.star_circlePowSymbol`,
  `ContinuousLinearMap.norm_circlePowSymbol_sub_le`.
- `ContinuousLinearMap.circlePow`, `ContinuousLinearMap.circlePow_def`,
  `ContinuousLinearMap.circlePow_zero`, `ContinuousLinearMap.circlePow_one`,
  `ContinuousLinearMap.circlePow_add`, `ContinuousLinearMap.circlePow_sub`,
  `ContinuousLinearMap.adjoint_circlePow`, `ContinuousLinearMap.circlePow_neg`,
  `ContinuousLinearMap.circlePow_mem_unitary`, `ContinuousLinearMap.norm_circlePow_le`,
  `ContinuousLinearMap.isometry_circlePow`, `ContinuousLinearMap.norm_circlePow_apply`,
  `ContinuousLinearMap.circlePow_natCast`, `ContinuousLinearMap.circlePow_neg_one`,
  `ContinuousLinearMap.circlePow_intCast`, `ContinuousLinearMap.commute_circlePow`,
  `ContinuousLinearMap.commute_circlePow_self`, `ContinuousLinearMap.circlePowEquiv`,
  `ContinuousLinearMap.circlePowEquiv_apply`, `ContinuousLinearMap.circlePowEquiv_symm_apply`,
  `ContinuousLinearMap.norm_circlePow_sub_le`, `ContinuousLinearMap.continuous_circlePow`.
- `ContinuousLinearMap.circlePow_apply_of_apply_eq_smul`,
  `ContinuousLinearMap.circlePow_apply_hilbertBasis`,
  `ContinuousLinearMap.hasSum_circlePow_hilbertBasis`,
  `ContinuousLinearMap.conj_linearIsometryEquiv_mem_unitary`,
  `ContinuousLinearMap.circlePow_conj_unitary`.
- `ContinuousLinearMap.exists_circlePow_witness`.

## References

* Yu Zhang, Bing-Zhao Li, *The Graph Fractional Fourier Transform in Hilbert Space*,
  arXiv:2403.10527 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped InnerProductSpace Real

namespace ContinuousLinearMap

private lemma circle_coe_mem_slitPlane_iff {z : Circle} :
    (z : ℂ) ∈ Complex.slitPlane ↔ z ≠ -1 := by
  rw [Complex.mem_slitPlane_iff]
  constructor
  · intro h hneg
    subst hneg
    norm_num at h
  · intro hne
    by_cases him : (z : ℂ).im = 0
    · left
      have hsq : (z : ℂ).re ^ 2 = 1 := by
        have hnsq := Complex.normSq_eq_norm_sq (z : ℂ)
        rw [Circle.norm_coe, one_pow, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hnsq
        exact hnsq
      rcases sq_eq_one_iff.mp hsq with hpos | hneg
      · linarith
      · exfalso
        exact hne (Circle.ext (Complex.ext hneg (by simpa using him)))
    · exact Or.inr him

private lemma continuousOn_circleArg :
    ContinuousOn (fun z : Circle ↦ Complex.arg (z : ℂ)) {(-1 : Circle)}ᶜ := by
  refine Complex.continuousOn_arg.comp continuous_subtypeVal.continuousOn fun z hz ↦ ?_
  exact circle_coe_mem_slitPlane_iff.mpr hz

private lemma measurable_circleArg :
    Measurable (fun z : Circle ↦ Complex.arg (z : ℂ)) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  let S : Set Circle := {(-1 : Circle)}ᶜ
  have hS : IsOpen S := isClosed_singleton.isOpen_compl
  have hU_S : IsOpen (S ∩ (fun z : Circle ↦ Complex.arg (z : ℂ)) ⁻¹' U) :=
    continuousOn_circleArg.isOpen_inter_preimage hS hU
  have hsplit : (fun z : Circle ↦ Complex.arg (z : ℂ)) ⁻¹' U =
      (S ∩ (fun z : Circle ↦ Complex.arg (z : ℂ)) ⁻¹' U) ∪
        (if Real.pi ∈ U then {(-1 : Circle)} else ∅) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, S, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    by_cases hz : z = -1
    · subst hz
      simp [Complex.arg_neg_one]
    · simp [hz]
  rw [hsplit]
  refine hU_S.measurableSet.union ?_
  split_ifs
  · exact measurableSet_singleton (-1 : Circle)
  · exact MeasurableSet.empty

private lemma norm_circle_exp_sub_one_le (θ : ℝ) :
    ‖(Circle.exp θ : ℂ) - 1‖ ≤ |θ| := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  have hsq : ‖(Complex.cos θ + Complex.sin θ * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    have hc : (Complex.cos θ + Complex.sin θ * Complex.I - 1) =
        (((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hc, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity), sq_abs]
    have hid : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      have hc2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (θ / 2)
      have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
      rw [hc2, hs2]
      nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
    rw [hid]
    have hle : |2 * Real.sin (θ / 2)| ≤ |θ| := by
      calc |2 * Real.sin (θ / 2)|
          = 2 * |Real.sin (θ / 2)| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
        _ = |θ| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    exact sq_le_sq.mpr (by simpa [abs_abs] using hle)
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma norm_circle_exp_sub_le (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ |a - b| := by
  have hfac : (Circle.exp a : ℂ) - (Circle.exp b : ℂ) =
      (Circle.exp b : ℂ) * ((Circle.exp (a - b) : ℂ) - 1) := by
    rw [mul_sub, mul_one, ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel]
  rw [hfac, norm_mul, Circle.norm_coe, one_mul]
  exact norm_circle_exp_sub_one_le (a - b)

/-- Principal-branch Borel symbol `z ↦ (Circle.exp (α * Complex.arg (z : ℂ)) : ℂ)` on `Circle`
corresponding to `z ^ (α : ℂ)` with `Complex.arg ∈ (-π, π]`. -/
def circlePowSymbol (α : ℝ) : TauCeti.BoundedBorelFunction Circle :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun z : Circle ↦ (Circle.exp (α * Complex.arg (z : ℂ)) : ℂ))
    (Circle.exp.continuous.measurable.comp
      (measurable_const.mul measurable_circleArg)).subtypeVal
    ⟨1, zero_le_one, fun _ ↦ (Circle.norm_coe _).le⟩

/-- Pointwise evaluation of `ContinuousLinearMap.circlePowSymbol`. -/
@[simp, grind =]
theorem circlePowSymbol_apply (α : ℝ) (z : Circle) :
    circlePowSymbol α z = (Circle.exp (α * Complex.arg (z : ℂ)) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ z

/-- Definitional expansion of `ContinuousLinearMap.circlePowSymbol`. -/
theorem circlePowSymbol_def (α : ℝ)
    (hmeas : Measurable (fun z : Circle ↦ (Circle.exp (α * Complex.arg (z : ℂ)) : ℂ))) :
    circlePowSymbol α = TauCeti.BoundedBorelFunction.ofFunction
      (fun z : Circle ↦ (Circle.exp (α * Complex.arg (z : ℂ)) : ℂ))
      hmeas ⟨1, zero_le_one, fun _ ↦ (Circle.norm_coe _).le⟩ := by
  ext z
  rw [circlePowSymbol_apply, TauCeti.BoundedBorelFunction.ofFunction_apply]

/-- On the unit circle, `circlePowSymbol α z` agrees with the principal complex power
`(z : ℂ) ^ (α : ℂ)`. -/
theorem circlePowSymbol_apply_eq_cpow (α : ℝ) (z : Circle) :
    circlePowSymbol α z = (z : ℂ) ^ (α : ℂ) := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  rw [circlePowSymbol_apply, Circle.coe_exp, Complex.cpow_def_of_ne_zero hz, Complex.log,
    Circle.norm_coe, Real.log_one, Complex.ofReal_zero, zero_add]
  congr 1
  push_cast
  ring

/-- At `α = 0`, `circlePowSymbol 0 = 1`. -/
@[simp]
theorem circlePowSymbol_zero : circlePowSymbol 0 = 1 := by
  ext z
  simp

/-- At `α = 1`, `circlePowSymbol 1 z = (z : ℂ)`. -/
theorem circlePowSymbol_one (z : Circle) : circlePowSymbol 1 z = (z : ℂ) := by
  simp [one_mul, Circle.exp_arg]

/-- Additivity of `circlePowSymbol`:
`circlePowSymbol (α + β) = circlePowSymbol α * circlePowSymbol β`. -/
theorem circlePowSymbol_add (α β : ℝ) :
    circlePowSymbol (α + β) = circlePowSymbol α * circlePowSymbol β := by
  ext z
  rw [mul_apply, circlePowSymbol_apply, circlePowSymbol_apply,
    circlePowSymbol_apply, add_mul, Circle.exp_add, Circle.coe_mul]

/-- Star involution of `circlePowSymbol`: `star (circlePowSymbol α) = circlePowSymbol (-α)`. -/
@[simp]
theorem star_circlePowSymbol (α : ℝ) :
    star (circlePowSymbol α) = circlePowSymbol (-α) := by
  ext z
  rw [TauCeti.BoundedBorelFunction.star_apply, circlePowSymbol_apply, circlePowSymbol_apply,
    neg_mul, Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.star_def]

/-- Uniform Lipschitz bound on `circlePowSymbol`:
`‖circlePowSymbol α z - circlePowSymbol β z‖ ≤ |α - β| * π`. -/
theorem norm_circlePowSymbol_sub_le (α β : ℝ) (z : Circle) :
    ‖circlePowSymbol α z - circlePowSymbol β z‖ ≤ |α - β| * Real.pi := by
  rw [circlePowSymbol_apply, circlePowSymbol_apply]
  refine (norm_circle_exp_sub_le _ _).trans ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
    (abs_nonneg _)

section UnitaryPower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Principal-branch fractional power `U ^ α` of a unitary operator `U : H →L[ℂ] H`, defined via
Borel functional calculus on `U.circleSpectralPVM hU`. -/
@[expose]
def circlePow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) : H →L[ℂ] H :=
  (U.circleSpectralPVM hU).integral (circlePowSymbol α)

/-- Definitional formula for `ContinuousLinearMap.circlePow`. -/
theorem circlePow_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) :
    U.circlePow hU α = (U.circleSpectralPVM hU).integral (circlePowSymbol α) := rfl

/-- Zero-order fractional power is the identity: `U.circlePow hU 0 = 1`. -/
@[simp]
theorem circlePow_zero (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.circlePow hU 0 = 1 := by
  rw [circlePow_def, circlePowSymbol_zero, map_one]

/-- First-order fractional power recovers `U`: `U.circlePow hU 1 = U`. -/
@[simp]
theorem circlePow_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.circlePow hU 1 = U := by
  have hsym : circlePowSymbol 1 =
      TauCeti.BoundedBorelFunction.ofContinuousMap ⟨fun z : Circle ↦ (z : ℂ), by fun_prop⟩ := by
    ext z
    rw [circlePowSymbol_one, TauCeti.BoundedBorelFunction.ofContinuousMap_apply]
    rfl
  rw [circlePow_def, hsym]
  simpa using U.integral_circleSpectralPVM_pow hU 1

/-- Additive semigroup law: `U.circlePow hU (α + β) = U.circlePow hU α * U.circlePow hU β`. -/
theorem circlePow_add (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α β : ℝ) :
    U.circlePow hU (α + β) = U.circlePow hU α * U.circlePow hU β := by
  rw [circlePow_def, circlePowSymbol_add, map_mul, ← circlePow_def, ← circlePow_def]

/-- Adjoint of `U.circlePow hU α` equals `U.circlePow hU (-α)`. -/
@[simp]
theorem adjoint_circlePow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) :
    (U.circlePow hU α).adjoint = U.circlePow hU (-α) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, circlePow_def, ← map_star, star_circlePowSymbol,
    ← circlePow_def]

/-- Subtraction law: `U.circlePow hU (α - β) = U.circlePow hU α * U.circlePow hU (-β)`. -/
theorem circlePow_sub (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α β : ℝ) :
    U.circlePow hU (α - β) = U.circlePow hU α * U.circlePow hU (-β) := by
  rw [sub_eq_add_neg, circlePow_add]

/-- Negation law: `U.circlePow hU (-α) = (U.circlePow hU α).adjoint`. -/
theorem circlePow_neg (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) :
    U.circlePow hU (-α) = (U.circlePow hU α).adjoint :=
  (U.adjoint_circlePow hU α).symm

/-- Every fractional power `U.circlePow hU α` is a unitary operator. -/
theorem circlePow_mem_unitary (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) :
    U.circlePow hU α ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_circlePow,
    ← circlePow_add, ← circlePow_add, neg_add_cancel, add_neg_cancel, circlePow_zero]
  exact ⟨rfl, rfl⟩

/-- Every fractional power `U.circlePow hU α` has operator norm at most `1`. -/
theorem norm_circlePow_le (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) :
    ‖U.circlePow hU α‖ ≤ 1 :=
  (U.circleSpectralPVM hU).norm_integral_le zero_le_one fun z ↦ by
    simp only [circlePowSymbol_apply, Circle.norm_coe, le_rfl]

/-- Every fractional power `U.circlePow hU α` preserves vector norms. -/
@[simp]
theorem norm_circlePow_apply (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) (x : H) :
    ‖U.circlePow hU α x‖ = ‖x‖ := by
  have hsq : ‖U.circlePow hU α x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [circlePow_def, (U.circleSpectralPVM hU).norm_sq_integral_apply]
    simp only [circlePowSymbol_apply, Circle.norm_coe, one_pow, integral_const, smul_eq_mul,
      mul_one, (U.circleSpectralPVM hU).diag_real_univ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every fractional power `U.circlePow hU α` is an isometry. -/
theorem isometry_circlePow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) :
    Isometry (U.circlePow hU α) :=
  AddMonoidHomClass.isometry_of_norm (U.circlePow hU α) (U.norm_circlePow_apply hU α)

/-- Natural-number consistency: `U.circlePow hU (n : ℝ) = U ^ n`. -/
@[simp]
theorem circlePow_natCast (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) :
    U.circlePow hU (n : ℝ) = U ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [circlePow_add, ih, circlePow_one, pow_succ]

/-- Integer consistency: `U.circlePow hU (-1 : ℝ) = U.adjoint`. -/
@[simp]
theorem circlePow_neg_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.circlePow hU (-1) = U.adjoint := by
  rw [← adjoint_circlePow, circlePow_one]

/-- Integer consistency: for `k : ℤ`, `U.circlePow hU (k : ℝ)` agrees with integer powers of `U`
and `U.adjoint`. -/
theorem circlePow_intCast (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) :
    U.circlePow hU (k : ℝ) = if 0 ≤ k then U ^ k.toNat else U.adjoint ^ (-k).toNat := by
  cases k with
  | ofNat n =>
    simp
  | negSucc n =>
    have hcoe : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc]
    rw [hcoe, ← adjoint_circlePow, circlePow_natCast]
    have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
    simp only [hneg, ↓reduceIte]
    have hnat : (-Int.negSucc n).toNat = n + 1 := by omega
    rw [hnat, ← ContinuousLinearMap.star_eq_adjoint, star_pow,
      ContinuousLinearMap.star_eq_adjoint]

/-- Commutativity of fractional powers of the same unitary operator. -/
theorem commute_circlePow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α β : ℝ) :
    Commute (U.circlePow hU α) (U.circlePow hU β) := by
  rw [Commute, SemiconjBy, ← circlePow_add, ← circlePow_add, add_comm]

/-- Every fractional power of `U` commutes with `U`. -/
theorem commute_circlePow_self (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) :
    Commute U (U.circlePow hU α) := by
  simpa using U.commute_circlePow hU 1 α

/-- Fractional power `U.circlePow hU α` bundled as a linear isometric equivalence `H ≃ₗᵢ[ℂ] H`. -/
@[expose]
def circlePowEquiv (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) : H ≃ₗᵢ[ℂ] H where
  toLinearMap := (U.circlePow hU α).toLinearMap
  invFun := U.circlePow hU (-α)
  left_inv x := by
    change (U.circlePow hU (-α) * U.circlePow hU α) x = x
    rw [← circlePow_add, neg_add_cancel, circlePow_zero]
    rfl
  right_inv x := by
    change (U.circlePow hU α * U.circlePow hU (-α)) x = x
    rw [← circlePow_add, add_neg_cancel, circlePow_zero]
    rfl
  norm_map' := U.norm_circlePow_apply hU α

/-- Application of `ContinuousLinearMap.circlePowEquiv` equals `circlePow`. -/
@[simp, grind =]
theorem circlePowEquiv_apply (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ) (x : H) :
    U.circlePowEquiv hU α x = U.circlePow hU α x := rfl

/-- Inverse application of `ContinuousLinearMap.circlePowEquiv` equals `circlePow (-α)`. -/
@[simp, grind =]
theorem circlePowEquiv_symm_apply (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α : ℝ)
    (x : H) :
    (U.circlePowEquiv hU α).symm x = U.circlePow hU (-α) x := rfl

/-- Operator-norm Lipschitz continuity of `α ↦ U.circlePow hU α` with constant `π`. -/
theorem norm_circlePow_sub_le (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (α β : ℝ) :
    ‖U.circlePow hU α - U.circlePow hU β‖ ≤ |α - β| * Real.pi := by
  rw [circlePow_def, circlePow_def, ← map_sub]
  refine (U.circleSpectralPVM hU).norm_integral_le (mul_nonneg (abs_nonneg _) Real.pi_pos.le)
    fun z ↦ ?_
  rw [sub_apply]
  exact norm_circlePowSymbol_sub_le α β z

/-- Continuity of `α ↦ U.circlePow hU α` in the operator norm topology. -/
@[fun_prop]
theorem continuous_circlePow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    Continuous (U.circlePow hU) := by
  rw [Metric.continuous_iff]
  intro α ε hε
  refine ⟨ε / (Real.pi + 1), div_pos hε (by positivity), fun β hβ ↦ ?_⟩
  rw [dist_eq_norm]
  refine (U.norm_circlePow_sub_le hU β α).trans_lt ?_
  rw [Real.dist_eq] at hβ
  calc
    |β - α| * Real.pi ≤ |β - α| * (Real.pi + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ < (ε / (Real.pi + 1)) * (Real.pi + 1) :=
      mul_lt_mul_of_pos_right hβ (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Eigenvector action of unitary fractional powers**: if `U v = (w : ℂ) • v` for `w : Circle`,
then `U.circlePow hU α v = ((w : ℂ) ^ (α : ℂ)) • v`. -/
theorem circlePow_apply_of_apply_eq_smul (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (α : ℝ) {v : H} {w : Circle} (hv : U v = (w : ℂ) • v) :
    U.circlePow hU α v = ((w : ℂ) ^ (α : ℂ)) • v := by
  let P := U.circleSpectralPVM hU
  have hv_ker : v ∈ (U - (w : ℂ) • ContinuousLinearMap.id ℂ H).ker := by
    rw [LinearMap.mem_ker]
    change (U - (w : ℂ) • ContinuousLinearMap.id ℂ H) v = 0
    rw [sub_apply, smul_apply, id_apply, hv, sub_self]
  have hv_proj : P.proj {w} (measurableSet_singleton w) v = v :=
    (TauCeti.ProjValMeasure.mem_range_proj_iff P (measurableSet_singleton w) v).mp
      ((U.ker_sub_smul_eq_range_circleSpectralPVM_singleton hU w) ▸ hv_ker)
  have hdiag_compl : (P.diag v) ({w} : Set Circle)ᶜ = 0 :=
    (TauCeti.ProjValMeasure.proj_apply_eq_self_iff_diag_compl_eq_zero
      P (measurableSet_singleton w) v).mp hv_proj
  have hae : ∀ᵐ z ∂(P.diag v), z = w := by
    rw [ae_iff]
    have hset : {a : Circle | ¬a = w} = ({w} : Set Circle)ᶜ := by ext a; simp
    rw [hset]
    exact hdiag_compl
  let c : ℂ := circlePowSymbol α w
  have hdiff_op : U.circlePow hU α - c • ContinuousLinearMap.id ℂ H =
      P.integral (circlePowSymbol α - algebraMap ℂ _ c) := by
    rw [circlePow_def, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      ContinuousLinearMap.one_def]
  have hnorm_sq : ‖(U.circlePow hU α - c • ContinuousLinearMap.id ℂ H) v‖ ^ 2 = 0 := by
    rw [hdiff_op, P.norm_sq_integral_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with z hz
    subst hz
    simp [c]
  have hzero : (U.circlePow hU α - c • ContinuousLinearMap.id ℂ H) v = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  rw [sub_apply, smul_apply, id_apply, sub_eq_zero] at hzero
  dsimp only [c] at hzero
  rw [circlePowSymbol_apply_eq_cpow] at hzero
  exact hzero

/-- Action of `U.circlePow hU α` on an orthonormal eigenbasis vector `b i` with eigenvalue
`w i : Circle`. -/
theorem circlePow_apply_hilbertBasis {ι : Type*} (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (b : HilbertBasis ι ℂ H) (w : ι → Circle)
    (hb : ∀ i, U (b i) = (w i : ℂ) • b i) (α : ℝ) (i : ι) :
    U.circlePow hU α (b i) = ((w i : ℂ) ^ (α : ℂ)) • b i :=
  U.circlePow_apply_of_apply_eq_smul hU α (hb i)

/-- Spectral series expansion of `U.circlePow hU α x` along an orthonormal eigenbasis `b` of `U`
with eigenvalues `w : ι → Circle`. -/
theorem hasSum_circlePow_hilbertBasis {ι : Type*} (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (b : HilbertBasis ι ℂ H) (w : ι → Circle)
    (hb : ∀ i, U (b i) = (w i : ℂ) • b i) (α : ℝ) (x : H) :
    HasSum (fun i ↦ (((w i : ℂ) ^ (α : ℂ)) * b.repr x i) • b i) (U.circlePow hU α x) := by
  have hsum_x : HasSum (fun i ↦ b.repr x i • b i) x := b.hasSum_repr x
  have hcont : Continuous (U.circlePow hU α) := (U.circlePow hU α).continuous
  have hmap := hsum_x.mapL (U.circlePow hU α)
  refine hmap.congr_fun fun i ↦ ?_
  rw [map_smul, U.circlePow_apply_hilbertBasis hU b w hb α i, smul_smul, mul_comm]

end UnitaryPower

section UnitaryConjugation

/-- Conjugating a unitary operator `U` by a linear isometric equivalence `V` yields a unitary
operator. -/
theorem conj_linearIsometryEquiv_mem_unitary {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (V : H₁ ≃ₗᵢ[ℂ] H₂) {U : H₁ →L[ℂ] H₁} (hU : U ∈ unitary (H₁ →L[ℂ] H₁)) :
    (V : H₁ →L[ℂ] H₂) ∘L U ∘L (V.symm : H₂ →L[ℂ] H₁) ∈ unitary (H₂ →L[ℂ] H₂) := by
  rw [Unitary.mem_iff] at hU ⊢
  simp only [ContinuousLinearMap.star_eq_adjoint] at hU ⊢
  have hVad : (V : H₁ →L[ℂ] H₂).adjoint = (V.symm : H₂ →L[ℂ] H₁) := V.adjoint_eq_symm
  have hVsad : (V.symm : H₂ →L[ℂ] H₁).adjoint = (V : H₁ →L[ℂ] H₂) := V.symm.adjoint_eq_symm
  have hV1 : (V.symm : H₂ →L[ℂ] H₁) ∘L (V : H₁ →L[ℂ] H₂) = ContinuousLinearMap.id ℂ H₁ := by
    ext x; simp
  have hV2 : (V : H₁ →L[ℂ] H₂) ∘L (V.symm : H₂ →L[ℂ] H₁) = ContinuousLinearMap.id ℂ H₂ := by
    ext x; simp
  have hU1 : U.adjoint ∘L U = ContinuousLinearMap.id ℂ H₁ := hU.1
  have hU2 : U ∘L U.adjoint = ContinuousLinearMap.id ℂ H₁ := hU.2
  constructor
  · change ((V : H₁ →L[ℂ] H₂) ∘L U ∘L (V.symm : H₂ →L[ℂ] H₁)).adjoint ∘L
        ((V : H₁ →L[ℂ] H₂) ∘L U ∘L (V.symm : H₂ →L[ℂ] H₁)) = ContinuousLinearMap.id ℂ H₂
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hVad, hVsad]
    ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    change V (U.adjoint (V.symm (V (U (V.symm x))))) = x
    rw [V.symm_apply_apply]
    have hx : U.adjoint (U (V.symm x)) = V.symm x :=
      congrArg (fun T : H₁ →L[ℂ] H₁ ↦ T (V.symm x)) hU1
    rw [hx, V.apply_symm_apply]
  · change ((V : H₁ →L[ℂ] H₂) ∘L U ∘L (V.symm : H₂ →L[ℂ] H₁)) ∘L
        ((V : H₁ →L[ℂ] H₂) ∘L U ∘L (V.symm : H₂ →L[ℂ] H₁)).adjoint = ContinuousLinearMap.id ℂ H₂
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hVad, hVsad]
    ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    change V (U (V.symm (V (U.adjoint (V.symm x))))) = x
    rw [V.symm_apply_apply]
    have hx : U (U.adjoint (V.symm x)) = V.symm x :=
      congrArg (fun T : H₁ →L[ℂ] H₁ ↦ T (V.symm x)) hU2
    rw [hx, V.apply_symm_apply]

private def conjProjValMeasure {X H₁ H₂ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (P : TauCeti.ProjValMeasure X H₁) (V : H₁ ≃ₗᵢ[ℂ] H₂) :
    TauCeti.ProjValMeasure X H₂ where
  proj B hB := (V : H₁ →L[ℂ] H₂) ∘L P.proj B hB ∘L (V.symm : H₂ →L[ℂ] H₁)
  diag ξ := P.diag (V.symm ξ)
  diag_finite ξ := P.diag_finite (V.symm ξ)
  inner_proj B hB ξ := by
    change ⟪ξ, V (P.proj B hB (V.symm ξ))⟫_ℂ = _
    have hV : ⟪ξ, V (P.proj B hB (V.symm ξ))⟫_ℂ = ⟪V.symm ξ, P.proj B hB (V.symm ξ)⟫_ℂ := by
      calc ⟪ξ, V (P.proj B hB (V.symm ξ))⟫_ℂ
          = ⟪V (V.symm ξ), V (P.proj B hB (V.symm ξ))⟫_ℂ := by simp
        _ = ⟪V.symm ξ, P.proj B hB (V.symm ξ)⟫_ℂ := V.inner_map_map _ _
    rw [hV, P.inner_proj]
  proj_univ := by
    ext ξ
    simp
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext ξ
    change V (P.proj B₁ hB₁ (V.symm (V (P.proj B₂ hB₂ (V.symm ξ))))) =
      V (P.proj (B₁ ∩ B₂) (hB₁.inter hB₂) (V.symm ξ))
    rw [V.symm_apply_apply]
    exact congrArg (fun T : H₁ →L[ℂ] H₁ ↦ V (T (V.symm ξ))) (P.proj_inter B₁ B₂ hB₁ hB₂)

private lemma integral_conjProjValMeasure {X H₁ H₂ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (P : TauCeti.ProjValMeasure X H₁) (V : H₁ ≃ₗᵢ[ℂ] H₂)
    (f : TauCeti.BoundedBorelFunction X) :
    (conjProjValMeasure P V).integral f =
      (V : H₁ →L[ℂ] H₂) ∘L P.integral f ∘L (V.symm : H₂ →L[ℂ] H₁) := by
  let L : (H₁ →L[ℂ] H₁) →L[ℂ] (H₂ →L[ℂ] H₂) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ (V : H₁ →L[ℂ] H₂) ∘L T ∘L (V.symm : H₂ →L[ℂ] H₁)
        map_add' := fun S T ↦ by ext x; simp
        map_smul' := fun c T ↦ by ext x; simp }
      (‖(V : H₁ →L[ℂ] H₂)‖ * ‖(V.symm : H₂ →L[ℂ] H₁)‖)
      fun T ↦ by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖(V : H₁ →L[ℂ] H₂)‖ * ‖T ∘L (V.symm : H₂ →L[ℂ] H₁)‖
            ≤ ‖(V : H₁ →L[ℂ] H₂)‖ * (‖T‖ * ‖(V.symm : H₂ →L[ℂ] H₁)‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ = ‖(V : H₁ →L[ℂ] H₂)‖ * ‖(V.symm : H₂ →L[ℂ] H₁)‖ * ‖T‖ := by ring
  let Φ : TauCeti.BoundedBorelFunction X → (H₂ →L[ℂ] H₂) := fun g ↦ L (P.integral g)
  have hΦ : Continuous Φ := L.continuous.comp P.continuous_integral
  have heq := (conjProjValMeasure P V).eq_integral_of_continuous hΦ fun s ↦ by
    change L (P.integral (TauCeti.BoundedBorelFunction.ofSimpleFunc s)) =
      (conjProjValMeasure P V).integral (TauCeti.BoundedBorelFunction.ofSimpleFunc s)
    rw [P.integral_ofSimpleFunc, (conjProjValMeasure P V).integral_ofSimpleFunc]
    ext ξ
    simp [L, conjProjValMeasure, sum_apply]
  exact (congrFun heq f).symm

/-- **Unitary conjugation invariance of `circlePow`**: if `V : H₁ ≃ₗᵢ[ℂ] H₂`, then
`V ∘L U.circlePow hU α ∘L V.symm = (V ∘L U ∘L V.symm).circlePow _ α`. -/
theorem circlePow_conj_unitary {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (U : H₁ →L[ℂ] H₁) (hU : U ∈ unitary (H₁ →L[ℂ] H₁)) (α : ℝ) :
    (V : H₁ →L[ℂ] H₂) ∘L U.circlePow hU α ∘L (V.symm : H₂ →L[ℂ] H₁) =
      ((V : H₁ →L[ℂ] H₂) ∘L U ∘L (V.symm : H₂ →L[ℂ] H₁)).circlePow
        (conj_linearIsometryEquiv_mem_unitary V hU) α := by
  let W := (V : H₁ →L[ℂ] H₂) ∘L U ∘L (V.symm : H₂ →L[ℂ] H₁)
  have hW : W ∈ unitary (H₂ →L[ℂ] H₂) := conj_linearIsometryEquiv_mem_unitary V hU
  let Q := conjProjValMeasure (U.circleSpectralPVM hU) V
  have hQ_eq : Q = W.circleSpectralPVM hW := by
    refine TauCeti.ProjValMeasure.ext_of_diag fun y ↦ ?_
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    let φ : C(Circle, ℂ) := g.toContinuousMap.realToRCLike ℂ
    have hdiag (P : TauCeti.ProjValMeasure Circle H₂) :
        ((∫ z : Circle, g z ∂(P.diag y) : ℝ) : ℂ) =
          ⟪y, P.integral (TauCeti.BoundedBorelFunction.ofContinuousMap φ) y⟫_ℂ := by
      have hφ_int : ∫ z : Circle, (g z : ℂ) ∂(P.diag y) =
          ∫ z : Circle, (TauCeti.BoundedBorelFunction.ofContinuousMap φ) z ∂(P.diag y) :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          rw [TauCeti.BoundedBorelFunction.ofContinuousMap_apply]
          rfl)
      rw [← integral_complex_ofReal, hφ_int, P.integral_diag_eq_inner_integral _ y]
    have hop : Q.integral (TauCeti.BoundedBorelFunction.ofContinuousMap φ) =
        (W.circleSpectralPVM hW).integral (TauCeti.BoundedBorelFunction.ofContinuousMap φ) := by
      let π₁ : C(Circle, ℂ) →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) :=
        Q.integral.comp TauCeti.BoundedBorelFunction.ofContinuousMap
      let π₂ : C(Circle, ℂ) →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) :=
        (W.circleSpectralPVM hW).integral.comp TauCeti.BoundedBorelFunction.ofContinuousMap
      have hcont₁ : Continuous π₁ :=
        Q.continuous_integral.comp TauCeti.BoundedBorelFunction.isometry_ofContinuousMap.continuous
      have hcont₂ : Continuous π₂ :=
        (W.circleSpectralPVM hW).continuous_integral.comp
          TauCeti.BoundedBorelFunction.isometry_ofContinuousMap.continuous
      let S : StarSubalgebra ℂ C(Circle, ℂ) := StarAlgHom.equalizer π₁ π₂
      have hclosed : IsClosed (S : Set C(Circle, ℂ)) := isClosed_eq hcont₁ hcont₂
      let φ₀ : C(Circle, ℂ) := ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩
      have hφ₀_mem : φ₀ ∈ S := by
        change Q.integral (TauCeti.BoundedBorelFunction.ofContinuousMap φ₀) =
            (W.circleSpectralPVM hW).integral (TauCeti.BoundedBorelFunction.ofContinuousMap φ₀)
        rw [integral_conjProjValMeasure]
        have hU1 : (U.circleSpectralPVM hU).integral
            (TauCeti.BoundedBorelFunction.ofContinuousMap φ₀) = U := by
          simpa [φ₀] using U.integral_circleSpectralPVM_pow hU 1
        have hW1 : (W.circleSpectralPVM hW).integral
            (TauCeti.BoundedBorelFunction.ofContinuousMap φ₀) = W := by
          simpa [φ₀] using W.integral_circleSpectralPVM_pow hW 1
        rw [hU1, hW1]
      have hsep : S.SeparatesPoints := fun z₁ z₂ hz ↦
        ⟨⇑φ₀, ⟨φ₀, hφ₀_mem, rfl⟩, Subtype.coe_injective.ne hz⟩
      have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
      have hmem_cl : φ ∈ (S.topologicalClosure : Set C(Circle, ℂ)) := by rw [htop]; trivial
      rw [S.topologicalClosure_coe, hclosed.closure_eq] at hmem_cl
      exact hmem_cl
    exact Complex.ofReal_injective (by rw [hdiag Q, hdiag (W.circleSpectralPVM hW), hop])
  rw [circlePow_def, circlePow_def, ← hQ_eq, integral_conjProjValMeasure]

end UnitaryConjugation

section Witness

/-- Concrete non-vacuity witness for `ContinuousLinearMap.circlePow`: on `Lp ℂ 2 Circle.haarCircle`,
`Circle.mulZUnitary` satisfies `(M_z ^ (1/2)) ^ 2 = M_z` with `M_z ^ 0 = 1`, and on
`EuclideanSpace ℂ (Fin 2)`, the diagonal unitary `diag(1, -1)` satisfies `(D ^ (1/2)) e₁ = i • e₁`
and `(D ^ (1/2)) ^ 2 = D`. -/
theorem exists_circlePow_witness :
    let hM := Circle.mulZUnitary_mem_unitary
    (Circle.mulZUnitary.circlePow hM (1 / 2) * Circle.mulZUnitary.circlePow hM (1 / 2) =
        Circle.mulZUnitary) ∧
      (Circle.mulZUnitary.circlePow hM 0 = 1) ∧
      ∃ (D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (hD : D ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        let e := EuclideanSpace.basisFun (Fin 2) ℂ
        D.circlePow hD (1 / 2) (e 0) = e 0 ∧
          D.circlePow hD (1 / 2) (e 1) = Complex.I • e 1 ∧
          D.circlePow hD (1 / 2) * D.circlePow hD (1 / 2) = D := by
  let hM := Circle.mulZUnitary_mem_unitary
  refine ⟨?_, Circle.mulZUnitary.circlePow_zero hM, ?_⟩
  · rw [← Circle.mulZUnitary.circlePow_add hM (1 / 2) (1 / 2)]
    norm_num
  · let e := EuclideanSpace.basisFun (Fin 2) ℂ
    let D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℂ), -1]))
    have hD_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
        D x i = ![(1 : ℂ), -1] i * x i := by
      change Matrix.mulVec (Matrix.diagonal ![(1 : ℂ), -1]) x.ofLp i = _
      simp [Matrix.mulVec_diagonal]
    have hD_e0 : D (e 0) = (1 : ℂ) • e 0 := by
      ext i
      fin_cases i <;> simp [hD_apply, e, EuclideanSpace.basisFun_apply]
    have hD_e1 : D (e 1) = (-1 : ℂ) • e 1 := by
      ext i
      fin_cases i <;> simp [hD_apply, e, EuclideanSpace.basisFun_apply]
    have hD : D ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
      rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
      have hadj : D.adjoint = D := by
        refine ((eq_adjoint_iff D D).mpr fun x y ↦ ?_).symm
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          Pi.star_apply]
        rw [hD_apply x 0, hD_apply x 1, hD_apply y 0, hD_apply y 1]
        simp
      rw [hadj]
      have hsq : D * D = 1 := by
        ext x i
        fin_cases i <;> simp [hD_apply]
      exact ⟨hsq, hsq⟩
    refine ⟨D, hD, ?_, ?_, ?_⟩
    · have h1 := D.circlePow_apply_of_apply_eq_smul hD (1 / 2) (w := (1 : Circle)) hD_e0
      simpa only [Circle.coe_one, Complex.one_cpow, one_smul] using h1
    · have hneg1 := D.circlePow_apply_of_apply_eq_smul hD (1 / 2) (w := (-1 : Circle)) hD_e1
      have hcpow : (((-1 : Circle) : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) = Complex.I := by
        change ((-1 : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) = Complex.I
        rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
        have hmul : (Real.pi * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
            (Real.pi / 2 : ℂ) * Complex.I := by
          push_cast; ring
        rw [hmul, Complex.exp_pi_div_two_mul_I]
      rw [hcpow] at hneg1
      exact hneg1
    · rw [← D.circlePow_add hD (1 / 2) (1 / 2)]
      norm_num

end Witness

end ContinuousLinearMap
