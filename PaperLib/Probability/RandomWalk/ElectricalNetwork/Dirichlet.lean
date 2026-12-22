module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Invariance

import TauCeti.Probability.Kernel.Invariance

/-!
# Dirichlet Forms, Detailed Balance, Variational Effective Conductance, and Rayleigh Monotonicity

For a conductance network `c : V → V → ℝ≥0` on a finite vertex type `V`, this module develops the
bilinear Dirichlet form `networkDirichlet c`, the nonnegative quadratic Dirichlet energy
`networkEnergy c`, the Markov transition operator `networkTransitionOp c`, detailed balance and
reversibility/stationarity of `conductanceKernel c` with respect to `conductanceMeasure c`,
Green–Gauss summation by parts, admissible unit-drop voltages `voltageSet A B`, variational
`effectiveConductance c A B`, Rayleigh's monotonicity law, and orthogonal Pythagorean harmonic
minimality.

## Main declarations

- `ProbabilityTheory.networkDirichlet`, `ProbabilityTheory.networkEnergy`,
  `ProbabilityTheory.networkEnergy_eq_half_sum_sq`, `ProbabilityTheory.networkEnergy_nonneg`:
  bilinear Dirichlet form, quadratic Dirichlet energy, and bilinearity/constant-invariance API.
- `ProbabilityTheory.networkTransitionOp`, `ProbabilityTheory.networkTransitionOp_eq_integral`:
  Markov transition operator and Bochner-integral representation.
- `ProbabilityTheory.detailed_balance_conductanceKernel`,
  `ProbabilityTheory.isReversible_conductanceKernel`,
  `ProbabilityTheory.invariant_conductanceKernel`,
  `ProbabilityTheory.invariant_conductanceKernel_normalized`,
  `ProbabilityTheory.networkDirichlet_eq_sum_vertexConductance_mul`: detailed balance,
  reversibility, stationarity, and Green–Gauss summation by parts.
- `ProbabilityTheory.voltageSet`, `ProbabilityTheory.effectiveConductance`,
  `ProbabilityTheory.effectiveConductance_symm`, `ProbabilityTheory.effectiveConductance_mono`:
  admissible unit-drop voltages, variational effective conductance, symmetry, and Rayleigh's
  monotonicity law.
- `ProbabilityTheory.networkEnergy_eq_add_of_harmonic`,
  `ProbabilityTheory.networkEnergy_le_of_harmonic`,
  `ProbabilityTheory.effectiveConductance_eq_networkEnergy_of_harmonic`: Pythagorean harmonic
  decomposition and Dirichlet's variational principle for harmonic voltages.

## References

* Kijung Jeon, Thuy-Duong Vuong, Molei Tao, *VGB for Masked Diffusion Model: Efficient Test-time
  Scaling for Reward Satisfaction and Sample Editing*, arXiv:2606.28301 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Transition operator, Dirichlet form, detailed balance, and Green–Gauss summation -/

section DirichletForm

variable {V : Type*} [Fintype V]

/-- The **bilinear Dirichlet form**
`𝓔_c(f, g) = (1 / 2) * ∑ x, ∑ y, c(x, y) * (f x - f y) * (g x - g y)`. -/
noncomputable def networkDirichlet (c : V → V → ℝ≥0) (f g : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (c x y : ℝ) * (f x - f y) * (g x - g y)

/-- Definitional expansion of `networkDirichlet`. -/
theorem networkDirichlet_def (c : V → V → ℝ≥0) (f g : V → ℝ) :
    networkDirichlet c f g =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (c x y : ℝ) * (f x - f y) * (g x - g y) := by rfl

/-- The **Dirichlet energy** `𝓔_c(f) = 𝓔_c(f, f)` of an observable `f : V → ℝ`. -/
noncomputable def networkEnergy (c : V → V → ℝ≥0) (f : V → ℝ) : ℝ :=
  networkDirichlet c f f

/-- Definitional expansion of `networkEnergy`. -/
theorem networkEnergy_def (c : V → V → ℝ≥0) (f : V → ℝ) :
    networkEnergy c f = networkDirichlet c f f := by rfl

/-- `networkEnergy c f` equals `(1 / 2) * ∑ x, ∑ y, c(x, y) * (f x - f y) ^ 2`. -/
theorem networkEnergy_eq_half_sum_sq (c : V → V → ℝ≥0) (f : V → ℝ) :
    networkEnergy c f = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (c x y : ℝ) * (f x - f y) ^ 2 := by
  rw [networkEnergy_def, networkDirichlet_def]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Dirichlet energy is nonnegative for every weight kernel `c` and observable `f`. -/
theorem networkEnergy_nonneg (c : V → V → ℝ≥0) (f : V → ℝ) :
    0 ≤ networkEnergy c f := by
  rw [networkEnergy_eq_half_sum_sq]
  exact mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (NNReal.coe_nonneg (c x y)) (sq_nonneg _)

/-- Symmetry of the bilinear Dirichlet form `networkDirichlet c f g = networkDirichlet c g f`. -/
theorem networkDirichlet_symm (c : V → V → ℝ≥0) (f g : V → ℝ) :
    networkDirichlet c f g = networkDirichlet c g f := by
  rw [networkDirichlet_def, networkDirichlet_def]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Additivity of `networkDirichlet` in its first argument. -/
theorem networkDirichlet_add_left (c : V → V → ℝ≥0) (f₁ f₂ g : V → ℝ) :
    networkDirichlet c (f₁ + f₂) g = networkDirichlet c f₁ g + networkDirichlet c f₂ g := by
  simp only [networkDirichlet_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Additivity of `networkDirichlet` in its second argument. -/
theorem networkDirichlet_add_right (c : V → V → ℝ≥0) (f g₁ g₂ : V → ℝ) :
    networkDirichlet c f (g₁ + g₂) = networkDirichlet c f g₁ + networkDirichlet c f g₂ := by
  rw [networkDirichlet_symm, networkDirichlet_add_left, networkDirichlet_symm c g₁,
    networkDirichlet_symm c g₂]

/-- Scalar linearity of `networkDirichlet` in its first argument. -/
theorem networkDirichlet_smul_left (c : V → V → ℝ≥0) (r : ℝ) (f g : V → ℝ) :
    networkDirichlet c (r • f) g = r * networkDirichlet c f g := by
  rw [networkDirichlet_def, networkDirichlet_def, ← mul_assoc, mul_comm r (1 / 2 : ℝ), mul_assoc,
    Finset.mul_sum (a := r)]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.mul_sum (a := r)]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar linearity of `networkDirichlet` in its second argument. -/
theorem networkDirichlet_smul_right (c : V → V → ℝ≥0) (r : ℝ) (f g : V → ℝ) :
    networkDirichlet c f (r • g) = r * networkDirichlet c f g := by
  rw [networkDirichlet_symm, networkDirichlet_smul_left, networkDirichlet_symm]

/-- Subtraction linearity of `networkDirichlet` in its first argument. -/
theorem networkDirichlet_sub_left (c : V → V → ℝ≥0) (f₁ f₂ g : V → ℝ) :
    networkDirichlet c (f₁ - f₂) g = networkDirichlet c f₁ g - networkDirichlet c f₂ g := by
  have heq : (f₁ - f₂ : V → ℝ) = f₁ + (-1 : ℝ) • f₂ := funext fun x ↦ by simp [sub_eq_add_neg]
  rw [heq, networkDirichlet_add_left, networkDirichlet_smul_left]; ring

/-- Subtraction linearity of `networkDirichlet` in its second argument. -/
theorem networkDirichlet_sub_right (c : V → V → ℝ≥0) (f g₁ g₂ : V → ℝ) :
    networkDirichlet c f (g₁ - g₂) = networkDirichlet c f g₁ - networkDirichlet c f g₂ := by
  rw [networkDirichlet_symm, networkDirichlet_sub_left, networkDirichlet_symm c g₁,
    networkDirichlet_symm c g₂]

/-- The Dirichlet form `networkDirichlet c` vanishes when its first argument is constant. -/
@[simp]
theorem networkDirichlet_const_left (c : V → V → ℝ≥0) (r : ℝ) (g : V → ℝ) :
    networkDirichlet c (fun _ ↦ r) g = 0 := by simp [networkDirichlet_def]

/-- The Dirichlet form `networkDirichlet c` vanishes when its second argument is constant. -/
@[simp]
theorem networkDirichlet_const_right (c : V → V → ℝ≥0) (f : V → ℝ) (r : ℝ) :
    networkDirichlet c f (fun _ ↦ r) = 0 := by simp [networkDirichlet_def]

/-- Invariance of `networkDirichlet` under adding a constant function in its first argument. -/
theorem networkDirichlet_add_const_left (c : V → V → ℝ≥0) (f : V → ℝ) (r : ℝ) (g : V → ℝ) :
    networkDirichlet c (fun x ↦ f x + r) g = networkDirichlet c f g := by
  have heq : (fun x ↦ f x + r) = f + fun _ ↦ r := rfl
  rw [heq, networkDirichlet_add_left, networkDirichlet_const_left, add_zero]

/-- Invariance of `networkDirichlet` under adding a constant function in its second argument. -/
theorem networkDirichlet_add_const_right (c : V → V → ℝ≥0) (f g : V → ℝ) (r : ℝ) :
    networkDirichlet c f (fun x ↦ g x + r) = networkDirichlet c f g := by
  have heq : (fun x ↦ g x + r) = g + fun _ ↦ r := rfl
  rw [heq, networkDirichlet_add_right, networkDirichlet_const_right, add_zero]

end DirichletForm

section DirichletAndBalance

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The **Markov transition operator** `(P_c g)(x) = ∑ y, 𝓚_c(x, {y}) g(y)` associated with a
conductance network `c : V → V → ℝ≥0`. -/
noncomputable def networkTransitionOp (c : V → V → ℝ≥0) (g : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, (conductanceKernel c x).real {y} * g y

/-- Definitional expansion of `networkTransitionOp`. -/
theorem networkTransitionOp_def (c : V → V → ℝ≥0) (g : V → ℝ) :
    networkTransitionOp c g = fun x ↦ ∑ y : V, (conductanceKernel c x).real {y} * g y := by rfl

/-- Pointwise evaluation of `networkTransitionOp c g` at a vertex `x : V`. -/
@[simp, grind =]
theorem networkTransitionOp_apply (c : V → V → ℝ≥0) (g : V → ℝ) (x : V) :
    networkTransitionOp c g x = ∑ y : V, (conductanceKernel c x).real {y} * g y := by rfl

/-- `(P_c g)(x)` coincides with the Bochner integral `∫ y, g y ∂(conductanceKernel c x)`. -/
theorem networkTransitionOp_eq_integral (c : V → V → ℝ≥0) (g : V → ℝ) (x : V) :
    networkTransitionOp c g x = ∫ y, g y ∂(conductanceKernel c x) := by
  rw [integral_fintype Integrable.of_finite]
  simp [networkTransitionOp_apply, smul_eq_mul]

/-- Constant observables are fixed by `networkTransitionOp c`. -/
theorem networkTransitionOp_const (c : V → V → ℝ≥0) (r : ℝ) (x : V) :
    networkTransitionOp c (fun _ ↦ r) x = r := by
  rw [networkTransitionOp_eq_integral, MeasureTheory.integral_const, probReal_univ, one_smul]

/-- Additivity of `networkTransitionOp c` in the observable. -/
theorem networkTransitionOp_add (c : V → V → ℝ≥0) (f g : V → ℝ) (x : V) :
    networkTransitionOp c (f + g) x = networkTransitionOp c f x + networkTransitionOp c g x := by
  simp only [networkTransitionOp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `networkTransitionOp c` in the observable. -/
theorem networkTransitionOp_sub (c : V → V → ℝ≥0) (f g : V → ℝ) (x : V) :
    networkTransitionOp c (f - g) x = networkTransitionOp c f x - networkTransitionOp c g x := by
  simp only [networkTransitionOp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar linearity of `networkTransitionOp c` in the observable. -/
theorem networkTransitionOp_smul (c : V → V → ℝ≥0) (r : ℝ) (g : V → ℝ) (x : V) :
    networkTransitionOp c (r • g) x = r * networkTransitionOp c g x := by
  simp only [networkTransitionOp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_conductanceKernel_real_singleton_of_ne {c : V → V → ℝ≥0} {x y : V}
    (hxy : x ≠ y) :
    vertexConductance c x * (conductanceKernel c x).real {y} = (c x y : ℝ) := by
  rcases eq_or_lt_of_le (vertexConductance_nonneg c x) with hx0 | hxpos
  · have hc0 : c x y = 0 := (vertexConductance_eq_zero_iff c x).mp hx0.symm y
    have hdirac : (conductanceKernel c x).real {y} = 0 := by
      rw [conductanceKernel_apply_of_eq_zero hx0.symm, Measure.real,
        Measure.dirac_apply' x (measurableSet_singleton y),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy), ENNReal.toReal_zero]
    rw [hdirac, mul_zero, hc0, NNReal.coe_zero]
  · rw [conductanceKernel_real_singleton_of_pos hxpos, mul_div_cancel₀ _ hxpos.ne']

/-- **Detailed balance for conductance networks.** For every conductance network `c` and all
vertices `x, y : V`, `π_c(x) * 𝓚_c(x, {y}) = π_c(y) * 𝓚_c(y, {x})`. -/
theorem detailed_balance_conductanceKernel {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c)
    (x y : V) :
    vertexConductance c x * (conductanceKernel c x).real {y} =
      vertexConductance c y * (conductanceKernel c y).real {x} := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [mul_conductanceKernel_real_singleton_of_ne hxy,
      mul_conductanceKernel_real_singleton_of_ne hxy.symm, hc.symm x y]

/-- `conductanceKernel c` is reversible with respect to `conductanceMeasure c`. -/
theorem isReversible_conductanceKernel {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) :
    (conductanceKernel c).IsReversible (conductanceMeasure c) := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  have hL : ENNReal.ofReal (vertexConductance c x * (conductanceKernel c x).real {y}) =
      conductanceMeasure c {x} * conductanceKernel c x {y} := by
    rw [ENNReal.ofReal_mul (vertexConductance_nonneg c x), conductanceMeasure_singleton,
      ofReal_measureReal]
  have hR : ENNReal.ofReal (vertexConductance c y * (conductanceKernel c y).real {x}) =
      conductanceMeasure c {y} * conductanceKernel c y {x} := by
    rw [ENNReal.ofReal_mul (vertexConductance_nonneg c y), conductanceMeasure_singleton,
      ofReal_measureReal]
  rw [← hL, ← hR, detailed_balance_conductanceKernel hc x y]

/-- `conductanceMeasure c` is invariant under `conductanceKernel c`. -/
theorem invariant_conductanceKernel {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) :
    (conductanceKernel c).Invariant (conductanceMeasure c) :=
  (isReversible_conductanceKernel hc).invariant

/-- The normalized stationary distribution `(ENNReal.ofReal (totalConductance c))⁻¹ •
conductanceMeasure c` is invariant under `conductanceKernel c`. -/
theorem invariant_conductanceKernel_normalized {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) :
    (conductanceKernel c).Invariant
      ((ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c) := by
  refine Kernel.IsReversible.invariant (Kernel.isReversible_iff_singleton.mpr fun x y ↦ ?_)
  have hxy := (Kernel.isReversible_iff_singleton.mp (isReversible_conductanceKernel hc)) x y
  simp only [smul_apply, smul_eq_mul, mul_assoc, hxy]

/-- **Green–Gauss summation by parts.** For any conductance network `c` and observables
`f, g : V → ℝ`, `𝓔_c(f, g) = ∑ x, π_c(x) * f(x) * (g(x) - (P_c g)(x))`. -/
theorem networkDirichlet_eq_sum_vertexConductance_mul {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) (f g : V → ℝ) :
    networkDirichlet c f g =
      ∑ x : V, vertexConductance c x * f x * (g x - networkTransitionOp c g x) := by
  have hsplit : ∑ x : V, ∑ y : V, (c x y : ℝ) * (f x - f y) * (g x - g y) =
      2 * ∑ x : V, f x * ∑ y : V, (c x y : ℝ) * (g x - g y) := by
    have h1 : ∀ x y : V,
        (c x y : ℝ) * (f x - f y) * (g x - g y) =
          f x * ((c x y : ℝ) * (g x - g y)) + f y * ((c y x : ℝ) * (g y - g x)) := fun x y ↦ by
      rw [hc.symm y x]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x y ↦ f y * ((c y x : ℝ) * (g y - g x)))]
    simp_rw [← Finset.mul_sum]; ring
  rw [networkDirichlet_def, hsplit, show (1 / 2 : ℝ) * (2 * ∑ x : V, f x *
      ∑ y : V, (c x y : ℝ) * (g x - g y)) =
      ∑ x : V, f x * ∑ y : V, (c x y : ℝ) * (g x - g y) by ring]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (vertexConductance_nonneg c x) with hx0 | hxpos
  · have hc0 : ∀ y, c x y = 0 := (vertexConductance_eq_zero_iff c x).mp hx0.symm
    simp [← hx0, hc0]
  · have hrow : ∑ y : V, (c x y : ℝ) * (g x - g y) =
        vertexConductance c x * (g x - networkTransitionOp c g x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← vertexConductance_def,
        networkTransitionOp_apply, conductanceKernel_real_singleton_of_pos hxpos,
        div_eq_mul_inv, Finset.mul_sum]
      refine congrArg (vertexConductance c x * g x - ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
      have hne : vertexConductance c x ≠ 0 := hxpos.ne'
      field_simp [hne]
    rw [hrow]; ring

end DirichletAndBalance

/-! ### Dirichlet's variational principle and Rayleigh's monotonicity law -/

section VariationalAndRayleigh

/-- The affine space `𝓥(A, B)` of admissible unit-drop voltages `f : V → ℝ` satisfying `f x = 1`
on `A` and `f x = 0` on `B`. -/
def voltageSet {V : Type*} (A B : Set V) : Set (V → ℝ) :=
  {f | (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ B, f x = 0)}

/-- Definitional expansion of `voltageSet`. -/
theorem voltageSet_def {V : Type*} (A B : Set V) :
    voltageSet A B = {f | (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ B, f x = 0)} := by rfl

/-- Membership in `voltageSet A B` characterizes voltages equal to `1` on `A` and `0` on `B`. -/
@[simp, grind =]
theorem mem_voltageSet_iff {V : Type*} {A B : Set V} {f : V → ℝ} :
    f ∈ voltageSet A B ↔ (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ B, f x = 0) := by rfl

/-- For disjoint sets `A` and `B`, `voltageSet A B` is nonempty (containing `A.indicator 1`). -/
theorem voltageSet_nonempty {V : Type*} {A B : Set V} (hAB : Disjoint A B) :
    (voltageSet A B).Nonempty := by
  classical
  exact ⟨A.indicator 1, fun _ hxA ↦ Set.indicator_of_mem hxA 1,
    fun _ hxB ↦ Set.indicator_of_notMem (Set.disjoint_right.mp hAB hxB) 1⟩

variable {V : Type*} [Fintype V]

/-- The image of any subset of voltages under `networkEnergy c` is bounded below by `0`. -/
theorem bddBelow_image_networkEnergy (c : V → V → ℝ≥0) (S : Set (V → ℝ)) :
    BddBelow (networkEnergy c '' S) :=
  ⟨0, by rintro _ ⟨f, -, rfl⟩; exact networkEnergy_nonneg c f⟩

/-- The **effective conductance** `C_eff(c; A, B) = inf {𝓔_c(f) : f ∈ 𝓥(A, B)}` between `A` and
`B`. -/
noncomputable def effectiveConductance (c : V → V → ℝ≥0) (A B : Set V) : ℝ :=
  sInf (networkEnergy c '' voltageSet A B)

/-- Definitional expansion of `effectiveConductance`. -/
theorem effectiveConductance_def (c : V → V → ℝ≥0) (A B : Set V) :
    effectiveConductance c A B = sInf (networkEnergy c '' voltageSet A B) := by rfl

/-- When `Disjoint A B`, `effectiveConductance c A B` is nonnegative. -/
theorem effectiveConductance_nonneg (c : V → V → ℝ≥0) {A B : Set V} (hAB : Disjoint A B) :
    0 ≤ effectiveConductance c A B :=
  le_csInf ((voltageSet_nonempty hAB).image _)
    (by rintro _ ⟨f, -, rfl⟩; exact networkEnergy_nonneg c f)

/-- Every admissible voltage `f ∈ voltageSet A B` has Dirichlet energy at least
`effectiveConductance c A B`. -/
theorem effectiveConductance_le_networkEnergy (c : V → V → ℝ≥0) {A B : Set V} {f : V → ℝ}
    (hf : f ∈ voltageSet A B) :
    effectiveConductance c A B ≤ networkEnergy c f :=
  csInf_le (bddBelow_image_networkEnergy c _) ⟨f, hf, rfl⟩

private lemma networkEnergy_one_sub (c : V → V → ℝ≥0) (f : V → ℝ) :
    networkEnergy c (fun x ↦ 1 - f x) = networkEnergy c f := by
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Symmetry of effective conductance.** For any weight kernel `c` and subsets `A, B : Set V`,
`effectiveConductance c A B = effectiveConductance c B A`. -/
theorem effectiveConductance_symm (c : V → V → ℝ≥0) (A B : Set V) :
    effectiveConductance c A B = effectiveConductance c B A := by
  rw [effectiveConductance_def, effectiveConductance_def]
  congr 1
  ext r
  simp only [Set.mem_image, mem_voltageSet_iff]
  exact ⟨fun ⟨f, ⟨hfA, hfB⟩, hrf⟩ ↦ ⟨fun x ↦ 1 - f x,
      ⟨fun x hxB ↦ by simp [hfB x hxB], fun x hxA ↦ by simp [hfA x hxA]⟩,
      (networkEnergy_one_sub c f).trans hrf⟩,
    fun ⟨g, ⟨hgB, hgA⟩, hrg⟩ ↦ ⟨fun x ↦ 1 - g x,
      ⟨fun x hxA ↦ by simp [hgA x hxA], fun x hxB ↦ by simp [hgB x hxB]⟩,
      (networkEnergy_one_sub c g).trans hrg⟩⟩

/-- **Rayleigh's monotonicity law.** Increasing edge conductances pointwise (`c ≤ c'`) monotonically
increases `effectiveConductance` between any disjoint subsets `A` and `B`. -/
theorem effectiveConductance_mono {c c' : V → V → ℝ≥0} (hcc' : ∀ x y, c x y ≤ c' x y)
    {A B : Set V} (hAB : Disjoint A B) :
    effectiveConductance c A B ≤ effectiveConductance c' A B := by
  refine le_csInf ((voltageSet_nonempty hAB).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  refine (effectiveConductance_le_networkEnergy c hf).trans ?_
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hcc' x y)) (sq_nonneg _))
    (by positivity)

end VariationalAndRayleigh

section HarmonicMinimality

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Orthogonal Pythagorean energy decomposition.** If `c` is a conductance network, `h ∈
voltageSet A B` is `networkTransitionOp c`-harmonic outside `A ∪ B`, and `f ∈ voltageSet A B`, then
`networkEnergy c f = networkEnergy c h + networkEnergy c (f - h)`. -/
theorem networkEnergy_eq_add_of_harmonic {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c)
    {A B : Set V} {h : V → ℝ} (hh : h ∈ voltageSet A B)
    (hharm : ∀ x, x ∉ A ∪ B → networkTransitionOp c h x = h x)
    {f : V → ℝ} (hf : f ∈ voltageSet A B) :
    networkEnergy c f = networkEnergy c h + networkEnergy c (f - h) := by
  set η : V → ℝ := f - h
  have horth : networkDirichlet c η h = 0 := by
    rw [networkDirichlet_eq_sum_vertexConductance_mul hc]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxAB : x ∈ A ∪ B
    · rcases hxAB with hxA | hxB
      · simp [η, hf.1 x hxA, hh.1 x hxA]
      · simp [η, hf.2 x hxB, hh.2 x hxB]
    · rw [hharm x hxAB, sub_self, mul_zero]
  have hf_eq : f = h + η := funext fun x ↦ by simp [η]
  calc networkEnergy c f
      = networkDirichlet c (h + η) (h + η) := by rw [← hf_eq, networkEnergy_def]
    _ = networkDirichlet c h h + networkDirichlet c h η +
          (networkDirichlet c η h + networkDirichlet c η η) := by
        rw [networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right]
    _ = networkEnergy c h + networkEnergy c η := by
        rw [networkDirichlet_symm c h η, horth, networkEnergy_def, networkEnergy_def]; ring

/-- Any harmonic voltage `h ∈ voltageSet A B` minimizes `networkEnergy c` over `voltageSet A B`. -/
theorem networkEnergy_le_of_harmonic {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c)
    {A B : Set V} {h : V → ℝ} (hh : h ∈ voltageSet A B)
    (hharm : ∀ x, x ∉ A ∪ B → networkTransitionOp c h x = h x)
    {f : V → ℝ} (hf : f ∈ voltageSet A B) :
    networkEnergy c h ≤ networkEnergy c f := by
  rw [networkEnergy_eq_add_of_harmonic hc hh hharm hf]
  linarith [networkEnergy_nonneg c (f - h)]

/-- **Dirichlet's variational principle (harmonic attainment).** If `h ∈ voltageSet A B` is
`networkTransitionOp c`-harmonic outside `A ∪ B`, then `effectiveConductance c A B =
networkEnergy c h`. -/
theorem effectiveConductance_eq_networkEnergy_of_harmonic {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {A B : Set V} {h : V → ℝ} (hh : h ∈ voltageSet A B)
    (hharm : ∀ x, x ∉ A ∪ B → networkTransitionOp c h x = h x) :
    effectiveConductance c A B = networkEnergy c h := by
  refine le_antisymm (effectiveConductance_le_networkEnergy c hh)
    (le_csInf ⟨networkEnergy c h, h, hh, rfl⟩ ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact networkEnergy_le_of_harmonic hc hh hharm hf

end HarmonicMinimality

end ProbabilityTheory

end
