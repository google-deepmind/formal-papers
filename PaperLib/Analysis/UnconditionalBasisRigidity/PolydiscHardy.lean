module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Polydisc Analytic Hardy Spaces $H_p(\mathbb{T}^d)$

This module constructs the canonical polydisc analytic Hardy spaces `PolydiscHardy p d`
($H_p(\mathbb{T}^d)$ for $0 < p < \infty$ and $d \in \mathbb{N}$) directly over the open unit
polydisc `unitPolydisc d ⊆ Fin d → ℂ` and the normalized Haar product measure
`polydiscTorusMeasure d` on `Fin d → AddCircle (1 : ℝ)`:

1. **Open unit polydisc and poly-radial $L^p$ means**: `unitPolydisc d`, the normalized Haar
   probability measure `polydiscTorusMeasure d` (`IsProbabilityMeasure`, `IsOpenPosMeasure`),
   the poly-radial parametrization `polydiscRadialPoint r θ` (`exists_polydiscRadialPoint_eq`),
   the $p$-th power mean `polydiscRadialMean p f r`, and the uniform Hardy boundedness predicate
   `SatisfiesPolydiscHardyBound p d f` (with a negative witness
   `exists_not_satisfiesPolydiscHardyBound`).
2. **Bundled Hardy space `PolydiscHardy p d` and quasi-normed structure**: holomorphic functions
   on `unitPolydisc d` vanishing outside `unitPolydisc d` with uniform poly-radial $L^p$ means,
   equipped with `FunLike`, `@[ext]`, `mkOfDifferentiableOn`, `AddCommGroup`, `Module ℂ`,
   `Module ℝ`, `IsScalarTower ℝ ℂ`, the quasi-norm `‖f‖`, sharpness laws (`norm_eq_zero`,
   `norm_smul`, `norm_real_smul`, `norm_algebraMap_smul`, `norm_add_rpow_le` and `norm_add_le` for
   `0 < p ≤ 1`, and `norm_add_le_general` for all `0 < p`), the induced `UniformSpace`
   (`uniformity_hasBasis`, `IsUniformAddGroup`, `ContinuousAdd`, `ContinuousSMul ℂ`,
   `ContinuousSMul ℝ`, `T2Space`), and `Bornology` (`isBounded_iff`).
3. **Monomials and zero-dimensional identification**: unit-norm analytic monomials
   `PolydiscHardy.monomial p d α` (`norm_monomial`), nontriviality `PolydiscHardy.nontrivial`,
   the complex linear equivalence `PolydiscHardy.zeroDimLinearEquivComplex p :
   PolydiscHardy p 0 ≃ₗ[ℂ] ℂ`, and finite-dimensionality over `ℂ` and `ℝ` when `d = 0`.

## Main declarations

- `unitPolydisc`, `mem_unitPolydisc_iff`, `isOpen_unitPolydisc`, `polydiscTorusMeasure`,
  `polydiscRadialPoint`, `polydiscRadialPoint_mem_unitPolydisc`, `continuous_polydiscRadialPoint`,
  `exists_polydiscRadialPoint_eq`, `polydiscRadialMean`, `SatisfiesPolydiscHardyBound`,
  `exists_not_satisfiesPolydiscHardyBound`
- `PolydiscHardy`, `PolydiscHardy.ext`, `PolydiscHardy.mkOfDifferentiableOn`,
  `PolydiscHardy.differentiableOn`, `PolydiscHardy.continuousOn`, `PolydiscHardy.hardyBound`
- `PolydiscHardy.norm_nonneg`, `PolydiscHardy.norm_zero`, `PolydiscHardy.norm_eq_zero`,
  `PolydiscHardy.norm_neg`, `PolydiscHardy.norm_smul`, `PolydiscHardy.norm_real_smul`,
  `PolydiscHardy.norm_algebraMap_smul`, `PolydiscHardy.norm_add_rpow_le`,
  `PolydiscHardy.norm_add_le`, `PolydiscHardy.norm_add_le_general`
- `PolydiscHardy.uniformity_hasBasis`, `PolydiscHardy.isBounded_iff`
- `PolydiscHardy.monomial`, `PolydiscHardy.monomial_apply_of_mem`, `PolydiscHardy.norm_monomial`,
  `PolydiscHardy.nontrivial`, `PolydiscHardy.zeroDimLinearEquivComplex`,
  `PolydiscHardy.instModuleFiniteComplexZero`, `PolydiscHardy.instModuleFiniteRealZero`
-/

public section

open Filter MeasureTheory Set
open scoped Topology Uniformity

/-! ### Open unit polydisc and poly-radial $L^p$ means -/

/-- The open unit polydisc $\mathbb{D}^d = \{z \in \mathbb{C}^d : \forall i,\, |z_i| < 1\}$. -/
def unitPolydisc (d : ℕ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i‖ < 1}

theorem unitPolydisc_def (d : ℕ) : unitPolydisc d = {z | ∀ i, ‖z i‖ < 1} := by rfl

@[simp]
theorem mem_unitPolydisc_iff {d : ℕ} {z : Fin d → ℂ} :
    z ∈ unitPolydisc d ↔ ∀ i, ‖z i‖ < 1 :=
  Iff.rfl

/-- The open unit polydisc `unitPolydisc d` is open in `Fin d → ℂ`. -/
theorem isOpen_unitPolydisc (d : ℕ) : IsOpen (unitPolydisc d) := by
  have hEq : unitPolydisc d = ⋂ i : Fin d, {z : Fin d → ℂ | ‖z i‖ < 1} := by
    ext z; simp [unitPolydisc]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_norm.comp (continuous_apply i)) continuous_const

/-- The origin belongs to the open unit polydisc `unitPolydisc d`. -/
theorem zero_mem_unitPolydisc (d : ℕ) : (0 : Fin d → ℂ) ∈ unitPolydisc d := fun _ ↦ by simp

/-- The normalized product Haar probability measure on the $d$-torus
`Fin d → AddCircle (1 : ℝ)`. -/
noncomputable def polydiscTorusMeasure (d : ℕ) :
    MeasureTheory.Measure (Fin d → AddCircle (1 : ℝ)) :=
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  MeasureTheory.Measure.pi (fun _ : Fin d ↦ AddCircle.haarAddCircle (T := 1))

theorem polydiscTorusMeasure_def (d : ℕ) :
    polydiscTorusMeasure d =
      @MeasureTheory.Measure.pi (Fin d) (fun _ ↦ AddCircle (1 : ℝ)) _ _
        (fun _ : Fin d ↦ @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by rfl

/-- The torus measure `polydiscTorusMeasure d` is a probability measure. -/
instance instIsProbabilityMeasurePolydiscTorusMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (polydiscTorusMeasure d) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  dsimp [polydiscTorusMeasure]; infer_instance

/-- The torus measure `polydiscTorusMeasure d` assigns positive measure to every nonempty open
set. -/
instance instIsOpenPosMeasurePolydiscTorusMeasure (d : ℕ) :
    (polydiscTorusMeasure d).IsOpenPosMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  dsimp [polydiscTorusMeasure]; infer_instance

/-- The poly-radial point $z_i = r_i e^{2 \pi i \theta_i}$ in $\mathbb{C}^d$ associated with radii
`r : Fin d → ℝ` and torus angles `θ : Fin d → AddCircle (1 : ℝ)`. -/
noncomputable def polydiscRadialPoint {d : ℕ} (r : Fin d → ℝ)
    (θ : Fin d → AddCircle (1 : ℝ)) : Fin d → ℂ :=
  fun i ↦ (r i : ℂ) * AddCircle.fourier (T := 1) (1 : ℤ) (θ i)

@[simp]
theorem polydiscRadialPoint_apply {d : ℕ} (r : Fin d → ℝ)
    (θ : Fin d → AddCircle (1 : ℝ)) (i : Fin d) :
    polydiscRadialPoint r θ i = (r i : ℂ) * AddCircle.fourier (T := 1) (1 : ℤ) (θ i) := by rfl

/-- The coordinate modulus of `polydiscRadialPoint r θ` equals `|r i|`. -/
theorem norm_polydiscRadialPoint_apply {d : ℕ} (r : Fin d → ℝ)
    (θ : Fin d → AddCircle (1 : ℝ)) (i : Fin d) :
    ‖polydiscRadialPoint r θ i‖ = |r i| := by
  rw [polydiscRadialPoint_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    AddCircle.fourier_apply, Circle.norm_coe, mul_one]

/-- Whenever every radius `r i` lies in `[0, 1)`, every poly-radial point
`polydiscRadialPoint r θ` lies in `unitPolydisc d`. -/
theorem polydiscRadialPoint_mem_unitPolydisc {d : ℕ} {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) (θ : Fin d → AddCircle (1 : ℝ)) :
    polydiscRadialPoint r θ ∈ unitPolydisc d := fun i ↦ by
  rw [norm_polydiscRadialPoint_apply, abs_of_nonneg (hr i).1]
  exact (hr i).2

/-- For fixed radii `r : Fin d → ℝ`, the torus parametrization `polydiscRadialPoint r` is
continuous. -/
theorem continuous_polydiscRadialPoint {d : ℕ} (r : Fin d → ℝ) :
    Continuous (polydiscRadialPoint r) :=
  continuous_pi fun i ↦
    continuous_const.mul ((AddCircle.fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))

/-- Every point `z ∈ unitPolydisc d` arises as `polydiscRadialPoint r θ` for some poly-radius
`r ∈ [0, 1)^d` and torus angle `θ : Fin d → AddCircle (1 : ℝ)`. -/
theorem exists_polydiscRadialPoint_eq {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    ∃ r : Fin d → ℝ, (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) ∧
      ∃ θ : Fin d → AddCircle (1 : ℝ), polydiscRadialPoint r θ = z := by
  refine ⟨fun i ↦ ‖z i‖, fun i ↦ ⟨norm_nonneg _, hz i⟩,
    fun i ↦ ((Complex.arg (z i) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  ext i
  rw [polydiscRadialPoint_apply, AddCircle.fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg :
      (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) *
        ((Complex.arg (z i) / (2 * Real.pi) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
      (Complex.arg (z i) : ℂ) * Complex.I := by
    push_cast; field_simp [hpi]
  rw [harg]
  exact Complex.norm_mul_exp_arg_mul_I (z i)

/-- The poly-radial $p$-th power mean $\int_{\mathbb{T}^d} |f(r e^{2\pi i \theta})|^p \, d\theta$
with respect to the normalized Haar product measure `polydiscTorusMeasure d`. -/
noncomputable def polydiscRadialMean (p : ℝ) {d : ℕ} (f : (Fin d → ℂ) → ℂ)
    (r : Fin d → ℝ) : ℝ :=
  ∫ θ, ‖f (polydiscRadialPoint r θ)‖ ^ p ∂(polydiscTorusMeasure d)

theorem polydiscRadialMean_def (p : ℝ) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (r : Fin d → ℝ) :
    polydiscRadialMean p f r =
      ∫ θ, ‖f (polydiscRadialPoint r θ)‖ ^ p ∂(polydiscTorusMeasure d) := by rfl

/-- Every poly-radial mean is nonnegative. -/
theorem polydiscRadialMean_nonneg (p : ℝ) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (r : Fin d → ℝ) :
    0 ≤ polydiscRadialMean p f r :=
  MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- The poly-radial mean of the zero function vanishes for `0 < p`. -/
theorem polydiscRadialMean_zero {p : ℝ} (hp : 0 < p) {d : ℕ} (r : Fin d → ℝ) :
    polydiscRadialMean p (0 : (Fin d → ℂ) → ℂ) r = 0 := by
  simp [polydiscRadialMean, Real.zero_rpow hp.ne']

/-- Scaling a function by `c : ℂ` scales its poly-radial $p$-th mean by `‖c‖ ^ p`. -/
theorem polydiscRadialMean_smul (p : ℝ) {d : ℕ} (c : ℂ) (f : (Fin d → ℂ) → ℂ) (r : Fin d → ℝ) :
    polydiscRadialMean p (fun z ↦ c * f z) r = ‖c‖ ^ p * polydiscRadialMean p f r := by
  simp only [polydiscRadialMean, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  exact MeasureTheory.integral_const_mul _ _

/-- Negating a function leaves its poly-radial $p$-th mean unchanged. -/
theorem polydiscRadialMean_neg (p : ℝ) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (r : Fin d → ℝ) :
    polydiscRadialMean p (fun z ↦ -f z) r = polydiscRadialMean p f r := by simp [polydiscRadialMean]

private lemma continuous_rpow_polydiscRadialPoint {p : ℝ} (hp : 0 < p) {d : ℕ}
    {f : (Fin d → ℂ) → ℂ} (hf : ContinuousOn f (unitPolydisc d)) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦ ‖f (polydiscRadialPoint r θ)‖ ^ p :=
  ((hf.comp_continuous (continuous_polydiscRadialPoint r)
    (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦ Or.inr hp.le

private lemma integrable_rpow_polydiscRadialPoint {p : ℝ} (hp : 0 < p) {d : ℕ}
    {f : (Fin d → ℂ) → ℂ} (hf : ContinuousOn f (unitPolydisc d)) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun θ : Fin d → AddCircle (1 : ℝ) ↦ ‖f (polydiscRadialPoint r θ)‖ ^ p)
      (polydiscTorusMeasure d) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact (continuous_rpow_polydiscRadialPoint hp hf hr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma real_rpow_add_le_mul_rpow_add_rpow {p a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) : (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  lift a to NNReal using ha; lift b to NNReal using hb
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp

private lemma polydiscRadialMean_add_le_of_le_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {d : ℕ}
    {f g : (Fin d → ℂ) → ℂ} (hf : ContinuousOn f (unitPolydisc d))
    (hg : ContinuousOn g (unitPolydisc d)) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p (fun z ↦ f z + g z) r ≤
      polydiscRadialMean p f r + polydiscRadialMean p g r := by
  have hfi := integrable_rpow_polydiscRadialPoint hp hf hr
  have hgi := integrable_rpow_polydiscRadialPoint hp hg hr
  simp_rw [polydiscRadialMean]
  rw [← MeasureTheory.integral_add hfi hgi]
  exact MeasureTheory.integral_mono (integrable_rpow_polydiscRadialPoint hp (hf.add hg) hr)
    (hfi.add hgi) fun _ ↦ (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp.le hp1)

private lemma polydiscRadialMean_add_le_of_one_le {p : ℝ} (hp1 : 1 ≤ p) {d : ℕ}
    {f g : (Fin d → ℂ) → ℂ} (hf : ContinuousOn f (unitPolydisc d))
    (hg : ContinuousOn g (unitPolydisc d)) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p (fun z ↦ f z + g z) r ≤
      (2 : ℝ) ^ (p - 1) * (polydiscRadialMean p f r + polydiscRadialMean p g r) := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hfi := integrable_rpow_polydiscRadialPoint hp hf hr
  have hgi := integrable_rpow_polydiscRadialPoint hp hg hr
  simp_rw [polydiscRadialMean]
  rw [← MeasureTheory.integral_add hfi hgi, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono (integrable_rpow_polydiscRadialPoint hp (hf.add hg) hr)
    ((hfi.add hgi).const_mul _) fun _ ↦ (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _)
      hp.le).trans (real_rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hp1)

private lemma polydiscRadialMean_add_le {p : ℝ} (hp : 0 < p) {d : ℕ}
    {f g : (Fin d → ℂ) → ℂ} (hf : ContinuousOn f (unitPolydisc d))
    (hg : ContinuousOn g (unitPolydisc d)) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p (fun z ↦ f z + g z) r ≤
      max 1 ((2 : ℝ) ^ (p - 1)) * (polydiscRadialMean p f r + polydiscRadialMean p g r) := by
  have hsum := add_nonneg (polydiscRadialMean_nonneg p f r) (polydiscRadialMean_nonneg p g r)
  rcases le_total p 1 with hp1 | hp1
  · exact (polydiscRadialMean_add_le_of_le_one hp hp1 hf hg hr).trans <| by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 ((2 : ℝ) ^ (p - 1))) hsum
  · exact (polydiscRadialMean_add_le_of_one_le hp1 hf hg hr).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum)

/-- Uniform boundedness of the poly-radial $L^p$ means of `f : (Fin d → ℂ) → ℂ` over all
poly-radii `r ∈ [0, 1)^d`. -/
def SatisfiesPolydiscHardyBound (p : ℝ) (d : ℕ) (f : (Fin d → ℂ) → ℂ) : Prop :=
  ∃ M : ℝ, ∀ r : Fin d → ℝ, (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) → polydiscRadialMean p f r ≤ M

theorem satisfiesPolydiscHardyBound_iff (p : ℝ) (d : ℕ) (f : (Fin d → ℂ) → ℂ) :
    SatisfiesPolydiscHardyBound p d f ↔
      ∃ M : ℝ, ∀ r : Fin d → ℝ, (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) → polydiscRadialMean p f r ≤ M :=
  Iff.rfl

/-- Non-tautology witness: for every `0 < p` and every positive dimension `d + 1`, there exists
a function on `Fin (d + 1) → ℂ` failing `SatisfiesPolydiscHardyBound p (d + 1)`. -/
theorem exists_not_satisfiesPolydiscHardyBound {p : ℝ} (hp : 0 < p) (d : ℕ) :
    ∃ f : (Fin (d + 1) → ℂ) → ℂ, ¬ SatisfiesPolydiscHardyBound p (d + 1) f := by
  refine ⟨fun z ↦ (((1 - ‖z 0‖)⁻¹ ^ (1 / p) : ℝ) : ℂ), ?_⟩
  rintro ⟨M, hM⟩
  set K : ℝ := max M 0 + 2
  have hK1 : 1 < K := by linarith [le_max_right M 0]
  have hK0 : 0 < K := lt_trans zero_lt_one hK1
  set t : ℝ := 1 - K⁻¹
  have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hK1.le), by linarith [inv_pos.mpr hK0]⟩
  have hpt : ∀ θ : Fin (d + 1) → AddCircle (1 : ℝ),
      ‖((((1 - ‖polydiscRadialPoint (fun _ ↦ t) θ 0‖)⁻¹ ^ (1 / p) : ℝ) : ℂ))‖ ^ p = K := fun _ ↦ by
    have h1t : 1 - t = K⁻¹ := by dsimp [t]; ring
    rw [norm_polydiscRadialPoint_apply, abs_of_nonneg ht_mem.1, h1t, inv_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.rpow_mul hK0.le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hle := hM (fun _ ↦ t) (fun _ ↦ ht_mem)
  simp_rw [polydiscRadialMean, hpt] at hle
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hle
  linarith [le_max_left M 0]

/-! ### Bundled polydisc analytic Hardy space `PolydiscHardy p d` -/

/-- The polydisc analytic Hardy space $H_p(\mathbb{T}^d)$ consisting of holomorphic functions on
the open unit polydisc `unitPolydisc d` (normalized to `0` outside `unitPolydisc d`) whose
poly-radial $L^p$ means over the $d$-torus are uniformly bounded. -/
structure PolydiscHardy (p : ℝ) (d : ℕ) where
  /-- The underlying complex-valued function on `Fin d → ℂ`. -/
  toFun : (Fin d → ℂ) → ℂ
  /-- Holomorphicity on the open unit polydisc `unitPolydisc d`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (unitPolydisc d)
  /-- Uniform boundedness of the poly-radial $L^p$ means on `[0, 1)^d`. -/
  hardyBound' : SatisfiesPolydiscHardyBound p d toFun
  /-- Canonical normalization to `0` outside `unitPolydisc d`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ unitPolydisc d → toFun z = 0

namespace PolydiscHardy

section Basic

variable {p : ℝ} {d : ℕ}

/-- Function-like coercion for elements of `PolydiscHardy p d`. -/
instance instFunLike : FunLike (PolydiscHardy p d) (Fin d → ℂ) ℂ where
  coe := PolydiscHardy.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every element of `PolydiscHardy p d` vanishes outside `unitPolydisc d`. -/
theorem eq_zero_of_notMem (f : PolydiscHardy p d) {z : Fin d → ℂ} (hz : z ∉ unitPolydisc d) :
    f z = 0 := f.eq_zero_of_notMem' z hz

/-- Two elements of `PolydiscHardy p d` coincide if and only if they agree on `unitPolydisc d`. -/
@[ext]
theorem ext {f g : PolydiscHardy p d} (h : ∀ z ∈ unitPolydisc d, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ unitPolydisc d
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Every element of `PolydiscHardy p d` is holomorphic on `unitPolydisc d`. -/
theorem differentiableOn (f : PolydiscHardy p d) : DifferentiableOn ℂ f (unitPolydisc d) :=
  f.differentiableOn'

/-- Every element of `PolydiscHardy p d` is continuous on `unitPolydisc d`. -/
theorem continuousOn (f : PolydiscHardy p d) : ContinuousOn f (unitPolydisc d) :=
  f.differentiableOn'.continuousOn

/-- Every element of `PolydiscHardy p d` has uniformly bounded poly-radial $L^p$ means. -/
theorem hardyBound (f : PolydiscHardy p d) : SatisfiesPolydiscHardyBound p d f := f.hardyBound'

/-- Construct an element of `PolydiscHardy p d` from any holomorphic function on `unitPolydisc d`
satisfying `SatisfiesPolydiscHardyBound p d`, cutting it off to `0` outside `unitPolydisc d`. -/
noncomputable def mkOfDifferentiableOn (f : (Fin d → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc d))
    (hb : SatisfiesPolydiscHardyBound p d f) : PolydiscHardy p d where
  toFun := fun z ↦ by classical exact if z ∈ unitPolydisc d then f z else 0
  differentiableOn' := by classical exact hf.congr fun z hz ↦ by simp [hz]
  hardyBound' := by
    classical
    rcases hb with ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    have hcongr :
        polydiscRadialMean p (fun z ↦ if z ∈ unitPolydisc d then f z else 0) r =
          polydiscRadialMean p f r :=
      MeasureTheory.integral_congr_ae <| Eventually.of_forall fun θ ↦ by
        simp [polydiscRadialPoint_mem_unitPolydisc hr θ]
    rw [hcongr]; exact hM r hr
  eq_zero_of_notMem' z hz := by classical simp [hz]

@[simp]
theorem mkOfDifferentiableOn_apply_of_mem {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc d)) (hb : SatisfiesPolydiscHardyBound p d f)
    {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) : mkOfDifferentiableOn f hf hb z = f z := by
  classical
  change (if z ∈ unitPolydisc d then f z else 0) = f z; simp [hz]

@[simp]
theorem mkOfDifferentiableOn_apply_of_notMem {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc d)) (hb : SatisfiesPolydiscHardyBound p d f)
    {z : Fin d → ℂ} (hz : z ∉ unitPolydisc d) : mkOfDifferentiableOn f hf hb z = 0 := by
  classical
  change (if z ∈ unitPolydisc d then f z else 0) = 0; simp [hz]

/-- The canonical $H_p(\mathbb{T}^d)$ quasi-norm (norm for `1 ≤ p`) given by the `1 / p`-th power
of the supremum of poly-radial $L^p$ means over `[0, 1)^d`. -/
noncomputable instance instNorm : Norm (PolydiscHardy p d) where
  norm f :=
    (⨆ r : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1}, polydiscRadialMean p f r.val) ^ (1 / p)

theorem norm_def (f : PolydiscHardy p d) :
    ‖f‖ =
      (⨆ r : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
        polydiscRadialMean p f r.val) ^ (1 / p) := by rfl

private lemma nonempty_polydiscRadii (n : ℕ) :
    Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
  ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩

private lemma bddAbove_polydiscRadialMean (f : PolydiscHardy p d) :
    BddAbove (Set.range fun r : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} ↦
      polydiscRadialMean p f r.val) := by
  rcases f.hardyBound' with ⟨M, hM⟩
  exact ⟨M, by rintro _ ⟨r, rfl⟩; exact hM r.val r.property⟩

private lemma iSup_polydiscRadialMean_nonneg (f : PolydiscHardy p d) :
    0 ≤ ⨆ r : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1}, polydiscRadialMean p f r.val := by
  let r₀ : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} := ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩
  exact (polydiscRadialMean_nonneg p f r₀.val).trans (le_ciSup (bddAbove_polydiscRadialMean f) r₀)

/-- The `PolydiscHardy p d` quasi-norm is nonnegative. -/
theorem norm_nonneg (f : PolydiscHardy p d) : 0 ≤ ‖f‖ :=
  Real.rpow_nonneg (iSup_polydiscRadialMean_nonneg f) (1 / p)

/-- Pointwise negation on `PolydiscHardy p d`. -/
instance instNeg : Neg (PolydiscHardy p d) where
  neg f :=
    ⟨fun z ↦ -f z, f.differentiableOn'.neg,
      by rcases f.hardyBound' with ⟨M, hM⟩
         exact ⟨M, fun r hr ↦ by rw [polydiscRadialMean_neg]; exact hM r hr⟩,
      fun z hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

@[simp]
theorem neg_apply (f : PolydiscHardy p d) (z : Fin d → ℂ) : (-f) z = -f z := by rfl

/-- Complex scalar multiplication on `PolydiscHardy p d`. -/
instance instSMulComplex : SMul ℂ (PolydiscHardy p d) where
  smul c f :=
    ⟨fun z ↦ c * f z, (differentiableOn_const c).mul f.differentiableOn',
      by rcases f.hardyBound' with ⟨M, hM⟩
         refine ⟨‖c‖ ^ p * M, fun r hr ↦ ?_⟩
         rw [polydiscRadialMean_smul]
         exact mul_le_mul_of_nonneg_left (hM r hr) (Real.rpow_nonneg (_root_.norm_nonneg c) p),
      fun z hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

@[simp]
theorem smul_apply (c : ℂ) (f : PolydiscHardy p d) (z : Fin d → ℂ) : (c • f) z = c * f z := by rfl

end Basic

/-! ### Algebraic and quasi-normed structure -/

section AlgebraicAndNorm

variable {p : ℝ} {d : ℕ} [Fact (0 < p)]

/-- Zero element of `PolydiscHardy p d`. -/
instance instZero : Zero (PolydiscHardy p d) where
  zero :=
    ⟨0, differentiableOn_const 0,
      (satisfiesPolydiscHardyBound_iff p d 0).mpr
        ⟨0, fun r _ ↦ by rw [polydiscRadialMean_zero Fact.out r]⟩,
      fun _ _ ↦ rfl⟩

/-- Pointwise addition on `PolydiscHardy p d`. -/
instance instAdd : Add (PolydiscHardy p d) where
  add f g :=
    ⟨fun z ↦ f z + g z, f.differentiableOn'.add g.differentiableOn',
      by rcases f.hardyBound' with ⟨Mf, hMf⟩
         rcases g.hardyBound' with ⟨Mg, hMg⟩
         refine ⟨max 1 ((2 : ℝ) ^ (p - 1)) * (Mf + Mg), fun r hr ↦ ?_⟩
         exact (polydiscRadialMean_add_le Fact.out f.continuousOn g.continuousOn hr).trans
           (mul_le_mul_of_nonneg_left (add_le_add (hMf r hr) (hMg r hr))
             (le_trans zero_le_one (le_max_left _ _))),
      fun z hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

@[simp]
theorem zero_apply (z : Fin d → ℂ) : (0 : PolydiscHardy p d) z = 0 := by rfl

@[simp]
theorem add_apply (f g : PolydiscHardy p d) (z : Fin d → ℂ) : (f + g) z = f z + g z := by rfl

/-- Pointwise additive commutative group structure on `PolydiscHardy p d` for `0 < p`. -/
instance instAddCommGroup : AddCommGroup (PolydiscHardy p d) where
  add_assoc f g h := ext fun z _ ↦ add_assoc (f z) (g z) (h z)
  zero_add f := ext fun z _ ↦ zero_add (f z)
  add_zero f := ext fun z _ ↦ add_zero (f z)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := ext fun z _ ↦ neg_add_cancel (f z)
  add_comm f g := ext fun z _ ↦ add_comm (f z) (g z)

@[simp]
theorem sub_apply (f g : PolydiscHardy p d) (z : Fin d → ℂ) : (f - g) z = f z - g z := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

/-- Complex vector space structure on `PolydiscHardy p d`. -/
instance instModuleComplex : Module ℂ (PolydiscHardy p d) where
  one_smul f := ext fun z _ ↦ one_mul (f z)
  mul_smul c₁ c₂ f := ext fun z _ ↦ mul_assoc c₁ c₂ (f z)
  smul_zero c := ext fun _ _ ↦ mul_zero c
  smul_add c f g := ext fun z _ ↦ mul_add c (f z) (g z)
  add_smul c₁ c₂ f := ext fun z _ ↦ add_mul c₁ c₂ (f z)
  zero_smul f := ext fun z _ ↦ zero_mul (f z)

/-- Real vector space structure on `PolydiscHardy p d` obtained by restricting `Module ℂ`. -/
noncomputable instance instModuleReal : Module ℝ (PolydiscHardy p d) :=
  Module.compHom (PolydiscHardy p d) (algebraMap ℝ ℂ)

/-- Compatibility of the real and complex scalar actions on `PolydiscHardy p d`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (PolydiscHardy p d) where
  smul_assoc r c f := ext fun z _ ↦ by
    change ((r : ℂ) * c) * f z = (r : ℂ) * (c * f z); rw [mul_assoc]

@[simp]
theorem real_smul_apply (r : ℝ) (f : PolydiscHardy p d) (z : Fin d → ℂ) :
    (r • f) z = (r : ℂ) * f z := by rfl

/-- The $p$-th power of the `PolydiscHardy p d` quasi-norm equals the supremum of poly-radial
$L^p$ means over `[0, 1)^d`. -/
theorem norm_rpow_eq_iSup (f : PolydiscHardy p d) :
    ‖f‖ ^ p =
      ⨆ r : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1}, polydiscRadialMean p f r.val := by
  rw [norm_def, ← Real.rpow_mul (iSup_polydiscRadialMean_nonneg f),
    one_div_mul_cancel (Fact.out : 0 < p).ne', Real.rpow_one]

private lemma norm_rpow_inv_rpow (f : PolydiscHardy p d) : (‖f‖ ^ p) ^ (1 / p) = ‖f‖ := by
  rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel (Fact.out : 0 < p).ne', Real.rpow_one]

/-- Every poly-radial $L^p$ mean on `[0, 1)^d` is bounded above by `‖f‖ ^ p`. -/
theorem polydiscRadialMean_le_norm_rpow (f : PolydiscHardy p d) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p f r ≤ ‖f‖ ^ p := by
  rw [norm_rpow_eq_iSup]
  exact le_ciSup (bddAbove_polydiscRadialMean f) ⟨r, hr⟩

/-- The `PolydiscHardy p d` quasi-norm of `0` is `0`. -/
@[simp]
theorem norm_zero : ‖(0 : PolydiscHardy p d)‖ = 0 := by
  have hp : 0 < p := Fact.out
  have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} := nonempty_polydiscRadii d
  rw [norm_def]
  have hfun : ∀ r : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
      polydiscRadialMean p (0 : PolydiscHardy p d) r.val = 0 :=
        fun r ↦ polydiscRadialMean_zero hp r.val
  simp_rw [hfun, ciSup_const, Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- Definiteness of the `PolydiscHardy p d` quasi-norm: `‖f‖ = 0` if and only if `f = 0`. -/
@[simp]
theorem norm_eq_zero {f : PolydiscHardy p d} : ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hp : 0 < p := Fact.out
    have hpow : ‖f‖ ^ p = 0 := by rw [hf, Real.zero_rpow hp.ne']
    ext z hz
    rcases exists_polydiscRadialPoint_eq hz with ⟨r, hr, θ, hθ⟩
    have hmean : polydiscRadialMean p f r = 0 :=
      le_antisymm ((polydiscRadialMean_le_norm_rpow f hr).trans_eq hpow)
        (polydiscRadialMean_nonneg p f r)
    have hae : (fun φ : Fin d → AddCircle (1 : ℝ) ↦ ‖f (polydiscRadialPoint r φ)‖ ^ p) =ᵐ[
        polydiscTorusMeasure d] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg
        (fun φ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
        (integrable_rpow_polydiscRadialPoint hp f.continuousOn hr)).mp hmean
    have hall : (fun φ : Fin d → AddCircle (1 : ℝ) ↦ ‖f (polydiscRadialPoint r φ)‖ ^ p) = 0 :=
      ((continuous_rpow_polydiscRadialPoint hp f.continuousOn hr).ae_eq_iff_eq
        (μ := polydiscTorusMeasure d) continuous_const).mp hae
    have hθ0 : ‖f (polydiscRadialPoint r θ)‖ ^ p = 0 := congrFun hall θ
    rw [hθ] at hθ0
    rw [zero_apply]
    exact _root_.norm_eq_zero.mp ((Real.rpow_eq_zero (_root_.norm_nonneg _) hp.ne').mp hθ0)
  · rintro rfl; exact norm_zero

/-- Absolute homogeneity of `PolydiscHardy p d` under complex scalar multiplication. -/
@[simp]
theorem norm_smul (c : ℂ) (f : PolydiscHardy p d) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hpt : ∀ r : {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
      polydiscRadialMean p (c • f) r.val = ‖c‖ ^ p * polydiscRadialMean p f r.val :=
    fun r ↦ polydiscRadialMean_smul p c f r.val
  rw [norm_def]
  simp_rw [hpt, ← Real.mul_iSup_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg c) p)]
  rw [Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg c) p) (iSup_polydiscRadialMean_nonneg f),
    ← Real.rpow_mul (_root_.norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, ← norm_def]

/-- Absolute homogeneity of `PolydiscHardy p d` under real scalar multiplication. -/
@[simp]
theorem norm_real_smul (r : ℝ) (f : PolydiscHardy p d) : ‖r • f‖ = ‖r‖ * ‖f‖ := by
  change ‖(r : ℂ) • f‖ = ‖r‖ * ‖f‖; rw [norm_smul, Complex.norm_real]

/-- Absolute homogeneity of `PolydiscHardy p d` under any scalar field `𝕜` (`ℝ` or `ℂ`) acting
compatibly through `algebraMap 𝕜 ℂ`. -/
theorem norm_algebraMap_smul {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (c : 𝕜) (f : PolydiscHardy p d) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hsmul : c • f = (algebraMap 𝕜 ℂ c) • f := by
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  rw [hsmul, norm_smul, norm_algebraMap' ℂ c]

/-- Negation invariance of the `PolydiscHardy p d` quasi-norm. -/
@[simp]
theorem norm_neg (f : PolydiscHardy p d) : ‖-f‖ = ‖f‖ := by
  have hneg : -f = (-1 : ℂ) • f := ext fun z _ ↦ by simp
  rw [hneg, norm_smul, _root_.norm_neg, norm_one, one_mul]

/-- Symmetry of the quasi-norm difference `‖f - g‖ = ‖g - f‖`. -/
theorem norm_sub_rev (f g : PolydiscHardy p d) : ‖f - g‖ = ‖g - f‖ := by
  rw [← norm_neg (f - g), neg_sub]

/-- Sharp $p$-subadditivity of the `PolydiscHardy p d` quasi-norm for `0 < p ≤ 1`. -/
theorem norm_add_rpow_le (hp1 : p ≤ 1) (f g : PolydiscHardy p d) :
    ‖f + g‖ ^ p ≤ ‖f‖ ^ p + ‖g‖ ^ p := by
  have hp : 0 < p := Fact.out
  have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} := nonempty_polydiscRadii d
  rw [norm_rpow_eq_iSup]
  refine ciSup_le fun r ↦ (polydiscRadialMean_add_le_of_le_one hp hp1
    f.continuousOn g.continuousOn r.property).trans ?_
  exact add_le_add (polydiscRadialMean_le_norm_rpow f r.property)
    (polydiscRadialMean_le_norm_rpow g r.property)

/-- Sharp quasi-triangle inequality `‖f + g‖ ≤ 2 ^ (1 / p - 1) * (‖f‖ + ‖g‖)` for `0 < p ≤ 1`. -/
theorem norm_add_le (hp1 : p ≤ 1) (f g : PolydiscHardy p d) :
    ‖f + g‖ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖f‖ + ‖g‖) := by
  have hp : 0 < p := Fact.out
  calc
    ‖f + g‖ = (‖f + g‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow _).symm
    _ ≤ (‖f‖ ^ p + ‖g‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (norm_add_rpow_le hp1 f g)
        (by positivity)
    _ ≤ (2 : ℝ) ^ (1 / p - 1) * ((‖f‖ ^ p) ^ (1 / p) + (‖g‖ ^ p) ^ (1 / p)) :=
      real_rpow_add_le_mul_rpow_add_rpow (Real.rpow_nonneg (norm_nonneg f) p)
        (Real.rpow_nonneg (norm_nonneg g) p) ((one_le_div hp).mpr hp1)
    _ = (2 : ℝ) ^ (1 / p - 1) * (‖f‖ + ‖g‖) := by rw [norm_rpow_inv_rpow, norm_rpow_inv_rpow]

/-- General quasi-triangle inequality valid for all `0 < p < ∞`. -/
theorem norm_add_le_general (f g : PolydiscHardy p d) :
    ‖f + g‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f‖ + ‖g‖) := by
  have hp : 0 < p := Fact.out
  have hsum : 0 ≤ ‖f‖ + ‖g‖ := add_nonneg (norm_nonneg f) (norm_nonneg g)
  rcases le_total p 1 with hp1 | hp1
  · exact (norm_add_le hp1 f g).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum)
  · have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} := nonempty_polydiscRadii d
    have hrpow : ‖f + g‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖f‖ + ‖g‖) ^ p := by
      rw [norm_rpow_eq_iSup]
      refine ciSup_le fun r ↦
        (polydiscRadialMean_add_le_of_one_le hp1 f.continuousOn g.continuousOn r.property).trans <|
          mul_le_mul_of_nonneg_left
            ((add_le_add (polydiscRadialMean_le_norm_rpow f r.property)
              (polydiscRadialMean_le_norm_rpow g r.property)).trans
              (Real.add_rpow_le_rpow_add (norm_nonneg f) (norm_nonneg g) hp1))
            (Real.rpow_nonneg zero_le_two _)
    have hbound : ‖f + g‖ ≤ (2 : ℝ) ^ ((p - 1) * (1 / p)) * (‖f‖ + ‖g‖) := by
      calc
        ‖f + g‖ = (‖f + g‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow _).symm
        _ ≤ ((2 : ℝ) ^ (p - 1) * (‖f‖ + ‖g‖) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
        _ = (2 : ℝ) ^ ((p - 1) * (1 / p)) * (‖f‖ + ‖g‖) := by
          rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hsum p),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hsum,
            mul_one_div_cancel hp.ne', Real.rpow_one]
    have h2le : (2 : ℝ) ^ ((p - 1) * (1 / p)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by rw [mul_one_div, div_le_one hp]; linarith)).trans_eq (Real.rpow_one 2)
    exact hbound.trans (mul_le_mul_of_nonneg_right (h2le.trans (le_max_left _ _)) hsum)

/-- Three-point quasi-triangle inequality for `PolydiscHardy p d`. -/
theorem norm_sub_le_general (f g h : PolydiscHardy p d) :
    ‖f - h‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f - g‖ + ‖g - h‖) := by
  have hEq : f - h = (f - g) + (g - h) := by abel
  rw [hEq]; exact norm_add_le_general (f - g) (g - h)

/-! ### Uniform, topological, and bornological structure -/

private lemma quasiConst_pos (q : ℝ) : 0 < max 2 ((2 : ℝ) ^ (1 / q - 1)) :=
  lt_of_lt_of_le zero_lt_two (le_max_left _ _)

private lemma norm_add_lt_of_lt_half {a : ℝ} {f g : PolydiscHardy p d}
    (hf : ‖f‖ < a / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1))))
    (hg : ‖g‖ < a / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))) :
    ‖f + g‖ < a := by
  set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hK : 0 < K := quasiConst_pos p
  calc
    ‖f + g‖ ≤ K * (‖f‖ + ‖g‖) := norm_add_le_general f g
    _ < K * (a / (2 * K) + a / (2 * K)) := mul_lt_mul_of_pos_left (add_lt_add hf hg) hK
    _ = a := by field_simp [hK.ne']; ring

private lemma uniformityFilter_hasBasis :
    (⨅ ε ∈ Set.Ioi (0 : ℝ),
        Filter.principal {x : PolydiscHardy p d × PolydiscHardy p d | ‖x.1 - x.2‖ < ε}).HasBasis
      (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {x : PolydiscHardy p d × PolydiscHardy p d | ‖x.1 - x.2‖ < ε}) := by
  have h :
      (⨅ ε ∈ Set.Ioi (0 : ℝ),
          Filter.principal {x : PolydiscHardy p d × PolydiscHardy p d | ‖x.1 - x.2‖ < ε}).HasBasis
        (fun ε : ℝ ↦ ε ∈ Set.Ioi (0 : ℝ))
        (fun ε ↦ {x : PolydiscHardy p d × PolydiscHardy p d | ‖x.1 - x.2‖ < ε}) :=
    Filter.hasBasis_biInf_principal
      (fun ε₁ hε₁ ε₂ hε₂ ↦ ⟨min ε₁ ε₂, Set.mem_Ioi.mpr (lt_min hε₁ hε₂),
        fun _ hx ↦ lt_of_lt_of_le (show ‖_ - _‖ < min ε₁ ε₂ from hx) (min_le_left _ _),
        fun _ hx ↦ lt_of_lt_of_le (show ‖_ - _‖ < min ε₁ ε₂ from hx) (min_le_right _ _)⟩)
      ⟨(1 : ℝ), Set.mem_Ioi.mpr zero_lt_one⟩
  simpa only [Set.mem_Ioi] using h

/-- The canonical quasi-norm uniformity on `PolydiscHardy p d`, generated by the entourages
`{(f, g) | ‖f - g‖ < ε}` (`ε > 0`). -/
noncomputable instance instUniformSpace : UniformSpace (PolydiscHardy p d) :=
  UniformSpace.ofCore <| UniformSpace.Core.mk'
    (⨅ ε ∈ Set.Ioi (0 : ℝ),
      Filter.principal {x : PolydiscHardy p d × PolydiscHardy p d | ‖x.1 - x.2‖ < ε})
    (fun s hs f ↦ by
      rcases (uniformityFilter_hasBasis (p := p) (d := d)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      exact hsub (by simpa [sub_self] using hε))
    (fun s hs ↦ by
      rcases (uniformityFilter_hasBasis (p := p) (d := d)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      refine (uniformityFilter_hasBasis (p := p) (d := d)).mem_iff.mpr ⟨ε, hε, fun x hx ↦ hsub ?_⟩
      change ‖x.2 - x.1‖ < ε
      rwa [norm_sub_rev])
    (fun s hs ↦ by
      rcases (uniformityFilter_hasBasis (p := p) (d := d)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      set δ : ℝ := ε / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))
      refine ⟨{x | ‖x.1 - x.2‖ < δ},
        (uniformityFilter_hasBasis (p := p) (d := d)).mem_iff.mpr
          ⟨δ, div_pos hε (mul_pos zero_lt_two (quasiConst_pos p)), subset_rfl⟩, ?_⟩
      rintro ⟨f, h⟩ ⟨g, hfg, hgh⟩
      refine hsub ?_
      change ‖f - h‖ < ε
      have hEq : f - h = (f - g) + (g - h) := by abel
      rw [hEq]
      exact norm_add_lt_of_lt_half hfg hgh)

/-- The uniformity of `PolydiscHardy p d` has the quasi-norm ball entourages
`{(f, g) | ‖f - g‖ < ε}` (`ε > 0`) as a filter basis. -/
theorem uniformity_hasBasis :
    (𝓤 (PolydiscHardy p d)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {x : PolydiscHardy p d × PolydiscHardy p d | ‖x.1 - x.2‖ < ε}) :=
  uniformityFilter_hasBasis

/-- The neighborhood filter at `f : PolydiscHardy p d` has the open quasi-norm balls
`{g | ‖f - g‖ < ε}` (`ε > 0`) as a filter basis. -/
theorem nhds_hasBasis (f : PolydiscHardy p d) :
    (𝓝 f).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {g : PolydiscHardy p d | ‖f - g‖ < ε}) := by
  rw [nhds_eq_comap_uniformity]
  exact uniformity_hasBasis.comap (Prod.mk f)

/-- `PolydiscHardy p d` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (PolydiscHardy p d) where
  uniformContinuous_sub := by
    rw [UniformContinuous, uniformity_prod_eq_prod, Filter.tendsto_map'_iff,
      Filter.HasBasis.tendsto_iff (uniformity_hasBasis.prod_self) uniformity_hasBasis]
    intro ε hε
    refine ⟨ε / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1))),
      div_pos hε (mul_pos zero_lt_two (quasiConst_pos p)), ?_⟩
    rintro ⟨⟨f₁, f₂⟩, ⟨g₁, g₂⟩⟩ ⟨hf, hg⟩
    change ‖(f₁ - g₁) - (f₂ - g₂)‖ < ε
    have hEq : (f₁ - g₁) - (f₂ - g₂) = (f₁ - f₂) + -(g₁ - g₂) := by abel
    rw [hEq]
    exact norm_add_lt_of_lt_half hf (by rw [norm_neg]; exact hg)

/-- Addition on `PolydiscHardy p d` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (PolydiscHardy p d) :=
  ⟨uniformContinuous_add.continuous⟩

/-- Complex scalar multiplication on `PolydiscHardy p d` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (PolydiscHardy p d) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨c₀, f₀⟩
    rw [ContinuousAt, nhds_prod_eq, Filter.HasBasis.tendsto_iff
      (Metric.nhds_basis_ball.prod (nhds_hasBasis f₀)) (nhds_hasBasis (c₀ • f₀))]
    intro ε hε
    set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
    have hK : 0 < K := quasiConst_pos p
    have hf0 : 0 < ‖f₀‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg f₀) zero_lt_one
    have hc0 : 0 < 1 + ‖c₀‖ := add_pos_of_pos_of_nonneg zero_lt_one (_root_.norm_nonneg c₀)
    set δ₁ : ℝ := min 1 (ε / (2 * K * (‖f₀‖ + 1)))
    set δ₂ : ℝ := ε / (2 * K * (1 + ‖c₀‖))
    refine ⟨(δ₁, δ₂), ⟨lt_min zero_lt_one (div_pos hε (mul_pos (mul_pos zero_lt_two hK) hf0)),
      div_pos hε (mul_pos (mul_pos zero_lt_two hK) hc0)⟩, ?_⟩
    rintro ⟨c, f⟩ ⟨hc, hf⟩
    have hc_dist : ‖c - c₀‖ < δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hc
    have hc_bound : ‖c‖ < 1 + ‖c₀‖ := by
      have htri : ‖c‖ ≤ ‖c - c₀‖ + ‖c₀‖ := by
        simpa [sub_add_cancel] using _root_.norm_add_le (c - c₀) c₀
      linarith [lt_of_lt_of_le hc_dist (min_le_left _ _)]
    have h1 : ‖(c₀ - c) • f₀‖ < ε / (2 * K) := by
      rw [norm_smul, _root_.norm_sub_rev c₀ c]
      calc
        ‖c - c₀‖ * ‖f₀‖ ≤ ‖c - c₀‖ * (‖f₀‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (_root_.norm_nonneg _)
        _ < (ε / (2 * K * (‖f₀‖ + 1))) * (‖f₀‖ + 1) :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hc_dist (min_le_right _ _)) hf0
        _ = ε / (2 * K) := by field_simp [hK.ne', hf0.ne']
    have h2 : ‖c • (f₀ - f)‖ < ε / (2 * K) := by
      rw [norm_smul]
      calc
        ‖c‖ * ‖f₀ - f‖ ≤ (1 + ‖c₀‖) * ‖f₀ - f‖ :=
          mul_le_mul_of_nonneg_right hc_bound.le (norm_nonneg _)
        _ < (1 + ‖c₀‖) * δ₂ := mul_lt_mul_of_pos_left hf hc0
        _ = ε / (2 * K) := by dsimp [δ₂]; field_simp [hK.ne', hc0.ne']
    change ‖c₀ • f₀ - c • f‖ < ε
    have hsplit : c₀ • f₀ - c • f = (c₀ - c) • f₀ + c • (f₀ - f) :=
      ext fun z _ ↦ by simp only [sub_apply, add_apply, smul_apply]; ring
    rw [hsplit]
    exact norm_add_lt_of_lt_half h1 h2

/-- Real scalar multiplication on `PolydiscHardy p d` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (PolydiscHardy p d) where
  continuous_smul := by
    have hcomp :
        (fun x : ℝ × PolydiscHardy p d ↦ x.1 • x.2) =
          (fun y : ℂ × PolydiscHardy p d ↦ y.1 • y.2) ∘
            (fun x : ℝ × PolydiscHardy p d ↦ ((x.1 : ℂ), x.2)) := by
      ext ⟨r, f⟩ z; rfl
    rw [hcomp]
    exact continuous_smul.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      continuous_snd)

/-- `PolydiscHardy p d` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (PolydiscHardy p d) := by
  rw [t2Space_iff_disjoint_nhds]
  intro f g hfg
  have hpos : 0 < ‖f - g‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt norm_eq_zero.mp (sub_ne_zero.mpr hfg)))
  set δ : ℝ := ‖f - g‖ / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))
  have hδ : 0 < δ := div_pos hpos (mul_pos zero_lt_two (quasiConst_pos p))
  refine Filter.disjoint_iff.mpr ⟨{h | ‖f - h‖ < δ}, (nhds_hasBasis f).mem_of_mem hδ,
    {h | ‖g - h‖ < δ}, (nhds_hasBasis g).mem_of_mem hδ, Set.disjoint_left.mpr fun h hfh hgh ↦ ?_⟩
  have hEq : f - g = (f - h) + (h - g) := by abel
  have hlt : ‖(f - h) + (h - g)‖ < ‖f - g‖ :=
    norm_add_lt_of_lt_half hfh (by rw [norm_sub_rev]; exact hgh)
  rw [← hEq] at hlt
  exact lt_irrefl _ hlt

private lemma norm_sub_le_of_chain {C₁ C₂ : ℝ} {f f₁ f₂ g : PolydiscHardy p d}
    (h1 : ‖f - f₁‖ ≤ C₁) (h2 : ‖f₂ - g‖ ≤ C₂) :
    ‖f - g‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) *
      (C₁ + max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f₁ - f₂‖ + C₂)) := by
  set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hK : 0 ≤ K := (quasiConst_pos p).le
  calc
    ‖f - g‖ ≤ K * (‖f - f₁‖ + ‖f₁ - g‖) := norm_sub_le_general f f₁ g
    _ ≤ K * (C₁ + K * (‖f₁ - f₂‖ + ‖f₂ - g‖)) := by gcongr; exact norm_sub_le_general f₁ f₂ g
    _ ≤ K * (C₁ + K * (‖f₁ - f₂‖ + C₂)) := by gcongr

/-- The canonical quasi-norm bornology on `PolydiscHardy p d`, declaring a set `s` bounded when
the quasi-norm differences `‖f - g‖` are uniformly bounded for `f, g ∈ s`. -/
noncomputable instance instBornology : Bornology (PolydiscHardy p d) :=
  Bornology.ofBounded
    {s : Set (PolydiscHardy p d) | ∃ C : ℝ, ∀ f ∈ s, ∀ g ∈ s, ‖f - g‖ ≤ C}
    ⟨0, by simp⟩
    (fun _ ⟨C, hC⟩ _ hsub ↦ ⟨C, fun f hf g hg ↦ hC f (hsub hf) g (hsub hg)⟩)
    (fun s₁ ⟨C₁, hC₁⟩ s₂ ⟨C₂, hC₂⟩ ↦ by
      rcases s₁.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
      · exact ⟨C₂, by simpa using hC₂⟩
      rcases s₂.eq_empty_or_nonempty with rfl | ⟨f₂, hf₂⟩
      · exact ⟨C₁, by simpa using hC₁⟩
      set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
      refine ⟨max (max C₁ C₂) (K * (C₁ + K * (‖f₁ - f₂‖ + C₂))), fun f hf g hg ↦ ?_⟩
      rcases hf with hf | hf <;> rcases hg with hg | hg
      · exact (hC₁ f hf g hg).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (norm_sub_le_of_chain (hC₁ f hf f₁ hf₁) (hC₂ f₂ hf₂ g hg)).trans (le_max_right _ _)
      · rw [norm_sub_rev]
        exact (norm_sub_le_of_chain (hC₁ g hg f₁ hf₁) (hC₂ f₂ hf₂ f hf)).trans (le_max_right _ _)
      · exact (hC₂ f hf g hg).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun f ↦ ⟨0, fun g hg h hh ↦ by
      rw [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hh, sub_self, norm_zero]⟩)

/-- Characterization of bornologically bounded subsets of `PolydiscHardy p d`. -/
theorem isBounded_iff {s : Set (PolydiscHardy p d)} :
    Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ f ∈ s, ∀ g ∈ s, ‖f - g‖ ≤ C := by
  simp [Bornology.isBounded_def]

end AlgebraicAndNorm

/-! ### Analytic monomials and zero-dimensional identification -/

section MonomialsAndZeroDim

private lemma differentiable_apply_pow {d : ℕ} (i : Fin d) (n : ℕ) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ z i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simp_rw [pow_succ]; exact ih.mul (differentiable_apply i)

private lemma differentiable_finset_prod_pow {d : ℕ} (α : Fin d → ℕ) (s : Finset (Fin d)) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i ∈ s, z i ^ α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]; exact (differentiable_apply_pow i (α i)).mul ih

private lemma polydiscRadialMean_monomial_fun (p : ℝ) {d : ℕ} (α : Fin d → ℕ) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p (fun z : Fin d → ℂ ↦ ∏ i : Fin d, z i ^ α i) r =
      (∏ i : Fin d, r i ^ α i) ^ p := by
  have hpt : ∀ θ : Fin d → AddCircle (1 : ℝ),
      ‖∏ i : Fin d, polydiscRadialPoint r θ i ^ α i‖ ^ p = (∏ i : Fin d, r i ^ α i) ^ p := by
    intro θ
    congr 1; rw [norm_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [norm_pow, norm_polydiscRadialPoint_apply, abs_of_nonneg (hr i).1]
  simp_rw [polydiscRadialMean, hpt]
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

private lemma prod_rpow_le_one {p : ℝ} (hp : 0 < p) {d : ℕ} (α : Fin d → ℕ) {r : Fin d → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    (∏ i : Fin d, r i ^ α i) ^ p ≤ 1 :=
  (Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i).1 _)
    (Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hr i).1 _)
      (fun i _ ↦ pow_le_one₀ (hr i).1 (hr i).2.le)) hp.le).trans_eq (Real.one_rpow p)

/-- The analytic monomial $z \mapsto \prod_{i=1}^d z_i^{\alpha_i}$ in `PolydiscHardy p d` for a
multi-index `α : Fin d → ℕ`. -/
noncomputable def monomial (p : ℝ) (d : ℕ) [Fact (0 < p)] (α : Fin d → ℕ) : PolydiscHardy p d :=
  mkOfDifferentiableOn (fun z : Fin d → ℂ ↦ ∏ i : Fin d, z i ^ α i)
    (differentiable_finset_prod_pow α Finset.univ).differentiableOn
    ((satisfiesPolydiscHardyBound_iff p d _).mpr ⟨1, fun r hr ↦ by
      rw [polydiscRadialMean_monomial_fun p α hr]; exact prod_rpow_le_one Fact.out α hr⟩)

@[simp]
theorem monomial_apply_of_mem {p : ℝ} {d : ℕ} [Fact (0 < p)] (α : Fin d → ℕ)
    {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) : monomial p d α z = ∏ i : Fin d, z i ^ α i :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem monomial_apply_of_notMem {p : ℝ} {d : ℕ} [Fact (0 < p)] (α : Fin d → ℕ)
    {z : Fin d → ℂ} (hz : z ∉ unitPolydisc d) : monomial p d α z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Every analytic monomial `monomial p d α` has unit quasi-norm in `PolydiscHardy p d`. -/
@[simp]
theorem norm_monomial (p : ℝ) (d : ℕ) [Fact (0 < p)] (α : Fin d → ℕ) : ‖monomial p d α‖ = 1 := by
  have hp : 0 < p := Fact.out
  have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} := nonempty_polydiscRadii d
  have hmean : ∀ r : Fin d → ℝ, (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) →
      polydiscRadialMean p (monomial p d α) r = (∏ i : Fin d, r i ^ α i) ^ p := fun r hr ↦ by
    have hcongr : polydiscRadialMean p (monomial p d α) r =
        polydiscRadialMean p (fun z : Fin d → ℂ ↦ ∏ i : Fin d, z i ^ α i) r :=
      MeasureTheory.integral_congr_ae <| Eventually.of_forall fun θ ↦ by
        dsimp only; rw [monomial_apply_of_mem α (polydiscRadialPoint_mem_unitPolydisc hr θ)]
    rw [hcongr, polydiscRadialMean_monomial_fun p α hr]
  have hrpow_le : ‖monomial p d α‖ ^ p ≤ 1 := by
    rw [norm_rpow_eq_iSup]
    exact ciSup_le fun r ↦ by rw [hmean r.val r.property]; exact prod_rpow_le_one hp α r.property
  have hle_rpow : 1 ≤ ‖monomial p d α‖ ^ p := by
    have htend :
        Filter.Tendsto (fun t : ℝ ↦ (t ^ ∑ i : Fin d, α i) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hcont : Continuous fun t : ℝ ↦ (t ^ ∑ i : Fin d, α i) ^ p :=
        (continuous_pow _).rpow_const fun _ ↦ Or.inr hp.le
      simpa [Real.one_rpow] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hr : ∀ _ : Fin d, t ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ ⟨ht.1.le, ht.2⟩
    calc
      (t ^ ∑ i : Fin d, α i) ^ p = (∏ i : Fin d, t ^ α i) ^ p := by rw [Finset.prod_pow_eq_pow_sum]
      _ = polydiscRadialMean p (monomial p d α) (fun _ ↦ t) := (hmean (fun _ ↦ t) hr).symm
      _ ≤ ‖monomial p d α‖ ^ p := polydiscRadialMean_le_norm_rpow (monomial p d α) hr
  rw [← norm_rpow_inv_rpow (monomial p d α), le_antisymm hrpow_le hle_rpow, Real.one_rpow]

/-- `PolydiscHardy p d` is nontrivial for every `0 < p` and `d : ℕ`, witnessed by
`monomial p d 0`. -/
instance nontrivial (p : ℝ) (d : ℕ) [Fact (0 < p)] : Nontrivial (PolydiscHardy p d) :=
  ⟨⟨monomial p d 0, 0, fun h ↦ one_ne_zero <| by
    have hnorm := congrArg norm h
    simpa only [norm_monomial, norm_zero] using hnorm⟩⟩

/-- In dimension `d = 0`, `PolydiscHardy p 0` is canonically complex-linearly isomorphic to `ℂ`
via evaluation at the unique point `0 : Fin 0 → ℂ`. -/
noncomputable def zeroDimLinearEquivComplex (p : ℝ) [Fact (0 < p)] :
    PolydiscHardy p 0 ≃ₗ[ℂ] ℂ where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • monomial p 0 0
  left_inv f := ext fun z _ ↦ by have hz0 : z = 0 := Subsingleton.elim z 0; subst hz0; simp
  right_inv c := by simp

@[simp]
theorem zeroDimLinearEquivComplex_apply (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 0) :
    zeroDimLinearEquivComplex p f = f 0 := by dsimp [zeroDimLinearEquivComplex]

@[simp]
theorem zeroDimLinearEquivComplex_symm_apply (p : ℝ) [Fact (0 < p)] (c : ℂ) :
    (zeroDimLinearEquivComplex p).symm c = c • monomial p 0 0 := by
  dsimp [zeroDimLinearEquivComplex]

/-- `PolydiscHardy p 0` is finite-dimensional over `ℂ`. -/
instance instModuleFiniteComplexZero (p : ℝ) [Fact (0 < p)] :
    Module.Finite ℂ (PolydiscHardy p 0) :=
  Module.Finite.equiv (zeroDimLinearEquivComplex p).symm

/-- `PolydiscHardy p 0` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteRealZero (p : ℝ) [Fact (0 < p)] :
    Module.Finite ℝ (PolydiscHardy p 0) :=
  Module.Finite.equiv ((zeroDimLinearEquivComplex p).restrictScalars ℝ).symm

end MonomialsAndZeroDim

end PolydiscHardy
