module

public import PaperLib.NumberTheory.ModularForms.PoincareSeries.Basic
public import PaperLib.NumberTheory.ModularForms.PoincareSeries.BaselineZeros
public import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# Unit-Arc Cosine Decomposition for Level-One Poincaré Series

Along the upper unit-circle arc $\theta \in (0, \pi)$, parameterized in $\mathbb{H}$ by
$z(\theta) = e^{i\theta}$ (`PaperLib.ModularForm.unitCircleUHP`), the level-one Poincaré series
$G_k(z(\theta), m)$ (`PaperLib.ModularForm.poincareSeries`) of even weight $k \ge 3$ and integer
index $m \in \mathbb{Z}$ admits a real-valued rescaling
$$
H_{k,m}(\theta) = e^{2\pi m \sin\theta} e^{ik\theta/2} G_k(e^{i\theta}, m)
$$
(`PaperLib.ModularForm.poincareArcH`). Pairing each coprime bottom row $(c, d)$ with its transposed
partner $(d, c)$ shows that both $H_{k,m}(\theta)$ and the higher-norm tail $R_{k,m}(\theta)$
(`PaperLib.ModularForm.poincareArcR`, summed over $c^2 + d^2 \ge 5$) are real-valued on $(0, \pi)$,
while explicitly evaluating the eight coprime pairs with $c^2 + d^2 < 5$ yields the exact cosine
decomposition
$$
H_{k,m}(\theta) = 2 \cos b_{k,m}(\theta) + T_{k,m}(\theta)
$$
connecting `PaperLib.ModularForm.poincarePhase`, `PaperLib.ModularForm.poincareArcP`, and
`PaperLib.ModularForm.poincareArcQ`.

## Main declarations

* `PaperLib.ModularForm.unitCircleUHP`: total parameterization
  $\theta \mapsto e^{i\theta} \in \mathbb{H}$ on $(0, \pi)$ (defaulting to $i$ outside $(0, \pi)$),
  with coordinate, norm, injectivity, endpoint ($i$ at $\pi/2$, $\rho$ at $2\pi/3$), and
  `ModularGroup.fd` membership lemmas.
* `PaperLib.ModularForm.poincareArcHComplex`, `PaperLib.ModularForm.poincareArcRComplex`,
  `PaperLib.ModularForm.poincareArcR`, `PaperLib.ModularForm.poincareArcT`,
  `PaperLib.ModularForm.poincareArcH`: complex and real unit-arc auxiliary functions,
  real-valuedness, zero-locus equivalence, and continuity.
* `PaperLib.ModularForm.five_le_sq_add_sq_iff_two_le_max_natAbs`,
  `PaperLib.ModularForm.poincareArcH_eq_two_mul_cos_add_poincareArcT`: low-norm coprime
  classification and exact cosine decomposition
  $H_{k,m}(\theta) = 2\cos b_{k,m}(\theta) + T_{k,m}(\theta)$.

## References

* Divyanshu Kala, *On the monomials of Poincaré Series of negative index*, arXiv:2609.28350
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Function Set
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups Modular ModularForm Real Topology

namespace PaperLib.ModularForm

/-! ### 1. Unit-Circle Parameterization in the Upper Half-Plane -/

/-- Parameterizes the upper unit-circle arc `θ ↦ exp(θ * I) ∈ ℍ` for `θ ∈ (0, π)`, taking the
value `UpperHalfPlane.I` outside `(0, π)`. -/
noncomputable def unitCircleUHP (θ : ℝ) : ℍ :=
  if hθ : θ ∈ Set.Ioo 0 Real.pi then
    ⟨Complex.exp ((θ : ℂ) * Complex.I), by
      rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_mem_Ioo hθ⟩
  else UpperHalfPlane.I

theorem unitCircleUHP_def (θ : ℝ) :
    unitCircleUHP θ = if hθ : θ ∈ Set.Ioo 0 Real.pi then
      ⟨Complex.exp ((θ : ℂ) * Complex.I), by
        rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_mem_Ioo hθ⟩
    else UpperHalfPlane.I := by rfl

@[simp, grind =]
theorem coe_unitCircleUHP {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (unitCircleUHP θ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [unitCircleUHP_def, hθ]

@[simp]
theorem im_unitCircleUHP {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (unitCircleUHP θ).im = Real.sin θ := by
  change (unitCircleUHP θ : ℂ).im = Real.sin θ
  rw [coe_unitCircleUHP hθ, Complex.exp_ofReal_mul_I_im]

@[simp]
theorem re_unitCircleUHP {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (unitCircleUHP θ).re = Real.cos θ := by
  change (unitCircleUHP θ : ℂ).re = Real.cos θ
  rw [coe_unitCircleUHP hθ, Complex.exp_ofReal_mul_I_re]

theorem norm_coe_unitCircleUHP {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ‖(unitCircleUHP θ : ℂ)‖ = 1 := by
  rw [coe_unitCircleUHP hθ, Complex.norm_exp_ofReal_mul_I]

private lemma mem_Ioo_zero_pi_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) : θ ∈ Set.Ioo 0 Real.pi :=
  ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_bounds_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    -(1 / 2 : ℝ) ≤ Real.cos θ ∧ Real.cos θ ≤ 0 := by
  have hIoo := mem_Ioo_zero_pi_of_mem_Icc hθ
  refine ⟨?_, ?_⟩
  · rw [← cos_two_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn (Set.Ioo_subset_Icc_self hIoo)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
  · rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (Set.Ioo_subset_Icc_self hIoo) hθ.1

/-- `unitCircleUHP` is injective on the open arc `(0, π)`. -/
theorem unitCircleUHP_injOn : Set.InjOn unitCircleUHP (Set.Ioo 0 Real.pi) := fun _ h₁ _ h₂ h ↦
  Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self h₁) (Set.Ioo_subset_Icc_self h₂)
    (by rw [← re_unitCircleUHP h₁, ← re_unitCircleUHP h₂, h])

/-- `unitCircleUHP` is injective on the closed fundamental-domain arc `[π/2, 2π/3]`. -/
theorem unitCircleUHP_injOn_Icc :
    Set.InjOn unitCircleUHP (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :=
  unitCircleUHP_injOn.mono fun _ hθ ↦ mem_Ioo_zero_pi_of_mem_Icc hθ

/-- At `θ = π / 2`, `unitCircleUHP (π / 2)` equals the elliptic point `UpperHalfPlane.I`. -/
@[simp]
theorem unitCircleUHP_pi_div_two : unitCircleUHP (Real.pi / 2) = UpperHalfPlane.I := by
  have hθ : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine UpperHalfPlane.eq_I_of_re_eq_zero (norm_coe_unitCircleUHP hθ) ?_
  change (unitCircleUHP (Real.pi / 2)).re = 0; rw [re_unitCircleUHP hθ, Real.cos_pi_div_two]

/-- At `θ = 2π / 3`, `unitCircleUHP (2π / 3)` equals the elliptic point `UpperHalfPlane.ρ`. -/
@[simp]
theorem unitCircleUHP_two_pi_div_three : unitCircleUHP (2 * Real.pi / 3) = UpperHalfPlane.ρ := by
  have hθ : 2 * Real.pi / 3 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine UpperHalfPlane.eq_ρ_of_re_eq_neg_half (norm_coe_unitCircleUHP hθ) ?_
  change (unitCircleUHP (2 * Real.pi / 3)).re = -(1 / 2)
  rw [re_unitCircleUHP hθ, cos_two_pi_div_three]

/-- Every point `unitCircleUHP θ` for `θ ∈ [π/2, 2π/3]` belongs to the standard closed fundamental
domain `ModularGroup.fd` (`𝒟`) of `SL(2, ℤ)`. -/
theorem unitCircleUHP_mem_fd {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    unitCircleUHP θ ∈ ModularGroup.fd := by
  have hIoo := mem_Ioo_zero_pi_of_mem_Icc hθ
  have ⟨hge, hle⟩ := cos_bounds_of_mem_Icc hθ
  exact ⟨by rw [Complex.normSq_eq_norm_sq, norm_coe_unitCircleUHP hIoo, one_pow],
    by rw [re_unitCircleUHP hIoo, abs_le]; exact ⟨hge, by linarith⟩⟩

/-- `unitCircleUHP` is continuous on the open arc `(0, π)`. -/
theorem continuousOn_unitCircleUHP : ContinuousOn unitCircleUHP (Set.Ioo 0 Real.pi) := by
  rw [Topology.IsInducing.continuousOn_iff UpperHalfPlane.isOpenEmbedding_coe.isInducing]
  have hcont : Continuous (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
  exact hcont.continuousOn.congr fun θ hθ ↦ coe_unitCircleUHP hθ

/-! ### 2. Complex and Real Unit-Arc Functions and Real-Valuedness -/

/-- Complex unit-arc rescaled Poincaré series
`exp(2 * π * m * sin θ) * exp(I * k * θ / 2) * poincareSeries k m (unitCircleUHP θ)`. -/
noncomputable def poincareArcHComplex (k m : ℤ) (θ : ℝ) : ℂ :=
  Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
    Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) * poincareSeries k m (unitCircleUHP θ)

theorem poincareArcHComplex_def (k m : ℤ) (θ : ℝ) :
    poincareArcHComplex k m θ = Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) * poincareSeries k m (unitCircleUHP θ) := by
  rfl

/-- Complex higher-norm tail `R_{k,m}(θ)` summed over coprime pairs `v` with
`5 ≤ v.1 0 ^ 2 + v.1 1 ^ 2`. -/
noncomputable def poincareArcRComplex (k m : ℤ) (θ : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0,
    if 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 then
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
          ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ)) /
        ((v.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
          (v.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)) ^ k
    else 0

theorem poincareArcRComplex_def (k m : ℤ) (θ : ℝ) :
    poincareArcRComplex k m θ =
      (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0,
        if 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 then
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
              ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ)) /
            ((v.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
              (v.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)) ^ k
        else 0 := by rfl

/-- Real higher-norm tail `R_{k,m}(θ) = Re(poincareArcRComplex k m θ)`. -/
noncomputable def poincareArcR (k m : ℤ) (θ : ℝ) : ℝ := (poincareArcRComplex k m θ).re

theorem poincareArcR_def (k m : ℤ) (θ : ℝ) :
    poincareArcR k m θ = (poincareArcRComplex k m θ).re := by rfl

/-- Total unit-arc perturbation term
`T_{k,m}(θ) = (-1)^m P_{k,m}(θ) + (-1)^m Q_{k,m}(θ) + exp(2π m sin θ) R_{k,m}(θ)`. -/
noncomputable def poincareArcT (k m : ℤ) (θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * poincareArcP k m θ + (-1 : ℝ) ^ m * poincareArcQ k m θ +
    Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR k m θ

theorem poincareArcT_def (k m : ℤ) (θ : ℝ) :
    poincareArcT k m θ = (-1 : ℝ) ^ m * poincareArcP k m θ + (-1 : ℝ) ^ m * poincareArcQ k m θ +
      Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR k m θ := by rfl

/-- Real rescaled unit-arc Poincaré series `H_{k,m}(θ) = Re(poincareArcHComplex k m θ)`. -/
noncomputable def poincareArcH (k m : ℤ) (θ : ℝ) : ℝ := (poincareArcHComplex k m θ).re

theorem poincareArcH_def (k m : ℤ) (θ : ℝ) :
    poincareArcH k m θ = (poincareArcHComplex k m θ).re := by rfl

private def swapGammaSetOne :
    EisensteinSeries.gammaSet 1 1 0 ≃ EisensteinSeries.gammaSet 1 1 0 where
  toFun v := ⟨![v.val 1, v.val 0], by
    rw [EisensteinSeries.mem_gammaSet_one]
    simpa using ((EisensteinSeries.mem_gammaSet_one v.val).mp v.property).symm⟩
  invFun v := ⟨![v.val 1, v.val 0], by
    rw [EisensteinSeries.mem_gammaSet_one]
    simpa using ((EisensteinSeries.mem_gammaSet_one v.val).mp v.property).symm⟩
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private def swapSL (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨Matrix.of ![![-(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, -(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0],
      ![(γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0]], by
    have hd := γ.prop; rw [Matrix.det_fin_two] at hd ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith⟩

private lemma coe_swapSL_smul_unitCircleUHP (γ : SL(2, ℤ)) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ((swapSL γ • unitCircleUHP θ : ℍ) : ℂ) =
      -starRingEnd ℂ ((γ • unitCircleUHP θ : ℍ) : ℂ) := by
  have hz_ne : (unitCircleUHP θ : ℂ) ≠ 0 := by
    rw [coe_unitCircleUHP hθ]; exact Complex.exp_ne_zero _
  have hstar : starRingEnd ℂ (unitCircleUHP θ : ℂ) = (unitCircleUHP θ : ℂ)⁻¹ := by
    rw [coe_unitCircleUHP hθ, ← Complex.exp_conj]; simp [← Complex.exp_neg]
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [swapSL, eq_intCast, Complex.ofReal_neg, Complex.ofReal_intCast, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_div₀, map_add,
    map_mul, map_intCast, Int.cast_neg, hstar]
  set z : ℂ := (unitCircleUHP θ : ℂ)
  let a : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ)
  let b : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)
  let c : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)
  let d : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)
  have hden1 : d * z + c ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (swapSL γ) (unitCircleUHP θ)
    rw [ModularGroup.denom_apply] at h; simpa [swapSL, c, d, z] using h
  have hden2 : c * z⁻¹ + d ≠ 0 := fun h0 ↦ hden1 <| by
    calc d * z + c = (c * z⁻¹ + d) * z := by
          rw [add_mul, mul_assoc, inv_mul_cancel₀ hz_ne, mul_one, add_comm]
      _ = 0 := by rw [h0, zero_mul]
  change (-b * z + -a) / (d * z + c) = -((a * z⁻¹ + b) / (c * z⁻¹ + d))
  rw [← neg_div, div_eq_div_iff hden1 hden2]
  calc (-b * z + -a) * (c * z⁻¹ + d)
      = -b * (c * (z * z⁻¹)) - b * d * z - a * c * z⁻¹ - a * d := by ring
    _ = -a * (d * (z⁻¹ * z)) - a * c * z⁻¹ - b * d * z - b * c := by
        rw [mul_inv_cancel₀ hz_ne, inv_mul_cancel₀ hz_ne]; ring
    _ = -(a * z⁻¹ + b) * (d * z + c) := by ring

private lemma exp_two_pi_I_mul_swap_eq_conj (m : ℤ) (v : EisensteinSeries.gammaSet 1 1 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((liftBottomRowSL (swapGammaSetOne v) • unitCircleUHP θ : ℍ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ))) := by
  have hrow : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((liftBottomRowSL (swapGammaSetOne v) • unitCircleUHP θ : ℍ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((swapSL (liftBottomRowSL v) • unitCircleUHP θ : ℍ) : ℂ)) :=
    exp_two_pi_I_int_mul_smul_eq_of_bottom_row
      (by simp [swapGammaSetOne, swapSL]) (by simp [swapGammaSetOne, swapSL]) m (unitCircleUHP θ)
  rw [hrow, coe_swapSL_smul_unitCircleUHP _ hθ, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]; ring

private noncomputable def arcWeightedSummand (k m : ℤ)
    (v : EisensteinSeries.gammaSet 1 1 0) (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
      ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ)) /
    ((v.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
      (v.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)) ^ k

private lemma half_angle_denom_eq (c d : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (c : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (d : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2) =
      Complex.exp (-Complex.I * (θ : ℂ) / 2) * ((c : ℂ) * (unitCircleUHP θ : ℂ) + (d : ℂ)) := by
  rw [coe_unitCircleUHP hθ, mul_add, ← mul_assoc, mul_comm (Complex.exp _) (c : ℂ), mul_assoc,
    ← Complex.exp_add, show -Complex.I * (θ : ℂ) / 2 + (θ : ℂ) * Complex.I =
      Complex.I * (θ : ℂ) / 2 by ring, mul_comm (Complex.exp _) (d : ℂ)]

private lemma arcWeightedSummand_eq_exp_mul_poincareSummand {k : ℤ} (heven : Even k) (m : ℤ)
    (v : EisensteinSeries.gammaSet 1 1 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    arcWeightedSummand k m v θ =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) *
        poincareSummand k m v (unitCircleUHP θ) := by
  dsimp only [arcWeightedSummand]
  rw [poincareSummand_def, EisensteinSeries.eisSummand, half_angle_denom_eq _ _ hθ, mul_zpow]
  obtain ⟨r, rfl⟩ := heven
  have hexp_pow : (Complex.exp (-Complex.I * (θ : ℂ) / 2)) ^ (r + r) =
      Complex.exp (-Complex.I * ((r + r : ℤ) : ℂ) * (θ : ℂ) / 2) := by
    rw [← exp_intCast_mul]; congr 1; push_cast; ring
  have hexp_inv : (Complex.exp (-Complex.I * ((r + r : ℤ) : ℂ) * (θ : ℂ) / 2))⁻¹ =
      Complex.exp (Complex.I * ((r + r : ℤ) : ℂ) * (θ : ℂ) / 2) := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hexp_pow, div_eq_mul_inv, mul_inv, hexp_inv, zpow_neg]; ring

private lemma summable_arcWeightedSummand {k : ℤ} (hk : 3 ≤ k) (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ arcWeightedSummand k m v θ :=
  ((summable_poincareSummand hk m (unitCircleUHP θ)).mul_left
    (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2))).congr fun v ↦
    (arcWeightedSummand_eq_exp_mul_poincareSummand heven m v hθ).symm

private lemma summable_norm_arcWeightedSummand {k : ℤ} (hk : 3 ≤ k) (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ ‖arcWeightedSummand k m v θ‖ :=
  (summable_arcWeightedSummand hk heven m hθ).norm

private lemma arcWeightedSummand_swap_eq_conj (k m : ℤ) (v : EisensteinSeries.gammaSet 1 1 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    arcWeightedSummand k m (swapGammaSetOne v) θ =
      starRingEnd ℂ (arcWeightedSummand k m v θ) := by
  dsimp only [arcWeightedSummand]
  have hv0 : (swapGammaSetOne v).val 0 = v.val 1 := rfl
  have hv1 : (swapGammaSetOne v).val 1 = v.val 0 := rfl
  rw [exp_two_pi_I_mul_swap_eq_conj m v hθ, hv0, hv1, map_div₀, map_zpow₀]
  congr 2
  simp only [map_add, map_mul, map_intCast, ← Complex.exp_conj, map_div₀, map_neg,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_neg]
  ring

/-- On `(0, π)`, `poincareArcRComplex k m θ` has vanishing imaginary part for all `k, m ∈ ℤ`. -/
theorem im_poincareArcRComplex (k m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (poincareArcRComplex k m θ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [poincareArcRComplex_def]
  change starRingEnd ℂ ((2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0,
      if 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 then arcWeightedSummand k m v θ else 0) = _
  rw [map_mul, map_inv₀, map_ofNat, Complex.conj_tsum]
  congr 1; rw [← swapGammaSetOne.tsum_eq]; refine tsum_congr fun v ↦ ?_
  rw [show (swapGammaSetOne v).val 0 ^ 2 + (swapGammaSetOne v).val 1 ^ 2 =
    v.val 0 ^ 2 + v.val 1 ^ 2 by change v.val 1 ^ 2 + v.val 0 ^ 2 = _; ring]
  split_ifs
  · rw [arcWeightedSummand_swap_eq_conj k m v hθ, Complex.conj_conj]; rfl
  · exact map_zero _

/-- On `(0, π)`, `poincareArcR k m θ` coincides in `ℂ` with `poincareArcRComplex k m θ` for all
`k, m ∈ ℤ`. -/
theorem ofReal_poincareArcR (k m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (poincareArcR k m θ : ℂ) = poincareArcRComplex k m θ := by
  rw [poincareArcR_def]; exact Complex.ext rfl (im_poincareArcRComplex k m hθ).symm

private lemma exp_half_mul_poincareSeries_eq {k : ℤ} (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) * poincareSeries k m (unitCircleUHP θ) =
      (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, arcWeightedSummand k m v θ := by
  rw [poincareSeries_def, ← mul_assoc, mul_comm (Complex.exp _) (2 : ℂ)⁻¹, mul_assoc,
    ← tsum_mul_left]
  exact congrArg _ (tsum_congr fun v ↦
    (arcWeightedSummand_eq_exp_mul_poincareSummand heven m v hθ).symm)

/-- On `(0, π)`, `poincareArcHComplex k m θ` has vanishing imaginary part for even weight `k`. -/
theorem im_poincareArcHComplex {k : ℤ} (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (poincareArcHComplex k m θ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [poincareArcHComplex_def, mul_assoc, exp_half_mul_poincareSeries_eq heven m hθ,
    map_mul, Complex.conj_ofReal]
  congr 1; rw [map_mul, map_inv₀, map_ofNat, Complex.conj_tsum]
  congr 1; rw [← swapGammaSetOne.tsum_eq]
  exact tsum_congr fun v ↦ by rw [arcWeightedSummand_swap_eq_conj k m v hθ, Complex.conj_conj]

/-- On `(0, π)`, `poincareArcH k m θ` equals the full complex rescaled Poincaré series in `ℂ` for
even weight `k`. -/
theorem ofReal_poincareArcH {k : ℤ} (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (poincareArcH k m θ : ℂ) =
      Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) *
        poincareSeries k m (unitCircleUHP θ) := by
  rw [← poincareArcHComplex_def, poincareArcH_def]
  exact Complex.ext rfl (im_poincareArcHComplex heven m hθ).symm

/-- Zero-locus equivalence on `(0, π)`: for even weight `k`, `poincareArcH k m θ = 0` if and
only if `poincareSeries k m (unitCircleUHP θ) = 0`. -/
theorem poincareArcH_eq_zero_iff {k : ℤ} (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    poincareArcH k m θ = 0 ↔ poincareSeries k m (unitCircleUHP θ) = 0 := by
  rw [← Complex.ofReal_eq_zero, ofReal_poincareArcH heven m hθ]
  exact mul_eq_zero_iff_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    (Complex.exp_ne_zero _))

/-- `poincareArcH k m` is continuous on `(0, π)` for every weight `3 ≤ k` and index `m ∈ ℤ`. -/
theorem continuousOn_poincareArcH {k : ℤ} (hk : 3 ≤ k) (m : ℤ) :
    ContinuousOn (poincareArcH k m) (Set.Ioo 0 Real.pi) := by
  have hf1 : Continuous (fun θ : ℝ ↦ (Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2)) := by fun_prop
  have hf2 : ContinuousOn (fun θ : ℝ ↦ poincareSeries k m (unitCircleUHP θ)) (Set.Ioo 0 Real.pi) :=
    (poincareSeries_mdifferentiable hk m).continuous.comp_continuousOn continuousOn_unitCircleUHP
  exact Complex.continuous_re.comp_continuousOn (hf1.continuousOn.mul hf2)

/-- `poincareArcH k m` is continuous on the fundamental-domain arc `[π/2, 2π/3]` for `3 ≤ k`. -/
theorem continuousOn_poincareArcH_Icc {k : ℤ} (hk : 3 ≤ k) (m : ℤ) :
    ContinuousOn (poincareArcH k m) (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :=
  (continuousOn_poincareArcH hk m).mono fun _ hθ ↦ mem_Ioo_zero_pi_of_mem_Icc hθ

/-! ### 3. Low-Norm Coprime Classification and Exact Cosine Decomposition -/

/-- For coprime integers `c` and `d`, `5 ≤ c ^ 2 + d ^ 2` holds if and only if the Chebyshev norm
`max (Int.natAbs c) (Int.natAbs d)` is at least `2`. -/
theorem five_le_sq_add_sq_iff_two_le_max_natAbs {c d : ℤ} (hcop : IsCoprime c d) :
    5 ≤ c ^ 2 + d ^ 2 ↔ 2 ≤ max c.natAbs d.natAbs := by
  have hsq : c ^ 2 + d ^ 2 = ((c.natAbs ^ 2 + d.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
  rw [hsq]
  have aux : ∀ {x y : ℤ}, IsCoprime x y → 2 ≤ x.natAbs → 5 ≤ x.natAbs ^ 2 + y.natAbs ^ 2 := by
    intro x y hxy hx2
    by_cases hy0 : y = 0
    · subst hy0
      have hx1 : x.natAbs = 1 := by
        rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hxy) with rfl | rfl <;> rfl
      omega
    · have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy0; nlinarith
  refine ⟨fun h5 ↦ by
    by_contra hlt; push Not at hlt
    have hc1 : c.natAbs ^ 2 ≤ 1 :=
      Nat.pow_le_pow_left ((le_max_left _ _).trans (Nat.lt_succ_iff.mp hlt)) 2
    have hd1 : d.natAbs ^ 2 ≤ 1 :=
      Nat.pow_le_pow_left ((le_max_right _ _).trans (Nat.lt_succ_iff.mp hlt)) 2
    have : 5 ≤ c.natAbs ^ 2 + d.natAbs ^ 2 := by exact_mod_cast h5
    omega, fun h2 ↦ by
    rcases le_max_iff.mp h2 with hc2 | hd2
    · exact_mod_cast aux hcop hc2
    · rw [add_comm]; exact_mod_cast aux hcop.symm hd2⟩

private def mkGammaSetPair (c d : ℤ) (h : IsCoprime c d) : EisensteinSeries.gammaSet 1 1 0 :=
  ⟨![c, d], (EisensteinSeries.mem_gammaSet_one _).mpr h⟩

private lemma mkGammaSetPair_ext {v : EisensteinSeries.gammaSet 1 1 0} {c d : ℤ}
    {h : IsCoprime c d} (hc : v.val 0 = c) (hd : v.val 1 = d) : v = mkGammaSetPair c d h := by
  ext i; fin_cases i <;> simp [mkGammaSetPair, hc, hd]

private def v01 := mkGammaSetPair 0 1 (isCoprime_zero_left.mpr isUnit_one)

private def v0m1 := mkGammaSetPair 0 (-1) (isCoprime_zero_left.mpr isUnit_one.neg)

private def v10 := mkGammaSetPair 1 0 (isCoprime_zero_right.mpr isUnit_one)

private def vm10 := mkGammaSetPair (-1) 0 (isCoprime_zero_right.mpr isUnit_one.neg)

private def v11 := mkGammaSetPair 1 1 isCoprime_one_left

private def vm1m1 := mkGammaSetPair (-1) (-1) isCoprime_one_left.neg_left.neg_right

private def v1m1 := mkGammaSetPair 1 (-1) isCoprime_one_left.neg_right

private def vm11 := mkGammaSetPair (-1) 1 isCoprime_one_left.neg_left

private def lowNormFinset : Finset (EisensteinSeries.gammaSet 1 1 0) :=
  {v01, v0m1, v10, vm10, v11, vm1m1, v1m1, vm11}

private lemma mem_lowNormFinset_iff (v : EisensteinSeries.gammaSet 1 1 0) :
    v ∈ lowNormFinset ↔ v.val 0 ^ 2 + v.val 1 ^ 2 < 5 := by
  constructor
  · intro hv
    simp only [lowNormFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [v01, v0m1, v10, vm10, v11, vm1m1, v1m1, vm11, mkGammaSetPair]
  · intro hlt
    have hcop := (EisensteinSeries.mem_gammaSet_one v.val).mp v.property
    have hmax1 : max (v.val 0).natAbs (v.val 1).natAbs ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h5 := (five_le_sq_add_sq_iff_two_le_max_natAbs hcop).mpr hgt; omega
    have hc_le : (v.val 0).natAbs ≤ 1 := (le_max_left _ _).trans hmax1
    have hd_le : (v.val 1).natAbs ≤ 1 := (le_max_right _ _).trans hmax1
    have hnot00 : ¬ (v.val 0 = 0 ∧ v.val 1 = 0) := by
      rintro ⟨hc0, hd0⟩; rw [hc0, hd0, isCoprime_zero_left] at hcop; exact not_isUnit_zero hcop
    have hcases : (v.val 0 = 0 ∧ v.val 1 = 1) ∨ (v.val 0 = 0 ∧ v.val 1 = -1) ∨
        (v.val 0 = 1 ∧ v.val 1 = 0) ∨ (v.val 0 = -1 ∧ v.val 1 = 0) ∨
        (v.val 0 = 1 ∧ v.val 1 = 1) ∨ (v.val 0 = -1 ∧ v.val 1 = -1) ∨
        (v.val 0 = 1 ∧ v.val 1 = -1) ∨ (v.val 0 = -1 ∧ v.val 1 = 1) := by omega
    rcases hcases with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ |
        ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      simp [lowNormFinset, v01, v0m1, v10, vm10, v11, vm1m1, v1m1, vm11, mkGammaSetPair,
        Subtype.ext_iff, funext_iff, Fin.forall_fin_two, hc, hd]

private lemma sum_lowNormFinset_eq {f : EisensteinSeries.gammaSet 1 1 0 → ℂ} :
    ∑ v ∈ lowNormFinset, f v =
      f v01 + f v0m1 + f v10 + f vm10 + f v11 + f vm1m1 + f v1m1 + f vm11 := by
  have hnodup : ([v01, v0m1, v10, vm10, v11, vm1m1, v1m1, vm11] : List _).Nodup :=
    List.Nodup.of_map (fun v : EisensteinSeries.gammaSet 1 1 0 ↦ (v.val 0, v.val 1)) (by
      change [(0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (-1, -1), (1, -1), (-1, 1)].Nodup
      decide)
  rw [show lowNormFinset = ([v01, v0m1, v10, vm10, v11, vm1m1, v1m1, vm11] : List _).toFinset
      from rfl, List.sum_toFinset _ hnodup]
  change f v01 + (f v0m1 + (f v10 + (f vm10 + (f v11 + (f vm1m1 + (f v1m1 + (f vm11 + 0))))))) = _
  ring

private lemma arcWeightedSummand_neg {k : ℤ} (heven : Even k) (m : ℤ)
    (v : EisensteinSeries.gammaSet 1 1 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    arcWeightedSummand k m ⟨-v.val, neg_mem_gammaSet_one v.property⟩ θ =
        arcWeightedSummand k m v θ := by
  rw [arcWeightedSummand_eq_exp_mul_poincareSummand heven m _ hθ,
    arcWeightedSummand_eq_exp_mul_poincareSummand heven m v hθ,
    poincareSummand_neg heven m v (unitCircleUHP θ)]

private lemma eval_lowNorm_01_10 {k : ℤ} (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
        ((2 : ℂ)⁻¹ * (arcWeightedSummand k m v01 θ + arcWeightedSummand k m v0m1 θ +
          arcWeightedSummand k m v10 θ + arcWeightedSummand k m vm10 θ)) =
      (2 * Real.cos (poincarePhase k m θ) : ℂ) := by
  have hv0m1 : v0m1 = ⟨-v01.val, neg_mem_gammaSet_one v01.property⟩ := by
    ext i; fin_cases i <;> simp [v01, v0m1, mkGammaSetPair]
  have hvm10 : vm10 = ⟨-v10.val, neg_mem_gammaSet_one v10.property⟩ := by
    ext i; fin_cases i <;> simp [v10, vm10, mkGammaSetPair]
  have hv10_swap : v10 = swapGammaSetOne v01 := by ext i; fin_cases i <;> rfl
  rw [hv0m1, arcWeightedSummand_neg heven m v01 hθ, hvm10, arcWeightedSummand_neg heven m v10 hθ]
  have hhalf : (2 : ℂ)⁻¹ * (arcWeightedSummand k m v01 θ + arcWeightedSummand k m v01 θ +
        arcWeightedSummand k m v10 θ + arcWeightedSummand k m v10 θ) =
      arcWeightedSummand k m v01 θ + arcWeightedSummand k m v10 θ := by ring
  rw [hhalf, hv10_swap, arcWeightedSummand_swap_eq_conj k m v01 hθ]
  have hv01_val : Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * arcWeightedSummand k m v01 θ =
      Complex.exp (((poincarePhase k m θ : ℝ) : ℂ) * Complex.I) := by
    rw [arcWeightedSummand_eq_exp_mul_poincareSummand heven m v01 hθ,
      poincareSummand_eq_of_bottom_row (γ := 1)
        (by simp [v01, mkGammaSetPair]) (by simp [v01, mkGammaSetPair]) (unitCircleUHP θ),
      show EisensteinSeries.eisSummand k v01.val (unitCircleUHP θ) = 1 by
        simp [EisensteinSeries.eisSummand, v01, mkGammaSetPair],
      one_mul, one_smul, coe_unitCircleUHP hθ, Complex.exp_mul_I, Complex.ofReal_exp,
      ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [poincarePhase_def]; push_cast
    linear_combination (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.sin (θ : ℂ)) * Complex.I_sq
  have hconj_add : (Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) : ℂ) *
        (arcWeightedSummand k m v01 θ + starRingEnd ℂ (arcWeightedSummand k m v01 θ)) =
      Complex.exp (((poincarePhase k m θ : ℝ) : ℂ) * Complex.I) +
        starRingEnd ℂ (Complex.exp (((poincarePhase k m θ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_add, hv01_val, ← Complex.conj_ofReal (Real.exp _), ← map_mul, hv01_val]
  rw [hconj_add, ← Complex.exp_conj, Complex.ofReal_cos, Complex.cos]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul]; ring

private def mat11 : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; decide⟩

private def mat1m1 : SL(2, ℤ) :=
  ⟨Matrix.of ![![0, -1], ![1, -1]], by rw [Matrix.det_fin_two]; decide⟩

private lemma exp_half_eq_cos_add_I_sin (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ) / 2) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [show Complex.I * (θ : ℂ) / 2 = (((θ / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma exp_neg_half_eq_cos_sub_I_sin (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ) / 2) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) / 2 = (((-(θ / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring

private lemma exp_half_add_exp_neg_half (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ) / 2) + Complex.exp (-Complex.I * (θ : ℂ) / 2) =
      2 * (Real.cos (θ / 2) : ℂ) := by
  rw [exp_half_eq_cos_add_I_sin, exp_neg_half_eq_cos_sub_I_sin]; ring

private lemma exp_half_sub_exp_neg_half (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ) / 2) - Complex.exp (-Complex.I * (θ : ℂ) / 2) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [exp_half_eq_cos_add_I_sin, exp_neg_half_eq_cos_sub_I_sin]; ring

private lemma exp_half_mul_exp_neg_half (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ) / 2) * Complex.exp (-Complex.I * (θ : ℂ) / 2) = 1 := by
  rw [← Complex.exp_add, show Complex.I * (θ : ℂ) / 2 + -Complex.I * (θ : ℂ) / 2 = 0 by ring,
    Complex.exp_zero]

private lemma coe_unitCircleUHP_eq_sq_exp_half {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (unitCircleUHP θ : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ) / 2) * Complex.exp (Complex.I * (θ : ℂ) / 2) := by
  rw [coe_unitCircleUHP hθ, ← Complex.exp_add]; congr 1; ring

private lemma coe_mat11_smul_unitCircleUHP {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ((mat11 • unitCircleUHP θ : ℍ) : ℂ) =
      (1 : ℂ) / 2 + (Complex.I / 2) * (Real.tan (θ / 2) : ℂ) := by
  have hcos_ne : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
  set epos : ℂ := Complex.exp (Complex.I * (θ : ℂ) / 2)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [mat11, eq_intCast, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero]
  rw [coe_unitCircleUHP_eq_sq_exp_half hθ, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  change (1 * (epos * epos) + 0) / (1 * (epos * epos) + 1) =
    1 / 2 + Complex.I / 2 * ((Real.sin (θ / 2) : ℂ) / (Real.cos (θ / 2) : ℂ))
  have hden : 1 * (epos * epos) + 1 = epos * (2 * (Real.cos (θ / 2) : ℂ)) := by
    rw [← exp_half_add_exp_neg_half θ]; linear_combination -exp_half_mul_exp_neg_half θ
  rw [show 1 * (epos * epos) + 0 = epos * epos by ring, hden,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  dsimp only [epos]; rw [exp_half_eq_cos_add_I_sin]; field_simp [hcos_ne]

private lemma coe_mat1m1_smul_unitCircleUHP {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ((mat1m1 • unitCircleUHP θ : ℍ) : ℂ) =
      (1 : ℂ) / 2 + (Complex.I / 2) * ((Real.tan (θ / 2))⁻¹ : ℂ) := by
  have hsin_ne : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩).ne'
  set epos : ℂ := Complex.exp (Complex.I * (θ : ℂ) / 2)
  set eneg : ℂ := Complex.exp (-Complex.I * (θ : ℂ) / 2)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [mat1m1, eq_intCast, Complex.ofReal_neg, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, Int.cast_neg]
  rw [coe_unitCircleUHP_eq_sq_exp_half hθ, ← Complex.ofReal_inv, Real.tan_eq_sin_div_cos,
    inv_div, Complex.ofReal_div]
  change (0 * (epos * epos) + -1) / (1 * (epos * epos) + -1) =
    1 / 2 + Complex.I / 2 * ((Real.cos (θ / 2) : ℂ) / (Real.sin (θ / 2) : ℂ))
  have hnum : 0 * (epos * epos) + (-1 : ℂ) = epos * (-eneg) := by
    linear_combination exp_half_mul_exp_neg_half θ
  have hden : 1 * (epos * epos) + -1 = epos * (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    rw [← exp_half_sub_exp_neg_half θ]; linear_combination exp_half_mul_exp_neg_half θ
  rw [hnum, hden, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  dsimp only [eneg]; rw [exp_neg_half_eq_cos_sub_I_sin]; field_simp [hsin_ne, Complex.I_ne_zero]
  linear_combination -(Real.cos (θ / 2) : ℂ) * Complex.I_sq

private lemma exp_two_pi_I_half_add_I_half (m : ℤ) (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℂ) / 2 + Complex.I / 2 * (x : ℂ))) =
      (-1 : ℂ) ^ m * (Real.exp (-(m : ℝ) * Real.pi * x) : ℂ) := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 : ℂ) / 2 + Complex.I / 2 * (x : ℂ)) =
      (m : ℂ) * ((Real.pi : ℂ) * Complex.I) + ((-(m : ℝ) * Real.pi * x : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast]
    linear_combination ((m : ℂ) * Real.pi * (x : ℂ)) * Complex.I_sq
  rw [harg, Complex.exp_add, exp_intCast_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]

private lemma eval_lowNorm_11 {k : ℤ} (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
        ((2 : ℂ)⁻¹ * (arcWeightedSummand k m v11 θ + arcWeightedSummand k m vm1m1 θ)) =
      ((-1 : ℝ) ^ m * poincareArcP k m θ : ℝ) := by
  have hvm1m1 : vm1m1 = ⟨-v11.val, neg_mem_gammaSet_one v11.property⟩ := by
    ext i; fin_cases i <;> simp [v11, vm1m1, mkGammaSetPair]
  rw [hvm1m1, arcWeightedSummand_neg heven m v11 hθ,
    show (2 : ℂ)⁻¹ * (arcWeightedSummand k m v11 θ + arcWeightedSummand k m v11 θ) =
      arcWeightedSummand k m v11 θ by ring]
  dsimp only [arcWeightedSummand]
  rw [exp_two_pi_I_int_mul_smul_eq_of_bottom_row (γ₂ := mat11)
      (by simp [v11, mkGammaSetPair, mat11]) (by simp [v11, mkGammaSetPair, mat11]),
    coe_mat11_smul_unitCircleUHP hθ, exp_two_pi_I_half_add_I_half]
  have hden : (v11.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (v11.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2) =
      ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
    rw [show v11.val 0 = 1 from rfl, show v11.val 1 = 1 from rfl, Int.cast_one, one_mul, one_mul,
      exp_half_add_exp_neg_half]; push_cast; rfl
  rw [hden, poincareArcP_def]
  have hexp : Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - Real.tan (θ / 2))) =
      Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
        Real.exp (-(m : ℝ) * Real.pi * Real.tan (θ / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; push_cast; ring

private lemma eval_lowNorm_1m1 {k : ℤ} (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
        ((2 : ℂ)⁻¹ * (arcWeightedSummand k m v1m1 θ + arcWeightedSummand k m vm11 θ)) =
      ((-1 : ℝ) ^ m * poincareArcQ k m θ : ℝ) := by
  have hvm11 : vm11 = ⟨-v1m1.val, neg_mem_gammaSet_one v1m1.property⟩ := by
    ext i; fin_cases i <;> simp [v1m1, vm11, mkGammaSetPair]
  rw [hvm11, arcWeightedSummand_neg heven m v1m1 hθ,
    show (2 : ℂ)⁻¹ * (arcWeightedSummand k m v1m1 θ + arcWeightedSummand k m v1m1 θ) =
      arcWeightedSummand k m v1m1 θ by ring]
  dsimp only [arcWeightedSummand]
  rw [exp_two_pi_I_int_mul_smul_eq_of_bottom_row (γ₂ := mat1m1)
      (by simp [v1m1, mkGammaSetPair, mat1m1]) (by simp [v1m1, mkGammaSetPair, mat1m1]),
    coe_mat1m1_smul_unitCircleUHP hθ, ← Complex.ofReal_inv, exp_two_pi_I_half_add_I_half]
  have hden : (v1m1.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (v1m1.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2) =
      Complex.I * ((2 * Real.sin (θ / 2) : ℝ) : ℂ) := by
    rw [show v1m1.val 0 = 1 from rfl, show v1m1.val 1 = -1 from rfl, Int.cast_one, Int.cast_neg,
      Int.cast_one, one_mul, neg_one_mul, ← sub_eq_add_neg, exp_half_sub_exp_neg_half]
    push_cast; ring
  obtain ⟨r, rfl⟩ := heven
  have hI_pow : (Complex.I ^ (r + r))⁻¹ = (-1 : ℂ) ^ ((r + r) / 2) := by
    rw [show (r + r) / 2 = r by omega, show r + r = 2 * r by omega, zpow_mul, zpow_two,
      Complex.I_mul_I, ← inv_zpow, inv_neg, inv_one]
  rw [hden, mul_zpow, div_mul_eq_div_div, div_eq_mul_inv _ (Complex.I ^ (r + r)), hI_pow,
    poincareArcQ_def]
  have hexp : Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - (Real.tan (θ / 2))⁻¹)) =
      Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
        Real.exp (-(m : ℝ) * Real.pi * (Real.tan (θ / 2))⁻¹) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; push_cast; ring

/-- Exact cosine decomposition of the rescaled unit-arc Poincaré series on `(0, π)` for even weight
`3 ≤ k` and arbitrary integer index `m ∈ ℤ`:
`H_{k,m}(θ) = 2 cos b_{k,m}(θ) + T_{k,m}(θ)`. -/
theorem poincareArcH_eq_two_mul_cos_add_poincareArcT {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    poincareArcH k m θ = 2 * Real.cos (poincarePhase k m θ) + poincareArcT k m θ := by
  rw [← Complex.ofReal_inj, ofReal_poincareArcH heven m hθ]
  let f : EisensteinSeries.gammaSet 1 1 0 → ℂ := fun v ↦ arcWeightedSummand k m v θ
  have hsumm_low : Summable fun v ↦ if v ∈ lowNormFinset then f v else 0 :=
    summable_of_ne_finset_zero (s := lowNormFinset) fun v hv ↦ by simp [hv]
  have hsumm_high : Summable fun v ↦ if v ∈ lowNormFinset then 0 else f v :=
    ((summable_arcWeightedSummand hk heven m hθ).sub hsumm_low).congr fun v ↦ by
      by_cases hv : v ∈ lowNormFinset <;> simp [hv, f]
  have htsum_low : (∑' v, if v ∈ lowNormFinset then f v else 0) = ∑ v ∈ lowNormFinset, f v := by
    rw [tsum_eq_sum (s := lowNormFinset) fun v hv ↦ by simp [hv]]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
  have htsum_high : (2 : ℂ)⁻¹ * (∑' v, if v ∈ lowNormFinset then 0 else f v) =
      poincareArcRComplex k m θ := by
    rw [poincareArcRComplex_def]
    refine congrArg _ (tsum_congr fun v ↦ ?_)
    by_cases h5 : 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2
    · have hnot : v ∉ lowNormFinset := by rw [mem_lowNormFinset_iff]; omega
      simp only [hnot, ↓reduceIte, h5]; rfl
    · have hmem : v ∈ lowNormFinset := by rw [mem_lowNormFinset_iff]; omega
      simp only [hmem, ↓reduceIte, h5]
  have hsplit : (∑' v, f v) = (∑ v ∈ lowNormFinset, f v) +
      (∑' v, if v ∈ lowNormFinset then 0 else f v) := by
    have hadd := hsumm_low.tsum_add hsumm_high
    rw [show (fun v ↦ (if v ∈ lowNormFinset then f v else 0) +
          (if v ∈ lowNormFinset then 0 else f v)) = f by
      ext v; by_cases hv : v ∈ lowNormFinset <;> simp [hv]] at hadd
    rw [hadd, htsum_low]
  rw [mul_assoc, exp_half_mul_poincareSeries_eq heven m hθ]
  change (Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) : ℂ) * ((2 : ℂ)⁻¹ * ∑' v, f v) = _
  rw [hsplit, mul_add ((2 : ℂ)⁻¹), htsum_high, sum_lowNormFinset_eq]
  set E : ℂ := (Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) : ℂ)
  rw [show E * ((2 : ℂ)⁻¹ * (f v01 + f v0m1 + f v10 + f vm10 + f v11 + f vm1m1 + f v1m1 + f vm11) +
        poincareArcRComplex k m θ) =
      E * ((2 : ℂ)⁻¹ * (f v01 + f v0m1 + f v10 + f vm10)) +
      E * ((2 : ℂ)⁻¹ * (f v11 + f vm1m1)) + E * ((2 : ℂ)⁻¹ * (f v1m1 + f vm11)) +
      E * poincareArcRComplex k m θ by ring]
  dsimp only [E, f]
  rw [eval_lowNorm_01_10 heven m hθ, eval_lowNorm_11 heven m hθ, eval_lowNorm_1m1 heven m hθ,
    ← ofReal_poincareArcR k m hθ, poincareArcT_def]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring


end PaperLib.ModularForm
