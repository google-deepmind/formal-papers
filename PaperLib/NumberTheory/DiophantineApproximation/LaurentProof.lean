module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.NumberTheory.NumberField.Global.Places.Height
import PaperLib.NumberTheory.DiophantineApproximation.LaurentDetBounds
import PaperLib.NumberTheory.DiophantineApproximation.LaurentParamClosure
import PaperLib.NumberTheory.DiophantineApproximation.LaurentParamPoly
import PaperLib.NumberTheory.DiophantineApproximation.LaurentZeroEstimate

/-!
# Proof of the Laurent–Mignotte–Nesterenko Two-Logarithm Lower Bound

This module completes the pure-proof under standard Lean axioms of the Laurent–Mignotte–Nesterenko
(1995) explicit lower
bound for linear forms in two real logarithms of positive multiplicatively independent algebraic
numbers in a finite-degree real number field $E \subseteq \mathbb{R}$.

Combining the lifted-triangle zero estimate (`LaurentZero.exists_nonzero_interp_det`), the
local determinant and Liouville bounds (`LaurentDetBounds`), the global product formula over
finite and infinite places (`TauCeti.GlobalNumberFields`), and the explicit parameter closure
(`LaurentMoment.lmn_param_contradiction`), we establish the main theorem
`LaurentProof.laurentMignotteNesterenko_two_logs_proof`.
-/

open scoped Polynomial NumberField
open TauCeti.GlobalNumberFields

namespace LaurentProof

/-! ### Helper Lemmas for the Normalized Case -/

private lemma theta_upper_bound {b₁ b₂ : ℤ} {A₁ A₂ A H b' τ x₁ x₂ Γ : ℝ}
    (hA₁_pos : 0 < A₁) (hA₂_pos : 0 < A₂) (hA : A = A₁ * A₂) (hA_ge : 1 ≤ A)
    (hH21 : 21 ≤ H) (hτ_ge1 : 1 ≤ τ)
    (hb'_eq : b' = (b₁ : ℝ) / A₂ + (b₂ : ℝ) / A₁) (hb'_pos : 0 < b')
    (hAb'_eq : A * b' = (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂)
    (hsmall : 2 * τ * Real.sqrt A < (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂)
    (hΓ_eq : (b₁ : ℝ) * (x₁ * A₁) - (b₂ : ℝ) * (x₂ * A₂) = Γ)
    (hΓ_exp : |Γ| ≤ Real.exp (-(2434 / 100 * H ^ 2 * A)))
    (hx_sum : (1 / 1000 : ℝ) ≤ x₁ + x₂) :
    max ((b₁ : ℝ) / A₂) ((b₂ : ℝ) / A₁) / b' ≤ max x₁ x₂ / (x₁ + x₂) + (1 : ℝ) / 10 ^ 9 := by
  have hA_pos : 0 < A := by linarith only [hA_ge]
  set u₁ : ℝ := ((b₁ : ℝ) / A₂) / b'
  set u₂ : ℝ := ((b₂ : ℝ) / A₁) / b'
  have hu_sum : u₁ + u₂ = 1 := by simp only [u₁, u₂, ← add_div, ← hb'_eq, div_self hb'_pos.ne']
  have hΓ_u : A * b' * (u₁ * x₁ - u₂ * x₂) = Γ := by
    rw [← hΓ_eq]
    simp only [u₁, u₂, hA]
    field_simp [hb'_pos.ne', hA₁_pos.ne', hA₂_pos.ne']
  have hAb'_gt2 : 2 < A * b' := by
    have hsqA : 1 ≤ Real.sqrt A := by
      rw [Real.le_sqrt (by norm_num) hA_pos.le]; simpa only [one_pow] using hA_ge
    have : 2 ≤ 2 * τ * Real.sqrt A := by nlinarith only [hτ_ge1, hsqA]
    linarith only [this, hsmall, hAb'_eq]
  have hΓ_tiny : |Γ| ≤ (101 ^ (10 : ℕ) : ℝ)⁻¹ := by
    have h1000 : (1000 : ℝ) ≤ 2434 / 100 * H ^ 2 * A := by nlinarith only [hH21, hA_ge]
    have h1 : Real.exp (-(2434 / 100 * H ^ 2 * A)) ≤ Real.exp (-1000) :=
      Real.exp_le_exp.mpr (by linarith only [h1000])
    have h2 : (101 : ℝ) ≤ Real.exp 100 := by linarith only [Real.add_one_le_exp (100 : ℝ)]
    have h3 : (101 : ℝ) ^ (10 : ℕ) ≤ Real.exp 1000 := by
      have hp := pow_le_pow_left₀ (by norm_num) h2 10
      rw [← Real.exp_natCast_mul] at hp
      simpa only [show ((10 : ℕ) : ℝ) * 100 = 1000 by norm_num] using hp
    have h4 : Real.exp (-1000) ≤ (101 ^ (10 : ℕ) : ℝ)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h3
    exact hΓ_exp.trans (h1.trans h4)
  have herr : |Γ| / (A * b' * (x₁ + x₂)) ≤ (1 : ℝ) / 10 ^ 9 := by
    have hden : 1 / 500 ≤ A * b' * (x₁ + x₂) := by nlinarith only [hAb'_gt2, hx_sum]
    calc |Γ| / (A * b' * (x₁ + x₂))
        ≤ (101 ^ (10 : ℕ) : ℝ)⁻¹ / (1 / 500) :=
          div_le_div₀ (by positivity) hΓ_tiny (by norm_num) hden
      _ ≤ 1 / 10 ^ 9 := by norm_num
  have hx_pos : 0 < x₁ + x₂ := by linarith only [hx_sum]
  have hu₁_eq : u₁ = x₂ / (x₁ + x₂) + Γ / (A * b' * (x₁ + x₂)) := by
    have h1 : u₁ * (x₁ + x₂) - x₂ = u₁ * x₁ - u₂ * x₂ := by
      have : u₂ = 1 - u₁ := by linarith only [hu_sum]
      rw [this]; ring
    have h2 : (u₁ * (x₁ + x₂) - x₂) * (A * b') = Γ := by rw [h1, mul_comm, hΓ_u]
    field_simp [hx_pos.ne', (mul_pos hA_pos hb'_pos).ne'] at h2 ⊢
    linarith only [h2]
  have hu₂_eq : u₂ = x₁ / (x₁ + x₂) - Γ / (A * b' * (x₁ + x₂)) := by
    have h1 : u₂ * (x₁ + x₂) - x₁ = -(u₁ * x₁ - u₂ * x₂) := by
      have : u₁ = 1 - u₂ := by linarith only [hu_sum]
      rw [this]; ring
    have h2 : (u₂ * (x₁ + x₂) - x₁) * (A * b') = -Γ := by rw [h1, neg_mul, mul_comm, hΓ_u]
    field_simp [hx_pos.ne', (mul_pos hA_pos hb'_pos).ne'] at h2 ⊢
    linarith only [h2]
  have habs_div : |Γ / (A * b' * (x₁ + x₂))| = |Γ| / (A * b' * (x₁ + x₂)) := by
    rw [abs_div, abs_of_pos (mul_pos (mul_pos hA_pos hb'_pos) hx_pos)]
  have hθ_eq : max ((b₁ : ℝ) / A₂) ((b₂ : ℝ) / A₁) / b' = max u₁ u₂ := by
    rcases le_total ((b₁ : ℝ) / A₂) ((b₂ : ℝ) / A₁) with h | h
    · have hd : u₁ ≤ u₂ := div_le_div_of_nonneg_right h hb'_pos.le
      rw [max_eq_right h, max_eq_right hd]
    · have hd : u₂ ≤ u₁ := div_le_div_of_nonneg_right h hb'_pos.le
      rw [max_eq_left h, max_eq_left hd]
  rw [hθ_eq, max_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 : x₂ / (x₁ + x₂) ≤ max x₁ x₂ / (x₁ + x₂) :=
      div_le_div_of_nonneg_right (le_max_right _ _) hx_pos.le
    have h2 : Γ / (A * b' * (x₁ + x₂)) ≤ |Γ| / (A * b' * (x₁ + x₂)) :=
      (le_abs_self _).trans_eq habs_div
    linarith only [hu₁_eq, h1, h2, herr]
  · have h1 : x₁ / (x₁ + x₂) ≤ max x₁ x₂ / (x₁ + x₂) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hx_pos.le
    have h2 : -(Γ / (A * b' * (x₁ + x₂))) ≤ |Γ| / (A * b' * (x₁ + x₂)) :=
      (neg_le_abs _).trans_eq habs_div
    linarith only [hu₂_eq, h1, h2, herr]

private lemma rem_term_le_one {M N : ℕ} {τ c H A Γ : ℝ}
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hτ_ge1 : 1 ≤ τ) (hcN : 1 ≤ c * (N : ℝ))
    (hcrem : c * (N : ℝ) * Real.log 6 + Real.log (2 * (N : ℝ) * (M : ℝ) * τ) ≤
      2434 / 100 * H ^ 2 * A)
    (hΓ_exp : |Γ| ≤ Real.exp (-(2434 / 100 * H ^ 2 * A))) :
    (N : ℝ) * (M : ℝ) * (3 + (6 : ℝ) ^ (c * (N : ℝ))) * |Γ| ≤ 1 := by
  have h6_ge : (6 : ℝ) ≤ (6 : ℝ) ^ (c * (N : ℝ)) := by
    calc (6 : ℝ) = (6 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 6).symm
      _ ≤ (6 : ℝ) ^ (c * (N : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcN
  have hNM_nn : 0 ≤ (N : ℝ) * (M : ℝ) := mul_nonneg hN_pos.le hM_pos.le
  have h6_pos : 0 < (6 : ℝ) ^ (c * (N : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hfac1 : (N : ℝ) * (M : ℝ) * (3 + (6 : ℝ) ^ (c * (N : ℝ))) ≤
      2 * (N : ℝ) * (M : ℝ) * τ * (6 : ℝ) ^ (c * (N : ℝ)) := by
    have h1 : 3 + (6 : ℝ) ^ (c * (N : ℝ)) ≤ 2 * (6 : ℝ) ^ (c * (N : ℝ)) := by linarith only [h6_ge]
    have h2 : 2 * (6 : ℝ) ^ (c * (N : ℝ)) ≤ 2 * τ * (6 : ℝ) ^ (c * (N : ℝ)) := by
      have : 0 ≤ 2 * (6 : ℝ) ^ (c * (N : ℝ)) := by linarith only [h6_pos]
      nlinarith only [this, hτ_ge1]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hNM_nn
    linarith only [h3]
  have h2NMτ_pos : 0 < 2 * (N : ℝ) * (M : ℝ) * τ := by
    have hτ_pos : 0 < τ := by linarith only [hτ_ge1]
    positivity
  have hexp_eq : 2 * (N : ℝ) * (M : ℝ) * τ * (6 : ℝ) ^ (c * (N : ℝ)) =
      Real.exp (c * (N : ℝ) * Real.log 6 + Real.log (2 * (N : ℝ) * (M : ℝ) * τ)) := by
    rw [Real.exp_add, Real.exp_log h2NMτ_pos, mul_comm (c * (N : ℝ)),
      Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 6), mul_comm]
  calc (N : ℝ) * (M : ℝ) * (3 + (6 : ℝ) ^ (c * (N : ℝ))) * |Γ|
      ≤ (2 * (N : ℝ) * (M : ℝ) * τ * (6 : ℝ) ^ (c * (N : ℝ))) *
          Real.exp (-(2434 / 100 * H ^ 2 * A)) :=
        mul_le_mul hfac1 hΓ_exp (abs_nonneg _) (mul_nonneg h2NMτ_pos.le h6_pos.le)
    _ = Real.exp (c * (N : ℝ) * Real.log 6 + Real.log (2 * (N : ℝ) * (M : ℝ) * τ) -
          2434 / 100 * H ^ 2 * A) := by
        rw [hexp_eq, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hcrem])
    _ = 1 := Real.exp_zero

private lemma product_formula_ineq
    (E : IntermediateField ℚ ℝ) [NumberField E]
    {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {A₁ A₂ A τ B_cheb c : ℝ} (hA₁_pos : 0 < A₁) (hA₂_pos : 0 < A₂) (hA : A = A₁ * A₂)
    (hτ_ge1 : 1 ≤ τ) (hB_cheb_pos : 0 < B_cheb)
    (hc_lo : 1 / 3 ≤ c) (hcN : 1 ≤ c * ((LaurentZero.liftedTriSet M q 0).card : ℝ))
    {γ₁ γ₂ : E} (hγ₁ : 1 < (γ₁ : ℝ)) (hγ₂ : 1 < (γ₂ : ℝ))
    (hht₁ : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ₁ : ℝ) ≤ A₁)
    (hht₂ : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ₂ : ℝ) ≤ A₂)
    {b₁ b₂ : ℤ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hsmall : 2 * τ * Real.sqrt A < (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂)
    {pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ}
    (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond A₁ A₂ (τ * Real.sqrt A))
    (hx_le : ∀ j, |(((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : ℝ)| ≤ B_cheb)
    (hdet : (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
          (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det ≠ 0)
    (hrem : ((LaurentZero.liftedTriSet M q 0).card : ℝ) * (M : ℝ) *
        (3 + (6 : ℝ) ^ (c * ((LaurentZero.liftedTriSet M q 0).card : ℝ))) *
        |(b₁ : ℝ) * Real.log (γ₁ : ℝ) - (b₂ : ℝ) * Real.log (γ₂ : ℝ)| ≤ 1) :
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ)
    let x₁ : ℝ := Real.log (γ₁ : ℝ) / A₁
    let x₂ : ℝ := Real.log (γ₂ : ℝ) / A₂
    let R : ℝ := τ * Real.sqrt A + (A₁ + A₂) / 2
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let K4 : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * A)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
    let C_arch : ℝ := sum_k * Real.log (B_cheb / 2) -
      (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
        (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2
    let K_eff : ℝ := ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k
    K_eff * Real.log 6 ≤
      K4 * (4 - x₁ - x₂ + 6 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4)) +
        (Module.finrank ℚ E : ℝ) * C_arch + 2 := by
  classical
  subst hA
  intro N sum_k x₁ x₂ R L43 K4 C_arch K_eff
  let Δ : E := (Matrix.of fun i j : Fin N ↦
    ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
        (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
      (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det
  have hγ₁_ne : γ₁ ≠ 0 := fun h ↦ by
    have : (γ₁ : ℝ) = 0 := by rw [h, ZeroMemClass.coe_zero]
    linarith only [hγ₁, this]
  have hγ₂_ne : γ₂ ≠ 0 := fun h ↦ by
    have : (γ₂ : ℝ) = 0 := by rw [h, ZeroMemClass.coe_zero]
    linarith only [hγ₂, this]
  have hS1 := hasFiniteMulSupport_adicAbv hγ₁_ne
  have hS2 := hasFiniteMulSupport_adicAbv hγ₂_ne
  have hSΔ := hasFiniteMulSupport_adicAbv hdet
  set S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :=
    hS1.toFinset ∪ hS2.toFinset ∪ hSΔ.toFinset
  have hS_γ₁ : ∀ v ∉ S, NumberField.HeightOneSpectrum.adicAbv E v γ₁ = 1 := fun v hv ↦ by
    have hv1 :
        v ∉ Function.mulSupport (fun v ↦ NumberField.HeightOneSpectrum.adicAbv E v γ₁) := by
      intro hmem; exact hv (Finset.mem_union_left _ (Finset.mem_union_left _
        (hS1.mem_toFinset.mpr hmem)))
    exact Function.notMem_mulSupport.mp hv1
  have hS_γ₂ : ∀ v ∉ S, NumberField.HeightOneSpectrum.adicAbv E v γ₂ = 1 := fun v hv ↦ by
    have hv2 :
        v ∉ Function.mulSupport (fun v ↦ NumberField.HeightOneSpectrum.adicAbv E v γ₂) := by
      intro hmem; exact hv (Finset.mem_union_left _ (Finset.mem_union_right _
        (hS2.mem_toFinset.mpr hmem)))
    exact Function.notMem_mulSupport.mp hv2
  have hS_Δ : ∀ v ∉ S, NumberField.HeightOneSpectrum.adicAbv E v Δ = 1 := fun v hv ↦ by
    have hvΔ :
        v ∉ Function.mulSupport (fun v ↦ NumberField.HeightOneSpectrum.adicAbv E v Δ) := by
      intro hmem; exact hv (Finset.mem_union_right _ (hSΔ.mem_toFinset.mpr hmem))
    exact Function.notMem_mulSupport.mp hvΔ
  set w₀ : NumberField.InfinitePlace E :=
    NumberField.InfinitePlace.mk (Complex.ofRealHom.comp E.val.toRingHom)
  have hw₀_real : w₀.IsReal := NumberField.InfinitePlace.isReal_mk_iff.mpr (by
    ext z
    simp only [RingHom.star_apply, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
      Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal])
  have hw₀_mult : w₀.mult = 1 := hw₀_real.mult_eq_one
  have hw₀_γ₁ : w₀ γ₁ = (γ₁ : ℝ) := by
    change ‖(Complex.ofRealHom.comp E.val.toRingHom) γ₁‖ = (γ₁ : ℝ)
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      IntermediateField.coe_val, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hγ₁] : 0 < (γ₁ : ℝ))]
  have hw₀_γ₂ : w₀ γ₂ = (γ₂ : ℝ) := by
    change ‖(Complex.ofRealHom.comp E.val.toRingHom) γ₂‖ = (γ₂ : ℝ)
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      IntermediateField.coe_val, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hγ₂] : 0 < (γ₂ : ℝ))]
  have hT_nn : 0 ≤ τ * Real.sqrt (A₁ * A₂) :=
    mul_nonneg (by linarith only [hτ_ge1]) (Real.sqrt_nonneg _)
  have hfin_sum : ∑ v ∈ S, Real.log (NumberField.HeightOneSpectrum.adicAbv E v Δ) ≤
      K4 / A₁ * ∑ v ∈ S, |Real.log (NumberField.HeightOneSpectrum.adicAbv E v γ₁)| +
      K4 / A₂ * ∑ v ∈ S, |Real.log (NumberField.HeightOneSpectrum.adicAbv E v γ₂)| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    exact ultrametric_interp_det_bound hM idx hA₁_pos hA₂_pos hT_nn
      hγ₁_ne hγ₂_ne hpts_inj hpts_mem hdet v
  have hinf_other : ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * Real.log (w Δ) ≤
      (∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ)) * C_arch +
      K4 / A₁ * ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * |Real.log (w γ₁)| +
      K4 / A₂ * ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * |Real.log (w γ₂)| := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have harch : Real.log (w Δ) ≤
        C_arch + K4 / A₁ * |Real.log (w γ₁)| + K4 / A₂ * |Real.log (w γ₂)| :=
      archimedean_interp_det_bound hM hq idx
        hA₁_pos hA₂_pos hT_nn hB_cheb_pos hγ₁_ne hγ₂_ne hpts_inj hpts_mem hx_le hdet w
    have hm := mul_le_mul_of_nonneg_left harch (Nat.cast_nonneg w.mult)
    linarith only [hm]
  have hinf_w₀ : (w₀.mult : ℝ) * Real.log (w₀ Δ) ≤
      C_arch + 6 * K4 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) + 2 -
        K_eff * Real.log 6 := by
    rw [hw₀_mult, Nat.cast_one, one_mul]
    exact distinguished_real_place_det_bound hM hq idx
      hA₁_pos hA₂_pos rfl hτ_ge1 hB_cheb_pos hc_lo hcN hγ₁ hγ₂ hb₁ hb₂
      (by linarith only [hsmall]) hpts_inj hpts_mem hx_le hdet hrem
  have hprod_formula : ∑ v ∈ S, Real.log (NumberField.HeightOneSpectrum.adicAbv E v Δ) +
      ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.log (w Δ) = 0 :=
    sum_log_adicAbv_add_sum_mult_mul_log_eq_zero S hS_Δ
  have hsplit_Δ : ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.log (w Δ) =
      (w₀.mult : ℝ) * Real.log (w₀ Δ) +
        ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * Real.log (w Δ) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)).symm
  have hsum_mult : (1 : ℝ) + ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) =
      (Module.finrank ℚ E : ℝ) := by
    have h1 : (w₀.mult : ℝ) + ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) =
        ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) :=
      Finset.add_sum_erase Finset.univ (fun w : NumberField.InfinitePlace E ↦ (w.mult : ℝ))
        (Finset.mem_univ w₀)
    have h2 : ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) = (Module.finrank ℚ E : ℝ) := by
      rw [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
    rw [hw₀_mult, Nat.cast_one, h2] at h1
    exact h1
  have hht_sum₁ : ∑ v ∈ S, |Real.log (NumberField.HeightOneSpectrum.adicAbv E v γ₁)| +
      ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * |Real.log (w γ₁)| ≤ A₁ * (2 - x₁) := by
    have h2h :=
      two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log S hS_γ₁
    have hsp := (Finset.add_sum_erase Finset.univ
      (fun w : NumberField.InfinitePlace E ↦ (w.mult : ℝ) * |Real.log (w γ₁)|)
      (Finset.mem_univ w₀)).symm
    rw [hw₀_mult, Nat.cast_one, one_mul, hw₀_γ₁, abs_of_pos (Real.log_pos hγ₁)] at hsp
    rw [hsp, logHeight₁_eq_finrank_mul_absLogHeight₁ E γ₁] at h2h
    have hx₁A₁ : A₁ * x₁ = Real.log (γ₁ : ℝ) := mul_div_cancel₀ _ hA₁_pos.ne'
    linarith only [h2h, hht₁, hx₁A₁]
  have hht_sum₂ : ∑ v ∈ S, |Real.log (NumberField.HeightOneSpectrum.adicAbv E v γ₂)| +
      ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * |Real.log (w γ₂)| ≤ A₂ * (2 - x₂) := by
    have h2h :=
      two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log S hS_γ₂
    have hsp := (Finset.add_sum_erase Finset.univ
      (fun w : NumberField.InfinitePlace E ↦ (w.mult : ℝ) * |Real.log (w γ₂)|)
      (Finset.mem_univ w₀)).symm
    rw [hw₀_mult, Nat.cast_one, one_mul, hw₀_γ₂, abs_of_pos (Real.log_pos hγ₂)] at hsp
    rw [hsp, logHeight₁_eq_finrank_mul_absLogHeight₁ E γ₂] at h2h
    have hx₂A₂ : A₂ * x₂ = Real.log (γ₂ : ℝ) := mul_div_cancel₀ _ hA₂_pos.ne'
    linarith only [h2h, hht₂, hx₂A₂]
  have hK4_nn : 0 ≤ K4 := by
    have hR_nn : 0 ≤ R := add_nonneg hT_nn (by linarith only [hA₁_pos, hA₂_pos])
    have hL43_nn : 0 ≤ L43 := add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q))
        (Real.rpow_nonneg (Nat.cast_nonneg M) _))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hL43_nn _)
      (Real.rpow_nonneg (div_nonneg (by norm_num) (by positivity)) _)) (Real.rpow_nonneg hR_nn _)
  have hK4_1 : K4 / A₁ * (∑ v ∈ S, |Real.log (NumberField.HeightOneSpectrum.adicAbv E v γ₁)| +
      ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * |Real.log (w γ₁)|) ≤ K4 * (2 - x₁) := by
    have h := mul_le_mul_of_nonneg_left hht_sum₁ (div_nonneg hK4_nn hA₁_pos.le)
    have heq : K4 / A₁ * (A₁ * (2 - x₁)) = K4 * (2 - x₁) := by field_simp [hA₁_pos.ne']
    linarith only [h, heq]
  have hK4_2 : K4 / A₂ * (∑ v ∈ S, |Real.log (NumberField.HeightOneSpectrum.adicAbv E v γ₂)| +
      ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * |Real.log (w γ₂)|) ≤ K4 * (2 - x₂) := by
    have h := mul_le_mul_of_nonneg_left hht_sum₂ (div_nonneg hK4_nn hA₂_pos.le)
    have heq : K4 / A₂ * (A₂ * (2 - x₂)) = K4 * (2 - x₂) := by field_simp [hA₂_pos.ne']
    linarith only [h, heq]
  have hC_sum : C_arch + (∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ)) * C_arch =
      (Module.finrank ℚ E : ℝ) * C_arch := by
    have : C_arch + (∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ)) * C_arch =
        (1 + ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ)) * C_arch := by ring
    rw [this, hsum_mult]
  have hG_comb : K4 * (2 - x₁) + K4 * (2 - x₂) +
      6 * K4 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) =
      K4 * (4 - x₁ - x₂ + 6 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4)) := by ring
  linarith only [hprod_formula, hsplit_Δ, hfin_sum, hinf_other, hinf_w₀, hK4_1, hK4_2,
    hC_sum, hG_comb]

/-! ### Normalized Case ($1 < \gamma_1, \gamma_2$, $0 < b_1, b_2$, $\gcd(b_1, b_2) = 1$) -/

private lemma laurentMignotteNesterenko_normalized
    (E : IntermediateField ℚ ℝ) [NumberField E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {B₁ B₂ : ℝ}
    (hγ₁ : 1 < (γ₁ : ℝ)) (hγ₂ : 1 < (γ₂ : ℝ))
    (hindep : ∀ k₁ k₂ : ℤ, (γ₁ : ℝ) ^ k₁ * (γ₂ : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcop : Int.gcd b₁ b₂ = 1)
    (hlogB₁ : max (NumberField.absLogHeight₁ (γ₁ : ℝ))
      (max (|Real.log (γ₁ : ℝ)| / (Module.finrank ℚ E : ℝ))
        (1 / (Module.finrank ℚ E : ℝ))) ≤ Real.log B₁)
    (hlogB₂ : max (NumberField.absLogHeight₁ (γ₂ : ℝ))
      (max (|Real.log (γ₂ : ℝ)| / (Module.finrank ℚ E : ℝ))
        (1 / (Module.finrank ℚ E : ℝ))) ≤ Real.log B₂) :
    -(2434 / 100 * (Module.finrank ℚ E : ℝ) ^ 4 *
      (max (Real.log ((b₁ : ℝ) / ((Module.finrank ℚ E : ℝ) * Real.log B₂) +
          (b₂ : ℝ) / ((Module.finrank ℚ E : ℝ) * Real.log B₁)) + 14 / 100)
        (max (21 / (Module.finrank ℚ E : ℝ)) (1 / 2))) ^ 2 *
      Real.log B₁ * Real.log B₂) <
      Real.log |(b₁ : ℝ) * Real.log (γ₁ : ℝ) - (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
  classical
  set D : ℕ := Module.finrank ℚ E
  set b' : ℝ := (b₁ : ℝ) / ((D : ℝ) * Real.log B₂) + (b₂ : ℝ) / ((D : ℝ) * Real.log B₁)
  have hD : 1 ≤ D := Module.finrank_pos (R := ℚ) (M := E)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set A₁ : ℝ := (D : ℝ) * Real.log B₁
  set A₂ : ℝ := (D : ℝ) * Real.log B₂
  set A : ℝ := A₁ * A₂
  set H : ℝ := (D : ℝ) * max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2))
  have hA₁ : 1 ≤ A₁ := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogB₁
    rw [div_le_iff₀ hD_pos] at h; simpa only [A₁, mul_comm] using h
  have hA₂ : 1 ≤ A₂ := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogB₂
    rw [div_le_iff₀ hD_pos] at h; simpa only [A₂, mul_comm] using h
  have hA_ge : 1 ≤ A := by simp only [A]; nlinarith only [hA₁, hA₂]
  have hA₁_pos : 0 < A₁ := by linarith only [hA₁]
  have hA₂_pos : 0 < A₂ := by linarith only [hA₂]
  have hA_pos : 0 < A := by linarith only [hA_ge]
  have hht₁ : (D : ℝ) * NumberField.absLogHeight₁ (γ₁ : ℝ) ≤ A₁ :=
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hlogB₁) hD_pos.le
  have hht₂ : (D : ℝ) * NumberField.absLogHeight₁ (γ₂ : ℝ) ≤ A₂ :=
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hlogB₂) hD_pos.le
  have hlogγ₁_le : Real.log (γ₁ : ℝ) ≤ A₁ := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogB₁
    rw [div_le_iff₀ hD_pos, abs_of_pos (Real.log_pos hγ₁)] at h
    simpa only [A₁, mul_comm] using h
  have hlogγ₂_le : Real.log (γ₂ : ℝ) ≤ A₂ := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogB₂
    rw [div_le_iff₀ hD_pos, abs_of_pos (Real.log_pos hγ₂)] at h
    simpa only [A₂, mul_comm] using h
  have hH21 : 21 ≤ H := by
    have h : 21 / (D : ℝ) ≤ max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hm := mul_le_mul_of_nonneg_left h hD_pos.le
    rw [mul_div_cancel₀ _ hD_pos.ne'] at hm
    exact hm
  have hHD : (D : ℝ) / 2 ≤ H := by
    have h : (1 / 2 : ℝ) ≤ max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hm := mul_le_mul_of_nonneg_left h hD_pos.le
    simp only [H]; linarith only [hm]
  have hHb' : (D : ℝ) * (Real.log b' + 14 / 100) ≤ H :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hD_pos.le
  have hrhs_eq : 2434 / 100 * (D : ℝ) ^ 4 *
      (max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
      Real.log B₁ * Real.log B₂ = 2434 / 100 * H ^ 2 * A := by
    simp only [H, A, A₁, A₂]; ring
  rw [hrhs_eq]
  set M : ℕ := ⌊(4 / 5 : ℝ) * H + 1 / 2⌋₊
  set q : ℕ := ⌊36 * A + 1 / 2⌋₊
  set τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
  by_cases hsmall : (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂ ≤ 2 * τ * Real.sqrt A
  · exact liouville_two_log_lower_bound E hγ₁ hγ₂ hindep hb₁ hb₂ hA₁ hA₂ rfl hH21 hHD
      hht₁ hht₂ hsmall
  · push Not at hsmall
    by_contra hcontra
    push Not at hcontra
    set Γ : ℝ := (b₁ : ℝ) * Real.log (γ₁ : ℝ) - (b₂ : ℝ) * Real.log (γ₂ : ℝ)
    have hΓ_ne : Γ ≠ 0 := by
      intro h0
      have hexp : Real.exp Γ = 1 := by rw [h0, Real.exp_zero]
      have hγ₁_pos : 0 < (γ₁ : ℝ) := by linarith only [hγ₁]
      have hγ₂_pos : 0 < (γ₂ : ℝ) := by linarith only [hγ₂]
      have heq : (γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ (-b₂) = 1 := by
        rw [← hexp]; simp only [Γ, sub_eq_add_neg, Real.exp_add]
        congr 1
        · rw [mul_comm, Real.exp_mul, Real.exp_log hγ₁_pos, Real.rpow_intCast]
        · rw [show -((b₂ : ℝ) * Real.log (γ₂ : ℝ)) = Real.log (γ₂ : ℝ) * ((-b₂ : ℤ) : ℝ) by
              push_cast; ring,
            Real.exp_mul, Real.exp_log hγ₂_pos, Real.rpow_intCast]
      exact hb₁.ne' (hindep b₁ (-b₂) heq).1
    have hΓ_pos : 0 < |Γ| := abs_pos.mpr hΓ_ne
    have hΓ_exp : |Γ| ≤ Real.exp (-(2434 / 100 * H ^ 2 * A)) := by
      rw [← Real.log_le_iff_le_exp hΓ_pos]; exact hcontra
    have hM_ge : 17 ≤ M := by
      rw [Nat.le_floor_iff (by linarith only [hH21])]; linarith only [hH21]
    have hq_ge : 36 ≤ q := by
      rw [Nat.le_floor_iff (by linarith only [hA_ge])]; linarith only [hA_ge]
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    set T₁ : ℝ := (Real.sqrt ((M : ℝ) + 1) + 1 / 2) * Real.sqrt A
    set T₂ : ℝ := (Real.sqrt (((q * M ^ 2 : ℕ) : ℝ) + 1) + 1 / 2) * Real.sqrt A
    have hT_eq : T₁ + T₂ = τ * Real.sqrt A := by
      simp only [T₁, T₂, τ]; push_cast; ring
    have hcard₁ : 2 * M + 1 ≤ (LaurentZero.latticeDiamond A₁ A₂ T₁).card :=
      LaurentZero.card_latticeDiamond_ge hA₁_pos hA₂_pos (L := M) le_rfl
    have hcard₂ : 2 * (q * M ^ 2 + 2 * M * 0) + 1 ≤ (LaurentZero.latticeDiamond A₁ A₂ T₂).card := by
      simpa only [mul_zero, add_zero] using
        LaurentZero.card_latticeDiamond_ge hA₁_pos hA₂_pos (L := q * M ^ 2) le_rfl
    have hinj_x : Set.InjOn (fun p : ℤ × ℤ ↦ p.1 * b₂ + p.2 * b₁)
        (LaurentZero.latticeDiamond A₁ A₂ (T₁ + T₂) : Set (ℤ × ℤ)) := by
      rw [hT_eq]
      exact LaurentZero.injOn_linComb_latticeDiamond hA₁_pos hA₂_pos hb₁ hb₂ hcop
        (by linarith only [hsmall])
    have hinj_y : Function.Injective (fun p : ℤ × ℤ ↦ γ₁ ^ p.1 * γ₂ ^ p.2) := by
      intro p₁ p₂ heq
      have hreal : (γ₁ : ℝ) ^ p₁.1 * (γ₂ : ℝ) ^ p₁.2 = (γ₁ : ℝ) ^ p₂.1 * (γ₂ : ℝ) ^ p₂.2 := by
        simpa only [map_mul, map_zpow₀, IntermediateField.coe_val] using congr_arg E.val heq
      have hγ₁0 : (γ₁ : ℝ) ≠ 0 := by linarith only [hγ₁]
      have hγ₂0 : (γ₂ : ℝ) ≠ 0 := by linarith only [hγ₂]
      have h1 : (γ₁ : ℝ) ^ (p₁.1 - p₂.1) * (γ₂ : ℝ) ^ (p₁.2 - p₂.2) = 1 := by
        rw [zpow_sub₀ hγ₁0, zpow_sub₀ hγ₂0]
        field_simp [zpow_ne_zero p₂.1 hγ₁0, zpow_ne_zero p₂.2 hγ₂0]
        exact hreal
      obtain ⟨h1', h2'⟩ := hindep (p₁.1 - p₂.1) (p₁.2 - p₂.2) h1
      exact Prod.ext (by omega) (by omega)
    let idx : Fin N ≃ ↥(LaurentZero.liftedTriSet M q 0) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (LaurentZero.liftedTriSet M q 0))).symm
    obtain ⟨pts, hpts_inj, hpts_mem', hdet⟩ := LaurentZero.exists_nonzero_interp_det
      (by linarith only [hγ₁]) (by linarith only [hγ₂]) hA₁_pos hA₂_pos
      (by omega : 1 ≤ M) (by omega : 3 ≤ q) hcard₁ hcard₂ hinj_x hinj_y idx
    have hpts_mem : ∀ j : Fin N, pts j ∈ LaurentZero.latticeDiamond A₁ A₂ (τ * Real.sqrt A) :=
      fun j ↦ hT_eq ▸ hpts_mem' j
    set x₁ : ℝ := Real.log (γ₁ : ℝ) / A₁
    set x₂ : ℝ := Real.log (γ₂ : ℝ) / A₂
    have hx₁0 : 0 < x₁ := div_pos (Real.log_pos hγ₁) hA₁_pos
    have hx₂0 : 0 < x₂ := div_pos (Real.log_pos hγ₂) hA₂_pos
    have hx₁1 : x₁ ≤ 1 := (div_le_one hA₁_pos).mpr hlogγ₁_le
    have hx₂1 : x₂ ≤ 1 := (div_le_one hA₂_pos).mpr hlogγ₂_le
    have hb'_eq : b' = (b₁ : ℝ) / A₂ + (b₂ : ℝ) / A₁ := rfl
    have hb'_pos : 0 < b' := by
      have hb₁r : (0 : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb₁
      have hb₂r : (0 : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb₂
      rw [hb'_eq]; exact add_pos (div_pos hb₁r hA₂_pos) (div_pos hb₂r hA₁_pos)
    have hAb'_eq : A * b' = (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂ := by
      simp only [A, hb'_eq]; field_simp [hA₁_pos.ne', hA₂_pos.ne']
    set θ : ℝ := max ((b₁ : ℝ) / A₂) ((b₂ : ℝ) / A₁) / b'
    have hθ_pos : 0 < θ := by
      have : (0 : ℝ) < (b₁ : ℝ) / A₂ := div_pos (by exact_mod_cast hb₁) hA₂_pos
      exact div_pos (lt_of_lt_of_le this (le_max_left _ _)) hb'_pos
    have hθ_le_one : θ ≤ 1 := by
      rw [div_le_one hb'_pos, max_le_iff]
      have h1 : (0 : ℝ) < (b₁ : ℝ) / A₂ := div_pos (by exact_mod_cast hb₁) hA₂_pos
      have h2 : (0 : ℝ) < (b₂ : ℝ) / A₁ := div_pos (by exact_mod_cast hb₂) hA₁_pos
      rw [hb'_eq]; exact ⟨by linarith only [h2], by linarith only [h1]⟩
    have hτ_ge1 : 1 ≤ τ := by
      have h1 : 0 ≤ Real.sqrt ((M : ℝ) + 1) := Real.sqrt_nonneg _
      have h2 : 0 ≤ Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) := Real.sqrt_nonneg _
      simp only [τ]; linarith only [h1, h2]
    have hθ_bound : (1 / 1000 : ℝ) ≤ x₁ + x₂ →
        θ ≤ max x₁ x₂ / (x₁ + x₂) + (1 : ℝ) / 10 ^ 9 := by
      intro hx_sum
      have hΓ_eq : (b₁ : ℝ) * (x₁ * A₁) - (b₂ : ℝ) * (x₂ * A₂) = Γ := by
        simp only [x₁, x₂, Γ, div_mul_cancel₀ _ hA₁_pos.ne', div_mul_cancel₀ _ hA₂_pos.ne']
      exact theta_upper_bound hA₁_pos hA₂_pos rfl hA_ge hH21 hτ_ge1 hb'_eq hb'_pos hAb'_eq
        hsmall hΓ_eq hΓ_exp hx_sum
    set B_cheb : ℝ := θ * b' * τ * Real.sqrt A
    have hB_cheb_pos : 0 < B_cheb :=
      mul_pos (mul_pos (mul_pos hθ_pos hb'_pos) (by linarith only [hτ_ge1]))
        (Real.sqrt_pos.mpr hA_pos)
    have hx_le : ∀ j : Fin N, |(((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : ℝ)| ≤ B_cheb := by
      intro j
      have hmem := (LaurentZero.mem_latticeDiamond hA₁_pos hA₂_pos).mp (hpts_mem j)
      have hθb' : θ * b' = max ((b₁ : ℝ) / A₂) ((b₂ : ℝ) / A₁) :=
        div_mul_cancel₀ _ hb'_pos.ne'
      have hb₂_le : (b₂ : ℝ) ≤ θ * b' * A₁ := by
        rw [hθb', ← div_le_iff₀ hA₁_pos]; exact le_max_right _ _
      have hb₁_le : (b₁ : ℝ) ≤ θ * b' * A₂ := by
        rw [hθb', ← div_le_iff₀ hA₂_pos]; exact le_max_left _ _
      have htri : |(((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : ℝ)| ≤
          |((pts j).1 : ℝ)| * (b₂ : ℝ) + |((pts j).2 : ℝ)| * (b₁ : ℝ) := by
        push_cast
        calc |((pts j).1 : ℝ) * (b₂ : ℝ) + ((pts j).2 : ℝ) * (b₁ : ℝ)|
            ≤ |((pts j).1 : ℝ) * (b₂ : ℝ)| + |((pts j).2 : ℝ) * (b₁ : ℝ)| := abs_add_le _ _
          _ = |((pts j).1 : ℝ)| * (b₂ : ℝ) + |((pts j).2 : ℝ)| * (b₁ : ℝ) := by
              rw [abs_mul, abs_mul, abs_of_pos (a := (b₂ : ℝ)) (by exact_mod_cast hb₂),
                abs_of_pos (a := (b₁ : ℝ)) (by exact_mod_cast hb₁)]
      have h1 := mul_le_mul_of_nonneg_left hb₂_le (abs_nonneg ((pts j).1 : ℝ))
      have h2 := mul_le_mul_of_nonneg_left hb₁_le (abs_nonneg ((pts j).2 : ℝ))
      have h3 := mul_le_mul_of_nonneg_left hmem (mul_nonneg hθ_pos.le hb'_pos.le)
      have heq1 : θ * b' * (A₁ * |((pts j).1 : ℝ)| + A₂ * |((pts j).2 : ℝ)|) =
          |((pts j).1 : ℝ)| * (θ * b' * A₁) + |((pts j).2 : ℝ)| * (θ * b' * A₂) := by ring
      have heq2 : θ * b' * (τ * Real.sqrt A) = B_cheb := by simp only [B_cheb]; ring
      linarith only [htri, h1, h2, h3, heq1, heq2]
    set c : ℝ := 24277 / 1000 * H ^ 2 * A / ((N : ℝ) * Real.log 6)
    obtain ⟨hc_lo, _hc_lt, hcN, hcrem⟩ := LaurentMoment.lmn_c_bounds hH21 hA_ge
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have hcard := LaurentZero.card_liftedTriSet M q 0
      have : 1 ≤ N := by dsimp only [N]; omega
      exact_mod_cast this
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hrem : (N : ℝ) * (M : ℝ) * (3 + (6 : ℝ) ^ (c * (N : ℝ))) * |Γ| ≤ 1 := by
      have hcrem' : c * (N : ℝ) * Real.log 6 + Real.log (2 * (N : ℝ) * (M : ℝ) * τ) ≤
          2434 / 100 * H ^ 2 * A := by
        change c * (N : ℝ) * Real.log 6 + Real.log (2 * (N : ℝ) * (M : ℝ) * τ) + 10 ≤ _ at hcrem
        linarith only [hcrem]
      exact rem_term_le_one hM_pos hN_pos hτ_ge1 hcN hcrem' hΓ_exp
    have hineq := product_formula_ineq E (by omega : 1 ≤ M) (by omega : 1 ≤ q) idx
      hA₁_pos hA₂_pos rfl hτ_ge1 hB_cheb_pos hc_lo hcN hγ₁ hγ₂ hht₁ hht₂ hb₁ hb₂
      hsmall hpts_inj hpts_mem hx_le hdet hrem
    have hcontra_param := LaurentMoment.lmn_param_contradiction hD hA₁ hA₂ rfl hH21 hHb' hb'_pos
      hx₁0 hx₁1 hx₂0 hx₂1 hθ_pos hθ_le_one hθ_bound
    dsimp only at hineq hcontra_param
    have hB_half : B_cheb / 2 = θ * b' * τ * Real.sqrt A / 2 := rfl
    rw [hB_half] at hineq
    linarith only [hineq, hcontra_param]

/-! ### General Reduction and Main Exported Theorem -/

private lemma laurentMignotteNesterenko_gt_one
    (E : IntermediateField ℚ ℝ) [NumberField E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {B₁ B₂ : ℝ}
    (hγ₁ : 1 < (γ₁ : ℝ)) (hγ₂ : 1 < (γ₂ : ℝ))
    (hindep : ∀ k₁ k₂ : ℤ, (γ₁ : ℝ) ^ k₁ * (γ₂ : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlogB₁ : max (NumberField.absLogHeight₁ (γ₁ : ℝ))
      (max (|Real.log (γ₁ : ℝ)| / (Module.finrank ℚ E : ℝ))
        (1 / (Module.finrank ℚ E : ℝ))) ≤ Real.log B₁)
    (hlogB₂ : max (NumberField.absLogHeight₁ (γ₂ : ℝ))
      (max (|Real.log (γ₂ : ℝ)| / (Module.finrank ℚ E : ℝ))
        (1 / (Module.finrank ℚ E : ℝ))) ≤ Real.log B₂) :
    -(2434 / 100 * (Module.finrank ℚ E : ℝ) ^ 4 *
      (max (Real.log (|(b₁ : ℝ)| / ((Module.finrank ℚ E : ℝ) * Real.log B₂) +
          |(b₂ : ℝ)| / ((Module.finrank ℚ E : ℝ) * Real.log B₁)) + 14 / 100)
        (max (21 / (Module.finrank ℚ E : ℝ)) (1 / 2))) ^ 2 *
      Real.log B₁ * Real.log B₂) <
      Real.log |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
  set D : ℕ := Module.finrank ℚ E
  set b' : ℝ := |(b₁ : ℝ)| / ((D : ℝ) * Real.log B₂) + |(b₂ : ℝ)| / ((D : ℝ) * Real.log B₁)
  have hD : 1 ≤ D := Module.finrank_pos (R := ℚ) (M := E)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set A₁ : ℝ := (D : ℝ) * Real.log B₁
  set A₂ : ℝ := (D : ℝ) * Real.log B₂
  set A : ℝ := A₁ * A₂
  set H : ℝ := (D : ℝ) * max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2))
  have hA₁ : 1 ≤ A₁ := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogB₁
    rw [div_le_iff₀ hD_pos] at h; simpa only [A₁, mul_comm] using h
  have hA₂ : 1 ≤ A₂ := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogB₂
    rw [div_le_iff₀ hD_pos] at h; simpa only [A₂, mul_comm] using h
  have hA₁_pos : 0 < A₁ := by linarith only [hA₁]
  have hA₂_pos : 0 < A₂ := by linarith only [hA₂]
  have hht₁ : (D : ℝ) * NumberField.absLogHeight₁ (γ₁ : ℝ) ≤ A₁ :=
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hlogB₁) hD_pos.le
  have hH21 : 21 ≤ H := by
    have h : 21 / (D : ℝ) ≤ max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hm := mul_le_mul_of_nonneg_left h hD_pos.le
    rw [mul_div_cancel₀ _ hD_pos.ne'] at hm; exact hm
  have hHD : (D : ℝ) / 2 ≤ H := by
    have h : (1 / 2 : ℝ) ≤ max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hm := mul_le_mul_of_nonneg_left h hD_pos.le
    simp only [H]; linarith only [hm]
  have hrhs_eq : 2434 / 100 * (D : ℝ) ^ 4 *
      (max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
      Real.log B₁ * Real.log B₂ = 2434 / 100 * H ^ 2 * A := by
    simp only [H, A, A₁, A₂]; ring
  have hopp : ∀ c₁ c₂ : ℤ, 0 < c₁ → 0 < c₂ →
      |(b₁ : ℝ)| = (c₁ : ℝ) → |(b₂ : ℝ)| = (c₂ : ℝ) →
      |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| =
        |(c₁ : ℝ) * Real.log (γ₁ : ℝ) - (c₂ : ℝ) * Real.log (γ₂ : ℝ)| →
      -(2434 / 100 * (D : ℝ) ^ 4 *
        (max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
        Real.log B₁ * Real.log B₂) <
        Real.log |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
    intro c₁ c₂ hc₁ hc₂ hcb₁ hcb₂ habs
    set n₁ : ℕ := c₁.toNat
    set n₂ : ℕ := c₂.toNat
    set g : ℕ := Nat.gcd n₁ n₂
    have hn₁ : 0 < n₁ := by omega
    have hn₂ : 0 < n₂ := by omega
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n₂ hn₁
    set d₁ : ℤ := ((n₁ / g : ℕ) : ℤ)
    set d₂ : ℤ := ((n₂ / g : ℕ) : ℤ)
    have hd₁_mul : (g : ℤ) * d₁ = c₁ := by
      have h1 : g * (n₁ / g) = n₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂)
      have h2 : (n₁ : ℤ) = c₁ := Int.toNat_of_nonneg hc₁.le
      calc (g : ℤ) * d₁ = ((g * (n₁ / g) : ℕ) : ℤ) := by simp only [d₁, Nat.cast_mul]
        _ = (n₁ : ℤ) := by rw [h1]
        _ = c₁ := h2
    have hd₂_mul : (g : ℤ) * d₂ = c₂ := by
      have h1 : g * (n₂ / g) = n₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)
      have h2 : (n₂ : ℤ) = c₂ := Int.toNat_of_nonneg hc₂.le
      calc (g : ℤ) * d₂ = ((g * (n₂ / g) : ℕ) : ℤ) := by simp only [d₂, Nat.cast_mul]
        _ = (n₂ : ℤ) := by rw [h1]
        _ = c₂ := h2
    have hd₁_pos : 0 < d₁ :=
      Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hn₁ (Nat.gcd_dvd_left n₁ n₂)) hg_pos)
    have hd₂_pos : 0 < d₂ :=
      Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hn₂ (Nat.gcd_dvd_right n₁ n₂)) hg_pos)
    have hcop : Int.gcd d₁ d₂ = 1 := by
      simp only [d₁, d₂, Int.gcd_natCast_natCast]
      have h := Nat.gcd_mul_left g (n₁ / g) (n₂ / g)
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)] at h
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith only [h])
    have hnorm := laurentMignotteNesterenko_normalized E hγ₁ hγ₂ hindep hd₁_pos hd₂_pos hcop
      hlogB₁ hlogB₂
    set b'_d : ℝ := (d₁ : ℝ) / ((D : ℝ) * Real.log B₂) + (d₂ : ℝ) / ((D : ℝ) * Real.log B₁)
    have hg_ge : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hb'_rel : b' = (g : ℝ) * b'_d := by
      have hc₁_r : (c₁ : ℝ) = (g : ℝ) * (d₁ : ℝ) := by exact_mod_cast hd₁_mul.symm
      have hc₂_r : (c₂ : ℝ) = (g : ℝ) * (d₂ : ℝ) := by exact_mod_cast hd₂_mul.symm
      simp only [b', b'_d, hcb₁, hcb₂, hc₁_r, hc₂_r]; ring
    have hb'_d_pos : 0 < b'_d := by
      have : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
      have : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd₂_pos
      have : 0 < Real.log B₁ := Real.log_pos hB₁
      have : 0 < Real.log B₂ := Real.log_pos hB₂
      simp only [b'_d]; positivity
    have hb'_le : b'_d ≤ b' := by rw [hb'_rel]; exact le_mul_of_one_le_left hb'_d_pos.le hg_ge
    have hmax_le : max (Real.log b'_d + 14 / 100) (max (21 / (D : ℝ)) (1 / 2)) ≤
        max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2)) :=
      max_le_max_right _ (by linarith only [Real.log_le_log hb'_d_pos hb'_le])
    have hmax_nn : 0 ≤ max (Real.log b'_d + 14 / 100) (max (21 / (D : ℝ)) (1 / 2)) :=
      le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
    have hrhs_le : 2434 / 100 * (D : ℝ) ^ 4 *
          (max (Real.log b'_d + 14 / 100) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
          Real.log B₁ * Real.log B₂ ≤
        2434 / 100 * (D : ℝ) ^ 4 *
          (max (Real.log b' + 14 / 100) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
          Real.log B₁ * Real.log B₂ := by
      have hsq := pow_le_pow_left₀ hmax_nn hmax_le 2
      have h1 : 0 ≤ 2434 / 100 * (D : ℝ) ^ 4 := by positivity
      have h2 : 0 ≤ Real.log B₁ := (Real.log_pos hB₁).le
      have h3 : 0 ≤ Real.log B₂ := (Real.log_pos hB₂).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h1) h2) h3
    have hform_eq : |(c₁ : ℝ) * Real.log (γ₁ : ℝ) - (c₂ : ℝ) * Real.log (γ₂ : ℝ)| =
        (g : ℝ) * |(d₁ : ℝ) * Real.log (γ₁ : ℝ) - (d₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
      have hc₁_r : (c₁ : ℝ) = (g : ℝ) * (d₁ : ℝ) := by exact_mod_cast hd₁_mul.symm
      have hc₂_r : (c₂ : ℝ) = (g : ℝ) * (d₂ : ℝ) := by exact_mod_cast hd₂_mul.symm
      rw [hc₁_r, hc₂_r, show (g : ℝ) * (d₁ : ℝ) * Real.log (γ₁ : ℝ) -
          (g : ℝ) * (d₂ : ℝ) * Real.log (γ₂ : ℝ) =
        (g : ℝ) * ((d₁ : ℝ) * Real.log (γ₁ : ℝ) - (d₂ : ℝ) * Real.log (γ₂ : ℝ)) by ring,
        abs_mul, abs_of_pos (by linarith only [hg_ge])]
    have hd_ne : (d₁ : ℝ) * Real.log (γ₁ : ℝ) - (d₂ : ℝ) * Real.log (γ₂ : ℝ) ≠ 0 := by
      intro h0
      have hγ₁_pos : 0 < (γ₁ : ℝ) := by linarith only [hγ₁]
      have hγ₂_pos : 0 < (γ₂ : ℝ) := by linarith only [hγ₂]
      have hexp : Real.exp ((d₁ : ℝ) * Real.log (γ₁ : ℝ) - (d₂ : ℝ) * Real.log (γ₂ : ℝ)) = 1 := by
        rw [h0, Real.exp_zero]
      have h1 : (γ₁ : ℝ) ^ d₁ * (γ₂ : ℝ) ^ (-d₂) = 1 := by
        rw [← hexp, sub_eq_add_neg, Real.exp_add]
        congr 1
        · rw [mul_comm, Real.exp_mul, Real.exp_log hγ₁_pos, Real.rpow_intCast]
        · rw [show -((d₂ : ℝ) * Real.log (γ₂ : ℝ)) = Real.log (γ₂ : ℝ) * ((-d₂ : ℤ) : ℝ) by
              push_cast; ring,
            Real.exp_mul, Real.exp_log hγ₂_pos, Real.rpow_intCast]
      exact hd₁_pos.ne' (hindep d₁ (-d₂) h1).1
    have hlog_ge : Real.log |(d₁ : ℝ) * Real.log (γ₁ : ℝ) - (d₂ : ℝ) * Real.log (γ₂ : ℝ)| ≤
        Real.log |(c₁ : ℝ) * Real.log (γ₁ : ℝ) - (c₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
      rw [hform_eq]
      exact Real.log_le_log (abs_pos.mpr hd_ne)
        (le_mul_of_one_le_left (abs_nonneg _) hg_ge)
    rw [habs]
    linarith only [hnorm, hrhs_le, hlog_ge]
  rcases lt_or_gt_of_ne hb₁ with hb₁_neg | hb₁_pos
  · rcases lt_or_gt_of_ne hb₂ with hb₂_neg | hb₂_pos
    · rw [hrhs_eq]
      have habs : |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| =
          |((-b₁ : ℤ) : ℝ) * Real.log (γ₁ : ℝ) + ((-b₂ : ℤ) : ℝ) * Real.log (γ₂ : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring
      rw [habs]
      exact liouville_one_log_lower_bound E hγ₁ hγ₂ (by omega) (by omega) hA₁ hA₂ rfl hH21 hHD hht₁
    · refine hopp (-b₁) b₂ (by omega) hb₂_pos ?_ ?_ ?_
      · rw [abs_of_neg (by exact_mod_cast hb₁_neg)]; push_cast; ring
      · exact abs_of_pos (by exact_mod_cast hb₂_pos)
      · rw [← abs_neg]; congr 1; push_cast; ring
  · rcases lt_or_gt_of_ne hb₂ with hb₂_neg | hb₂_pos
    · refine hopp b₁ (-b₂) hb₁_pos (by omega) ?_ ?_ ?_
      · exact abs_of_pos (by exact_mod_cast hb₁_pos)
      · rw [abs_of_neg (by exact_mod_cast hb₂_neg)]; push_cast; ring
      · congr 1; push_cast; ring
    · rw [hrhs_eq]
      exact liouville_one_log_lower_bound E hγ₁ hγ₂ hb₁_pos hb₂_pos hA₁ hA₂ rfl hH21 hHD hht₁

public section

/-- Pure-proof under standard Lean axioms of the Laurent–Mignotte–Nesterenko two-logarithm lower
bound over any
finite-dimensional intermediate field $E \subseteq \mathbb{R}$ over $\mathbb{Q}$. -/
theorem laurentMignotteNesterenko_two_logs_proof
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ₁ γ₂ : E) (b₁ b₂ : ℤ) (B₁ B₂ : ℝ)
    (hγ₁ : 0 < (γ₁ : ℝ)) (hγ₂ : 0 < (γ₂ : ℝ))
    (hindep : ∀ k₁ k₂ : ℤ, (γ₁ : ℝ) ^ k₁ * (γ₂ : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlogB₁ : max (NumberField.absLogHeight₁ (γ₁ : ℝ))
      (max (|Real.log (γ₁ : ℝ)| / (Module.finrank ℚ E : ℝ))
        (1 / (Module.finrank ℚ E : ℝ))) ≤ Real.log B₁)
    (hlogB₂ : max (NumberField.absLogHeight₁ (γ₂ : ℝ))
      (max (|Real.log (γ₂ : ℝ)| / (Module.finrank ℚ E : ℝ))
        (1 / (Module.finrank ℚ E : ℝ))) ≤ Real.log B₂) :
    -(24.34 * (Module.finrank ℚ E : ℝ) ^ 4 *
      (max (Real.log (|(b₁ : ℝ)| / ((Module.finrank ℚ E : ℝ) * Real.log B₂) +
          |(b₂ : ℝ)| / ((Module.finrank ℚ E : ℝ) * Real.log B₁)) + 0.14)
        (max (21 / (Module.finrank ℚ E : ℝ)) (1 / 2))) ^ 2 *
      Real.log B₁ * Real.log B₂) <
      Real.log |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
  have : NumberField E := {}
  have hdec : (24.34 : ℝ) = 2434 / 100 ∧ (0.14 : ℝ) = 14 / 100 := by norm_num
  rw [hdec.1, hdec.2]
  have hγ₁_ne1 : (γ₁ : ℝ) ≠ 1 := fun h1 ↦
    one_ne_zero (hindep 1 0 (by simp [h1])).1
  have hγ₂_ne1 : (γ₂ : ℝ) ≠ 1 := fun h1 ↦
    one_ne_zero (hindep 0 1 (by simp [h1])).2
  let flip : E → ℤ → E × ℤ := fun γ b ↦ if (γ : ℝ) < 1 then (γ⁻¹, -b) else (γ, b)
  set p₁ := flip γ₁ b₁
  set p₂ := flip γ₂ b₂
  have hp₁_gt : 1 < (p₁.1 : ℝ) := by
    simp only [p₁, flip]
    split_ifs with hlt
    · simp only [IntermediateField.coe_inv]; exact one_lt_inv_iff₀.mpr ⟨hγ₁, hlt⟩
    · exact lt_of_le_of_ne (not_lt.mp hlt) hγ₁_ne1.symm
  have hp₂_gt : 1 < (p₂.1 : ℝ) := by
    simp only [p₂, flip]
    split_ifs with hlt
    · simp only [IntermediateField.coe_inv]; exact one_lt_inv_iff₀.mpr ⟨hγ₂, hlt⟩
    · exact lt_of_le_of_ne (not_lt.mp hlt) hγ₂_ne1.symm
  have hp₁_ne : p₁.2 ≠ 0 := by simp only [p₁, flip]; split_ifs <;> omega
  have hp₂_ne : p₂.2 ≠ 0 := by simp only [p₂, flip]; split_ifs <;> omega
  have hp₁_abs : |(p₁.2 : ℝ)| = |(b₁ : ℝ)| := by
    simp only [p₁, flip]; split_ifs <;> simp
  have hp₂_abs : |(p₂.2 : ℝ)| = |(b₂ : ℝ)| := by
    simp only [p₂, flip]; split_ifs <;> simp
  have hp₁_term : (p₁.2 : ℝ) * Real.log (p₁.1 : ℝ) = (b₁ : ℝ) * Real.log (γ₁ : ℝ) := by
    simp only [p₁, flip]
    split_ifs
    · simp only [IntermediateField.coe_inv, Real.log_inv, Int.cast_neg]; ring
    · rfl
  have hp₂_term : (p₂.2 : ℝ) * Real.log (p₂.1 : ℝ) = (b₂ : ℝ) * Real.log (γ₂ : ℝ) := by
    simp only [p₂, flip]
    split_ifs
    · simp only [IntermediateField.coe_inv, Real.log_inv, Int.cast_neg]; ring
    · rfl
  have hp₁_logB : max (NumberField.absLogHeight₁ (p₁.1 : ℝ))
      (max (|Real.log (p₁.1 : ℝ)| / (Module.finrank ℚ E : ℝ))
        (1 / (Module.finrank ℚ E : ℝ))) ≤ Real.log B₁ := by
    simp only [p₁, flip]
    split_ifs
    · simpa only [IntermediateField.coe_inv, NumberField.absLogHeight₁_inv, Real.log_inv,
        abs_neg] using hlogB₁
    · exact hlogB₁
  have hp₂_logB : max (NumberField.absLogHeight₁ (p₂.1 : ℝ))
      (max (|Real.log (p₂.1 : ℝ)| / (Module.finrank ℚ E : ℝ))
        (1 / (Module.finrank ℚ E : ℝ))) ≤ Real.log B₂ := by
    simp only [p₂, flip]
    split_ifs
    · simpa only [IntermediateField.coe_inv, NumberField.absLogHeight₁_inv, Real.log_inv,
        abs_neg] using hlogB₂
    · exact hlogB₂
  have hp_indep : ∀ k₁ k₂ : ℤ, (p₁.1 : ℝ) ^ k₁ * (p₂.1 : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 := by
    intro k₁ k₂ hmul
    simp only [p₁, p₂, flip] at hmul
    split_ifs at hmul with h1 h2
    · simp only [IntermediateField.coe_inv, inv_zpow, ← zpow_neg] at hmul
      obtain ⟨ha, hb⟩ := hindep (-k₁) (-k₂) hmul; exact ⟨by omega, by omega⟩
    · simp only [IntermediateField.coe_inv, inv_zpow, ← zpow_neg] at hmul
      obtain ⟨ha, hb⟩ := hindep (-k₁) k₂ hmul; exact ⟨by omega, hb⟩
    · simp only [IntermediateField.coe_inv, inv_zpow, ← zpow_neg] at hmul
      obtain ⟨ha, hb⟩ := hindep k₁ (-k₂) hmul; exact ⟨ha, by omega⟩
    · exact hindep k₁ k₂ hmul
  have hmain := laurentMignotteNesterenko_gt_one E hp₁_gt hp₂_gt hp_indep hp₁_ne hp₂_ne
    hB₁ hB₂ hp₁_logB hp₂_logB
  simpa only [hp₁_abs, hp₂_abs, hp₁_term, hp₂_term] using hmain

end

end LaurentProof
