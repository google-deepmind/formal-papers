module

public import PaperLib.Analysis.DifferenceEquation.BirkhoffAdams
public import PaperLib.Analysis.DifferenceEquation.PoincarePerron

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Birkhoff–Adams Analytic Realizations for Simple Roots and Subexponential Double Roots

Analytic existence, Poincaré asymptotic expansions, global extension, minimality, and equimodular
non-minimality for second-order homogeneous linear difference equations
$y(n + 2) + A(n)\,y(n + 1) + B(n)\,y(n) = 0$ whose coefficients $A, B \colon \mathbb{N} \to
\mathbb{C}$ admit all-orders Poincaré expansions along `invNatScale`:

1. **Real–complex minimal solution bridge**: exact equivalence between real and complex minimal
   solutions (`exists_isMinimalSol_real_iff_complex`), plus initial-ratio reality and normalized
   real minimal solution extraction (`exists_isMinimalSol_real_of_complex_ne_zero`).
2. **Simple characteristic roots (`r₁ ≠ r₂`)**: algebraic root identities
   (`ba_distinct_char_props`), tail and global analytic bases with all-orders `invNatScale`
   expansions and Casoratian limit `r₂ - r₁` (`exists_birkhoff_adams_distinct`,
   `exists_birkhoff_adams_distinct_global`), subdominant minimality, and non-existence of minimal
   solutions in the equimodular equal-exponent regime
   (`not_exists_isMinimalSol_of_birkhoff_adams_distinct_equimodular`).
3. **Subexponential double-root regime (`a 0 = -2 * r`, `b 0 = r ^ 2`, `a 1 * r + b 1 ≠ 0`)**:
   tail and global analytic bases with all-orders `invSqrtNatScale` expansions, Casoratian limit
   `r * γ`, and subdominant minimality when `0 < γ.re` (`exists_birkhoff_adams_subexp`,
   `exists_birkhoff_adams_subexp_global`).
4. **Concrete examples**: a non-constant rational distinct-root equation with a real minimal
   solution, an equimodular constant-coefficient equation admitting no minimal solution, and a
   non-constant rational subexponential double-root equation with a real minimal solution.

## Main declarations

* `DifferenceEquation.exists_isMinimalSol_real_iff_complex`,
  `DifferenceEquation.exists_isMinimalSol_real_of_complex_ne_zero`
* `DifferenceEquation.ba_distinct_char_props`,
  `DifferenceEquation.exists_birkhoff_adams_distinct`,
  `DifferenceEquation.exists_birkhoff_adams_distinct_global`,
  `DifferenceEquation.not_exists_isMinimalSol_of_birkhoff_adams_distinct_equimodular`
* `DifferenceEquation.exists_birkhoff_adams_subexp`,
  `DifferenceEquation.exists_birkhoff_adams_subexp_global`
* `DifferenceEquation.witness_rational_distinct_minimal`,
  `DifferenceEquation.witness_equimodular_no_minimal`,
  `DifferenceEquation.witness_rational_subexp_minimal`

## References

* Davide Batic, Marek Nowakowski, *The mathematical foundations of the asymptotic iteration
  method*, arXiv:2303.03262 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Asymptotics
open scoped Topology BigOperators

namespace DifferenceEquation

/-! ### 1. Real–Complex Minimal Solution Bridge -/

section RealComplexBridge

private lemma isOrderTwoSol_complex_of_real {p q x : ℕ → ℝ} (hx : IsOrderTwoSol p q x) :
    IsOrderTwoSol (fun n ↦ (p n : ℂ)) (fun n ↦ (q n : ℂ)) (fun n ↦ (x n : ℂ)) := fun n ↦ by
  simpa only [Complex.ofReal_add, Complex.ofReal_mul] using
    congrArg (fun r : ℝ ↦ (r : ℂ)) (hx n)

private lemma isMinimalSol_real_from_complex_at {p q : ℕ → ℝ} {ψ : ℕ → ℂ} {n₀ : ℕ}
    (hψ : IsMinimalSol (fun n ↦ (p n : ℂ)) (fun n ↦ (q n : ℂ)) ψ) (hn₀ : ψ n₀ ≠ 0) :
    (∀ n : ℕ, (ψ n / ψ n₀).im = 0) ∧ IsMinimalSol p q (fun n ↦ (ψ n / ψ n₀).re) := by
  let pC : ℕ → ℂ := fun n ↦ (p n : ℂ); let qC : ℕ → ℂ := fun n ↦ (q n : ℂ)
  let φ : ℕ → ℂ := fun n ↦ ψ n / ψ n₀
  have hφ : IsMinimalSol pC qC φ := by
    simpa only [φ, inv_mul_eq_div] using hψ.const_mul (inv_ne_zero hn₀)
  have hφn₀ : φ n₀ = 1 := div_self hn₀
  let φbar : ℕ → ℂ := fun n ↦ star (φ n)
  have hφbar_sol : IsOrderTwoSol pC qC φbar := fun n ↦ by
    simpa only [φbar, pC, qC, map_add, map_mul, Complex.star_def, Complex.conj_ofReal] using
      congrArg star (hφ.isOrderTwoSol n)
  have hprop : ∃ c : ℂ, ∀ n : ℕ, φbar n = c * φ n := by
    by_contra hnp; push Not at hnp
    obtain ⟨hnev, hlim⟩ := hφ.2.2 φbar hφbar_sol hnp
    have hnorm : Tendsto (fun n ↦ ‖φ n / φbar n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hlim.norm
    have h1 : ∀ᶠ n in atTop, ‖φ n / φbar n‖ = 1 := by
      filter_upwards [hnev] with n hn
      have hφn : φ n ≠ 0 := fun h0 ↦ hn (by simp only [φbar, h0, star_zero])
      dsimp only [φbar]
      rw [Complex.star_def, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hφn)]
    exact zero_ne_one (tendsto_nhds_unique hnorm
      (tendsto_const_nhds.congr' (h1.mono fun _ h ↦ h.symm)))
  obtain ⟨c, hc⟩ := hprop
  have hc1 : c = 1 := by simpa only [φbar, hφn₀, star_one, mul_one] using (hc n₀).symm
  have him : ∀ n : ℕ, (φ n).im = 0 := fun n ↦ by
    have h0 := congrArg Complex.im (hc n)
    simp only [φbar, hc1, one_mul, Complex.star_def, Complex.conj_im] at h0; linarith
  refine ⟨him, ?_⟩
  let φR : ℕ → ℝ := fun n ↦ (φ n).re
  have hφR_cast : ∀ n : ℕ, (φR n : ℂ) = φ n := fun n ↦ Complex.ext rfl (by simp [him n])
  have hφR_sol : IsOrderTwoSol p q φR := fun n ↦ Complex.ofReal_injective (by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, hφR_cast] using hφ.isOrderTwoSol n)
  have hφR_nz : ∃ n : ℕ, φR n ≠ 0 := ⟨n₀, fun h0 ↦ zero_ne_one (by
    have := hφR_cast n₀; rwa [h0, Complex.ofReal_zero, hφn₀] at this)⟩
  refine ⟨hφR_sol, hφR_nz, fun u hu hnp ↦ ?_⟩
  let uC : ℕ → ℂ := fun n ↦ (u n : ℂ)
  have huC_np : ∀ d : ℂ, ∃ n : ℕ, uC n ≠ d * φ n := by
    intro d; by_contra hd; push Not at hd
    have hd_real : d = (u n₀ : ℂ) := by simpa only [uC, hφn₀, mul_one] using (hd n₀).symm
    obtain ⟨n, hn⟩ := hnp (u n₀); apply hn
    have h1 := hd n; rw [← hφR_cast n] at h1
    exact Complex.ofReal_injective (by simpa only [uC, Complex.ofReal_mul, hd_real] using h1)
  obtain ⟨hunev, hlim⟩ := hφ.2.2 uC (isOrderTwoSol_complex_of_real hu) huC_np
  refine ⟨hunev.mono fun n hn h0 ↦ hn (by simp [uC, h0]), ?_⟩
  have hre : Tendsto (fun n ↦ (φ n / uC n).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp hlim
  refine hre.congr fun n ↦ ?_
  rw [← hφR_cast n]; dsimp only [φR, φ, uC]; rw [← Complex.ofReal_div, Complex.ofReal_re]

/-- **Real–complex minimal solution equivalence**: a second-order linear recurrence with real
coefficients admits a real minimal solution if and only if its complexification admits a complex
minimal solution. -/
theorem exists_isMinimalSol_real_iff_complex (p q : ℕ → ℝ) :
    (∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ) ↔
      (∃ ψ : ℕ → ℂ, IsMinimalSol (fun n ↦ (p n : ℂ)) (fun n ↦ (q n : ℂ)) ψ) := by
  constructor
  · rintro ⟨ψ, hψ⟩
    let u : ℕ → ℝ := if ψ 0 = 0 then cfNum p q else cfDen p q
    have hu_sol : IsOrderTwoSol p q u := by
      by_cases h0 : ψ 0 = 0 <;> simp only [u, h0, ↓reduceIte]
      · exact isOrderTwoSol_cfNum p q
      · exact isOrderTwoSol_cfDen p q
    have hnp : ∀ c : ℝ, ∃ n : ℕ, u n ≠ c * ψ n := by
      intro c; by_cases h0 : ψ 0 = 0
      · refine ⟨0, ?_⟩; simp only [u, h0, ↓reduceIte, cfNum_zero, mul_zero]; exact one_ne_zero
      · by_contra hc; push Not at hc
        have h0eq := hc 0; simp only [u, h0, ↓reduceIte, cfDen_zero] at h0eq
        have hc0 : c = 0 := (mul_eq_zero.mp h0eq.symm).resolve_right h0
        have h1eq := hc 1; simp only [u, h0, ↓reduceIte, cfDen_one, hc0, zero_mul] at h1eq
        exact one_ne_zero h1eq
    obtain ⟨hunev, hlim⟩ := hψ.2.2 u hu_sol hnp
    let ψC : ℕ → ℂ := fun n ↦ (ψ n : ℂ); let uC : ℕ → ℂ := fun n ↦ (u n : ℂ)
    obtain ⟨n₀, hn₀⟩ := hψ.exists_ne_zero
    have hlimC : Tendsto (fun n ↦ ψC n / uC n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_div] using
        (Complex.continuous_ofReal.tendsto 0).comp hlim
    exact ⟨ψC, isMinimalSol_of_tendsto_div_zero (isOrderTwoSol_complex_of_real hψ.isOrderTwoSol)
      (isOrderTwoSol_complex_of_real hu_sol) ⟨n₀, Complex.ofReal_ne_zero.mpr hn₀⟩
      (hunev.mono fun n hn ↦ Complex.ofReal_ne_zero.mpr hn) hlimC⟩
  · rintro ⟨ψ, hψ⟩; obtain ⟨n₀, hn₀⟩ := hψ.exists_ne_zero
    exact ⟨fun n ↦ (ψ n / ψ n₀).re, (isMinimalSol_real_from_complex_at hψ hn₀).2⟩

/-- **Initial-ratio reality**: if `ψ : ℕ → ℂ` is a minimal solution of a real-coefficient
recurrence with `ψ 0 ≠ 0`, then `ψ 1 / ψ 0` is real and `ψR n := (ψ n / ψ 0).re` is a real
minimal solution with `ψR 0 = 1` and `ψR 1 = (ψ 1 / ψ 0).re`. -/
theorem exists_isMinimalSol_real_of_complex_ne_zero {p q : ℕ → ℝ} {ψ : ℕ → ℂ}
    (hψ : IsMinimalSol (fun n ↦ (p n : ℂ)) (fun n ↦ (q n : ℂ)) ψ) (hψ0 : ψ 0 ≠ 0) :
    (ψ 1 / ψ 0).im = 0 ∧
      ∃ ψR : ℕ → ℝ, IsMinimalSol p q ψR ∧ ψR 0 = 1 ∧ ψR 1 = (ψ 1 / ψ 0).re := by
  obtain ⟨him, hmin⟩ := isMinimalSol_real_from_complex_at hψ hψ0
  refine ⟨him 1, fun n ↦ (ψ n / ψ 0).re, hmin, ?_, rfl⟩
  dsimp only; rw [div_self hψ0, Complex.one_re]

end RealComplexBridge

/-! ### 2. Shared Analytic Asymptotic & Variation Helpers -/

section SharedHelpers

private lemma nat_cast_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast Nat.succ_le_iff.mp hn

private lemma nat_cast_ne_zero_C {n : ℕ} (hn : 1 ≤ n) : (n : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'

private lemma cpow_nat_ne_zero_C {n : ℕ} (hn : 1 ≤ n) (α : ℂ) : (n : ℂ) ^ α ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (nat_cast_ne_zero_C hn)]; exact Complex.exp_ne_zero _

private lemma norm_cpow_nat_eq_rpow {n : ℕ} (hn : 1 ≤ n) (α : ℂ) :
    ‖(n : ℂ) ^ α‖ = (n : ℝ) ^ α.re := by
  simpa only [Complex.ofReal_natCast] using Complex.norm_natCast_cpow_of_pos (by omega : 0 < n) α

private lemma cpow_nat_succ_eq_mul {n : ℕ} (hn : 1 ≤ n) (α : ℂ) :
    ((n + 1 : ℕ) : ℂ) ^ α = (n : ℂ) ^ α * (1 + (n : ℂ)⁻¹) ^ α := by
  have hnC : (n : ℂ) ≠ 0 := nat_cast_ne_zero_C hn
  have hmul : ((n + 1 : ℕ) : ℂ) = (((n : ℝ) * (1 + (n : ℝ)⁻¹) : ℝ) : ℂ) := by
    push_cast; field_simp [hnC]
  rw [hmul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv]

private lemma tendsto_of_hasAllOrders_invNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) : Tendsto f atTop (𝓝 (c 0)) := by
  have h1 := hf 1; rw [hasPoincareExpansion_iff] at h1
  simp only [Finset.sum_range_one, invNatScale_apply, pow_zero, smul_eq_mul, one_mul] at h1
  have hinv : Tendsto (fun n : ℕ ↦ invNatScale 1 n) atTop (𝓝 (0 : ℂ)) := by
    have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine ht.congr fun n ↦ ?_
    simp only [invNatScale_apply, pow_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  simpa only [add_sub_cancel, add_zero] using
    (tendsto_const_nhds (x := c 0)).add (h1.trans_tendsto hinv)

private lemma tendsto_of_hasAllOrders_invSqrtNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invSqrtNatScale f c) :
    Tendsto f atTop (𝓝 (c 0)) := by
  have h1 := hf 1; rw [hasPoincareExpansion_iff] at h1
  simp only [Finset.sum_range_one, invSqrtNatScale_apply, pow_zero, smul_eq_mul, one_mul] at h1
  have hinv : Tendsto (fun n : ℕ ↦ invSqrtNatScale 1 n) atTop (𝓝 (0 : ℂ)) := by
    have ht : Tendsto (fun n : ℕ ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa only [invSqrtNatScale_apply, pow_one] using ht
  simpa only [add_sub_cancel, add_zero] using
    (tendsto_const_nhds (x := c 0)).add (h1.trans_tendsto hinv)

private lemma cross_weight_tendsto {w y₁ y₂ s₁ s₂ : ℕ → ℂ} {L r₂ : ℂ}
    (hL : L ≠ 0) (hr₂ : r₂ ≠ 0)
    (hcas : Tendsto (fun k : ℕ ↦ w k * casoratian y₁ y₂ (k + 1) / (y₁ (k + 1) * y₂ (k + 1)))
      atTop (𝓝 L))
    (hy₁ : Tendsto (fun k : ℕ ↦ y₁ k / s₁ k) atTop (𝓝 1))
    (hy₂ : Tendsto (fun k : ℕ ↦ y₂ k / s₂ k) atTop (𝓝 1))
    (hs₂_step : Tendsto (fun k : ℕ ↦ s₂ (k + 1) / s₂ k) atTop (𝓝 r₂))
    (hs₁ : ∀ᶠ k in atTop, s₁ k ≠ 0) (hs₂ : ∀ᶠ k in atTop, s₂ k ≠ 0)
    (hw : ∀ᶠ k in atTop, w k ≠ 0) (hW_ne : ∀ᶠ k in atTop, casoratian y₁ y₂ (k + 1) ≠ 0) :
    Tendsto (fun k : ℕ ↦ y₁ (k + 1) * s₂ k / (w k * casoratian y₁ y₂ (k + 1)))
      atTop (𝓝 ((r₂ * L)⁻¹)) := by
  have hprod := ((hcas.mul (hy₂.comp (tendsto_add_atTop_nat 1))).mul hs₂_step).inv₀
    (mul_ne_zero (mul_ne_zero hL one_ne_zero) hr₂)
  rw [mul_one, mul_comm L r₂] at hprod; refine hprod.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hs₁,
    (tendsto_add_atTop_nat 1).eventually hs₂, hs₂, hw,
    (tendsto_add_atTop_nat 1).eventually (hy₁.eventually_ne one_ne_zero),
    (tendsto_add_atTop_nat 1).eventually (hy₂.eventually_ne one_ne_zero), hW_ne] with k
    hs11 hs21 hs20 hwk hy11 hy21 hW0
  have hy1n : y₁ (k + 1) ≠ 0 := fun h0 ↦ hy11 (by simp [h0])
  have hy2n : y₂ (k + 1) ≠ 0 := fun h0 ↦ hy21 (by simp [h0])
  simp only [Function.comp_def]; field_simp [hs11, hs21, hs20, hwk, hy1n, hy2n, hW0]

private lemma variation_err_superpoly {y₁ y₂ s₁ s₂ α β : ℕ → ℂ}
    (hs₁ : ∀ᶠ n in atTop, s₁ n ≠ 0) (hs₂ : ∀ᶠ n in atTop, s₂ n ≠ 0)
    (hα : ∀ M : ℕ, (fun n ↦ α n - 1) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M))
    (hβ : ∀ M : ℕ, (fun n ↦ β n * (s₂ n / s₁ n)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M))
    (hy₁ : (fun n ↦ y₁ n / s₁ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hy₂ : (fun n ↦ y₂ n / s₂ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ M : ℕ, (fun n ↦ ((α n * y₁ n + β n * y₂ n) - y₁ n) / s₁ n) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := fun M ↦
  ((isBigO_superpoly_mul_one hα hy₁ M).add
    (isBigO_superpoly_mul_one hβ hy₂ M)).congr'
    (by filter_upwards [hs₁, hs₂] with n h1 h2; field_simp [h1, h2]; ring) EventuallyEq.rfl

private lemma extendFromTail_basis_props {A B : ℕ → ℂ} {N : ℕ} {u₁ u₂ : ℕ → ℂ}
    (hB_nz : ∀ n : ℕ, B n ≠ 0)
    (hu₁ : IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N u₁)
    (hu₂ : IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N u₂)
    (hnz : ∀ n ≥ N, u₁ n ≠ 0 ∧ u₂ n ≠ 0 ∧ casoratian u₁ u₂ n ≠ 0) :
    let x₁ := extendFromTail (fun n ↦ -A n) (fun n ↦ -B n) N u₁
    let x₂ := extendFromTail (fun n ↦ -A n) (fun n ↦ -B n) N u₂
    IsOrderTwoSol (fun n ↦ -A n) (fun n ↦ -B n) x₁ ∧
    IsOrderTwoSol (fun n ↦ -A n) (fun n ↦ -B n) x₂ ∧ casoratian x₁ x₂ 0 ≠ 0 ∧
    (∀ n ≥ N, x₁ n = u₁ n ∧ x₂ n = u₂ n ∧ casoratian x₁ x₂ n = casoratian u₁ u₂ n) ∧
    (∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0) := by
  intro x₁ x₂
  have hq : ∀ k < N, -B k ≠ 0 := fun k _ ↦ neg_ne_zero.mpr (hB_nz k)
  have hx₁ := isOrderTwoSol_extendFromTail hq hu₁; have hx₂ := isOrderTwoSol_extendFromTail hq hu₂
  have heq : ∀ n ≥ N, x₁ n = u₁ n ∧ x₂ n = u₂ n ∧ casoratian x₁ x₂ n = casoratian u₁ u₂ n := by
    intro n hn
    have h1 := extendFromTail_eq_of_le (fun k ↦ -A k) (fun k ↦ -B k) N u₁ hn
    have h2 := extendFromTail_eq_of_le (fun k ↦ -A k) (fun k ↦ -B k) N u₂ hn
    have h1s := extendFromTail_eq_of_le (fun k ↦ -A k) (fun k ↦ -B k) N u₁ (by omega : N ≤ n + 1)
    have h2s := extendFromTail_eq_of_le (fun k ↦ -A k) (fun k ↦ -B k) N u₂ (by omega : N ≤ n + 1)
    refine ⟨h1, h2, ?_⟩; dsimp only [x₁, x₂]; simp only [casoratian_apply, h1, h2, h1s, h2s]
  have hW0 : casoratian x₁ x₂ 0 ≠ 0 := by
    have hWN : casoratian x₁ x₂ N ≠ 0 := by rw [(heq N le_rfl).2.2]; exact (hnz N le_rfl).2.2
    rw [casoratian_eq_prod_of_isOrderTwoSol hx₁ hx₂ N] at hWN; exact right_ne_zero_of_mul hWN
  refine ⟨hx₁, hx₂, hW0, heq, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2, hw⟩ := heq n hn; rw [h1, h2, hw]; exact hnz n hn

private lemma eventually_basis_nonzero {x₁ x₂ s₁ s₂ w : ℕ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hs₁ : ∀ᶠ n in atTop, s₁ n ≠ 0) (hs₂ : ∀ᶠ n in atTop, s₂ n ≠ 0)
    (hx₁ : Tendsto (fun n ↦ x₁ n / s₁ n) atTop (𝓝 1))
    (hx₂ : Tendsto (fun n ↦ x₂ n / s₂ n) atTop (𝓝 1))
    (hcas : Tendsto (fun n ↦ w n * casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
      atTop (𝓝 L)) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0 := by
  have h1 : ∀ᶠ n in atTop, x₁ n ≠ 0 :=
    (hs₁.and (hx₁.eventually_ne one_ne_zero)).mono fun _ ⟨_, hl⟩ h0 ↦ hl (by simp [h0])
  have h2 : ∀ᶠ n in atTop, x₂ n ≠ 0 :=
    (hs₂.and (hx₂.eventually_ne one_ne_zero)).mono fun _ ⟨_, hl⟩ h0 ↦ hl (by simp [h0])
  have hW : ∀ᶠ n in atTop, casoratian x₁ x₂ n ≠ 0 := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hcas.eventually_ne hL)
    rw [eventually_atTop]; refine ⟨M + 1, fun n hn h0 ↦ ?_⟩
    rcases n with _ | m
    · omega
    · exact hM m (by omega) (by simp [h0])
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h1.and (h2.and hW))
  exact ⟨N₁, fun n hn ↦ hN₁ n hn⟩

private lemma sqrt_nat_isBigO_pow_one :
    (fun k : ℕ ↦ (Real.sqrt (k : ℝ) : ℂ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 1) :=
  isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity), pow_one, one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩⟩

private lemma casoratian_ansatz_scale_tendsto {w y₁ y₂ s₁ s₂ : ℕ → ℂ} {L : ℂ}
    (hcas : Tendsto (fun n ↦ w n * casoratian y₁ y₂ (n + 1) / (y₁ (n + 1) * y₂ (n + 1)))
      atTop (𝓝 L))
    (hy₁ : Tendsto (fun n ↦ y₁ n / s₁ n) atTop (𝓝 1))
    (hy₂ : Tendsto (fun n ↦ y₂ n / s₂ n) atTop (𝓝 1))
    (hs₁ : ∀ᶠ n in atTop, s₁ n ≠ 0) (hs₂ : ∀ᶠ n in atTop, s₂ n ≠ 0) :
    Tendsto (fun n ↦ w n * casoratian y₁ y₂ (n + 1) / (s₁ (n + 1) * s₂ (n + 1)))
      atTop (𝓝 L) := by
  have hmul := (hcas.mul (hy₁.comp (tendsto_add_atTop_nat 1))).mul
    (hy₂.comp (tendsto_add_atTop_nat 1))
  rw [mul_one, mul_one] at hmul; refine hmul.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hs₁,
    (tendsto_add_atTop_nat 1).eventually hs₂,
    (tendsto_add_atTop_nat 1).eventually (hy₁.eventually_ne one_ne_zero),
    (tendsto_add_atTop_nat 1).eventually (hy₂.eventually_ne one_ne_zero)] with n
    hs11 hs21 hy11 hy21
  have hy1n : y₁ (n + 1) ≠ 0 := fun h0 ↦ hy11 (by simp [h0])
  have hy2n : y₂ (n + 1) ≠ 0 := fun h0 ↦ hy21 (by simp [h0])
  simp only [Function.comp_def]; field_simp [hs11, hs21, hy1n, hy2n]

private lemma casoratian_sol_div_tendsto {w x₁ x₂ s₁ s₂ : ℕ → ℂ} {L : ℂ}
    (hWx_s : Tendsto (fun n ↦ w n * casoratian x₁ x₂ (n + 1) / (s₁ (n + 1) * s₂ (n + 1)))
      atTop (𝓝 L))
    (hx₁ : Tendsto (fun n ↦ x₁ n / s₁ n) atTop (𝓝 1))
    (hx₂ : Tendsto (fun n ↦ x₂ n / s₂ n) atTop (𝓝 1))
    (hs₁ : ∀ᶠ n in atTop, s₁ n ≠ 0) (hs₂ : ∀ᶠ n in atTop, s₂ n ≠ 0) :
    Tendsto (fun n ↦ w n * casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
      atTop (𝓝 L) := by
  have hdiv := hWx_s.div ((hx₁.comp (tendsto_add_atTop_nat 1)).mul
    (hx₂.comp (tendsto_add_atTop_nat 1))) (by norm_num : (1 : ℂ) * 1 ≠ 0)
  rw [one_mul, div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hs₁,
    (tendsto_add_atTop_nat 1).eventually hs₂,
    (tendsto_add_atTop_nat 1).eventually (hx₁.eventually_ne one_ne_zero),
    (tendsto_add_atTop_nat 1).eventually (hx₂.eventually_ne one_ne_zero)] with n
    hs11 hs21 hx11 hx21
  have hx1n : x₁ (n + 1) ≠ 0 := fun h0 ↦ hx11 (by simp [h0])
  have hx2n : x₂ (n + 1) ≠ 0 := fun h0 ↦ hx21 (by simp [h0])
  simp only [Function.comp_def, Pi.div_apply]; field_simp [hs11, hs21, hx1n, hx2n]

end SharedHelpers

/-! ### 3. Distinct Characteristic Roots -/

section DistinctRoots

private noncomputable def baDistinctScale (a b : ℕ → ℂ) (r : ℂ) (n : ℕ) : ℂ :=
  r ^ n * (n : ℂ) ^ baDistinctExp a b r

private lemma baDistinctAnsatz_div_scale (a b : ℕ → ℂ) {r : ℂ} (hr : r ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    baDistinctAnsatz a b r n / baDistinctScale a b r n =
      borelRittNat (baDistinctCoeff a b r) n := by
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
  have hna : (n : ℂ) ^ baDistinctExp a b r ≠ 0 := cpow_nat_ne_zero_C hn _
  dsimp only [baDistinctScale]; rw [baDistinctAnsatz_apply]; field_simp [hrn, hna]

/-- **Algebraic properties of distinct characteristic roots**: if `b 0 ≠ 0` and `r₁ ≠ r₂` satisfy
`r ^ 2 + a 0 * r + b 0 = 0`, then `r₁ ≠ 0`, `r₂ ≠ 0`, `r₁ + r₂ = -a 0`, `r₁ * r₂ = b 0`, and both
simple-root denominators `a 0 * r₁ + 2 * b 0` and `a 0 * r₂ + 2 * b 0` are nonzero. -/
theorem ba_distinct_char_props {a b : ℕ → ℂ} {r₁ r₂ : ℂ} (hb0 : b 0 ≠ 0)
    (hr₁ : r₁ ^ 2 + a 0 * r₁ + b 0 = 0) (hr₂ : r₂ ^ 2 + a 0 * r₂ + b 0 = 0)
    (hne : r₁ ≠ r₂) :
    r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₁ + r₂ = -a 0 ∧ r₁ * r₂ = b 0 ∧
      a 0 * r₁ + 2 * b 0 ≠ 0 ∧ a 0 * r₂ + 2 * b 0 ≠ 0 := by
  have hr₁0 : r₁ ≠ 0 := fun h0 ↦ hb0 (by rw [h0] at hr₁; linear_combination hr₁)
  have hr₂0 : r₂ ≠ 0 := fun h0 ↦ hb0 (by rw [h0] at hr₂; linear_combination hr₂)
  have hdiff : (r₁ - r₂) * (r₁ + r₂ + a 0) = 0 := by linear_combination hr₁ - hr₂
  have hsum : r₁ + r₂ = -a 0 := by
    have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hfac
  have hprod : r₁ * r₂ = b 0 := by linear_combination -hr₁ + r₁ * hsum
  have hden₁ : a 0 * r₁ + 2 * b 0 ≠ 0 := by
    rw [show a 0 * r₁ + 2 * b 0 = r₁ * (r₂ - r₁) by linear_combination r₁ * hsum - 2 * hprod]
    exact mul_ne_zero hr₁0 (sub_ne_zero.mpr hne.symm)
  have hden₂ : a 0 * r₂ + 2 * b 0 ≠ 0 := by
    rw [show a 0 * r₂ + 2 * b 0 = r₂ * (r₁ - r₂) by linear_combination r₂ * hsum - 2 * hprod]
    exact mul_ne_zero hr₂0 (sub_ne_zero.mpr hne)
  exact ⟨hr₁0, hr₂0, hsum, hprod, hden₁, hden₂⟩

private lemma distinct_scale_step_tendsto (a b : ℕ → ℂ) (r : ℂ) (hr : r ≠ 0) :
    Tendsto (fun n : ℕ ↦ baDistinctScale a b r (n + 1) / baDistinctScale a b r n)
      atTop (𝓝 r) := by
  have h1 : Tendsto (fun n : ℕ ↦ r * (1 + (n : ℂ)⁻¹) ^ (baDistinctExp a b r)) atTop (𝓝 r) := by
    simpa only [mul_one] using (tendsto_one_add_inv_cpow_atTop (baDistinctExp a b r)).const_mul r
  refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
  have hna : (n : ℂ) ^ baDistinctExp a b r ≠ 0 := cpow_nat_ne_zero_C hn _
  dsimp only [baDistinctScale]; rw [pow_succ', cpow_nat_succ_eq_mul hn]; field_simp [hrn, hna]

private lemma distinct_ansatz_setup {A B a b : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (hb0 : b 0 ≠ 0)
    (hr₁_char : r₁ ^ 2 + a 0 * r₁ + b 0 = 0) (hr₂_char : r₂ ^ 2 + a 0 * r₂ + b 0 = 0)
    (hr_ne : r₁ ≠ r₂) :
    let s₁ := baDistinctScale a b r₁
    let s₂ := baDistinctScale a b r₂
    let y₁ := baDistinctAnsatz a b r₁
    let y₂ := baDistinctAnsatz a b r₂
    (∀ᶠ k in atTop, s₁ k ≠ 0) ∧ (∀ᶠ k in atTop, s₂ k ≠ 0) ∧
    (∀ᶠ k in atTop, casoratian y₁ y₂ (k + 1) ≠ 0) ∧
    ((fun k ↦ y₁ k / s₁ k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ y₂ k / s₂ k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ s₁ (k + 1) / s₁ k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ s₂ (k + 1) / s₂ k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ y₁ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ y₂ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (∀ M : ℕ, (fun k ↦ (y₁ (k + 2) - (-A k) * y₁ (k + 1) - (-B k) * y₁ k) / s₁ k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) ∧
    (∀ M : ℕ, (fun k ↦ (y₂ (k + 2) - (-A k) * y₂ (k + 1) - (-B k) * y₂ k) / s₂ k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) := by
  intro s₁ s₂ y₁ y₂
  obtain ⟨hr₁, hr₂, _, _, hden₁, hden₂⟩ :=
    ba_distinct_char_props hb0 hr₁_char hr₂_char hr_ne
  have hs₁ : ∀ᶠ k in atTop, s₁ k ≠ 0 := (eventually_ge_atTop 1).mono fun k hk ↦
    mul_ne_zero (pow_ne_zero k hr₁) (cpow_nat_ne_zero_C hk _)
  have hs₂ : ∀ᶠ k in atTop, s₂ k ≠ 0 := (eventually_ge_atTop 1).mono fun k hk ↦
    mul_ne_zero (pow_ne_zero k hr₂) (cpow_nat_ne_zero_C hk _)
  have hy₁_tend : Tendsto (fun k ↦ y₁ k / s₁ k) atTop (𝓝 1) := by
    simpa only [baDistinctCoeff_zero] using
      (tendsto_borelRittNat_atTop (baDistinctCoeff a b r₁)).congr'
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baDistinctAnsatz_div_scale a b hr₁ hk).symm)
  have hy₂_tend : Tendsto (fun k ↦ y₂ k / s₂ k) atTop (𝓝 1) := by
    simpa only [baDistinctCoeff_zero] using
      (tendsto_borelRittNat_atTop (baDistinctCoeff a b r₂)).congr'
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baDistinctAnsatz_div_scale a b hr₂ hk).symm)
  have hcas := baDistinctAnsatz_casoratian_tendsto (a := a) (b := b) hr₁ hr₂
  have hW_ne : ∀ᶠ k in atTop, casoratian y₁ y₂ (k + 1) ≠ 0 := by
    filter_upwards [hcas.eventually_ne (sub_ne_zero.mpr hr_ne.symm)] with k hk h0
    dsimp only [y₁, y₂] at h0; rw [h0, zero_div] at hk; exact hk rfl
  have hcw₁₂ := cross_weight_tendsto (w := fun _ ↦ 1) (sub_ne_zero.mpr hr_ne.symm) hr₂
    (by simpa only [one_mul] using hcas) hy₁_tend hy₂_tend (distinct_scale_step_tendsto a b r₂ hr₂)
    hs₁ hs₂ (Eventually.of_forall fun _ ↦ one_ne_zero) hW_ne
  have hcas_swap : Tendsto (fun k : ℕ ↦ casoratian y₂ y₁ (k + 1) / (y₂ (k + 1) * y₁ (k + 1)))
      atTop (𝓝 (r₁ - r₂)) := by
    have hneg := hcas.neg; rw [neg_sub] at hneg; refine hneg.congr fun k ↦ ?_
    dsimp only [y₁, y₂]; rw [casoratian_antisymm (baDistinctAnsatz a b r₂), mul_comm, neg_div]
  have hcw₂₁_raw := cross_weight_tendsto (w := fun _ ↦ 1) (sub_ne_zero.mpr hr_ne) hr₁
    (by simpa only [one_mul] using hcas_swap) hy₂_tend hy₁_tend
    (distinct_scale_step_tendsto a b r₁ hr₁) hs₂ hs₁ (Eventually.of_forall fun _ ↦ one_ne_zero)
    (hW_ne.mono fun k hk ↦ by rw [casoratian_antisymm]; exact neg_ne_zero.mpr hk)
  have hcw₂₁ : Tendsto (fun k ↦ y₂ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1))
      atTop (𝓝 (-(r₁ * (r₁ - r₂))⁻¹)) := by
    refine hcw₂₁_raw.neg.congr fun k ↦ ?_
    rw [one_mul, casoratian_antisymm y₂ y₁, div_neg, neg_neg]
  exact ⟨hs₁, hs₂, hW_ne, hy₁_tend.isBigO_one ℝ, hy₂_tend.isBigO_one ℝ,
    (distinct_scale_step_tendsto a b r₁ hr₁).isBigO_one ℝ,
    (distinct_scale_step_tendsto a b r₂ hr₂).isBigO_one ℝ,
    (show Tendsto (fun k ↦ y₁ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1))
      atTop (𝓝 ((r₂ * (r₂ - r₁))⁻¹)) by simpa only [one_mul] using hcw₁₂).isBigO_one ℝ,
    hcw₂₁.isBigO_one ℝ,
    fun M ↦ (baDistinctAnsatz_residual_isBigO hr₁ hr₁_char hden₁ hA hB M).congr_left fun k ↦ by
      dsimp only [y₁, s₁, baDistinctScale]; ring,
    fun M ↦ (baDistinctAnsatz_residual_isBigO hr₂ hr₂_char hden₂ hA hB M).congr_left fun k ↦ by
      dsimp only [y₂, s₂, baDistinctScale]; ring⟩

private lemma norm_baDistinctScale_div_eq_rpow {a b : ℕ → ℂ} {r₁ r₂ : ℂ} (hr₂ : r₂ ≠ 0)
    (hnorm : ‖r₁‖ = ‖r₂‖) {k : ℕ} (hk : 1 ≤ k) :
    ‖baDistinctScale a b r₁ k / baDistinctScale a b r₂ k‖ =
      ‖(k : ℂ) ^ (baDistinctExp a b r₁ - baDistinctExp a b r₂)‖ := by
  dsimp only [baDistinctScale]
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hnorm, norm_cpow_nat_eq_rpow hk,
    norm_cpow_nat_eq_rpow hk, mul_div_mul_left _ _ (pow_ne_zero k (norm_ne_zero_iff.mpr hr₂)),
    norm_cpow_nat_eq_rpow hk, Complex.sub_re, Real.rpow_sub (nat_cast_pos hk)]

private lemma one_isBigO_pow_nat (D : ℕ) :
    (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D) :=
  isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ by
    simpa using one_le_pow₀ (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk) (n := D)⟩

private lemma exists_birkhoff_adams_distinct_norm_le {A B a b : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (hb0 : b 0 ≠ 0)
    (hr₁_char : r₁ ^ 2 + a 0 * r₁ + b 0 = 0) (hr₂_char : r₂ ^ 2 + a 0 * r₂ + b 0 = 0)
    (hr_ne : r₁ ≠ r₂) (hle : ‖r₁‖ ≤ ‖r₂‖) :
    ∃ (N : ℕ) (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N x₁ ∧
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N x₂ ∧
      (∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₁ n / (r₁ ^ n * (n : ℂ) ^ baDistinctExp a b r₁)) (baDistinctCoeff a b r₁) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₂ n / (r₂ ^ n * (n : ℂ) ^ baDistinctExp a b r₂)) (baDistinctCoeff a b r₂) ∧
      Tendsto (fun n ↦ casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
        atTop (𝓝 (r₂ - r₁)) := by
  let s₁ := baDistinctScale a b r₁; let s₂ := baDistinctScale a b r₂
  let y₁ := baDistinctAnsatz a b r₁; let y₂ := baDistinctAnsatz a b r₂
  obtain ⟨hr₁, hr₂, _, _, _, _⟩ := ba_distinct_char_props hb0 hr₁_char hr₂_char hr_ne
  obtain ⟨hs₁, hs₂, hW_ne, hy₁_O1, hy₂_O1, hs₁_O1, hs₂_O1, hcw₁₂, hcw₂₁, hR₁, hR₂⟩ :=
    distinct_ansatz_setup hA hB hb0 hr₁_char hr₂_char hr_ne
  let D : ℕ := Nat.ceil |(baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re|
  have hD : |(baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re| ≤ (D : ℝ) := Nat.le_ceil _
  have hpair : ∃ (N₀ : ℕ) (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N₀ x₁ ∧
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N₀ x₂ ∧
      (∀ M : ℕ, (fun n ↦ (x₁ n - y₁ n) / s₁ n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) ∧
      (∀ M : ℕ, (fun n ↦ (x₂ n - y₂ n) / s₂ n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) := by
    rcases eq_or_lt_of_le hle with hnorm | hlt
    · have hs₁s₂_O : (fun k ↦ s₁ k / s₂ k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D) := by
        have hre : (baDistinctExp a b r₁ - baDistinctExp a b r₂).re ≤ (D : ℝ) := by
          simp only [Complex.sub_re]; exact (le_abs_self _).trans hD
        exact isBigO_norm_left.mp ((isBigO_norm_left.mpr (isBigO_cpow_nat_le hre)).congr'
          ((eventually_ge_atTop 1).mono fun _ hk ↦
            (norm_baDistinctScale_div_eq_rpow (a := a) (b := b) hr₂ hnorm hk).symm)
          EventuallyEq.rfl)
      have hs₂s₁_O : (fun k ↦ s₂ k / s₁ k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D) := by
        have hre : (baDistinctExp a b r₂ - baDistinctExp a b r₁).re ≤ (D : ℝ) := by
          simp only [Complex.sub_re]; rw [← abs_neg, neg_sub] at hD; exact (le_abs_self _).trans hD
        exact isBigO_norm_left.mp ((isBigO_norm_left.mpr (isBigO_cpow_nat_le hre)).congr'
          ((eventually_ge_atTop 1).mono fun _ hk ↦
            (norm_baDistinctScale_div_eq_rpow (a := a) (b := b) hr₁ hnorm.symm hk).symm)
          EventuallyEq.rfl)
      have hs₁s₁_O : (fun k ↦ y₁ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ D) := by
        have hm := hcw₁₂.mul hs₁s₂_O
        rw [show (fun k : ℕ ↦ (1 : ℝ) * (k : ℝ) ^ D) = (fun k : ℕ ↦ (k : ℝ) ^ D) by ext; ring] at hm
        refine hm.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) EventuallyEq.rfl
        have hsk₂ : s₂ k ≠ 0 := mul_ne_zero (pow_ne_zero k hr₂) (cpow_nat_ne_zero_C hk _)
        field_simp [hsk₂]; dsimp only [s₁, s₂]; ring
      have hs₂s₂_O : (fun k ↦ y₂ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ D) := by
        have hm := hcw₂₁.mul hs₂s₁_O
        rw [show (fun k : ℕ ↦ (1 : ℝ) * (k : ℝ) ^ D) = (fun k : ℕ ↦ (k : ℝ) ^ D) by ext; ring] at hm
        refine hm.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) EventuallyEq.rfl
        have hsk₁ : s₁ k ≠ 0 := mul_ne_zero (pow_ne_zero k hr₁) (cpow_nat_ne_zero_C hk _)
        field_simp [hsk₁]; dsimp only [s₁, s₂]; ring
      obtain ⟨N₁, _, _, hx₁_sol, hα₁, hβ₁⟩ :=
        exists_variation_backward (a₀ := (1 : ℂ)) (b₀ := (0 : ℂ)) (D := D) hW_ne hs₁ hs₂
          hs₁s₁_O (hcw₁₂.trans (one_isBigO_pow_nat D)) (hcw₂₁.trans (one_isBigO_pow_nat D))
          hs₂s₂_O hR₁ hR₂
      obtain ⟨N₂, _, _, hx₂_sol, hα₂, hβ₂⟩ :=
        exists_variation_backward (a₀ := (0 : ℂ)) (b₀ := (1 : ℂ)) (D := D) hW_ne hs₁ hs₂
          hs₁s₁_O (hcw₁₂.trans (one_isBigO_pow_nat D)) (hcw₂₁.trans (one_isBigO_pow_nat D))
          hs₂s₂_O hR₁ hR₂
      exact ⟨max N₁ N₂, _, _, hx₁_sol.mono (le_max_left _ _), hx₂_sol.mono (le_max_right _ _),
        variation_err_superpoly hs₁ hs₂ hα₁
          (fun K ↦ isBigO_superpoly_mul_pow (fun L ↦ by simpa using hβ₁ L) hs₂s₁_O K)
          hy₁_O1 hy₂_O1,
        fun M ↦ ((variation_err_superpoly hs₂ hs₁ hβ₂
          (fun K ↦ isBigO_superpoly_mul_pow (fun L ↦ by simpa using hα₂ L) hs₁s₂_O K)
          hy₂_O1 hy₁_O1) M).congr_left fun n ↦ by ring⟩
    · let q₀ : ℝ := ‖r₁‖ / ‖r₂‖
      have hq0 : 0 ≤ q₀ := div_nonneg (norm_nonneg _) (norm_nonneg _)
      have hq1 : q₀ < 1 := (div_lt_one (norm_pos_iff.mpr hr₂)).mpr hlt
      have hnorm_bounds : ∀ m : ℕ, 1 ≤ m →
          ‖s₁ m / s₂ m‖ ≤ q₀ ^ m * (m : ℝ) ^ D ∧ ‖s₂ m / s₁ m‖ ≤ (q₀ ^ m)⁻¹ * (m : ℝ) ^ D := by
        intro m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := nat_cast_pos hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hnorm_eq : ‖s₁ m / s₂ m‖ =
            q₀ ^ m * (m : ℝ) ^ ((baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re) := by
          dsimp only [s₁, s₂, baDistinctScale, q₀]
          rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_cpow_nat_eq_rpow hm,
            norm_cpow_nat_eq_rpow hm, div_pow, Real.rpow_sub hm_pos]; ring
        have hup : (m : ℝ) ^ ((baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re) ≤
            (m : ℝ) ^ D := by
          simpa only [Real.rpow_natCast] using
            Real.rpow_le_rpow_of_exponent_le hm1 ((le_abs_self _).trans hD)
        have hlo : ((m : ℝ) ^ D)⁻¹ ≤
            (m : ℝ) ^ ((baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re) := by
          have h1 := Real.rpow_le_rpow_of_exponent_le hm1
            (show -(D : ℝ) ≤ (baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re by
              have := neg_abs_le ((baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re); linarith)
          simpa only [Real.rpow_neg hm_pos.le, Real.rpow_natCast] using h1
        refine ⟨by rw [hnorm_eq]; exact mul_le_mul_of_nonneg_left hup (pow_nonneg hq0 m), ?_⟩
        have hs_pos : 0 < ‖s₁ m / s₂ m‖ := norm_pos_iff.mpr (div_ne_zero
          (mul_ne_zero (pow_ne_zero m hr₁) (cpow_nat_ne_zero_C hm _))
          (mul_ne_zero (pow_ne_zero m hr₂) (cpow_nat_ne_zero_C hm _)))
        have hqpos : 0 < q₀ ^ m * ((m : ℝ) ^ D)⁻¹ := by
          by_cases hqz : q₀ = 0
          · exfalso; have hr10 : r₁ = 0 := norm_eq_zero.mp
              ((div_eq_zero_iff.mp hqz).resolve_right (norm_ne_zero_iff.mpr hr₂))
            simp [s₁, baDistinctScale, hr10, show m ≠ 0 by omega] at hs_pos
          · have : 0 < q₀ := lt_of_le_of_ne hq0 (Ne.symm hqz); positivity
        rw [show ‖s₂ m / s₁ m‖ = (‖s₁ m / s₂ m‖)⁻¹ by rw [← norm_inv, inv_div]]
        calc (‖s₁ m / s₂ m‖)⁻¹
            ≤ (q₀ ^ m * ((m : ℝ) ^ D)⁻¹)⁻¹ := inv_anti₀ hqpos
              (by rw [hnorm_eq]; exact mul_le_mul_of_nonneg_left hlo (pow_nonneg hq0 m))
          _ = (q₀ ^ m)⁻¹ * (m : ℝ) ^ D := by rw [mul_inv, inv_inv]
      have hcross : ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j →
          ‖(s₁ i / s₂ i) * (s₂ j / s₁ j)‖ ≤ (q₀ ^ i * (q₀ ^ j)⁻¹) * ((i : ℝ) ^ D * (j : ℝ) ^ D) :=
        fun i j hi hj ↦ by
          rw [norm_mul]; exact (mul_le_mul (hnorm_bounds i hi).1 (hnorm_bounds j hj).2
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hq_le_one : ∀ (i j : ℕ), j ≤ i → q₀ ^ i * (q₀ ^ j)⁻¹ ≤ 1 := fun i j hji ↦ by
        conv_lhs => rw [show i = j + (i - j) by omega, pow_add]
        by_cases hqz : q₀ ^ j = 0
        · simp [hqz]
        · calc q₀ ^ j * q₀ ^ (i - j) * (q₀ ^ j)⁻¹ = q₀ ^ (i - j) := by field_simp [hqz]
            _ ≤ 1 := pow_le_one₀ hq0 hq1.le
      have hbound_le : ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j → j ≤ i →
          ‖(s₁ i / s₂ i) * (s₂ j / s₁ j)‖ ≤ 1 * (i : ℝ) ^ (2 * D) := fun i j hi hj hji ↦ by
        calc ‖(s₁ i / s₂ i) * (s₂ j / s₁ j)‖
            ≤ (q₀ ^ i * (q₀ ^ j)⁻¹) * ((i : ℝ) ^ D * (j : ℝ) ^ D) := hcross i j hi hj
          _ ≤ 1 * ((i : ℝ) ^ D * (i : ℝ) ^ D) := by gcongr; exact hq_le_one i j hji
          _ = 1 * (i : ℝ) ^ (2 * D) := by rw [two_mul, pow_add]
      have hlow_dom : ∀ M : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, 1 ≤ k → k < n / 2 →
          ‖(s₁ n / s₂ n) * (s₂ k / s₁ k)‖ ≤ C * ((n : ℝ)⁻¹) ^ M := by
        intro M; let q2 : ℝ := Real.sqrt q₀
        have hq2_nn : 0 ≤ q2 := Real.sqrt_nonneg q₀
        have hq2_lt : q2 < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hq1)
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          ((tendsto_pow_nat_mul_rpow_zero hq2_nn hq2_lt (M + 2 * D)).eventually
            (eventually_lt_nhds zero_lt_one))
        refine ⟨1, max N₁ 2, fun n hn k hk1 hkn ↦ ?_⟩
        have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := nat_cast_pos (by omega)
        have hq_nk : q₀ ^ n * (q₀ ^ k)⁻¹ ≤ q2 ^ n := by
          conv_lhs => rw [show n = k + (n - k) by omega, pow_add]
          by_cases hqz : q₀ ^ k = 0
          · simp only [hqz, zero_mul]; positivity
          · have h1 : q₀ ^ k * q₀ ^ (n - k) * (q₀ ^ k)⁻¹ = q₀ ^ (n - k) := by field_simp [hqz]
            rw [h1, show q₀ = q2 ^ 2 from (Real.sq_sqrt hq0).symm, ← pow_mul]
            exact pow_le_pow_of_le_one hq2_nn hq2_lt.le (by omega)
        have hsmall : (n : ℝ) ^ (M + 2 * D) * q2 ^ n ≤ 1 := le_of_lt (by
          simpa only [Real.norm_of_nonneg (show 0 ≤ (n : ℝ) ^ (M + 2 * D) * q2 ^ n by positivity)]
            using hN₁ n (le_trans (le_max_left _ _) hn))
        calc ‖(s₁ n / s₂ n) * (s₂ k / s₁ k)‖
            ≤ (q₀ ^ n * (q₀ ^ k)⁻¹) * ((n : ℝ) ^ D * (k : ℝ) ^ D) := hcross n k (by omega) hk1
          _ ≤ q2 ^ n * ((n : ℝ) ^ D * (n : ℝ) ^ D) := by gcongr; exact_mod_cast (by omega : k ≤ n)
          _ = ((n : ℝ) ^ (M + 2 * D) * q2 ^ n) * ((n : ℝ)⁻¹) ^ M := by
              rw [show M + 2 * D = M + (D + D) by omega, pow_add, pow_add, inv_pow]
              field_simp [hn_pos.ne']
          _ ≤ 1 * ((n : ℝ)⁻¹) ^ M := by gcongr
      obtain ⟨N₁, _, _, hx₁_sol, hα₁, hβ₁⟩ :=
        exists_variation_subdominant (D := 2 * D) hW_ne hs₁ hs₂
          (hcw₁₂.trans (one_isBigO_pow_nat (2 * D))) (hcw₂₁.trans (one_isBigO_pow_nat (2 * D)))
          ⟨1, 1, fun n hn k hnk ↦ by rw [mul_comm]; exact hbound_le k n (le_trans hn hnk) hn hnk⟩
          hR₁ hR₂
      obtain ⟨N₂, _, _, hx₂_sol, hα₂, hβ₂⟩ :=
        exists_variation_dominant (D := 2 * D) hW_ne hs₁ hs₂
          (hcw₁₂.trans (one_isBigO_pow_nat (2 * D))) (hcw₂₁.trans (one_isBigO_pow_nat (2 * D)))
          hlow_dom
          ⟨1, 2, fun n hn k hk_lo hk_hi ↦ hbound_le n k (by omega) (by omega) hk_hi.le⟩
          hR₁ hR₂
      exact ⟨max N₁ N₂, _, _, hx₁_sol.mono (le_max_left _ _), hx₂_sol.mono (le_max_right _ _),
        variation_err_superpoly hs₁ hs₂ hα₁ hβ₁ hy₁_O1 hy₂_O1,
        fun M ↦ ((variation_err_superpoly hs₂ hs₁ hβ₂ hα₂ hy₂_O1 hy₁_O1) M).congr_left
          fun n ↦ by ring⟩
  obtain ⟨N₀, x₁, x₂, hx₁, hx₂, he₁, he₂⟩ := hpair
  have hexp₁ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ x₁ n / s₁ n) (baDistinctCoeff a b r₁) :=
    hasAllOrders_add_superpoly_invNat (g := fun n ↦ y₁ n / s₁ n)
      ((hasAllOrdersPoincareExpansion_borelRittNat (baDistinctCoeff a b r₁)).congr_left
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baDistinctAnsatz_div_scale a b hr₁ hk).symm))
      (fun M ↦ (he₁ M).congr_left fun n ↦ sub_div _ _ _)
  have hexp₂ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ x₂ n / s₂ n) (baDistinctCoeff a b r₂) :=
    hasAllOrders_add_superpoly_invNat (g := fun n ↦ y₂ n / s₂ n)
      ((hasAllOrdersPoincareExpansion_borelRittNat (baDistinctCoeff a b r₂)).congr_left
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baDistinctAnsatz_div_scale a b hr₂ hk).symm))
      (fun M ↦ (he₂ M).congr_left fun n ↦ sub_div _ _ _)
  have hx₁_lim : Tendsto (fun n ↦ x₁ n / s₁ n) atTop (𝓝 1) := by
    simpa only [baDistinctCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₁
  have hx₂_lim : Tendsto (fun n ↦ x₂ n / s₂ n) atTop (𝓝 1) := by
    simpa only [baDistinctCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₂
  have hy₁_tend : Tendsto (fun k ↦ y₁ k / s₁ k) atTop (𝓝 1) := by
    simpa only [baDistinctCoeff_zero] using
      (tendsto_borelRittNat_atTop (baDistinctCoeff a b r₁)).congr'
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baDistinctAnsatz_div_scale a b hr₁ hk).symm)
  have hy₂_tend : Tendsto (fun k ↦ y₂ k / s₂ k) atTop (𝓝 1) := by
    simpa only [baDistinctCoeff_zero] using
      (tendsto_borelRittNat_atTop (baDistinctCoeff a b r₂)).congr'
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baDistinctAnsatz_div_scale a b hr₂ hk).symm)
  have hWy_lim := casoratian_ansatz_scale_tendsto (w := fun _ ↦ 1)
    (by simpa only [one_mul] using baDistinctAnsatz_casoratian_tendsto (a := a) (b := b) hr₁ hr₂)
    hy₁_tend hy₂_tend hs₁ hs₂
  have hWx_s := casoratian_perturb_tendsto (D := 0) hWy_lim
    (by simpa only [pow_zero] using (tendsto_const_nhds (x := (1 : ℂ))).isBigO_one ℝ)
    hs₁ hs₂ hy₁_O1 hy₂_O1 hs₁_O1 hs₂_O1 he₁ he₂
  have hWx_lim : Tendsto (fun n ↦ casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
      atTop (𝓝 (r₂ - r₁)) := by
    simpa only [one_mul] using casoratian_sol_div_tendsto hWx_s hx₁_lim hx₂_lim hs₁ hs₂
  obtain ⟨N₁, hN₁⟩ := eventually_basis_nonzero (w := fun _ ↦ 1) (sub_ne_zero.mpr hr_ne.symm)
    hs₁ hs₂ hx₁_lim hx₂_lim (by simpa only [one_mul] using hWx_lim)
  exact ⟨max N₀ N₁, x₁, x₂, hx₁.mono (le_max_left _ _), hx₂.mono (le_max_left _ _),
    fun n hn ↦ hN₁ n (le_trans (le_max_right _ _) hn), hexp₁, hexp₂, hWx_lim⟩

/-- **Birkhoff–Adams distinct-root theorem (tail analytic realization)**: if `A, B` admit
all-orders `invNatScale` Poincaré expansions with formal coefficients `a, b`, `b 0 ≠ 0`, and
`r₁ ≠ r₂` are distinct roots of `r ^ 2 + a 0 * r + b 0 = 0`, then there exist `N` and tail
solutions `x₁, x₂` of `y (n + 2) + A n * y (n + 1) + B n * y n = 0` from `N` realizing the
formal `baDistinctAnsatz` series up to all-orders Poincaré expansions and satisfying
`casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)) → r₂ - r₁`. -/
theorem exists_birkhoff_adams_distinct {A B a b : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (hb0 : b 0 ≠ 0)
    (hr₁_char : r₁ ^ 2 + a 0 * r₁ + b 0 = 0) (hr₂_char : r₂ ^ 2 + a 0 * r₂ + b 0 = 0)
    (hr_ne : r₁ ≠ r₂) :
    ∃ (N : ℕ) (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N x₁ ∧
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N x₂ ∧
      (∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₁ n / (r₁ ^ n * (n : ℂ) ^ baDistinctExp a b r₁)) (baDistinctCoeff a b r₁) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₂ n / (r₂ ^ n * (n : ℂ) ^ baDistinctExp a b r₂)) (baDistinctCoeff a b r₂) ∧
      Tendsto (fun n ↦ casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
        atTop (𝓝 (r₂ - r₁)) := by
  rcases le_total ‖r₁‖ ‖r₂‖ with hle | hge
  · exact exists_birkhoff_adams_distinct_norm_le hA hB hb0 hr₁_char hr₂_char hr_ne hle
  · obtain ⟨N, x₂, x₁, hx₂, hx₁, hnz, hexp₂, hexp₁, hcas⟩ :=
      exists_birkhoff_adams_distinct_norm_le hA hB hb0 hr₂_char hr₁_char hr_ne.symm hge
    refine ⟨N, x₁, x₂, hx₁, hx₂, fun n hn ↦ ?_, hexp₁, hexp₂, ?_⟩
    · obtain ⟨h2, h1, hw⟩ := hnz n hn
      exact ⟨h1, h2, by rw [casoratian_antisymm]; exact neg_ne_zero.mpr hw⟩
    · have hneg := hcas.neg; rw [neg_sub] at hneg; refine hneg.congr fun n ↦ ?_
      rw [casoratian_antisymm x₁ x₂, mul_comm (x₁ (n + 1)) (x₂ (n + 1)), neg_div]

/-- **Birkhoff–Adams distinct-root theorem (global basis and subdominant minimality)**: under
the hypotheses of `exists_birkhoff_adams_distinct` together with `∀ n, B n ≠ 0`, the tail basis
extends to global solutions `(x₁, x₂)` with `casoratian x₁ x₂ 0 ≠ 0`; moreover, when
`‖r₁‖ < ‖r₂‖` or `‖r₁‖ = ‖r₂‖ ∧ (baDistinctExp a b r₁).re < (baDistinctExp a b r₂).re`,
`x₁ / x₂ → 0` and `x₁` is a minimal solution. -/
theorem exists_birkhoff_adams_distinct_global {A B a b : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (hB_nz : ∀ n : ℕ, B n ≠ 0) (hb0 : b 0 ≠ 0)
    (hr₁_char : r₁ ^ 2 + a 0 * r₁ + b 0 = 0) (hr₂_char : r₂ ^ 2 + a 0 * r₂ + b 0 = 0)
    (hr_ne : r₁ ≠ r₂) :
    ∃ (N : ℕ) (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSol (fun n ↦ -A n) (fun n ↦ -B n) x₁ ∧
      IsOrderTwoSol (fun n ↦ -A n) (fun n ↦ -B n) x₂ ∧
      casoratian x₁ x₂ 0 ≠ 0 ∧
      (∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₁ n / (r₁ ^ n * (n : ℂ) ^ baDistinctExp a b r₁)) (baDistinctCoeff a b r₁) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₂ n / (r₂ ^ n * (n : ℂ) ^ baDistinctExp a b r₂)) (baDistinctCoeff a b r₂) ∧
      Tendsto (fun n ↦ casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
        atTop (𝓝 (r₂ - r₁)) ∧
      ((‖r₁‖ < ‖r₂‖ ∨ (‖r₁‖ = ‖r₂‖ ∧ (baDistinctExp a b r₁).re < (baDistinctExp a b r₂).re)) →
        Tendsto (fun n ↦ x₁ n / x₂ n) atTop (𝓝 0) ∧
          IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) x₁) := by
  obtain ⟨N, u₁, u₂, hu₁, hu₂, hnz, hexp₁, hexp₂, hcas⟩ :=
    exists_birkhoff_adams_distinct hA hB hb0 hr₁_char hr₂_char hr_ne
  let x₁ := extendFromTail (fun n ↦ -A n) (fun n ↦ -B n) N u₁
  let x₂ := extendFromTail (fun n ↦ -A n) (fun n ↦ -B n) N u₂
  obtain ⟨hx₁_sol, hx₂_sol, hW0, heq, hnz'⟩ := extendFromTail_basis_props hB_nz hu₁ hu₂ hnz
  have hexp₁' : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ x₁ n / baDistinctScale a b r₁ n) (baDistinctCoeff a b r₁) :=
    hexp₁.congr_left ((eventually_ge_atTop N).mono fun n hn ↦ by
      dsimp only [x₁, baDistinctScale]; rw [(heq n hn).1])
  have hexp₂' : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ x₂ n / baDistinctScale a b r₂ n) (baDistinctCoeff a b r₂) :=
    hexp₂.congr_left ((eventually_ge_atTop N).mono fun n hn ↦ by
      dsimp only [x₂, baDistinctScale]; rw [(heq n hn).2.1])
  have hcas' : Tendsto (fun n ↦ casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
      atTop (𝓝 (r₂ - r₁)) :=
    hcas.congr' ((eventually_ge_atTop N).mono fun n hn ↦ by
      dsimp only [x₁, x₂]; rw [(heq (n + 1) (by omega)).2.2, (heq (n + 1) (by omega)).1,
        (heq (n + 1) (by omega)).2.1])
  refine ⟨N, x₁, x₂, hx₁_sol, hx₂_sol, hW0, hnz', hexp₁', hexp₂', hcas', fun hdom ↦ ?_⟩
  obtain ⟨hr₁, hr₂, _, _, _, _⟩ := ba_distinct_char_props hb0 hr₁_char hr₂_char hr_ne
  have hx₁_lim : Tendsto (fun n ↦ x₁ n / baDistinctScale a b r₁ n) atTop (𝓝 1) := by
    simpa only [baDistinctCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₁'
  have hx₂_lim : Tendsto (fun n ↦ x₂ n / baDistinctScale a b r₂ n) atTop (𝓝 1) := by
    simpa only [baDistinctCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₂'
  have hscale_lim : Tendsto (fun n : ℕ ↦
      baDistinctScale a b r₁ n / baDistinctScale a b r₂ n) atTop (𝓝 0) := by
    rcases hdom with hlt | ⟨heq_n, hαlt⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      let K : ℕ := Nat.ceil (max ((baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re) 0)
      have hK : (baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re ≤ (K : ℝ) :=
        (le_max_left _ _).trans (Nat.le_ceil _)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_pow_nat_mul_rpow_zero (div_nonneg (norm_nonneg _) (norm_nonneg _))
          ((div_lt_one (norm_pos_iff.mpr hr₂)).mpr hlt) K)
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [baDistinctScale]; rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
        norm_cpow_nat_eq_rpow hn, norm_cpow_nat_eq_rpow hn]
      calc (‖r₁‖ ^ n * (n : ℝ) ^ (baDistinctExp a b r₁).re) /
            (‖r₂‖ ^ n * (n : ℝ) ^ (baDistinctExp a b r₂).re)
          = (n : ℝ) ^ ((baDistinctExp a b r₁).re - (baDistinctExp a b r₂).re) *
            (‖r₁‖ / ‖r₂‖) ^ n := by rw [div_pow, Real.rpow_sub (nat_cast_pos hn)]; ring
        _ ≤ (n : ℝ) ^ K * (‖r₁‖ / ‖r₂‖) ^ n := by
            gcongr; simpa only [Real.rpow_natCast] using
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hK
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre_neg : (baDistinctExp a b r₁ - baDistinctExp a b r₂).re < 0 := by
        simpa only [Complex.sub_re, sub_lt_zero] using hαlt
      have h0 : Tendsto (fun n : ℕ ↦ ‖(n : ℂ) ^ (baDistinctExp a b r₁ - baDistinctExp a b r₂)‖)
          atTop (𝓝 0) := by simpa only [norm_zero] using (tendsto_rpow_zero_of_re_neg hre_neg).norm
      exact h0.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
        (norm_baDistinctScale_div_eq_rpow (a := a) (b := b) hr₂ heq_n hn).symm)
  have hdiv_lim : Tendsto (fun n ↦ x₁ n / x₂ n) atTop (𝓝 0) := by
    have h0 := (hx₁_lim.div hx₂_lim one_ne_zero).mul hscale_lim; rw [div_one, one_mul] at h0
    refine h0.congr' ((eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hs₁n : baDistinctScale a b r₁ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero n hr₁) (cpow_nat_ne_zero_C hn1 _)
    have hs₂n : baDistinctScale a b r₂ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero n hr₂) (cpow_nat_ne_zero_C hn1 _)
    have hx₂n : x₂ n ≠ 0 := (hnz' n (le_trans (le_max_left _ _) hn)).2.1
    simp only [Pi.div_apply]; field_simp [hs₁n, hs₂n, hx₂n]
  exact ⟨hdiv_lim, isMinimalSol_of_tendsto_div_zero hx₁_sol hx₂_sol
    ⟨N, (hnz' N le_rfl).1⟩ ((eventually_ge_atTop N).mono fun n hn ↦ (hnz' n hn).2.1) hdiv_lim⟩

/-- **Equimodular equal-exponent non-minimality**: when `‖r₁‖ = ‖r₂‖`,
`(baDistinctExp a b r₁).re = (baDistinctExp a b r₂).re`, `r₁ ≠ r₂`, and `∀ n, B n ≠ 0`, the
difference equation `y (n + 2) + A n * y (n + 1) + B n * y n = 0` admits no minimal solution over
`ℂ`. -/
theorem not_exists_isMinimalSol_of_birkhoff_adams_distinct_equimodular {A B a b : ℕ → ℂ}
    {r₁ r₂ : ℂ} (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (hB_nz : ∀ n : ℕ, B n ≠ 0) (hb0 : b 0 ≠ 0)
    (hr₁_char : r₁ ^ 2 + a 0 * r₁ + b 0 = 0) (hr₂_char : r₂ ^ 2 + a 0 * r₂ + b 0 = 0)
    (hr_ne : r₁ ≠ r₂) (heq_norm : ‖r₁‖ = ‖r₂‖)
    (heq_re : (baDistinctExp a b r₁).re = (baDistinctExp a b r₂).re) :
    ¬ ∃ ψ : ℕ → ℂ, IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) ψ := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨N, x₁, x₂, hx₁, hx₂, hW0, hnz, hexp₁, hexp₂, _, _⟩ :=
    exists_birkhoff_adams_distinct_global hA hB hB_nz hb0 hr₁_char hr₂_char hr_ne
  obtain ⟨hr₁, hr₂, _, _, _, _⟩ := ba_distinct_char_props hb0 hr₁_char hr₂_char hr_ne
  obtain ⟨c₁, c₂, hψ_comb⟩ := exists_linear_comb_of_casoratian_zero_ne_zero hx₁ hx₂ hW0 hψ.1
  have hnot_both : ¬ (c₁ = 0 ∧ c₂ = 0) := by
    rintro ⟨rfl, rfl⟩; obtain ⟨n₀, hn₀⟩ := hψ.exists_ne_zero; apply hn₀; rw [hψ_comb]; simp
  have hx₁_lim : Tendsto (fun n ↦ x₁ n / baDistinctScale a b r₁ n) atTop (𝓝 1) := by
    dsimp only [baDistinctScale]
    simpa only [baDistinctCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₁
  have hx₂_lim : Tendsto (fun n ↦ x₂ n / baDistinctScale a b r₂ n) atTop (𝓝 1) := by
    dsimp only [baDistinctScale]
    simpa only [baDistinctCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₂
  have hratio_norm : Tendsto (fun n ↦ ‖x₁ n / x₂ n‖) atTop (𝓝 1) := by
    have hq : Tendsto (fun n ↦
        ‖(x₁ n / baDistinctScale a b r₁ n) / (x₂ n / baDistinctScale a b r₂ n)‖)
        atTop (𝓝 1) := by
      simpa only [Pi.div_apply, div_one, norm_one] using (hx₁_lim.div hx₂_lim one_ne_zero).norm
    refine hq.congr' ((eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hs₂n : baDistinctScale a b r₂ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero n hr₂) (cpow_nat_ne_zero_C hn1 _)
    have hnorm_s : ‖baDistinctScale a b r₁ n‖ = ‖baDistinctScale a b r₂ n‖ := by
      dsimp only [baDistinctScale]; rw [norm_mul, norm_mul, norm_pow, norm_pow, heq_norm,
        norm_cpow_nat_eq_rpow hn1, norm_cpow_nat_eq_rpow hn1, heq_re]
    rw [norm_div, norm_div, norm_div, hnorm_s,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hs₂n), ← norm_div]
  have hx_step : ∀ {r : ℂ} {x : ℕ → ℂ}, r ≠ 0 →
      Tendsto (fun n ↦ x n / baDistinctScale a b r n) atTop (𝓝 1) →
      (∀ n ≥ N, x n ≠ 0) → Tendsto (fun n ↦ x (n + 1) / x n) atTop (𝓝 r) := by
    intro r x hr hlim hxnz
    have h0 := (((hlim.comp (tendsto_add_atTop_nat 1)).div hlim one_ne_zero).mul
      (distinct_scale_step_tendsto a b r hr))
    rw [div_one, one_mul] at h0
    refine h0.congr' ((eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hs0 : baDistinctScale a b r n ≠ 0 :=
      mul_ne_zero (pow_ne_zero n hr) (cpow_nat_ne_zero_C hn1 _)
    have hs1 : baDistinctScale a b r (n + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero (n + 1) hr) (cpow_nat_ne_zero_C (by omega) _)
    have hxn : x n ≠ 0 := hxnz n (le_trans (le_max_left _ _) hn)
    simp only [Function.comp_def, Pi.div_apply]; field_simp [hs0, hs1, hxn]
  have hx₁_step := hx_step hr₁ hx₁_lim (fun n hn ↦ (hnz n hn).1)
  have hx₂_step := hx_step hr₂ hx₂_lim (fun n hn ↦ (hnz n hn).2.1)
  have hnp : ∀ (y : ℕ → ℂ) (d : ℂ), casoratian y ψ 0 ≠ 0 → ∃ n : ℕ, y n ≠ d * ψ n := by
    intro y d hW; by_contra hall; push Not at hall
    exact hW (by rw [casoratian_apply, hall 0, hall 1]; ring)
  have hc₂_nz : c₂ ≠ 0 := by
    intro hc2
    have hW1 : casoratian x₂ ψ 0 ≠ 0 := by
      rw [hψ_comb, hc2]; simp only [casoratian_apply, zero_mul, add_zero]
      have hcalc : x₂ 0 * (c₁ * x₁ 1) - x₂ 1 * (c₁ * x₁ 0) = -c₁ * casoratian x₁ x₂ 0 := by
        simp only [casoratian_apply]; ring
      rw [hcalc]; exact mul_ne_zero (neg_ne_zero.mpr (fun hc1 ↦ hnot_both ⟨hc1, hc2⟩)) hW0
    obtain ⟨_, hlim⟩ := hψ.2.2 x₂ hx₂ (fun d ↦ hnp x₂ d hW1)
    have h0 : Tendsto (fun n ↦ ‖ψ n / x₂ n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hlim.norm
    have hc1n : Tendsto (fun n ↦ ‖ψ n / x₂ n‖) atTop (𝓝 ‖c₁‖) := by
      have h1 := hratio_norm.mul_const ‖c₁‖; rw [one_mul] at h1
      refine h1.congr' ((eventually_ge_atTop N).mono fun n _ ↦ ?_)
      rw [hψ_comb]; dsimp only; rw [hc2, zero_mul, add_zero, mul_div_assoc, norm_mul, mul_comm]
    exact hnot_both ⟨norm_eq_zero.mp (tendsto_nhds_unique hc1n h0), hc2⟩
  have hW1 : casoratian x₁ ψ 0 ≠ 0 := by
    rw [hψ_comb]; simp only [casoratian_apply]
    have hcalc : x₁ 0 * (c₁ * x₁ 1 + c₂ * x₂ 1) - x₁ 1 * (c₁ * x₁ 0 + c₂ * x₂ 0) =
        c₂ * casoratian x₁ x₂ 0 := by simp only [casoratian_apply]; ring
    rw [hcalc]; exact mul_ne_zero hc₂_nz hW0
  obtain ⟨_, hlim1⟩ := hψ.2.2 x₁ hx₁ (fun d ↦ hnp x₁ d hW1)
  have hc₁_nz : c₁ ≠ 0 := by
    intro hc1
    have h0 : Tendsto (fun n ↦ ‖x₁ n / x₂ n‖⁻¹) atTop (𝓝 0) := by
      have hdiv := (by simpa only [norm_zero] using hlim1.norm :
        Tendsto (fun n ↦ ‖ψ n / x₁ n‖) atTop (𝓝 0)).div_const ‖c₂‖
      rw [zero_div] at hdiv; refine hdiv.congr' ((eventually_ge_atTop N).mono fun n _ ↦ ?_)
      rw [hψ_comb]; dsimp only
      rw [hc1, zero_mul, zero_add, norm_div, norm_div, norm_mul, div_div, mul_comm ‖c₂‖,
        mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hc₂_nz), ← norm_div,
        show x₂ n / x₁ n = (x₁ n / x₂ n)⁻¹ from (inv_div _ _).symm, norm_inv]; rw [norm_div]
    exact one_ne_zero (by
      simpa only [inv_one] using tendsto_nhds_unique (hratio_norm.inv₀ one_ne_zero) h0)
  have hx₂x₁_lim : Tendsto (fun n ↦ x₂ n / x₁ n) atTop (𝓝 (-c₁ / c₂)) := by
    refine (by simpa only [zero_sub] using (hlim1.sub_const c₁).div_const c₂ :
      Tendsto (fun n ↦ (ψ n / x₁ n - c₁) / c₂) atTop (𝓝 (-c₁ / c₂))).congr'
      ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hx₁n : x₁ n ≠ 0 := (hnz n hn).1; rw [hψ_comb]; dsimp only; field_simp [hx₁n, hc₂_nz]; ring
  have hr_eq1 : Tendsto (fun n ↦ (x₂ (n + 1) / x₁ (n + 1)) / (x₂ n / x₁ n)) atTop (𝓝 1) := by
    have hL : -c₁ / c₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc₁_nz) hc₂_nz
    have h1 := (hx₂x₁_lim.comp (tendsto_add_atTop_nat 1)).div hx₂x₁_lim hL
    rw [div_self hL] at h1; exact h1
  have hr_eq2 : Tendsto (fun n ↦ (x₂ (n + 1) / x₁ (n + 1)) / (x₂ n / x₁ n))
      atTop (𝓝 (r₂ / r₁)) := by
    refine (hx₂_step.div hx₁_step hr₁).congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hx₁n : x₁ n ≠ 0 := (hnz n hn).1; have hx₂n : x₂ n ≠ 0 := (hnz n hn).2.1
    have hx₁n1 : x₁ (n + 1) ≠ 0 := (hnz (n + 1) (by omega)).1
    have hx₂n1 : x₂ (n + 1) ≠ 0 := (hnz (n + 1) (by omega)).2.1
    simp only [Pi.div_apply]; field_simp [hx₁n, hx₂n, hx₁n1, hx₂n1]
  have h1r : (1 : ℂ) = r₂ / r₁ := tendsto_nhds_unique hr_eq1 hr_eq2
  rw [eq_div_iff hr₁, one_mul] at h1r; exact hr_ne h1r

end DistinctRoots

/-! ### 4. Subexponential Double-Root Regime -/

section SubexponentialRegime

private noncomputable def baSubScale (b : ℕ → ℂ) (r γ : ℂ) (n : ℕ) : ℂ :=
  r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp b

private lemma baSubScale_ne_zero {b : ℕ → ℂ} {r γ : ℂ} (hr : r ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    baSubScale b r γ n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero n hr) (Complex.exp_ne_zero _)) (cpow_nat_ne_zero_C hn _)

private lemma baSubAnsatz_div_scale (a b : ℕ → ℂ) {r : ℂ} (hr : r ≠ 0) (γ : ℂ) {n : ℕ}
    (hn : 1 ≤ n) :
    baSubAnsatz a b r γ n / baSubScale b r γ n = borelRittSqrtNat (baSubCoeff a b r γ) n := by
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
  have hexp : Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hna : (n : ℂ) ^ baSubExp b ≠ 0 := cpow_nat_ne_zero_C hn _
  dsimp only [baSubScale]; rw [baSubAnsatz_apply]; field_simp [hrn, hexp, hna]

private lemma baSubScale_div_neg_pos {b : ℕ → ℂ} {r γ : ℂ} (hr : r ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    baSubScale b r (-γ) m / baSubScale b r γ m =
      Complex.exp (-2 * γ * (Real.sqrt (m : ℝ) : ℂ)) := by
  have hrm : r ^ m ≠ 0 := pow_ne_zero m hr
  have hma : (m : ℂ) ^ baSubExp b ≠ 0 := cpow_nat_ne_zero_C hm _
  dsimp only [baSubScale]
  have hexp : Complex.exp (-γ * (Real.sqrt (m : ℝ) : ℂ)) /
      Complex.exp (γ * (Real.sqrt (m : ℝ) : ℂ)) =
      Complex.exp (-2 * γ * (Real.sqrt (m : ℝ) : ℂ)) := by rw [← Complex.exp_sub]; congr 1; ring
  calc (r ^ m * Complex.exp (-γ * (Real.sqrt (m : ℝ) : ℂ)) * (m : ℂ) ^ baSubExp b) /
        (r ^ m * Complex.exp (γ * (Real.sqrt (m : ℝ) : ℂ)) * (m : ℂ) ^ baSubExp b)
      = Complex.exp (-γ * (Real.sqrt (m : ℝ) : ℂ)) /
          Complex.exp (γ * (Real.sqrt (m : ℝ) : ℂ)) := by field_simp [hrm, hma]
    _ = Complex.exp (-2 * γ * (Real.sqrt (m : ℝ) : ℂ)) := hexp

private lemma norm_subexp_scale_ratio_prod (b : ℕ → ℂ) {r γ : ℂ} (hr : r ≠ 0) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ‖(baSubScale b r (-γ) i / baSubScale b r γ i) *
      (baSubScale b r γ j / baSubScale b r (-γ) j)‖ =
      Real.exp (-(2 * γ.re) * Real.sqrt (i : ℝ) + (2 * γ.re) * Real.sqrt (j : ℝ)) := by
  have hs : ∀ m : ℕ, 1 ≤ m → ‖baSubScale b r (-γ) m / baSubScale b r γ m‖ =
      Real.exp (-(2 * γ.re) * Real.sqrt (m : ℝ)) := fun m hm ↦ by
    rw [baSubScale_div_neg_pos hr hm, Complex.norm_exp]; simp
  rw [norm_mul, show ‖baSubScale b r γ j / baSubScale b r (-γ) j‖ =
    (‖baSubScale b r (-γ) j / baSubScale b r γ j‖)⁻¹ by rw [← norm_inv, inv_div],
    hs i hi, hs j hj, ← Real.exp_neg, ← Real.exp_add]; ring_nf

private lemma subexp_scale_step_tendsto (b : ℕ → ℂ) (r γ : ℂ) (hr : r ≠ 0) :
    Tendsto (fun n : ℕ ↦ baSubScale b r γ (n + 1) / baSubScale b r γ n) atTop (𝓝 r) := by
  have hsqrt_diff : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hsqrt := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n ↦ sub_nonneg.mpr
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n))) ?_
      (tendsto_inv_atTop_zero.comp hsqrt)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := nat_cast_pos hn
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hs1_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hmul : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
      have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      calc (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))
          = Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 := by ring
        _ = ((n + 1 : ℕ) : ℝ) - (n : ℝ) := by rw [hsq1, hsq0]
        _ = 1 := by push_cast; ring
    calc Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)
        = (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))⁻¹ :=
          (inv_eq_of_mul_eq_one_left hmul).symm
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_anti₀ hs_pos (by linarith [hs1_pos])
  have hexp : Tendsto (fun n : ℕ ↦
      Complex.exp (γ * ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))))
      atTop (𝓝 1) := by
    have hc : Tendsto (fun n : ℕ ↦
        ((Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hsqrt_diff
    have harg : Tendsto (fun n : ℕ ↦
        γ * ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Complex.ofReal_sub] using hc.const_mul γ
    simpa only [Function.comp_def, Complex.exp_zero] using
      Complex.continuous_exp.continuousAt.tendsto.comp harg
  have hlim : Tendsto (fun n : ℕ ↦
      r * Complex.exp (γ * ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) *
        (1 + (n : ℂ)⁻¹) ^ (baSubExp b)) atTop (𝓝 r) := by
    simpa only [mul_one] using
      ((hexp.const_mul r).mul (tendsto_one_add_inv_cpow_atTop (baSubExp b)))
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
  have hna : (n : ℂ) ^ baSubExp b ≠ 0 := cpow_nat_ne_zero_C hn _
  have hexp_ne : Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_eq : Complex.exp (γ * (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)) =
      Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) *
        Complex.exp (γ * ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← mul_add, add_sub_cancel]
  dsimp only [baSubScale]; rw [pow_succ', hexp_eq, cpow_nat_succ_eq_mul hn]
  field_simp [hrn, hna, hexp_ne]

private lemma subexp_ansatz_setup {A B a b : ℕ → ℂ} {r γ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (ha0 : a 0 = -2 * r)
    (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hγ : γ ≠ 0)
    (hγ2 : r ^ 2 * γ ^ 2 + 4 * (a 1 * r + b 1) = 0) :
    let sNeg := baSubScale b r (-γ); let sPos := baSubScale b r γ
    let yNeg := baSubAnsatz a b r (-γ); let yPos := baSubAnsatz a b r γ
    (∀ᶠ k in atTop, sNeg k ≠ 0) ∧ (∀ᶠ k in atTop, sPos k ≠ 0) ∧
    (∀ᶠ k in atTop, casoratian yNeg yPos (k + 1) ≠ 0) ∧
    ((fun k ↦ yNeg k / sNeg k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ yPos k / sPos k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ sNeg (k + 1) / sNeg k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ sPos (k + 1) / sPos k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k ↦ yNeg (k + 1) * sPos k / casoratian yNeg yPos (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ 1)) ∧
    ((fun k ↦ yPos (k + 1) * sNeg k / casoratian yNeg yPos (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ 1)) ∧
    (∀ M : ℕ, (fun k ↦ (yNeg (k + 2) - (-A k) * yNeg (k + 1) - (-B k) * yNeg k) / sNeg k)
      =O[atTop] (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) ∧
    (∀ M : ℕ, (fun k ↦ (yPos (k + 2) - (-A k) * yPos (k + 1) - (-B k) * yPos k) / sPos k)
      =O[atTop] (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) := by
  intro sNeg sPos yNeg yPos
  have hsNeg : ∀ᶠ k in atTop, sNeg k ≠ 0 :=
    (eventually_ge_atTop 1).mono fun _ hk ↦ baSubScale_ne_zero hr hk
  have hsPos : ∀ᶠ k in atTop, sPos k ≠ 0 :=
    (eventually_ge_atTop 1).mono fun _ hk ↦ baSubScale_ne_zero hr hk
  have hyNeg_tend : Tendsto (fun k ↦ yNeg k / sNeg k) atTop (𝓝 1) := by
    simpa only [baSubCoeff_zero] using
      (tendsto_borelRittSqrtNat_atTop (baSubCoeff a b r (-γ))).congr'
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baSubAnsatz_div_scale a b hr (-γ) hk).symm)
  have hyPos_tend : Tendsto (fun k ↦ yPos k / sPos k) atTop (𝓝 1) := by
    simpa only [baSubCoeff_zero] using
      (tendsto_borelRittSqrtNat_atTop (baSubCoeff a b r γ)).congr'
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baSubAnsatz_div_scale a b hr γ hk).symm)
  have hcas := baSubAnsatz_casoratian_tendsto (a := a) (b := b) (r := r) (γ := γ) hr
  have hrγ : r * γ ≠ 0 := mul_ne_zero hr hγ
  have hW_ne : ∀ᶠ k in atTop, casoratian yNeg yPos (k + 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1, hcas.eventually_ne hrγ] with _ _ hne h0
    dsimp only [yNeg, yPos] at h0; rw [h0, mul_zero, zero_div] at hne; exact hne rfl
  have hw_ne : ∀ᶠ k : ℕ in atTop, (Real.sqrt (k : ℝ) : ℂ) ≠ 0 :=
    (eventually_ge_atTop (1 : ℕ)).mono fun k hk ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (nat_cast_pos hk))
  have hcw12_lim := cross_weight_tendsto hrγ hr hcas hyNeg_tend hyPos_tend
    (subexp_scale_step_tendsto b r γ hr) hsNeg hsPos hw_ne hW_ne
  have hcas_swap : Tendsto (fun k : ℕ ↦ (Real.sqrt (k : ℝ) : ℂ) * casoratian yPos yNeg (k + 1) /
      (yPos (k + 1) * yNeg (k + 1))) atTop (𝓝 (-(r * γ))) := by
    refine hcas.neg.congr fun k ↦ ?_; dsimp only [yNeg, yPos]
    rw [casoratian_antisymm (baSubAnsatz a b r γ), mul_comm, mul_neg, neg_div]; ring
  have hcw21_raw := cross_weight_tendsto (neg_ne_zero.mpr hrγ) hr hcas_swap hyPos_tend hyNeg_tend
    (subexp_scale_step_tendsto b r (-γ) hr) hsPos hsNeg hw_ne
    (hW_ne.mono fun k hk ↦ by rw [casoratian_antisymm]; exact neg_ne_zero.mpr hk)
  have hcw21_lim : Tendsto (fun k ↦
      yPos (k + 1) * sNeg k / ((Real.sqrt (k : ℝ) : ℂ) * casoratian yNeg yPos (k + 1)))
      atTop (𝓝 (-((r * -(r * γ))⁻¹))) := by
    refine hcw21_raw.neg.congr fun k ↦ ?_
    rw [casoratian_antisymm yPos yNeg, mul_neg, div_neg, neg_neg]
  have hmul_sq : ∀ {f : ℕ → ℂ},
      (fun k ↦ f k / ((Real.sqrt (k : ℝ) : ℂ) * casoratian yNeg yPos (k + 1))) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) →
      (fun k ↦ f k / casoratian yNeg yPos (k + 1)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 1) := by
    intro f hf
    have hm := hf.mul sqrt_nat_isBigO_pow_one
    rw [show (fun k : ℕ ↦ (1 : ℝ) * (k : ℝ) ^ 1) = (fun k : ℕ ↦ (k : ℝ) ^ 1) by ext; ring] at hm
    refine hm.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) EventuallyEq.rfl
    have hsq : (Real.sqrt (k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (nat_cast_pos hk))
    field_simp [hsq]
  exact ⟨hsNeg, hsPos, hW_ne, hyNeg_tend.isBigO_one ℝ, hyPos_tend.isBigO_one ℝ,
    (subexp_scale_step_tendsto b r (-γ) hr).isBigO_one ℝ,
    (subexp_scale_step_tendsto b r γ hr).isBigO_one ℝ,
    hmul_sq (hcw12_lim.isBigO_one ℝ), hmul_sq (hcw21_lim.isBigO_one ℝ),
    fun M ↦ (baSubAnsatz_residual_isBigO ha0 hb0 hr (neg_ne_zero.mpr hγ)
      (by simpa only [neg_sq] using hγ2) hA hB M).congr_left fun k ↦ by
      dsimp only [yNeg, sNeg, baSubScale]; ring,
    fun M ↦ (baSubAnsatz_residual_isBigO ha0 hb0 hr hγ hγ2 hA hB M).congr_left fun k ↦ by
      dsimp only [yPos, sPos, baSubScale]; ring⟩

private lemma exists_birkhoff_adams_subexp_re_nonneg {A B a b : ℕ → ℂ} {r γ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (ha0 : a 0 = -2 * r)
    (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hγ : γ ≠ 0)
    (hγ2 : r ^ 2 * γ ^ 2 + 4 * (a 1 * r + b 1) = 0) (hre : 0 ≤ γ.re) :
    ∃ (N : ℕ) (xNeg xPos : ℕ → ℂ),
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N xNeg ∧
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N xPos ∧
      (∀ n ≥ N, xNeg n ≠ 0 ∧ xPos n ≠ 0 ∧ casoratian xNeg xPos n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invSqrtNatScale
        (fun n ↦ xNeg n /
          (r ^ n * Complex.exp (-γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp b))
        (baSubCoeff a b r (-γ)) ∧
      HasAllOrdersPoincareExpansion atTop invSqrtNatScale
        (fun n ↦ xPos n /
          (r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp b))
        (baSubCoeff a b r γ) ∧
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ) * casoratian xNeg xPos (n + 1) /
          (xNeg (n + 1) * xPos (n + 1)))
        atTop (𝓝 (r * γ)) := by
  let sNeg := baSubScale b r (-γ); let sPos := baSubScale b r γ
  let yNeg := baSubAnsatz a b r (-γ); let yPos := baSubAnsatz a b r γ
  obtain ⟨hsNeg, hsPos, hW_ne, hyNeg_O1, hyPos_O1, hsNeg_O1, hsPos_O1,
    hcw12, hcw21, hRNeg, hRPos⟩ := subexp_ansatz_setup hA hB ha0 hb0 hr hγ hγ2
  have hpair : ∃ (N₀ : ℕ) (xNeg xPos : ℕ → ℂ),
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N₀ xNeg ∧
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N₀ xPos ∧
      (∀ M : ℕ, (fun n ↦ (xNeg n - yNeg n) / sNeg n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) ∧
      (∀ M : ℕ, (fun n ↦ (xPos n - yPos n) / sPos n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) := by
    rcases eq_or_lt_of_le hre with hzero | hpos
    · have hsNeg_sPos_O : (fun k ↦ sNeg k / sPos k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
        isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ by
          rw [baSubScale_div_neg_pos hr hk, Complex.norm_exp]; simp [← hzero]⟩
      have hsPos_sNeg_O : (fun k ↦ sPos k / sNeg k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
        isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ by
          rw [show sPos k / sNeg k = (sNeg k / sPos k)⁻¹ from (inv_div _ _).symm,
            norm_inv, baSubScale_div_neg_pos hr hk, Complex.norm_exp]; simp [← hzero]⟩
      have hcw11 : (fun k ↦ yNeg (k + 1) * sNeg k / casoratian yNeg yPos (k + 1)) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ 1) := by
        have hm := hcw12.mul hsNeg_sPos_O
        rw [show (fun k : ℕ ↦ (k : ℝ) ^ 1 * (1 : ℝ)) = (fun k : ℕ ↦ (k : ℝ) ^ 1) by ext; ring] at hm
        refine hm.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) EventuallyEq.rfl
        have hsk : sPos k ≠ 0 := baSubScale_ne_zero hr hk
        field_simp [hsk]; dsimp only [yNeg, yPos, sNeg, sPos]; ring
      have hcw22 : (fun k ↦ yPos (k + 1) * sPos k / casoratian yNeg yPos (k + 1)) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ 1) := by
        have hm := hcw21.mul hsPos_sNeg_O
        rw [show (fun k : ℕ ↦ (k : ℝ) ^ 1 * (1 : ℝ)) = (fun k : ℕ ↦ (k : ℝ) ^ 1) by ext; ring] at hm
        refine hm.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) EventuallyEq.rfl
        have hsk : sNeg k ≠ 0 := baSubScale_ne_zero hr hk
        field_simp [hsk]; dsimp only [yNeg, yPos, sNeg, sPos]; ring
      obtain ⟨N₁, _, _, hx₁_sol, hα₁, hβ₁⟩ :=
        exists_variation_backward (a₀ := (1 : ℂ)) (b₀ := (0 : ℂ)) (D := 1)
          hW_ne hsNeg hsPos hcw11 hcw12 hcw21 hcw22 hRNeg hRPos
      obtain ⟨N₂, _, _, hx₂_sol, hα₂, hβ₂⟩ :=
        exists_variation_backward (a₀ := (0 : ℂ)) (b₀ := (1 : ℂ)) (D := 1)
          hW_ne hsNeg hsPos hcw11 hcw12 hcw21 hcw22 hRNeg hRPos
      exact ⟨max N₁ N₂, _, _, hx₁_sol.mono (le_max_left _ _), hx₂_sol.mono (le_max_right _ _),
        variation_err_superpoly hsNeg hsPos hα₁
          (fun K ↦ isBigO_superpoly_mul_one (fun L ↦ by simpa using hβ₁ L) hsPos_sNeg_O K)
          hyNeg_O1 hyPos_O1,
        fun M ↦ ((variation_err_superpoly hsPos hsNeg hβ₂
          (fun K ↦ isBigO_superpoly_mul_one (fun L ↦ by simpa using hα₂ L) hsNeg_sPos_O K)
          hyPos_O1 hyNeg_O1) M).congr_left fun n ↦ by ring⟩
    · let δ : ℝ := 2 * γ.re
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hbound_le : ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j → j ≤ i →
          ‖(sNeg i / sPos i) * (sPos j / sNeg j)‖ ≤ 1 * (i : ℝ) ^ 1 := fun i j hi hj hji ↦ by
        rw [show ‖(sNeg i / sPos i) * (sPos j / sNeg j)‖ =
          Real.exp (-δ * Real.sqrt (i : ℝ) + δ * Real.sqrt (j : ℝ)) from
          norm_subexp_scale_ratio_prod b hr hi hj]
        have hexp_le : -δ * Real.sqrt (i : ℝ) + δ * Real.sqrt (j : ℝ) ≤ 0 := by
          have hs := Real.sqrt_le_sqrt (show (j : ℝ) ≤ (i : ℝ) by exact_mod_cast hji); nlinarith
        have hi1 : (1 : ℝ) ≤ (i : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast hi
        calc Real.exp (-δ * Real.sqrt (i : ℝ) + δ * Real.sqrt (j : ℝ))
            ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le
          _ = 1 := Real.exp_zero
          _ ≤ 1 * (i : ℝ) ^ 1 := by linarith
      have hlow_dom : ∀ M : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, 1 ≤ k → k < n / 2 →
          ‖(sNeg n / sPos n) * (sPos k / sNeg k)‖ ≤ C * ((n : ℝ)⁻¹) ^ M := by
        intro M
        obtain ⟨C, hC⟩ := isBigO_iff.mp (exp_neg_mul_sqrt_isBigO (by linarith : 0 < δ / 4) M)
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
        refine ⟨max C 0, max N₀ 2, fun n hn k hk1 hkn ↦ ?_⟩
        have hn1 : 1 ≤ n := by omega
        rw [show ‖(sNeg n / sPos n) * (sPos k / sNeg k)‖ =
          Real.exp (-δ * Real.sqrt (n : ℝ) + δ * Real.sqrt (k : ℝ)) from
          norm_subexp_scale_ratio_prod b hr hn1 hk1]
        have hsqrt_gap := sqrt_sub_sqrt_ge hn1 hkn
        have hexp_le : -δ * Real.sqrt (n : ℝ) + δ * Real.sqrt (k : ℝ) ≤
            -(δ / 4) * Real.sqrt (n : ℝ) := by nlinarith
        have hb := hN₀ n (le_trans (le_max_left _ _) hn)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) M)] at hb
        exact (Real.exp_le_exp.mpr hexp_le).trans
          (hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
      obtain ⟨N₁, _, _, hx₁_sol, hα₁, hβ₁⟩ :=
        exists_variation_subdominant (D := 1) hW_ne hsNeg hsPos hcw12 hcw21
          ⟨1, 1, fun n hn k hnk ↦ by rw [mul_comm]; exact hbound_le k n (le_trans hn hnk) hn hnk⟩
          hRNeg hRPos
      obtain ⟨N₂, _, _, hx₂_sol, hα₂, hβ₂⟩ :=
        exists_variation_dominant (D := 1) hW_ne hsNeg hsPos hcw12 hcw21 hlow_dom
          ⟨1, 2, fun n hn k hk_lo hkn ↦ hbound_le n k (by omega) (by omega) hkn.le⟩
          hRNeg hRPos
      exact ⟨max N₁ N₂, _, _, hx₁_sol.mono (le_max_left _ _), hx₂_sol.mono (le_max_right _ _),
        variation_err_superpoly hsNeg hsPos hα₁ hβ₁ hyNeg_O1 hyPos_O1,
        fun M ↦ ((variation_err_superpoly hsPos hsNeg hβ₂ hα₂ hyPos_O1 hyNeg_O1) M).congr_left
          fun n ↦ by ring⟩
  obtain ⟨N₀, xNeg, xPos, hxNeg, hxPos, heNeg, hePos⟩ := hpair
  have hexpNeg : HasAllOrdersPoincareExpansion atTop invSqrtNatScale
      (fun n ↦ xNeg n / sNeg n) (baSubCoeff a b r (-γ)) :=
    hasAllOrders_add_superpoly_invSqrtNat (g := fun n ↦ yNeg n / sNeg n)
      ((hasAllOrdersPoincareExpansion_borelRittSqrtNat (baSubCoeff a b r (-γ))).congr_left
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baSubAnsatz_div_scale a b hr (-γ) hk).symm))
      (fun M ↦ (heNeg M).congr_left fun n ↦ sub_div _ _ _)
  have hexpPos : HasAllOrdersPoincareExpansion atTop invSqrtNatScale
      (fun n ↦ xPos n / sPos n) (baSubCoeff a b r γ) :=
    hasAllOrders_add_superpoly_invSqrtNat (g := fun n ↦ yPos n / sPos n)
      ((hasAllOrdersPoincareExpansion_borelRittSqrtNat (baSubCoeff a b r γ)).congr_left
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baSubAnsatz_div_scale a b hr γ hk).symm))
      (fun M ↦ (hePos M).congr_left fun n ↦ sub_div _ _ _)
  have hxNeg_lim : Tendsto (fun n ↦ xNeg n / sNeg n) atTop (𝓝 1) := by
    simpa only [baSubCoeff_zero] using tendsto_of_hasAllOrders_invSqrtNat hexpNeg
  have hxPos_lim : Tendsto (fun n ↦ xPos n / sPos n) atTop (𝓝 1) := by
    simpa only [baSubCoeff_zero] using tendsto_of_hasAllOrders_invSqrtNat hexpPos
  have hyNeg_tend : Tendsto (fun k ↦ yNeg k / sNeg k) atTop (𝓝 1) := by
    simpa only [baSubCoeff_zero] using
      (tendsto_borelRittSqrtNat_atTop (baSubCoeff a b r (-γ))).congr'
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baSubAnsatz_div_scale a b hr (-γ) hk).symm)
  have hyPos_tend : Tendsto (fun k ↦ yPos k / sPos k) atTop (𝓝 1) := by
    simpa only [baSubCoeff_zero] using
      (tendsto_borelRittSqrtNat_atTop (baSubCoeff a b r γ)).congr'
        ((eventually_ge_atTop 1).mono fun _ hk ↦ (baSubAnsatz_div_scale a b hr γ hk).symm)
  have hWy_lim := casoratian_ansatz_scale_tendsto
    (baSubAnsatz_casoratian_tendsto (a := a) (b := b) (r := r) (γ := γ) hr)
    hyNeg_tend hyPos_tend hsNeg hsPos
  have hWx_s := casoratian_perturb_tendsto (D := 1) hWy_lim sqrt_nat_isBigO_pow_one hsNeg hsPos
    hyNeg_O1 hyPos_O1 hsNeg_O1 hsPos_O1 heNeg hePos
  have hWx_lim := casoratian_sol_div_tendsto hWx_s hxNeg_lim hxPos_lim hsNeg hsPos
  obtain ⟨N₁, hN₁⟩ := eventually_basis_nonzero (mul_ne_zero hr hγ)
    hsNeg hsPos hxNeg_lim hxPos_lim hWx_lim
  exact ⟨max N₀ N₁, xNeg, xPos, hxNeg.mono (le_max_left _ _), hxPos.mono (le_max_left _ _),
    fun n hn ↦ hN₁ n (le_trans (le_max_right _ _) hn), hexpNeg, hexpPos, hWx_lim⟩

/-- **Birkhoff–Adams subexponential double-root theorem (tail analytic realization)**: when
`a 0 = -2 * r`, `b 0 = r ^ 2`, `r ≠ 0`, `γ ≠ 0`, and `r ^ 2 * γ ^ 2 + 4 * (a 1 * r + b 1) = 0`,
there exist `N` and tail solutions `(xNeg, xPos)` of `y (n + 2) + A n * y (n + 1) + B n * y n = 0`
from `N` realizing the half-integer `baSubAnsatz` series up to all-orders `invSqrtNatScale`
Poincaré expansions and satisfying
`√n * casoratian xNeg xPos (n + 1) / (xNeg (n + 1) * xPos (n + 1)) → r * γ`. -/
theorem exists_birkhoff_adams_subexp {A B a b : ℕ → ℂ} {r γ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (ha0 : a 0 = -2 * r)
    (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hγ : γ ≠ 0)
    (hγ2 : r ^ 2 * γ ^ 2 + 4 * (a 1 * r + b 1) = 0) :
    ∃ (N : ℕ) (xNeg xPos : ℕ → ℂ),
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N xNeg ∧
      IsOrderTwoSolFrom (fun n ↦ -A n) (fun n ↦ -B n) N xPos ∧
      (∀ n ≥ N, xNeg n ≠ 0 ∧ xPos n ≠ 0 ∧ casoratian xNeg xPos n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invSqrtNatScale
        (fun n ↦ xNeg n /
          (r ^ n * Complex.exp (-γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp b))
        (baSubCoeff a b r (-γ)) ∧
      HasAllOrdersPoincareExpansion atTop invSqrtNatScale
        (fun n ↦ xPos n /
          (r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp b))
        (baSubCoeff a b r γ) ∧
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ) * casoratian xNeg xPos (n + 1) /
          (xNeg (n + 1) * xPos (n + 1)))
        atTop (𝓝 (r * γ)) := by
  rcases le_total 0 γ.re with hge | hle
  · exact exists_birkhoff_adams_subexp_re_nonneg hA hB ha0 hb0 hr hγ hγ2 hge
  · obtain ⟨N, xPos, xNeg, hxPos, hxNeg, hnz, hexpPos, hexpNeg, hcas⟩ :=
      exists_birkhoff_adams_subexp_re_nonneg hA hB ha0 hb0 hr (neg_ne_zero.mpr hγ)
        (by simpa only [neg_sq] using hγ2) (by simp only [Complex.neg_re]; linarith)
    simp only [neg_neg] at hexpPos
    refine ⟨N, xNeg, xPos, hxNeg, hxPos, fun n hn ↦ ?_, hexpNeg, hexpPos, ?_⟩
    · obtain ⟨h2, h1, hw⟩ := hnz n hn
      exact ⟨h1, h2, by rw [casoratian_antisymm]; exact neg_ne_zero.mpr hw⟩
    · have hneg := hcas.neg; rw [show -(r * -γ) = r * γ by ring] at hneg
      refine hneg.congr fun n ↦ ?_
      rw [casoratian_antisymm xNeg xPos, mul_comm (xNeg (n + 1)) (xPos (n + 1)), mul_neg, neg_div]

/-- **Birkhoff–Adams subexponential double-root theorem (global basis and subdominant
minimality)**: under the hypotheses of `exists_birkhoff_adams_subexp` together with `∀ n, B n ≠ 0`,
the tail basis extends to global solutions `(xNeg, xPos)` with `casoratian xNeg xPos 0 ≠ 0`;
moreover, whenever `0 < γ.re`, `xNeg / xPos → 0` and `xNeg` is a minimal solution. -/
theorem exists_birkhoff_adams_subexp_global {A B a b : ℕ → ℂ} {r γ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (hB_nz : ∀ n : ℕ, B n ≠ 0) (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2)
    (hr : r ≠ 0) (hγ : γ ≠ 0) (hγ2 : r ^ 2 * γ ^ 2 + 4 * (a 1 * r + b 1) = 0) :
    ∃ (N : ℕ) (xNeg xPos : ℕ → ℂ),
      IsOrderTwoSol (fun n ↦ -A n) (fun n ↦ -B n) xNeg ∧
      IsOrderTwoSol (fun n ↦ -A n) (fun n ↦ -B n) xPos ∧
      casoratian xNeg xPos 0 ≠ 0 ∧
      (∀ n ≥ N, xNeg n ≠ 0 ∧ xPos n ≠ 0 ∧ casoratian xNeg xPos n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invSqrtNatScale
        (fun n ↦ xNeg n /
          (r ^ n * Complex.exp (-γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp b))
        (baSubCoeff a b r (-γ)) ∧
      HasAllOrdersPoincareExpansion atTop invSqrtNatScale
        (fun n ↦ xPos n /
          (r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ baSubExp b))
        (baSubCoeff a b r γ) ∧
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ) * casoratian xNeg xPos (n + 1) /
          (xNeg (n + 1) * xPos (n + 1)))
        atTop (𝓝 (r * γ)) ∧
      (0 < γ.re → Tendsto (fun n ↦ xNeg n / xPos n) atTop (𝓝 0) ∧
        IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) xNeg) := by
  obtain ⟨N, uNeg, uPos, huNeg, huPos, hnz, hexpNeg, hexpPos, hcas⟩ :=
    exists_birkhoff_adams_subexp hA hB ha0 hb0 hr hγ hγ2
  let xNeg := extendFromTail (fun n ↦ -A n) (fun n ↦ -B n) N uNeg
  let xPos := extendFromTail (fun n ↦ -A n) (fun n ↦ -B n) N uPos
  obtain ⟨hxNeg_sol, hxPos_sol, hW0, heq, hnz'⟩ := extendFromTail_basis_props hB_nz huNeg huPos hnz
  have hexpNeg' : HasAllOrdersPoincareExpansion atTop invSqrtNatScale
      (fun n ↦ xNeg n / baSubScale b r (-γ) n) (baSubCoeff a b r (-γ)) :=
    hexpNeg.congr_left ((eventually_ge_atTop N).mono fun n hn ↦ by
      dsimp only [xNeg, baSubScale]; rw [(heq n hn).1])
  have hexpPos' : HasAllOrdersPoincareExpansion atTop invSqrtNatScale
      (fun n ↦ xPos n / baSubScale b r γ n) (baSubCoeff a b r γ) :=
    hexpPos.congr_left ((eventually_ge_atTop N).mono fun n hn ↦ by
      dsimp only [xPos, baSubScale]; rw [(heq n hn).2.1])
  have hcas' : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ) * casoratian xNeg xPos (n + 1) /
      (xNeg (n + 1) * xPos (n + 1))) atTop (𝓝 (r * γ)) :=
    hcas.congr' ((eventually_ge_atTop N).mono fun n hn ↦ by
      dsimp only [xNeg, xPos]; rw [(heq (n + 1) (by omega)).2.2, (heq (n + 1) (by omega)).1,
        (heq (n + 1) (by omega)).2.1])
  refine ⟨N, xNeg, xPos, hxNeg_sol, hxPos_sol, hW0, hnz', hexpNeg', hexpPos', hcas', fun hre ↦ ?_⟩
  have hxNeg_lim : Tendsto (fun n ↦ xNeg n / baSubScale b r (-γ) n) atTop (𝓝 1) := by
    simpa only [baSubCoeff_zero] using tendsto_of_hasAllOrders_invSqrtNat hexpNeg'
  have hxPos_lim : Tendsto (fun n ↦ xPos n / baSubScale b r γ n) atTop (𝓝 1) := by
    simpa only [baSubCoeff_zero] using tendsto_of_hasAllOrders_invSqrtNat hexpPos'
  have hscale_lim : Tendsto (fun n ↦ baSubScale b r (-γ) n / baSubScale b r γ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_exp_neg_sqrt_zero (show 0 < 2 * γ.re by linarith)).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only; rw [baSubScale_div_neg_pos (γ := γ) hr hn, Complex.norm_exp]; congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hdiv_lim : Tendsto (fun n ↦ xNeg n / xPos n) atTop (𝓝 0) := by
    have h0 := (hxNeg_lim.div hxPos_lim one_ne_zero).mul hscale_lim; rw [div_one, one_mul] at h0
    refine h0.congr' ((eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hxPos_ne : xPos n ≠ 0 := (hnz' n (le_trans (le_max_left _ _) hn)).2.1
    simp only [Pi.div_apply]
    field_simp [baSubScale_ne_zero (γ := -γ) hr hn1,
      baSubScale_ne_zero (γ := γ) hr hn1, hxPos_ne]
  exact ⟨hdiv_lim, isMinimalSol_of_tendsto_div_zero hxNeg_sol hxPos_sol
    ⟨N, (hnz' N le_rfl).1⟩ ((eventually_ge_atTop N).mono fun n hn ↦ (hnz' n hn).2.1) hdiv_lim⟩

end SubexponentialRegime

/-! ### 5. Non-Degenerate Active and Sharpness Witnesses -/

section Witnesses

private lemma hasAllOrders_const_invNat (c₀ : ℂ) :
    HasAllOrdersPoincareExpansion atTop invNatScale (fun _ : ℕ ↦ c₀)
      (fun k : ℕ ↦ if k = 0 then c₀ else 0) := by
  rw [hasAllOrdersPoincareExpansion_iff]; intro M; rw [hasPoincareExpansion_iff]
  rcases M with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    exact (tendsto_const_nhds (x := c₀)).isBigO_one ℂ
  · have hzero : (fun n : ℕ ↦ c₀ -
        ∑ k ∈ Finset.range (m + 1), invNatScale k n • (if k = 0 then c₀ else 0)) = 0 := by
      ext n; rw [Finset.sum_eq_single 0]
      · simp [invNatScale_apply]
      · intro k _ hk; simp [hk]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    rw [hzero]; exact isBigO_zero _ _

private lemma hasAllOrders_inv_succ_invNat :
    HasAllOrdersPoincareExpansion atTop invNatScale (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹)
      (fun k : ℕ ↦ if k = 0 then 0 else (-1 : ℂ) ^ (k - 1)) := by
  rw [hasAllOrdersPoincareExpansion_iff]; intro M; rw [hasPoincareExpansion_iff]
  rcases M with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    refine isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n _ ↦ ?_⟩
    simp only [invNatScale_apply, pow_zero, norm_one, one_mul, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
  · refine isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := nat_cast_pos hn
    have hnC : (n : ℂ) ≠ 0 := nat_cast_ne_zero_C hn
    have h1nC : (1 + (n : ℂ)⁻¹) ≠ 0 := by
      have heq : 1 + (n : ℂ)⁻¹ = ((n + 1 : ℕ) : ℂ) / (n : ℂ) := by push_cast; field_simp [hnC]
      rw [heq]; exact div_ne_zero (nat_cast_ne_zero_C (by omega)) hnC
    have hsplit : ∑ k ∈ Finset.range (m + 1),
        invNatScale k n • (if k = 0 then (0 : ℂ) else (-1 : ℂ) ^ (k - 1)) =
        (n : ℂ)⁻¹ * ∑ j ∈ Finset.range m, (-((n : ℂ)⁻¹)) ^ j := by
      rw [Finset.sum_range_succ', ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        smul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, smul_eq_mul, invNatScale_apply, pow_succ']
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    have hgeom : (∑ j ∈ Finset.range m, (-((n : ℂ)⁻¹)) ^ j) * (1 + (n : ℂ)⁻¹) =
        1 - (-((n : ℂ)⁻¹)) ^ m := by linear_combination -geom_sum_mul (-((n : ℂ)⁻¹)) m
    have hinv1 : ((n + 1 : ℕ) : ℂ)⁻¹ = (n : ℂ)⁻¹ / (1 + (n : ℂ)⁻¹) := by
      have heq : ((n + 1 : ℕ) : ℂ) = (n : ℂ) * (1 + (n : ℂ)⁻¹) := by push_cast; field_simp [hnC]
      rw [heq, mul_inv, div_eq_mul_inv]
    have hcal : (((n + 1 : ℕ) : ℂ)⁻¹ -
        ∑ k ∈ Finset.range (m + 1),
          invNatScale k n • (if k = 0 then (0 : ℂ) else (-1 : ℂ) ^ (k - 1)) -
        ((-1 : ℂ) ^ m / (1 + (n : ℂ)⁻¹)) * invNatScale (m + 1) n) * (1 + (n : ℂ)⁻¹) = 0 := by
      rw [hsplit, hinv1, sub_mul, sub_mul, div_mul_cancel₀ _ h1nC, mul_assoc (n : ℂ)⁻¹ _ _,
        hgeom, mul_right_comm _ (invNatScale (m + 1) n) _, div_mul_cancel₀ _ h1nC,
        invNatScale_apply, pow_succ', neg_eq_neg_one_mul, mul_pow]; ring
    rw [eq_of_sub_eq_zero ((mul_eq_zero.mp hcal).resolve_right h1nC),
      norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
    have hnorm_den : 1 ≤ ‖1 + (n : ℂ)⁻¹‖ := by
      have heq : 1 + (n : ℂ)⁻¹ = (((1 + (n : ℝ)⁻¹ : ℝ) : ℂ)) := by simp
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [inv_nonneg.mpr hn_pos.le]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hnorm_den) (norm_nonneg _)

/-- **Non-constant rational distinct-root witness**: the real equation
`x (n + 2) = (3 - (n + 1)⁻¹) * x (n + 1) - 2 * x n` has distinct characteristic roots `1, 2`
and admits a real minimal solution. -/
theorem witness_rational_distinct_minimal :
    ∃ ψ : ℕ → ℝ, IsMinimalSol (fun n : ℕ ↦ (3 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹)
      (fun _ : ℕ ↦ (-2 : ℝ)) ψ := by
  let pR : ℕ → ℝ := fun n ↦ 3 - ((n + 1 : ℕ) : ℝ)⁻¹; let qR : ℕ → ℝ := fun _ ↦ -2
  let A : ℕ → ℂ := fun n ↦ -3 + ((n + 1 : ℕ) : ℂ)⁻¹; let B : ℕ → ℂ := fun _ ↦ 2
  let a : ℕ → ℂ := fun k ↦ (if k = 0 then -3 else 0) + (if k = 0 then 0 else (-1 : ℂ) ^ (k - 1))
  let b : ℕ → ℂ := fun k ↦ if k = 0 then 2 else 0
  have hA : HasAllOrdersPoincareExpansion atTop invNatScale A a :=
    (hasAllOrders_const_invNat (-3)).add hasAllOrders_inv_succ_invNat
  have hB : HasAllOrdersPoincareExpansion atTop invNatScale B b := hasAllOrders_const_invNat 2
  obtain ⟨_, x₁, _, _, _, _, _, _, _, _, hmin⟩ :=
    exists_birkhoff_adams_distinct_global (r₁ := 1) (r₂ := 2) hA hB
      (fun _ ↦ by norm_num [B]) (by norm_num [b])
      (by norm_num [a, b]) (by norm_num [a, b]) (by norm_num)
  have hmin1 := (hmin (Or.inl (by norm_num))).2
  have hpC : (fun n ↦ (pR n : ℂ)) = (fun n ↦ -A n) := by ext n; simp only [pR, A]; push_cast; ring
  have hqC : (fun n ↦ (qR n : ℂ)) = (fun n ↦ -B n) := by ext n; simp only [qR, B]; push_cast; ring
  rw [← hpC, ← hqC] at hmin1
  exact (exists_isMinimalSol_real_iff_complex pR qR).mpr ⟨x₁, hmin1⟩

/-- **Equimodular sharpness witness**: `y (n + 2) + y n = 0` (`A = 0, B = 1`, roots `i, -i`)
admits no minimal solution over `ℂ` (nor over `ℝ`). -/
theorem witness_equimodular_no_minimal :
    (¬ ∃ ψ : ℕ → ℂ, IsMinimalSol (fun _ : ℕ ↦ (0 : ℂ)) (fun _ : ℕ ↦ (-1 : ℂ)) ψ) ∧
      (¬ ∃ ψ : ℕ → ℝ, IsMinimalSol (fun _ : ℕ ↦ (0 : ℝ)) (fun _ : ℕ ↦ (-1 : ℝ)) ψ) := by
  let A : ℕ → ℂ := fun _ ↦ 0; let B : ℕ → ℂ := fun _ ↦ 1
  let a : ℕ → ℂ := fun _ ↦ 0; let b : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  have hA : HasAllOrdersPoincareExpansion atTop invNatScale A a :=
    HasAllOrdersPoincareExpansion.zero atTop invNatScale
  have hB : HasAllOrdersPoincareExpansion atTop invNatScale B b := hasAllOrders_const_invNat 1
  have hnoC := not_exists_isMinimalSol_of_birkhoff_adams_distinct_equimodular
    (A := A) (B := B) (a := a) (b := b) (r₁ := Complex.I) (r₂ := -Complex.I)
    hA hB (fun _ ↦ one_ne_zero) (by norm_num [b])
    (by simp [a, b, Complex.I_sq]) (by simp [a, b, Complex.I_sq])
    (by intro h; have := congrArg Complex.im h; simp at this; linarith)
    (by simp) (by rw [baDistinctExp_def, baDistinctExp_def]; simp [a, b])
  have hnoC' : ¬ ∃ ψ : ℕ → ℂ, IsMinimalSol (fun _ : ℕ ↦ (0 : ℂ)) (fun _ : ℕ ↦ (-1 : ℂ)) ψ := by
    simpa only [A, B, neg_zero] using hnoC
  refine ⟨hnoC', fun ⟨ψ, hψ⟩ ↦ hnoC' ?_⟩
  have h01 := (exists_isMinimalSol_real_iff_complex (fun _ ↦ (0 : ℝ)) (fun _ ↦ (-1 : ℝ))).mp ⟨ψ, hψ⟩
  simpa only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one] using h01

/-- **Non-constant rational subexponential double-root witness**: the equation
`z (n + 2) = (2 + (n + 1)⁻¹) * z (n + 1) - z n` (`r = 1, γ = 2`) admits a global basis
`(xNeg, xPos)` with `casoratian xNeg xPos 0 ≠ 0`, all-orders `invSqrtNatScale` expansions,
and minimal solution `xNeg`. -/
theorem witness_rational_subexp_minimal :
    ∃ (xNeg xPos : ℕ → ℂ),
      IsOrderTwoSol (fun n : ℕ ↦ (2 : ℂ) + ((n + 1 : ℕ) : ℂ)⁻¹) (fun _ : ℕ ↦ (-1 : ℂ)) xNeg ∧
      IsOrderTwoSol (fun n : ℕ ↦ (2 : ℂ) + ((n + 1 : ℕ) : ℂ)⁻¹) (fun _ : ℕ ↦ (-1 : ℂ)) xPos ∧
      casoratian xNeg xPos 0 ≠ 0 ∧
      IsMinimalSol (fun n : ℕ ↦ (2 : ℂ) + ((n + 1 : ℕ) : ℂ)⁻¹) (fun _ : ℕ ↦ (-1 : ℂ)) xNeg := by
  let A : ℕ → ℂ := fun n ↦ -2 - ((n + 1 : ℕ) : ℂ)⁻¹; let B : ℕ → ℂ := fun _ ↦ 1
  let a : ℕ → ℂ := fun k ↦ (if k = 0 then -2 else 0) - (if k = 0 then 0 else (-1 : ℂ) ^ (k - 1))
  let b : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  have hA : HasAllOrdersPoincareExpansion atTop invNatScale A a :=
    (hasAllOrders_const_invNat (-2)).sub hasAllOrders_inv_succ_invNat
  have hB : HasAllOrdersPoincareExpansion atTop invNatScale B b := hasAllOrders_const_invNat 1
  obtain ⟨_, xNeg, xPos, hxNeg, hxPos, hW0, _, _, _, _, hmin⟩ :=
    exists_birkhoff_adams_subexp_global (r := 1) (γ := 2) hA hB (fun _ ↦ one_ne_zero)
      (by norm_num [a]) (by norm_num [b]) one_ne_zero (by norm_num) (by norm_num [a, b])
  have hmin' := (hmin (by norm_num)).2
  have hp : (fun n ↦ -A n) = (fun n : ℕ ↦ (2 : ℂ) + ((n + 1 : ℕ) : ℂ)⁻¹) := by ext n; simp [A]; ring
  have hq : (fun n ↦ -B n) = (fun _ : ℕ ↦ (-1 : ℂ)) := by ext n; simp only [B]
  rw [hp, hq] at hxNeg hxPos hmin'
  exact ⟨xNeg, xPos, hxNeg, hxPos, hW0, hmin'⟩

end Witnesses

end DifferenceEquation
