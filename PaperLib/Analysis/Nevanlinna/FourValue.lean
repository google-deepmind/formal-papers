module

public import PaperLib.Analysis.Nevanlinna.HyperbolicLogDeriv

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Möbius Invariance and Nevanlinna's Four-Value Theorem

This module develops Möbius transformation invariance for Nevanlinna value multiplicities,
counting functions, and `IsSmallError` terms on `ℂ`, and proves Nevanlinna's classical
Four-Value Theorem for meromorphic functions sharing four distinct values counting multiplicities:

1. **Möbius transformation invariance**:
   `ValueDistribution.moebiusFun`, `ValueDistribution.moebiusVal`,
   `ValueDistribution.valueMultiplicity_moebiusFun`,
   `ValueDistribution.shareValueWithWeight_moebiusFun`,
   `ValueDistribution.shareValueWithWeight_moebiusFun_iff`,
   `ValueDistribution.truncatedLogCounting_moebiusFun`,
   `ValueDistribution.kTruncatedLogCounting_moebiusFun`,
   `ValueDistribution.exists_characteristic_moebius_bound`, and
   `ValueDistribution.isSmallError_moebiusFun_iff`.
2. **Nevanlinna's Four-Value Theorem**:
   `ValueDistribution.nevanlinna_four_value_theorem` and
   `ValueDistribution.nevanlinna_four_value_theorem'`.

## Main declarations

* `ValueDistribution.moebiusFun`, `ValueDistribution.moebiusFun_apply`,
  `ValueDistribution.moebiusVal`, `ValueDistribution.moebiusVal_top`,
  `ValueDistribution.moebiusVal_coe`
* `ValueDistribution.meromorphic_moebiusFun`,
  `ValueDistribution.moebiusFun_denom_ne_zero_codiscrete`,
  `ValueDistribution.moebiusFun_inv_codiscrete`, `ValueDistribution.not_const_moebiusFun`,
  `ValueDistribution.moebiusVal_inv_cancel`, `ValueDistribution.moebiusVal_injective`,
  `ValueDistribution.moebiusFun_comp_codiscrete`
* `ValueDistribution.valueMultiplicity_moebiusFun`,
  `ValueDistribution.shareValueWithWeight_moebiusFun`,
  `ValueDistribution.shareValueWithWeight_moebiusFun_iff`,
  `ValueDistribution.truncatedLogCounting_moebiusFun`,
  `ValueDistribution.kTruncatedLogCounting_moebiusFun`,
  `ValueDistribution.exists_characteristic_moebius_bound`,
  `ValueDistribution.isSmallError_moebiusFun_iff`
* `ValueDistribution.nevanlinna_four_value_theorem`,
  `ValueDistribution.nevanlinna_four_value_theorem'`

## References

* Molla Basir Ahamed, *On uniqueness of two meromorphic functions sharing three sets with finite
  weights*, arXiv:2005.05780 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Function MeromorphicOn Metric Real Set Topology

namespace ValueDistribution

/-! ### Section 1: Möbius Transformation Invariance Helpers -/

section MoebiusInvariance

/-- Fractional-linear (Möbius) transformation `(α * f z + β) / (γ * f z + δ)`. -/
noncomputable def moebiusFun (α β γ δ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (α * f z + β) / (γ * f z + δ)

/-- Pointwise evaluation lemma for `ValueDistribution.moebiusFun`. -/
@[simp] theorem moebiusFun_apply (α β γ δ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    moebiusFun α β γ δ f z = (α * f z + β) / (γ * f z + δ) := rfl

/-- Action of a Möbius transformation on `WithTop ℂ`. -/
noncomputable def moebiusVal (α β γ δ : ℂ) : WithTop ℂ → WithTop ℂ
  | ⊤ => if γ = 0 then ⊤ else ((α / γ : ℂ) : WithTop ℂ)
  | (a₀ : ℂ) => if γ * a₀ + δ = 0 then ⊤ else (((α * a₀ + β) / (γ * a₀ + δ) : ℂ) : WithTop ℂ)

/-- Evaluation of `ValueDistribution.moebiusVal` at `⊤`. -/
theorem moebiusVal_top (α β γ δ : ℂ) :
    moebiusVal α β γ δ ⊤ = if γ = 0 then ⊤ else ((α / γ : ℂ) : WithTop ℂ) := rfl

/-- Evaluation of `ValueDistribution.moebiusVal` at a finite value `a₀ : ℂ`. -/
theorem moebiusVal_coe (α β γ δ a₀ : ℂ) :
    moebiusVal α β γ δ (a₀ : WithTop ℂ) =
      if γ * a₀ + δ = 0 then ⊤ else (((α * a₀ + β) / (γ * a₀ + δ) : ℂ) : WithTop ℂ) := rfl

/-- Meromorphy is preserved by `ValueDistribution.moebiusFun`. -/
theorem meromorphic_moebiusFun {α β γ δ : ℂ} {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (moebiusFun α β γ δ f) :=
  (((Meromorphic.const α).fun_mul hf).add (Meromorphic.const β)).div
    (((Meromorphic.const γ).fun_mul hf).add (Meromorphic.const δ))

/-- For non-constant meromorphic `f` and `α * δ - β * γ ≠ 0`, `γ * f z + δ ≠ 0` codiscretely. -/
theorem moebiusFun_denom_ne_zero_codiscrete {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) : ∀ᶠ z in codiscrete ℂ, γ * f z + δ ≠ 0 := by
  by_cases hγ : γ = 0
  · subst hγ; exact Eventually.of_forall fun _ ↦ by simpa using fun h0 : δ = 0 ↦ hΔ (by simp [h0])
  · filter_upwards [ne_const_codiscrete_of_not_const hf hnf (-δ / γ)] with z hz h0
    apply hz; apply mul_left_cancel₀ hγ; linear_combination h0 - mul_div_cancel₀ (-δ) hγ

/-- Codiscrete left-inverse law for `ValueDistribution.moebiusFun`. -/
theorem moebiusFun_inv_codiscrete {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) :
    moebiusFun (α := δ) (β := -β) (γ := -γ) (δ := α)
      (moebiusFun α β γ δ f) =ᶠ[codiscrete ℂ] f := by
  filter_upwards [moebiusFun_denom_ne_zero_codiscrete hf hnf hΔ] with z hden
  have hmul : moebiusFun α β γ δ f z * (γ * f z + δ) = α * f z + β := div_mul_cancel₀ _ hden
  have hden2 : (-γ) * moebiusFun α β γ δ f z + α ≠ 0 := fun h0 ↦ hΔ <| by
    have h1 := congrArg (· * (γ * f z + δ)) h0; rw [zero_mul] at h1
    linear_combination h1 + γ * hmul
  rw [moebiusFun, div_eq_iff hden2]
  exact mul_right_cancel₀ hden (by linear_combination (δ + γ * f z) * hmul)

/-- A non-degenerate Möbius transform preserves non-codiscrete-constancy. -/
theorem not_const_moebiusFun {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) : ¬ ∃ w : ℂ, moebiusFun α β γ δ f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩; apply hnf; refine ⟨(δ * w - β) / ((-γ) * w + α), ?_⟩
  filter_upwards [moebiusFun_inv_codiscrete hf hnf hΔ, hw] with z hiz hwz
  rw [← hiz, moebiusFun, hwz]; ring

/-- Inverse cancellation for `ValueDistribution.moebiusVal` on `WithTop ℂ`. -/
theorem moebiusVal_inv_cancel {α β γ δ : ℂ} (hΔ : α * δ - β * γ ≠ 0) (a : WithTop ℂ) :
    moebiusVal (α := δ) (β := -β) (γ := -γ) (δ := α) (moebiusVal α β γ δ a) = a := by
  cases a with
  | top =>
    rw [moebiusVal_top]
    by_cases hγ : γ = 0
    · rw [ite_eq_left hγ, moebiusVal_top, ite_eq_left (neg_eq_zero.mpr hγ)]
    · rw [ite_eq_right hγ, moebiusVal_coe, ite_eq_left (by field_simp [hγ]; ring)]
  | coe a₀ =>
    rw [moebiusVal_coe]
    by_cases hd : γ * a₀ + δ = 0
    · have hγ : γ ≠ 0 := by rintro rfl; rw [zero_mul, zero_add] at hd; exact hΔ (by simp [hd])
      rw [ite_eq_left hd, moebiusVal_top, ite_eq_right (neg_ne_zero.mpr hγ)]
      congr 1; field_simp [hγ]; linear_combination -hd
    · have hmul : ((α * a₀ + β) / (γ * a₀ + δ)) * (γ * a₀ + δ) = α * a₀ + β := div_mul_cancel₀ _ hd
      have hden2 : (-γ) * ((α * a₀ + β) / (γ * a₀ + δ)) + α ≠ 0 := fun h0 ↦ hΔ <| by
        have h1 := congrArg (· * (γ * a₀ + δ)) h0; rw [zero_mul] at h1
        linear_combination h1 + γ * hmul
      rw [ite_eq_right hd, moebiusVal_coe, ite_eq_right hden2]; congr 1; rw [div_eq_iff hden2]
      exact mul_right_cancel₀ hd (by linear_combination (δ + γ * a₀) * hmul)

/-- Injectivity of `ValueDistribution.moebiusVal` when `α * δ - β * γ ≠ 0`. -/
theorem moebiusVal_injective {α β γ δ : ℂ} (hΔ : α * δ - β * γ ≠ 0) :
    Function.Injective (moebiusVal α β γ δ) := fun x y hxy ↦ by
  have h := congrArg (moebiusVal δ (-β) (-γ) α) hxy
  rwa [moebiusVal_inv_cancel hΔ, moebiusVal_inv_cancel hΔ] at h

/-- Codiscrete composition law for `ValueDistribution.moebiusFun`. -/
theorem moebiusFun_comp_codiscrete {α' β' γ' δ' α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ₁ : α * δ - β * γ ≠ 0) (hΔ₂ : α' * δ' - β' * γ' ≠ 0) :
    (α' * α + β' * γ) * (γ' * β + δ' * δ) - (α' * β + β' * δ) * (γ' * α + δ' * γ) ≠ 0 ∧
      moebiusFun α' β' γ' δ' (moebiusFun α β γ δ f) =ᶠ[codiscrete ℂ]
        moebiusFun (α' * α + β' * γ) (α' * β + β' * δ) (γ' * α + δ' * γ) (γ' * β + δ' * δ) f := by
  have hΔ : (α' * α + β' * γ) * (γ' * β + δ' * δ) -
      (α' * β + β' * δ) * (γ' * α + δ' * γ) ≠ 0 := by
    rw [show (α' * α + β' * γ) * (γ' * β + δ' * δ) - (α' * β + β' * δ) * (γ' * α + δ' * γ) =
      (α' * δ' - β' * γ') * (α * δ - β * γ) by ring]
    exact mul_ne_zero hΔ₂ hΔ₁
  refine ⟨hΔ, ?_⟩
  filter_upwards [moebiusFun_denom_ne_zero_codiscrete hf hnf hΔ₁,
    moebiusFun_denom_ne_zero_codiscrete (meromorphic_moebiusFun hf)
      (not_const_moebiusFun hf hnf hΔ₁) hΔ₂,
    moebiusFun_denom_ne_zero_codiscrete hf hnf hΔ] with z hd1 hd2 hd3
  have hm1 : moebiusFun α β γ δ f z * (γ * f z + δ) = α * f z + β := div_mul_cancel₀ _ hd1
  have hA : (α' * moebiusFun α β γ δ f z + β') * (γ * f z + δ) =
      (α' * α + β' * γ) * f z + (α' * β + β' * δ) := by linear_combination α' * hm1
  have hB : (γ' * moebiusFun α β γ δ f z + δ') * (γ * f z + δ) =
      (γ' * α + δ' * γ) * f z + (γ' * β + δ' * δ) := by linear_combination γ' * hm1
  dsimp only [moebiusFun] at hd2 hA hB ⊢
  rw [div_eq_div_iff hd2 hd3]
  apply mul_right_cancel₀ hd1
  linear_combination ((γ' * α + δ' * γ) * f z + (γ' * β + δ' * δ)) * hA -
    ((α' * α + β' * γ) * f z + (α' * β + β' * δ)) * hB

private lemma valueMultiplicity_le_moebiusFun {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity f a z ≤
      valueMultiplicity (moebiusFun α β γ δ f) (moebiusVal α β γ δ a) z := by
  let f₁ := moebiusFun α β γ δ f
  have hf₁ : Meromorphic f₁ := meromorphic_moebiusFun hf
  have hden_ne : ∀ᶠ w in 𝓝[≠] z, γ * f w + δ ≠ 0 :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp (moebiusFun_denom_ne_zero_codiscrete hf hnf hΔ) z
  rcases Nat.eq_zero_or_pos (valueMultiplicity f a z) with hm0 | hmpos
  · exact hm0 ▸ Nat.zero_le _
  · cases a with
    | top =>
      set m : ℕ := valueMultiplicity f ⊤ z
      have hm_z : 0 < (m : ℤ) := Int.natCast_pos.mpr hmpos
      have hord_f : meromorphicOrderAt f z = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
        have hp : poleMultiplicity f z = m := by rw [poleMultiplicity_def, ← valueMultiplicity_top]
        rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)] at hp
        cases ho : meromorphicOrderAt f z with
        | top => simp [ho] at hp; omega
        | coe n => rw [ho, WithTop.untop₀_coe] at hp; exact_mod_cast (by omega : n = -(m : ℤ))
      by_cases hγ : γ = 0
      · subst hγ
        have hδ : δ ≠ 0 := by rintro rfl; simp at hΔ
        have hα : α ≠ 0 := by rintro rfl; simp at hΔ
        have hf1_eq : f₁ = fun w ↦ (α / δ) • f w + (β / δ) := by
          ext w; simp [f₁, smul_eq_mul]; field_simp [hδ]
        have hlt : meromorphicOrderAt (fun w ↦ (α / δ) • f w) z <
            meromorphicOrderAt (fun _ : ℂ ↦ β / δ) z := by
          rw [meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt (div_ne_zero hα hδ), hord_f]
          exact (WithTop.coe_lt_coe.mpr (by omega : -(m : ℤ) < 0)).trans_le
            analyticAt_const.meromorphicOrderAt_nonneg
        have ho_f1 : meromorphicOrderAt f₁ z = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
          rw [hf1_eq, show (fun w ↦ (α / δ) • f w + β / δ) =
              (fun w ↦ (α / δ) • f w) + fun _ ↦ β / δ from rfl,
            meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ z) hlt,
            meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt (div_ne_zero hα hδ), hord_f]
        rw [moebiusVal_top, ite_eq_left rfl, valueMultiplicity_top,
          divisor_apply hf₁.meromorphicOn (mem_univ z), ho_f1, WithTop.untop₀_coe]
        simp
      · have hdiff_eq : (fun w ↦ f₁ w - α / γ) =ᶠ[𝓝[≠] z]
            fun w ↦ ((β * γ - α * δ) / γ) • (γ • f w + δ)⁻¹ := by
          filter_upwards [hden_ne] with w hden
          have hden' : f w * γ + δ ≠ 0 := by rw [mul_comm]; exact hden
          simp only [f₁, moebiusFun, smul_eq_mul]; field_simp [hγ, hden, hden']; ring
        have hK : (β * γ - α * δ) / γ ≠ 0 := div_ne_zero (fun h ↦ hΔ (by linear_combination -h)) hγ
        have hlt : meromorphicOrderAt (fun w ↦ γ • f w) z <
            meromorphicOrderAt (fun _ : ℂ ↦ δ) z := by
          rw [meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hγ, hord_f]
          exact (WithTop.coe_lt_coe.mpr (by omega : -(m : ℤ) < 0)).trans_le
            analyticAt_const.meromorphicOrderAt_nonneg
        have hord_den : meromorphicOrderAt (fun w ↦ γ • f w + δ) z =
            ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
          rw [show (fun w ↦ γ • f w + δ) = (fun w ↦ γ • f w) + fun _ ↦ δ from rfl,
            meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const δ z) hlt,
            meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hγ, hord_f]
        have ho_f1 : meromorphicOrderAt (fun w ↦ f₁ w - α / γ) z = (m : WithTop ℤ) := by
          rw [meromorphicOrderAt_congr hdiff_eq,
            meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hK]
          change meromorphicOrderAt ((fun w ↦ γ • f w + δ)⁻¹) z = _
          rw [meromorphicOrderAt_inv, hord_den]; exact_mod_cast (by ring : -(-(m : ℤ)) = (m : ℤ))
        rw [moebiusVal_top, ite_eq_right hγ, valueMultiplicity_coe,
          divisor_apply (hf₁.fun_sub (Meromorphic.const _)).meromorphicOn (mem_univ z), ho_f1]
        simp
    | coe a₀ =>
      set m : ℕ := valueMultiplicity f (a₀ : WithTop ℂ) z
      have hm_z : 0 < (m : ℤ) := Int.natCast_pos.mpr hmpos
      have hord_a := meromorphicOrderAt_sub_const_eq_of_zeroMult hf hmpos rfl
      by_cases hd0 : γ * a₀ + δ = 0
      · have hγ : γ ≠ 0 := by rintro rfl; rw [zero_mul, zero_add] at hd0; exact hΔ (by simp [hd0])
        have hK : (α * a₀ + β) / γ ≠ 0 := div_ne_zero (fun h0 ↦ hΔ <| by
          have h1 : δ = -γ * a₀ := by linear_combination hd0
          have h2 : β = -α * a₀ := by linear_combination h0
          rw [h1, h2]; ring) hγ
        have heq_f1 : f₁ =ᶠ[𝓝[≠] z] fun w ↦ ((α * a₀ + β) / γ) • (f w - a₀)⁻¹ + α / γ := by
          filter_upwards [hden_ne] with w hden
          have hden_sub : γ * (f w - a₀) = γ * f w + δ := by linear_combination -hd0
          have hfz : f w - a₀ ≠ 0 := fun h0 ↦ hden (by rw [← hden_sub, h0, mul_zero])
          simp only [f₁, moebiusFun, ← hden_sub, smul_eq_mul]; field_simp [hγ, hfz]; ring
        have hlt : meromorphicOrderAt (fun w ↦ ((α * a₀ + β) / γ) • (f w - a₀)⁻¹) z <
            meromorphicOrderAt (fun _ : ℂ ↦ α / γ) z := by
          rw [meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hK]
          change meromorphicOrderAt ((fun w ↦ f w - a₀)⁻¹) z < _
          rw [meromorphicOrderAt_inv, hord_a]
          exact (WithTop.coe_lt_coe.mpr (by omega : -(m : ℤ) < 0)).trans_le
            analyticAt_const.meromorphicOrderAt_nonneg
        have ho_f1 : meromorphicOrderAt f₁ z = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
          rw [meromorphicOrderAt_congr heq_f1,
            show (fun w ↦ ((α * a₀ + β) / γ) • (f w - a₀)⁻¹ + α / γ) =
              (fun w ↦ ((α * a₀ + β) / γ) • (f w - a₀)⁻¹) + fun _ ↦ α / γ from rfl,
            meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ z) hlt,
            meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hK]
          change meromorphicOrderAt ((fun w ↦ f w - a₀)⁻¹) z = _
          rw [meromorphicOrderAt_inv, hord_a]; rfl
        rw [moebiusVal_coe, ite_eq_left hd0, valueMultiplicity_top,
          divisor_apply hf₁.meromorphicOn (mem_univ z), ho_f1, WithTop.untop₀_coe]
        simp
      · have hdiff_eq : (fun w ↦ f₁ w - (α * a₀ + β) / (γ * a₀ + δ)) =ᶠ[𝓝[≠] z]
            fun w ↦ ((α * δ - β * γ) / (γ * a₀ + δ)) • ((f w - a₀) / (γ * f w + δ)) := by
          filter_upwards [hden_ne] with w hden
          have hden' : f w * γ + δ ≠ 0 := by rw [mul_comm]; exact hden
          simp only [f₁, moebiusFun, smul_eq_mul]; field_simp [hden, hden', hd0]; ring
        have hden0 : meromorphicOrderAt (fun w ↦ γ * f w + δ) z = 0 := by
          by_cases hγ : γ = 0
          · subst hγ; simp [meromorphicOrderAt_const, show δ ≠ 0 from by simpa using hd0]
          · have hlt : meromorphicOrderAt (fun _ : ℂ ↦ γ * a₀ + δ) z <
                meromorphicOrderAt (fun w ↦ γ • (f w - a₀)) z := by
              rw [meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hγ, hord_a,
                meromorphicOrderAt_const, ite_eq_right hd0]
              exact WithTop.coe_lt_coe.mpr hm_z
            have hden_sub : (fun w ↦ γ * f w + δ) =
                (fun _ : ℂ ↦ γ * a₀ + δ) + fun w ↦ γ • (f w - a₀) := by
              ext w; simp [smul_eq_mul]; ring
            rw [hden_sub,
              meromorphicOrderAt_add_eq_left_of_lt
                ((MeromorphicAt.const γ z).fun_smul
                  ((hf z).fun_sub (MeromorphicAt.const a₀ z))) hlt,
              meromorphicOrderAt_const, ite_eq_right hd0]
        have ho_f1 : meromorphicOrderAt (fun w ↦ f₁ w - (α * a₀ + β) / (γ * a₀ + δ)) z =
            (m : WithTop ℤ) := by
          rw [meromorphicOrderAt_congr hdiff_eq,
            meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt (div_ne_zero hΔ hd0)]
          change meromorphicOrderAt ((fun w ↦ f w - a₀) / (fun w ↦ γ * f w + δ)) z = _
          rw [meromorphicOrderAt_div ((hf z).fun_sub (MeromorphicAt.const a₀ z))
              (((MeromorphicAt.const γ z).fun_mul (hf z)).fun_add (MeromorphicAt.const δ z)),
            hord_a, hden0, sub_zero]
        rw [moebiusVal_coe, ite_eq_right hd0, valueMultiplicity_coe,
          divisor_apply (hf₁.fun_sub (Meromorphic.const _)).meromorphicOn (mem_univ z), ho_f1]
        simp

/-- Value multiplicity is invariant under a non-degenerate Möbius transformation. -/
theorem valueMultiplicity_moebiusFun {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity (moebiusFun α β γ δ f) (moebiusVal α β γ δ a) z =
      valueMultiplicity f a z := by
  refine le_antisymm ?_ (valueMultiplicity_le_moebiusFun hf hnf hΔ a z)
  have hΔ' : δ * α - (-β) * (-γ) ≠ 0 := fun h ↦ hΔ (by linear_combination h)
  have hle := valueMultiplicity_le_moebiusFun (meromorphic_moebiusFun hf)
    (not_const_moebiusFun hf hnf hΔ) hΔ' (moebiusVal α β γ δ a) z
  rwa [moebiusVal_inv_cancel hΔ,
    valueMultiplicity_congr_codiscrete (moebiusFun_inv_codiscrete hf hnf hΔ) a z] at hle

/-- Weighted value sharing is invariant under a non-degenerate Möbius transformation. -/
theorem shareValueWithWeight_moebiusFun {α β γ δ : ℂ} {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) {a : WithTop ℂ} {k : ℕ∞}
    (h : ShareValueWithWeight f g a k) :
    ShareValueWithWeight (moebiusFun α β γ δ f) (moebiusFun α β γ δ g)
      (moebiusVal α β γ δ a) k := by
  rw [shareValueWithWeight_iff] at h ⊢; intro z
  rw [valueMultiplicity_moebiusFun hf hnf hΔ a z, valueMultiplicity_moebiusFun hg hng hΔ a z]
  exact h z

/-- Equivalence of weighted value sharing under a non-degenerate Möbius transformation. -/
theorem shareValueWithWeight_moebiusFun_iff {α β γ δ : ℂ} {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) {a : WithTop ℂ} {k : ℕ∞} :
    ShareValueWithWeight (moebiusFun α β γ δ f) (moebiusFun α β γ δ g)
      (moebiusVal α β γ δ a) k ↔ ShareValueWithWeight f g a k := by
  simp only [shareValueWithWeight_iff, valueMultiplicity_moebiusFun hf hnf hΔ a,
    valueMultiplicity_moebiusFun hg hng hΔ a]

/-- Truncated counting is invariant under a non-degenerate Möbius transformation. -/
theorem truncatedLogCounting_moebiusFun {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) (a : WithTop ℂ) (r : ℝ) :
    truncatedLogCounting (moebiusFun α β γ δ f) (moebiusVal α β γ δ a) r =
      truncatedLogCounting f a r := by
  have hdiv : (valueDivisor (moebiusFun α β γ δ f) (moebiusVal α β γ δ a)).truncate₁ =
      (valueDivisor f a).truncate₁ := by
    ext z; simp [← natCast_valueMultiplicity, valueMultiplicity_moebiusFun hf hnf hΔ a z]
  rw [← logCounting_valueDivisor_truncate₁, hdiv, logCounting_valueDivisor_truncate₁]

/-- `p`-truncated counting is invariant under a non-degenerate Möbius transformation. -/
theorem kTruncatedLogCounting_moebiusFun {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    kTruncatedLogCounting (moebiusFun α β γ δ f) (moebiusVal α β γ δ a) p r =
      kTruncatedLogCounting f a p r := by
  have hdiv : valueDivisor (moebiusFun α β γ δ f) (moebiusVal α β γ δ a) = valueDivisor f a := by
    ext z; simp [← natCast_valueMultiplicity, valueMultiplicity_moebiusFun hf hnf hΔ a z]
  simp [kTruncatedLogCounting_def, hdiv]

/-- Bounded difference between `characteristic f ⊤` and `characteristic (moebiusFun ...) ⊤`. -/
theorem exists_characteristic_moebius_bound {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hΔ : α * δ - β * γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop,
      |characteristic f ⊤ r - characteristic (moebiusFun α β γ δ f) ⊤ r| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (isBigO_characteristic_sub_characteristic_moebius (a := α) (b := β)
    (c := γ) (d := δ) hf hΔ).exists_pos
  exact ⟨C, hC0, hC.bound.mono fun r hr ↦ by
    have heq : ((fun x ↦ α * f x + β) / fun x ↦ γ * f x + δ) = moebiusFun α β γ δ f := rfl
    rw [heq] at hr; simpa [Real.norm_eq_abs] using hr⟩

/-- `IsSmallError` is invariant under a non-degenerate Möbius transformation. -/
theorem isSmallError_moebiusFun_iff {α β γ δ : ℂ} {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hΔ : α * δ - β * γ ≠ 0) {S : ℝ → ℝ} :
    IsSmallError (moebiusFun α β γ δ f) S ↔ IsSmallError f S := by
  let f₁ := moebiusFun α β γ δ f
  have hf₁ : Meromorphic f₁ := meromorphic_moebiusFun hf
  have hnf₁ : ¬ ∃ w : ℂ, f₁ =ᶠ[codiscrete ℂ] fun _ ↦ w := not_const_moebiusFun hf hnf hΔ
  obtain ⟨C, _, hC⟩ := exists_characteristic_moebius_bound hf hΔ
  have hbd : ∀ (u v : ℂ → ℂ), Meromorphic u → (¬ ∃ w, u =ᶠ[codiscrete ℂ] fun _ ↦ w) →
      (∀ᶠ r in atTop, |characteristic u ⊤ r - characteristic v ⊤ r| ≤ C) →
      ∃ E : Set ℝ, HasZeroUpperDensity E ∧
        ∀ᶠ r in atTop, r ∉ E → characteristic v ⊤ r ≤ 2 * characteristic u ⊤ r :=
    fun u v hu hnu huv ↦
    ⟨∅, hasZeroUpperDensity_empty, by
      filter_upwards [huv, (tendsto_characteristic_top_atTop hu hnu).eventually_ge_atTop C]
        with r hr hTC _; linarith [(abs_le.mp hr).1]⟩
  exact ⟨fun hS ↦ IsSmallError.of_characteristic_le_mul two_pos (hbd f f₁ hf hnf hC) hS,
    fun hS ↦ IsSmallError.of_characteristic_le_mul two_pos
      (hbd f₁ f hf₁ hnf₁ (hC.mono fun _ hr ↦ by rwa [abs_sub_comm])) hS⟩

private lemma exists_moebius_triple_zero_one_top (b₀ b₁ b₃ : WithTop ℂ)
    (h01 : b₀ ≠ b₁) (h03 : b₀ ≠ b₃) (h13 : b₁ ≠ b₃) :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      moebiusVal α β γ δ b₀ = 0 ∧ moebiusVal α β γ δ b₁ = (1 : ℂ) ∧ moebiusVal α β γ δ b₃ = ⊤ := by
  cases b₃ with
  | top =>
    obtain ⟨c₀, rfl⟩ := WithTop.ne_top_iff_exists.mp h03
    obtain ⟨c₁, rfl⟩ := WithTop.ne_top_iff_exists.mp h13
    have hne : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h01 (by rw [h]))
    refine ⟨1, -c₀, 0, c₁ - c₀, by simpa using hne, by simp [moebiusVal_coe, hne],
      ?_, by simp [moebiusVal_top]⟩
    rw [moebiusVal_coe, ite_eq_right (by simpa using hne)]; congr 1
    rw [one_mul, ← sub_eq_add_neg, zero_mul, zero_add, div_self hne]
  | coe c₃ =>
    cases b₀ with
    | top =>
      obtain ⟨c₁, rfl⟩ := WithTop.ne_top_iff_exists.mp (Ne.symm h01)
      have hne : c₁ - c₃ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h13 (by rw [h]))
      refine ⟨0, c₁ - c₃, 1, -c₃, by simpa using neg_ne_zero.mpr hne, by simp [moebiusVal_top], ?_,
        by simp [moebiusVal_coe]⟩
      rw [moebiusVal_coe, ite_eq_right (by simpa [sub_eq_add_neg] using hne)]
      congr 1; rw [zero_mul, zero_add, one_mul, ← sub_eq_add_neg, div_self hne]
    | coe c₀ =>
      cases b₁ with
      | top =>
        have hne : c₀ - c₃ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h03 (by rw [h]))
        refine ⟨1, -c₀, 1, -c₃, fun h ↦ hne (by linear_combination h), ?_,
          by simp [moebiusVal_top], by simp [moebiusVal_coe]⟩
        rw [moebiusVal_coe, ite_eq_right (fun h ↦ hne (by linear_combination h))]; simp
      | coe c₁ =>
        have h13' : c₁ - c₃ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h13 (by rw [h]))
        have h10' : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h01 (by rw [h]))
        have h03' : c₀ - c₃ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h03 (by rw [h]))
        refine ⟨c₁ - c₃, -(c₁ - c₃) * c₀, c₁ - c₀, -(c₁ - c₀) * c₃, ?_, ?_, ?_, ?_⟩
        · rw [show (c₁ - c₃) * (-(c₁ - c₀) * c₃) - -(c₁ - c₃) * c₀ * (c₁ - c₀) =
            (c₁ - c₃) * (c₁ - c₀) * (c₀ - c₃) by ring]
          exact mul_ne_zero (mul_ne_zero h13' h10') h03'
        · have hd : (c₁ - c₀) * c₀ + -(c₁ - c₀) * c₃ ≠ 0 := by
            rw [show (c₁ - c₀) * c₀ + -(c₁ - c₀) * c₃ = (c₁ - c₀) * (c₀ - c₃) by ring]
            exact mul_ne_zero h10' h03'
          rw [moebiusVal_coe, ite_eq_right hd]; congr 1; rw [div_eq_zero_iff]; left; ring
        · have hd : (c₁ - c₀) * c₁ + -(c₁ - c₀) * c₃ ≠ 0 := by
            rw [show (c₁ - c₀) * c₁ + -(c₁ - c₀) * c₃ = (c₁ - c₀) * (c₁ - c₃) by ring]
            exact mul_ne_zero h10' h13'
          rw [moebiusVal_coe, ite_eq_right hd]; congr 1; rw [div_eq_one_iff_eq hd]; ring
        · rw [moebiusVal_coe, ite_eq_left (by ring)]

private lemma exists_moebius_all_finite (s : Finset (WithTop ℂ)) :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      ∀ a ∈ s, ∃ b : ℂ, moebiusVal α β γ δ a = (b : WithTop ℂ) := by
  let t : Finset ℂ := s.preimage (fun c : ℂ ↦ (c : WithTop ℂ))
    fun _ _ _ _ h ↦ WithTop.coe_eq_coe.mp h
  obtain ⟨c, _, hc⟩ := (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).exists_notMem_finset t
  refine ⟨0, 1, 1, -c, by norm_num, fun a ha ↦ ?_⟩
  cases a with
  | top => exact ⟨0, by simp [moebiusVal_top]⟩
  | coe a₀ =>
    have hne : a₀ - c ≠ 0 :=
      fun h ↦ hc (Finset.mem_preimage.mpr (by simpa [sub_eq_zero.mp h] using ha))
    exact ⟨(a₀ - c)⁻¹, by
      simp [moebiusVal_coe, show a₀ + -c ≠ 0 by simpa [sub_eq_add_neg] using hne, sub_eq_add_neg]⟩

end MoebiusInvariance

/-! ### Section 2: Nevanlinna's Four-Value Theorem -/

section FourValueTheorem

private lemma characteristic_eq_characteristic_of_share_four {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : Fin 4 → WithTop ℂ}
    (ha : Function.Injective a) (hshare : ∀ i : Fin 4, ShareValueWithWeight f g (a i) ⊤)
    (hfg_ne : ¬ (f =ᶠ[codiscrete ℂ] g)) :
    (IsSmallError f (fun r ↦ characteristic f ⊤ r - characteristic g ⊤ r)) ∧
      (∀ S : ℝ → ℝ, IsSmallError g S → IsSmallError f S) ∧
      (IsSmallError f (fun r ↦ (∑ i : Fin 4, truncatedLogCounting f (a i) r) -
        2 * characteristic f ⊤ r)) := by
  obtain ⟨α, β, γ, δ, hΔ, hfin⟩ := exists_moebius_all_finite (Finset.univ.image a)
  choose b hb using fun i : Fin 4 ↦ hfin (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hb_inj : Function.Injective b := fun i j hij ↦
    ha (moebiusVal_injective hΔ (by rw [hb i, hb j, hij]))
  let f₁ := moebiusFun α β γ δ f
  let g₁ := moebiusFun α β γ δ g
  have hf₁ : Meromorphic f₁ := meromorphic_moebiusFun hf
  have hg₁ : Meromorphic g₁ := meromorphic_moebiusFun hg
  have hfg₁_ne : ¬ (f₁ =ᶠ[codiscrete ℂ] g₁) := fun heq ↦ hfg_ne <| by
    filter_upwards [moebiusFun_inv_codiscrete hf hnf hΔ,
      moebiusFun_inv_codiscrete hg hng hΔ, heq] with z h1 h2 h3
    dsimp only [f₁, g₁] at h3
    rw [← h1, ← h2]
    exact congrArg (fun u ↦ (δ * u + -β) / ((-γ) * u + α)) h3
  have hntop_fg : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ f₁ w - g₁ w) z ≠ ⊤ := fun z htop ↦
    hfg₁_ne (((hf₁.fun_sub hg₁).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
      ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw)
  have hdiv_le : ∑ i : Fin 4, (valueDivisor f₁ (b i : ℂ)).truncate₁ ≤
      (divisor (fun w ↦ f₁ w - g₁ w) univ)⁺ := fun z ↦ by
    rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    by_cases hex : ∃ i : Fin 4, 0 < valueMultiplicity f₁ (b i : ℂ) z
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsum_eq : ∑ i : Fin 4, (valueDivisor f₁ (b i : ℂ)).truncate₁ z = 1 := by
        rw [Finset.sum_eq_single i₀]
        · rw [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply]
          exact min_eq_right (by exact_mod_cast hi₀)
        · intro j _ hji
          have hj0 : valueMultiplicity f₁ (b j : ℂ) z = 0 := by
            by_contra hne0
            exact hji (hb_inj (WithTop.coe_eq_coe.mp
              (valueMultiplicity_eq_of_pos_of_pos hf₁ hi₀ (Nat.pos_of_ne_zero hne0)).symm))
          rw [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply, hj0]; simp
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      have hsh := shareValueWithWeight_moebiusFun hf hg hnf hng hΔ (hshare i₀); rw [hb i₀] at hsh
      have hg_pos : 0 < valueMultiplicity g₁ (b i₀ : ℂ) z := by
        have hiff := shareValueWithWeight_iff.mp hsh z; simp only [top_add, min_top_right] at hiff
        have h' : (valueMultiplicity f₁ (b i₀ : ℂ) z : ℕ∞) =
            (valueMultiplicity g₁ (b i₀ : ℂ) z : ℕ∞) := hiff
        rw [Nat.cast_inj] at h'; rwa [← h']
      have hord_pos : ∀ (u : ℂ → ℂ), Meromorphic u → 0 < valueMultiplicity u (b i₀ : ℂ) z →
          1 ≤ meromorphicOrderAt (fun w ↦ u w - b i₀) z := fun u hu hup ↦ by
        rw [valueMultiplicity_coe,
          divisor_apply (hu.fun_sub (Meromorphic.const _)).meromorphicOn (mem_univ z)] at hup
        cases ho : meromorphicOrderAt (fun w ↦ u w - b i₀) z with
        | top => exact le_top
        | coe n => rw [ho, WithTop.untop₀_coe] at hup; exact WithTop.coe_le_coe.mpr (by omega)
      have hord_fg : 1 ≤ meromorphicOrderAt (fun w ↦ f₁ w - g₁ w) z := by
        have hsum_fn : (fun w ↦ f₁ w - g₁ w) =
            (fun w ↦ f₁ w - b i₀) + -(fun w ↦ g₁ w - b i₀) := by
          ext w; simp [sub_eq_add_neg]
        have hg_neg : (1 : WithTop ℤ) ≤ meromorphicOrderAt (-(fun w ↦ g₁ w - b i₀)) z := by
          rw [← meromorphicOrderAt_neg]; exact hord_pos g₁ hg₁ hg_pos
        rw [hsum_fn]
        exact (le_min (hord_pos f₁ hf₁ hi₀) hg_neg).trans
          (meromorphicOrderAt_add ((hf₁ z).fun_sub (MeromorphicAt.const _ z))
            ((hg₁ z).fun_sub (MeromorphicAt.const _ z)).neg)
      rw [hsum_eq, Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply (hf₁.fun_sub hg₁).meromorphicOn (mem_univ z)]
      cases ho : meromorphicOrderAt (fun w ↦ f₁ w - g₁ w) z with
      | top => exact absurd ho (hntop_fg z)
      | coe n =>
        have hn := WithTop.coe_le_coe.mp (ho ▸ hord_fg)
        rw [WithTop.untop₀_coe]; exact le_trans (by exact_mod_cast hn) (le_posPart n)
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply,
          Nat.eq_zero_of_le_zero (hex i)]; simp]
      rw [Function.locallyFinsuppWithin.posPart_apply]; exact posPart_nonneg _
  obtain ⟨Cfg, _, hCfg⟩ := exists_logCounting_le_characteristic_add_const (hf₁.fun_sub hg₁) 0
  obtain ⟨C₁, _, hC₁⟩ := exists_characteristic_moebius_bound hf hΔ
  obtain ⟨C₂, _, hC₂⟩ := exists_characteristic_moebius_bound hg hΔ
  obtain ⟨S_smt_f, hS_smt_f, hbound_f⟩ :=
    second_main_theorem_meromorphic hf hnf (Finset.univ.image a)
  obtain ⟨S_smt_g, hS_smt_g, hbound_g⟩ :=
    second_main_theorem_meromorphic hg hng (Finset.univ.image a)
  have hfg_char : ∀ r : ℝ, 1 ≤ r →
      ∑ i : Fin 4, truncatedLogCounting f (a i) r ≤
        characteristic f₁ ⊤ r + characteristic g₁ ⊤ r + (Real.log 2 + Cfg) := fun r hr ↦ by
    have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
    simp only [map_sum, Finset.sum_apply, logCounting_valueDivisor_truncate₁,
      ← logCounting_zero] at hlog
    have hsum_le : ∑ i : Fin 4, truncatedLogCounting f (a i) r ≤
        logCounting (fun w ↦ f₁ w - g₁ w) 0 r :=
      (Finset.sum_le_sum fun i _ ↦ by
        rw [← truncatedLogCounting_moebiusFun hf hnf hΔ (a i) r, hb i]).trans hlog
    have hneg : characteristic (-g₁) ⊤ r = characteristic g₁ ⊤ r := by
      have hdiv : divisor (-g₁) univ = divisor g₁ univ := by
        ext z; rw [divisor_apply hg₁.neg.meromorphicOn (mem_univ z),
          divisor_apply hg₁.meromorphicOn (mem_univ z), ← meromorphicOrderAt_neg]
      simp [characteristic, proximity_top, logCounting_top, hdiv]
    have hadd : characteristic (fun w ↦ f₁ w - g₁ w) ⊤ r ≤
        characteristic f₁ ⊤ r + characteristic g₁ ⊤ r + Real.log 2 := by
      have hfn : f₁ + -g₁ = fun w ↦ f₁ w - g₁ w := by ext w; simp [sub_eq_add_neg]
      rw [← hfn]; simpa [hneg] using characteristic_add_top_le hf₁ hg₁.neg hr
    linarith [hCfg r hr]
  have himg_card : (Finset.univ.image a).card = 4 := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_fin]
  have himg_sum_f : ∀ r, ∑ x ∈ Finset.univ.image a, truncatedLogCounting f x r =
      ∑ i : Fin 4, truncatedLogCounting f (a i) r := fun _ ↦
    Finset.sum_image fun _ _ _ _ hij ↦ ha hij
  have himg_sum_g : ∀ r, ∑ x ∈ Finset.univ.image a, truncatedLogCounting g x r =
      ∑ i : Fin 4, truncatedLogCounting f (a i) r := fun _ ↦ by
    rw [Finset.sum_image fun _ _ _ _ hij ↦ ha hij]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [truncatedLogCounting_eq_of_shareValueWithWeight (hshare i)]
  let C_tot := C₁ + C₂ + Real.log 2 + Cfg
  have hTf_le : ∀ᶠ r in atTop, characteristic f ⊤ r - characteristic g ⊤ r ≤ S_smt_f r + C_tot := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC₁, hC₂] with r hr1 h1 h2
    have hsmt := hbound_f r hr1; rw [himg_card, himg_sum_f r] at hsmt
    norm_num at hsmt; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1, hfg_char r hr1]
  have hTg_le : ∀ᶠ r in atTop, characteristic g ⊤ r - characteristic f ⊤ r ≤ S_smt_g r + C_tot := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC₁, hC₂] with r hr1 h1 h2
    have hsmt := hbound_g r hr1; rw [himg_card, himg_sum_g r] at hsmt
    norm_num at hsmt; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1, hfg_char r hr1]
  have hgf_mul : ∃ E₀ : Set ℝ, HasZeroUpperDensity E₀ ∧
      ∀ᶠ r in atTop, r ∉ E₀ → characteristic g ⊤ r ≤ 2 * characteristic f ⊤ r := by
    obtain ⟨Eg, hEg, hSg⟩ := (isSmallError_def g _).mp
      (hS_smt_g.add (IsSmallError.of_const_of_not_const hg hng C_tot))
    exact ⟨Eg, hEg, by
      filter_upwards [hTg_le, hSg (1 / 2) (by norm_num)] with r hle hsg hrE
      linarith [(abs_le.mp (hsg hrE)).2]⟩
  have htrans_gf : ∀ S : ℝ → ℝ, IsSmallError g S → IsSmallError f S :=
    fun S hS ↦ IsSmallError.of_characteristic_le_mul two_pos hgf_mul hS
  have hS_diff : IsSmallError f (fun r ↦ characteristic f ⊤ r - characteristic g ⊤ r) := by
    have hSf_small := (hS_smt_f.add (IsSmallError.of_const_of_not_const hf hnf C_tot)).of_abs_le
      (Eventually.of_forall fun _ ↦ by rw [abs_abs])
    have hSg_small := htrans_gf _ ((hS_smt_g.add
      (IsSmallError.of_const_of_not_const hg hng C_tot)).of_abs_le
      (Eventually.of_forall fun _ ↦ by rw [abs_abs]))
    refine IsSmallError.of_abs_le ?_ (hSf_small.add hSg_small)
    filter_upwards [hTf_le, hTg_le] with r h1 h2
    exact (abs_le.mpr
      ⟨by linarith [le_abs_self (S_smt_g r + C_tot), abs_nonneg (S_smt_f r + C_tot)],
        by linarith [le_abs_self (S_smt_f r + C_tot), abs_nonneg (S_smt_g r + C_tot)]⟩).trans
      (le_abs_self _)
  have hsum_eq : IsSmallError f (fun r ↦ (∑ i : Fin 4, truncatedLogCounting f (a i) r) -
      2 * characteristic f ⊤ r) := by
    have hdiff_rev : IsSmallError f (fun r ↦ characteristic g ⊤ r - characteristic f ⊤ r) :=
      IsSmallError.of_abs_le (Eventually.of_forall fun r ↦ by rw [abs_sub_comm]) hS_diff
    have h1 := (hdiff_rev.add (IsSmallError.of_const_of_not_const hf hnf C_tot)).of_abs_le
      (Eventually.of_forall fun _ ↦ by rw [abs_abs])
    refine IsSmallError.of_abs_le ?_
      (h1.add (hS_smt_f.of_abs_le (Eventually.of_forall fun _ ↦ by rw [abs_abs])))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC₁, hC₂] with r hr1 h1b h2b
    have hsmt := hbound_f r hr1; rw [himg_card, himg_sum_f r] at hsmt; norm_num at hsmt
    have hupp : (∑ i : Fin 4, truncatedLogCounting f (a i) r) - 2 * characteristic f ⊤ r ≤
        characteristic g ⊤ r - characteristic f ⊤ r + C_tot := by
      linarith [(abs_le.mp h1b).1, (abs_le.mp h2b).1, hfg_char r hr1]
    have hlow : -(S_smt_f r) ≤
        (∑ i : Fin 4, truncatedLogCounting f (a i) r) - 2 * characteristic f ⊤ r := by linarith
    have habs_l : -(|characteristic g ⊤ r - characteristic f ⊤ r + C_tot| + |S_smt_f r|) ≤
        (∑ i : Fin 4, truncatedLogCounting f (a i) r) - 2 * characteristic f ⊤ r := by
      linarith [le_abs_self (S_smt_f r),
        abs_nonneg (characteristic g ⊤ r - characteristic f ⊤ r + C_tot)]
    have habs_u : (∑ i : Fin 4, truncatedLogCounting f (a i) r) - 2 * characteristic f ⊤ r ≤
        |characteristic g ⊤ r - characteristic f ⊤ r + C_tot| + |S_smt_f r| := by
      linarith [le_abs_self (characteristic g ⊤ r - characteristic f ⊤ r + C_tot),
        abs_nonneg (S_smt_f r)]
    exact (abs_le.mpr ⟨habs_l, habs_u⟩).trans (le_abs_self _)
  exact ⟨hS_diff, htrans_gf, hsum_eq⟩

private lemma exists_two_non_small_indices {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : Fin 4 → WithTop ℂ}
    (hsum : IsSmallError f (fun r ↦ (∑ i : Fin 4, truncatedLogCounting f (a i) r) -
      2 * characteristic f ⊤ r)) :
    ∃ i₀ i₁ : Fin 4, i₀ ≠ i₁ ∧ ¬ IsSmallError f (truncatedLogCounting f (a i₀)) ∧
      ¬ IsSmallError f (truncatedLogCounting f (a i₁)) := by
  classical
  let bad : Finset (Fin 4) :=
    Finset.univ.filter fun i ↦ IsSmallError f (truncatedLogCounting f (a i))
  have hc_bad := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  simp only [Finset.card_univ, Fintype.card_fin] at hc_bad
  have hbad_le : bad.card ≤ 2 := by
    by_contra! hge3
    obtain ⟨j₀, hj₀_sub⟩ : ∃ j₀ : Fin 4, Finset.univ \ bad ⊆ {j₀} := by
      rcases (Finset.univ \ bad).eq_empty_or_nonempty with he | ⟨j₀, hj₀⟩
      · exact ⟨0, by rw [he]; exact Finset.empty_subset _⟩
      · exact ⟨j₀, fun j hj ↦ Finset.mem_singleton.mpr
          (Finset.card_le_one.mp (by omega : (Finset.univ \ bad).card ≤ 1) j hj j₀ hj₀)⟩
    obtain ⟨C, _, hC⟩ := exists_logCounting_le_characteristic_add_const hf (a j₀)
    have hbad_sum := IsSmallError.sum bad fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine not_isSmallError_characteristic_of_not_const hf hnf <| IsSmallError.of_abs_le ?_
      ((hbad_sum.sub hsum).add (IsSmallError.of_const_of_not_const hf hnf C))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hsplit : ∑ i : Fin 4, truncatedLogCounting f (a i) r =
        (∑ i ∈ bad, truncatedLogCounting f (a i) r) +
          (∑ i ∈ Finset.univ \ bad, truncatedLogCounting f (a i) r) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ bad)]
    have hgood_bound : ∑ i ∈ Finset.univ \ bad, truncatedLogCounting f (a i) r ≤
        characteristic f ⊤ r + C := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hj₀_sub fun _ _ _ ↦
        truncatedLogCounting_nonneg hr1).trans ?_
      rw [Finset.sum_singleton]; exact (truncatedLogCounting_le hr1).trans (hC r hr1)
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    exact (by linarith : characteristic f ⊤ r ≤ _).trans (le_abs_self _)
  obtain ⟨i₀, hi₀, i₁, hi₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ bad).card)
  exact ⟨i₀, i₁, hne,
    fun h ↦ (Finset.mem_sdiff.mp hi₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
    fun h ↦ (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

private lemma exists_remaining_two_indices (i₀ i₁ : Fin 4) (h01 : i₀ ≠ i₁) :
    ∃ i₂ i₃ : Fin 4, i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({i₀, i₁} : Finset (Fin 4)))
  rw [Finset.card_pair h01] at h1; simp only [Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨i₂, hi₂, i₃, hi₃, h23⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ {i₀, i₁}).card)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hi₂ hi₃
  exact ⟨i₂, i₃, Ne.symm hi₂.1, Ne.symm hi₃.1, Ne.symm hi₂.2, Ne.symm hi₃.2, h23⟩

private lemma four_value_H_zero_of_not_small {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) {c b₀ b₁ k : ℂ} (hb_ne : b₀ ≠ b₁)
    (hbc_ne : b₀ ≠ c) (hshare_0 : ShareValueWithWeight f g (b₀ : WithTop ℂ) ⊤)
    (hshare_1 : ShareValueWithWeight f g (b₁ : WithTop ℂ) ⊤)
    (hshare_c : ShareValueWithWeight f g (c : WithTop ℂ) ⊤)
    (hshare_top : ShareValueWithWeight f g ⊤ ⊤)
    (hnot_small : ¬ IsSmallError f (truncatedLogCounting f (b₀ : WithTop ℂ)))
    (hsmall_g : ∀ S : ℝ → ℝ, IsSmallError g S → IsSmallError f S)
    (hk0 : (b₀ - b₁)⁻¹ - k * (b₀ - c)⁻¹ = 0) :
    (fun z ↦ logDerivDiff f g b₁ z - k * logDerivDiff f g c z) =ᶠ[codiscrete ℂ] 0 := by
  let H := fun z ↦ logDerivDiff f g b₁ z - k * logDerivDiff f g c z
  have hH : Meromorphic H := (meromorphic_logDerivDiff b₁ hf hg).fun_sub
    ((Meromorphic.const k).fun_mul (meromorphic_logDerivDiff c hf hg))
  by_contra hne0
  have hntop : ∀ z : ℂ, meromorphicOrderAt H z ≠ ⊤ := fun z htop ↦
    hne0 (hH.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  have hdiv_le : (valueDivisor f (b₀ : WithTop ℂ)).truncate₁ ≤ (divisor H univ)⁺ := fun z ↦ by
    rw [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply]
    rcases Nat.eq_zero_or_pos (valueMultiplicity f (b₀ : WithTop ℂ) z) with hm0 | hmpos
    · rw [hm0]; simp [posPart_nonneg]
    · have hg_pos : 0 < valueMultiplicity g (b₀ : WithTop ℂ) z := by
        have h := shareValueWithWeight_iff.mp hshare_0 z; simp only [top_add, min_top_right] at h
        have heq : valueMultiplicity f (b₀ : WithTop ℂ) z =
            valueMultiplicity g (b₀ : WithTop ℂ) z := by exact_mod_cast h
        rwa [← heq]
      have htend_zero : ∀ u : ℂ → ℂ, Meromorphic u → 0 < valueMultiplicity u (b₀ : WithTop ℂ) z →
          Tendsto (fun w ↦ deriv u w / (u w - b₁) - k * (deriv u w / (u w - c)))
            (𝓝[≠] z) (𝓝 0) := by
        intro u hu hupos
        have hu_nn : 0 ≤ meromorphicOrderAt u z := by
          by_contra! hneg
          have hord_b0 : meromorphicOrderAt (fun w ↦ u w - b₀) z = meromorphicOrderAt u z := by
            rw [show (fun w ↦ u w - b₀) = u + fun _ ↦ -b₀ from funext fun w ↦ sub_eq_add_neg _ _]
            exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-b₀) z)
              (hneg.trans_le analyticAt_const.meromorphicOrderAt_nonneg)
          rw [valueMultiplicity_coe,
            divisor_apply (hu.fun_sub (Meromorphic.const b₀)).meromorphicOn (mem_univ z),
            hord_b0] at hupos
          cases ho : meromorphicOrderAt u z with
          | top => simp [ho] at hneg
          | coe n =>
            have := WithTop.coe_lt_coe.mp (ho ▸ hneg)
            rw [ho, WithTop.untop₀_coe] at hupos; omega
        let u₀ := toMeromorphicNFAt u z
        have hu₀_an := (hu z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hu_nn
        have hu₀_eq : u =ᶠ[𝓝[≠] z] u₀ := (hu z).eq_nhdsNE_toMeromorphicNFAt
        have hu₀_z : u₀ z = b₀ := by
          have hceq : (fun w ↦ u w - b₀) =ᶠ[𝓝[≠] z] fun w ↦ u₀ w - b₀ :=
            hu₀_eq.mono fun w hw ↦ by change u w - b₀ = u₀ w - b₀; rw [hw]
          have hpos : 0 < meromorphicOrderAt (fun w ↦ u₀ w - b₀) z := by
            rw [valueMultiplicity_coe,
              divisor_apply (hu.fun_sub (Meromorphic.const b₀)).meromorphicOn (mem_univ z)] at hupos
            cases ho : meromorphicOrderAt (fun w ↦ u w - b₀) z with
            | top => rw [← meromorphicOrderAt_congr hceq, ho]; exact WithTop.coe_lt_top 0
            | coe n =>
              rw [ho, WithTop.untop₀_coe] at hupos
              have hn : (0 : ℤ) < n := by omega
              rw [← meromorphicOrderAt_congr hceq, ho]; exact WithTop.coe_pos.mpr hn
          exact sub_eq_zero.mp (tendsto_nhds_unique
            (hu₀_an.sub analyticAt_const).continuousAt.continuousWithinAt.tendsto
            (tendsto_zero_of_meromorphicOrderAt_pos hpos))
        have hcont : ContinuousAt (fun w ↦ deriv u₀ w * ((u₀ w - b₁)⁻¹ - k * (u₀ w - c)⁻¹)) z :=
          hu₀_an.deriv.continuousAt.mul <|
            ((hu₀_an.continuousAt.sub continuousAt_const).inv₀
              (show u₀ z - b₁ ≠ 0 by rw [hu₀_z]; exact sub_ne_zero.mpr hb_ne)).sub
              (continuousAt_const.mul ((hu₀_an.continuousAt.sub continuousAt_const).inv₀
                (show u₀ z - c ≠ 0 by rw [hu₀_z]; exact sub_ne_zero.mpr hbc_ne)))
        have hval0 : deriv u₀ z * ((u₀ z - b₁)⁻¹ - k * (u₀ z - c)⁻¹) = 0 := by
          rw [hu₀_z, hk0, mul_zero]
        refine (hval0 ▸ hcont.continuousWithinAt.tendsto).congr' ?_
        filter_upwards [hu₀_eq, hu₀_eq.nhdsNE_deriv] with w hwu hwdw
        rw [← hwu, ← hwdw]; ring
      have hH_pos : 0 < meromorphicOrderAt H z :=
        (tendsto_zero_iff_meromorphicOrderAt_pos (hH z)).mp <| by
          simpa only [sub_self] using ((htend_zero f hf hmpos).sub (htend_zero g hg hg_pos)).congr
            fun w ↦ by simp only [H, logDerivDiff_def]; ring
      rw [min_eq_right (by exact_mod_cast hmpos : (1 : ℤ) ≤ _),
        Function.locallyFinsuppWithin.posPart_apply, divisor_apply hH.meromorphicOn (mem_univ z)]
      cases ho : meromorphicOrderAt H z with
      | top => exact absurd ho (hntop z)
      | coe n =>
        have hn := WithTop.coe_lt_coe.mp (ho ▸ hH_pos)
        rw [WithTop.untop₀_coe]; exact le_trans (by exact_mod_cast hn) (le_posPart n)
  obtain ⟨CH, _, hCH⟩ := exists_logCounting_le_characteristic_add_const hH 0
  have hlog_top0 : ∀ r, logCounting H ⊤ r = 0 := fun r ↦ by
    have hdiv0 : (divisor H univ)⁻ = 0 := by
      ext z
      have hnn1 := meromorphicOrderAt_logDerivDiff_nonneg_of_share_cm hf hg hshare_1 hshare_top z
      have hnn2 := meromorphicOrderAt_logDerivDiff_nonneg_of_share_cm hf hg hshare_c hshare_top z
      have hnn2' : 0 ≤ meromorphicOrderAt (fun w ↦ -k * logDerivDiff f g c w) z := by
        by_cases hk0' : -k = 0
        · simp [hk0', meromorphicOrderAt_const]
        · rw [show (fun w ↦ -k * logDerivDiff f g c w) =
              fun w ↦ (-k) • logDerivDiff f g c w from rfl,
            meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hk0']; exact hnn2
      have hH_nn : 0 ≤ meromorphicOrderAt H z := by
        rw [show H = logDerivDiff f g b₁ + fun w ↦ -k * logDerivDiff f g c w from
          funext fun w ↦ by dsimp only [H]; simp [sub_eq_add_neg, neg_mul]]
        exact (le_min hnn1 hnn2').trans
          (meromorphicOrderAt_add (meromorphicAt_logDerivDiff (hf z) (hg z))
            ((MeromorphicAt.const (-k) z).fun_mul (meromorphicAt_logDerivDiff (hf z) (hg z))))
      have hp0 := poleMultiplicity_eq_zero_of_nonneg hH hH_nn
      rw [poleMultiplicity_def] at hp0
      change (divisor H univ)⁻ z = 0
      rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
    simp [logCounting_top, hdiv0]
  have hprox_H : IsSmallError f (fun r ↦ proximity H ⊤ r) := by
    obtain ⟨S₁, S₂, hS₁, hS₂, hle1⟩ := proximity_logDerivDiff_le_isSmallError hf hg hnf hng b₁
    obtain ⟨S₃, S₄, hS₃, hS₄, hle2⟩ := proximity_logDerivDiff_le_isSmallError hf hg hnf hng c
    refine IsSmallError.of_abs_le ?_ (((hS₁.add (hsmall_g S₂ hS₂)).add
      ((hS₃.add (hsmall_g S₄ hS₄)).add
        (IsSmallError.of_const_of_not_const hf hnf (Real.posLog ‖k‖ + Real.log 2)))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    have hsum_eq : H = logDerivDiff f g b₁ + fun w ↦ (-k) * logDerivDiff f g c w := by
      ext w; simp [H, sub_eq_add_neg, neg_mul]
    have h1 := proximity_add_top_le (meromorphic_logDerivDiff b₁ hf hg)
      ((Meromorphic.const (-k)).fun_mul (meromorphic_logDerivDiff c hf hg)) r
    have h2 := proximity_mul_top_le (Meromorphic.const (-k)) (meromorphic_logDerivDiff c hf hg) r
    change proximity (fun w ↦ (-k) * logDerivDiff f g c w) ⊤ r ≤
      proximity (fun _ : ℂ ↦ -k) ⊤ r + proximity (logDerivDiff f g c) ⊤ r at h2
    have hc : proximity (fun _ : ℂ ↦ -k) ⊤ r = Real.posLog ‖-k‖ := by simp [proximity_const]
    have hle1r := hle1 r; have hle2r := hle2 r
    have hp1 : 0 ≤ S₁ r + S₂ r := (proximity_nonneg r).trans hle1r
    have hp2 : 0 ≤ S₃ r + S₄ r := (proximity_nonneg r).trans hle2r
    have hp3 : 0 ≤ Real.posLog ‖k‖ + Real.log 2 :=
      add_nonneg Real.posLog_nonneg (Real.log_nonneg (by norm_num))
    rw [norm_neg] at hc
    have hbd_H : proximity H ⊤ r ≤
        (S₁ r + S₂ r) + ((S₃ r + S₄ r) + (Real.posLog ‖k‖ + Real.log 2)) := by
      rw [hsum_eq]; simp only [Pi.add_apply] at h1; linarith
    rw [abs_of_nonneg (proximity_nonneg r), abs_of_nonneg (by linarith)]; exact hbd_H
  exact hnot_small <| IsSmallError.of_abs_le (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have h1 := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    simp only [logCounting_valueDivisor_truncate₁, ← logCounting_zero] at h1
    have h2 := hCH r hr1
    change logCounting H 0 r ≤ proximity H ⊤ r + logCounting H ⊤ r + CH at h2
    rw [hlog_top0 r, add_zero] at h2
    rw [abs_of_nonneg (truncatedLogCounting_nonneg hr1)]
    exact (by linarith : truncatedLogCounting f (b₀ : WithTop ℂ) r ≤ proximity H ⊤ r + CH).trans
      (le_abs_self _)) (hprox_H.add (IsSmallError.of_const_of_not_const hf hnf CH))

private lemma moebius_pullback_of_logDerivDiff_zero {f₀ g₀ : ℂ → ℂ} (hf₀ : Meromorphic f₀)
    (hg₀ : Meromorphic g₀) (hnf₀ : ¬ ∃ w : ℂ, f₀ =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng₀ : ¬ ∃ w : ℂ, g₀ =ᶠ[codiscrete ℂ] fun _ ↦ w) {b : ℂ}
    (hzero : logDerivDiff f₀ g₀ b =ᶠ[codiscrete ℂ] 0) :
    ∃ α' β' γ' δ' : ℂ, α' * δ' - β' * γ' ≠ 0 ∧
      f₀ =ᶠ[codiscrete ℂ] moebiusFun α' β' γ' δ' g₀ := by
  have hlog : (fun z ↦ deriv (fun w ↦ f₀ w - b) z / (f₀ z - b)) =ᶠ[codiscrete ℂ]
      fun z ↦ deriv (fun w ↦ g₀ w - b) z / (g₀ z - b) := by
    filter_upwards [hzero] with z hz
    simp only [logDerivDiff_def, deriv_sub_const, Pi.zero_apply, sub_eq_zero] at hz ⊢; exact hz
  obtain ⟨A, hA0, hmul⟩ := eventuallyEq_mul_const_of_deriv_div_eq
    (hf₀.fun_sub (Meromorphic.const b)) (hg₀.fun_sub (Meromorphic.const b))
    (not_eventuallyEq_codiscrete_zero_of_not_const hnf₀ b)
    (not_eventuallyEq_codiscrete_zero_of_not_const hng₀ b) hlog
  exact ⟨A, b - A * b, 0, 1, by simpa using hA0, hmul.mono fun z hz ↦ by
    dsimp only [moebiusFun]; rw [zero_mul, zero_add, div_one]; linear_combination hz⟩

/-- **Nevanlinna's Four-Value Theorem**: if two non-codiscretely-constant meromorphic functions
`f, g : ℂ → ℂ` share four distinct values `a 0, a 1, a 2, a 3 : WithTop ℂ` CM
(`ShareValueWithWeight f g (a i) ⊤`), then `f` and `g` are related codiscretely by a
non-degenerate Möbius transformation `f z = (α * g z + β) / (γ * g z + δ)` with
`α * δ - β * γ ≠ 0`. -/
theorem nevanlinna_four_value_theorem {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a : Fin 4 → WithTop ℂ} (ha : Function.Injective a)
    (hshare : ∀ i : Fin 4, ShareValueWithWeight f g (a i) ⊤) :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      ∀ᶠ z in codiscrete ℂ, f z = (α * g z + β) / (γ * g z + δ) := by
  by_cases hfg : f =ᶠ[codiscrete ℂ] g
  · refine ⟨1, 0, 0, 1, by norm_num, hfg.mono fun z hz ↦ ?_⟩; simpa using hz
  obtain ⟨_, hsmall_gf, hsum_eq⟩ :=
    characteristic_eq_characteristic_of_share_four hf hg hnf hng ha hshare hfg
  obtain ⟨i₀, i₁, h01, hns0, hns1⟩ := exists_two_non_small_indices hf hnf hsum_eq
  obtain ⟨i₂, i₃, h02, h03, h12, h13, h23⟩ := exists_remaining_two_indices i₀ i₁ h01
  obtain ⟨α₁, β₁, γ₁, δ₁, hΔ₁, hb0, hb1, hb3⟩ :=
    exists_moebius_triple_zero_one_top (a i₀) (a i₁) (a i₃) (ha.ne h01) (ha.ne h03) (ha.ne h13)
  have hc_ne_top : moebiusVal α₁ β₁ γ₁ δ₁ (a i₂) ≠ ⊤ := by
    rw [← hb3]; exact fun h ↦ h23 (ha (moebiusVal_injective hΔ₁ h))
  obtain ⟨c, hc_eq⟩ := WithTop.ne_top_iff_exists.mp hc_ne_top
  have hc0 : c ≠ 0 := fun h0 ↦ h02 (ha (moebiusVal_injective hΔ₁ (by
    rw [hb0, ← hc_eq, h0]; rfl))).symm
  have hc1 : c ≠ 1 := fun h1 ↦ h12 (ha (moebiusVal_injective hΔ₁ (by rw [hb1, ← hc_eq, h1])))
  let f₀ := moebiusFun α₁ β₁ γ₁ δ₁ f
  let g₀ := moebiusFun α₁ β₁ γ₁ δ₁ g
  have hf₀ : Meromorphic f₀ := meromorphic_moebiusFun hf
  have hg₀ : Meromorphic g₀ := meromorphic_moebiusFun hg
  have hnf₀ := not_const_moebiusFun hf hnf hΔ₁; have hng₀ := not_const_moebiusFun hg hng hΔ₁
  have hfg₀_ne : ¬ (f₀ =ᶠ[codiscrete ℂ] g₀) := fun heq ↦ hfg <| by
    filter_upwards [moebiusFun_inv_codiscrete hf hnf hΔ₁,
      moebiusFun_inv_codiscrete hg hng hΔ₁, heq] with z h1 h2 h3
    dsimp only [f₀, g₀] at h3
    rw [← h1, ← h2]
    exact congrArg (fun u ↦ (δ₁ * u + -β₁) / ((-γ₁) * u + α₁)) h3
  have hsh0 : ShareValueWithWeight f₀ g₀ 0 ⊤ := by
    simpa [hb0] using shareValueWithWeight_moebiusFun hf hg hnf hng hΔ₁ (hshare i₀)
  have hsh1 : ShareValueWithWeight f₀ g₀ (1 : ℂ) ⊤ := by
    simpa [hb1] using shareValueWithWeight_moebiusFun hf hg hnf hng hΔ₁ (hshare i₁)
  have hshc : ShareValueWithWeight f₀ g₀ (c : ℂ) ⊤ := by
    simpa [hc_eq] using shareValueWithWeight_moebiusFun hf hg hnf hng hΔ₁ (hshare i₂)
  have hshtop : ShareValueWithWeight f₀ g₀ ⊤ ⊤ := by
    simpa [hb3] using shareValueWithWeight_moebiusFun hf hg hnf hng hΔ₁ (hshare i₃)
  have hns_f₀_0 : ¬ IsSmallError f₀ (truncatedLogCounting f₀ 0) := fun hsm ↦ hns0 <| by
    have heq : truncatedLogCounting f₀ 0 = truncatedLogCounting f (a i₀) := by
      ext r; simpa [f₀, hb0] using truncatedLogCounting_moebiusFun hf hnf hΔ₁ (a i₀) r
    exact (isSmallError_moebiusFun_iff hf hnf hΔ₁).mp (heq ▸ hsm)
  have hns_f₀_1 : ¬ IsSmallError f₀ (truncatedLogCounting f₀ (1 : ℂ)) := fun hsm ↦ hns1 <| by
    have heq : truncatedLogCounting f₀ (1 : ℂ) = truncatedLogCounting f (a i₁) := by
      ext r; simpa [f₀, hb1] using truncatedLogCounting_moebiusFun hf hnf hΔ₁ (a i₁) r
    exact (isSmallError_moebiusFun_iff hf hnf hΔ₁).mp (heq ▸ hsm)
  have hsmall_g₀_f₀ : ∀ S : ℝ → ℝ, IsSmallError g₀ S → IsSmallError f₀ S := fun S hS ↦
    (isSmallError_moebiusFun_iff hf hnf hΔ₁).mpr
      (hsmall_gf S ((isSmallError_moebiusFun_iff hg hng hΔ₁).mp hS))
  have hpull : ∀ {α₂ β₂ γ₂ δ₂ : ℂ}, α₂ * δ₂ - β₂ * γ₂ ≠ 0 →
      f₀ =ᶠ[codiscrete ℂ] moebiusFun α₂ β₂ γ₂ δ₂ g₀ →
      ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
        ∀ᶠ z in codiscrete ℂ, f z = (α * g z + β) / (γ * g z + δ) := by
    intro α₂ β₂ γ₂ δ₂ hΔ₂ heq₀
    obtain ⟨hΔ₂₃, hcomp₂⟩ := moebiusFun_comp_codiscrete hg hng hΔ₁ hΔ₂
    have hΔ₁_inv : δ₁ * α₁ - (-β₁) * (-γ₁) ≠ 0 := fun h ↦ hΔ₁ (by linear_combination h)
    obtain ⟨hΔ_fin, hcomp₃⟩ := moebiusFun_comp_codiscrete hg hng hΔ₂₃ hΔ₁_inv
    refine ⟨_, _, _, _, hΔ_fin, ?_⟩
    filter_upwards [moebiusFun_inv_codiscrete hf hnf hΔ₁, heq₀, hcomp₂, hcomp₃] with z h1 h2 h3 h4
    have h23 : moebiusFun α₁ β₁ γ₁ δ₁ f z =
        moebiusFun (α₂ * α₁ + β₂ * γ₁) (α₂ * β₁ + β₂ * δ₁)
          (γ₂ * α₁ + δ₂ * γ₁) (γ₂ * β₁ + δ₂ * δ₁) g z := (h2 : f₀ z = _).trans h3
    have hlhs : f z = moebiusFun δ₁ (-β₁) (-γ₁) α₁
        (moebiusFun (α₂ * α₁ + β₂ * γ₁) (α₂ * β₁ + β₂ * δ₁)
          (γ₂ * α₁ + δ₂ * γ₁) (γ₂ * β₁ + δ₂ * δ₁) g) z := by
      rw [← h1]; dsimp only [moebiusFun] at h23 ⊢; rw [h23]
    exact hlhs.trans h4
  let ψ₁ := logDerivDiff f₀ g₀ 0; let ψ₂ := logDerivDiff f₀ g₀ 1; let ψ₃ := logDerivDiff f₀ g₀ c
  by_cases hψ₁ : ψ₁ =ᶠ[codiscrete ℂ] 0
  · obtain ⟨_, _, _, _, hΔ₂, heq₀⟩ := moebius_pullback_of_logDerivDiff_zero hf₀ hg₀ hnf₀ hng₀ hψ₁
    exact hpull hΔ₂ heq₀
  by_cases hψ₂ : ψ₂ =ᶠ[codiscrete ℂ] 0
  · obtain ⟨_, _, _, _, hΔ₂, heq₀⟩ := moebius_pullback_of_logDerivDiff_zero hf₀ hg₀ hnf₀ hng₀ hψ₂
    exact hpull hΔ₂ heq₀
  by_cases hψ₃ : ψ₃ =ᶠ[codiscrete ℂ] 0
  · obtain ⟨_, _, _, _, hΔ₂, heq₀⟩ := moebius_pullback_of_logDerivDiff_zero hf₀ hg₀ hnf₀ hng₀ hψ₃
    exact hpull hΔ₂ heq₀
  have hH₀ : (fun z ↦ ψ₂ z - c * ψ₃ z) =ᶠ[codiscrete ℂ] 0 :=
    four_value_H_zero_of_not_small hf₀ hg₀ hnf₀ hng₀ zero_ne_one hc0.symm hsh0 hsh1 hshc hshtop
      hns_f₀_0 hsmall_g₀_f₀ (by field_simp [hc0]; ring)
  have hH₁ : (fun z ↦ ψ₁ z - (1 - c) * ψ₃ z) =ᶠ[codiscrete ℂ] 0 :=
    four_value_H_zero_of_not_small hf₀ hg₀ hnf₀ hng₀ one_ne_zero (Ne.symm hc1) hsh1 hsh0 hshc hshtop
      hns_f₀_1 hsmall_g₀_f₀ (by field_simp [sub_ne_zero.mpr hc1.symm]; ring)
  have hlog_u : ∀ u : ℂ → ℂ, Meromorphic u → (¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w) →
      (fun z ↦ deriv (fun w ↦ u w * (u w - 1) / (u w - c)) z / (u z * (u z - 1) / (u z - c)))
        =ᶠ[codiscrete ℂ] fun z ↦
          deriv u z * (u z ^ 2 - 2 * c * u z + c) / (u z * (u z - 1) * (u z - c)) := by
    intro u hu hnu
    filter_upwards [hu.meromorphicOn.analyticAt_mem_codiscreteWithin,
      ne_const_codiscrete_of_not_const hu hnu 0, ne_const_codiscrete_of_not_const hu hnu 1,
      ne_const_codiscrete_of_not_const hu hnu c] with z hau hu0 hu1 huc
    have hsub1 : u z - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hsubc : u z - c ≠ 0 := sub_ne_zero.mpr huc
    have hd_num : HasDerivAt (fun w ↦ u w * (u w - 1))
        (deriv u z * (u z - 1) + u z * deriv u z) z := by
      simpa using hau.differentiableAt.hasDerivAt.fun_mul
        (hau.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const z (1 : ℂ)))
    have hd_den : HasDerivAt (fun w ↦ u w - c) (deriv u z) z := by
      simpa using hau.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const z c)
    rw [(hd_num.fun_div hd_den hsubc).deriv]; field_simp [hu0, hsub1, hsubc]; ring
  have hlog_FG : (fun z ↦ deriv (fun w ↦ f₀ w * (f₀ w - 1) / (f₀ w - c)) z /
        (f₀ z * (f₀ z - 1) / (f₀ z - c))) =ᶠ[codiscrete ℂ]
      fun z ↦ deriv (fun w ↦ g₀ w * (g₀ w - 1) / (g₀ w - c)) z /
        (g₀ z * (g₀ z - 1) / (g₀ z - c)) := by
    filter_upwards [hlog_u f₀ hf₀ hnf₀, hlog_u g₀ hg₀ hng₀, hH₀, hH₁,
      ne_const_codiscrete_of_not_const hf₀ hnf₀ 0, ne_const_codiscrete_of_not_const hf₀ hnf₀ 1,
      ne_const_codiscrete_of_not_const hf₀ hnf₀ c,
      ne_const_codiscrete_of_not_const hg₀ hng₀ 0, ne_const_codiscrete_of_not_const hg₀ hng₀ 1,
      ne_const_codiscrete_of_not_const hg₀ hng₀ c]
      with z hlf hlg h0z h1z hf0z hf1z hfcz hg0z hg1z hgcz
    rw [hlf, hlg]
    dsimp only [Pi.zero_apply] at h0z h1z
    have hsum : ψ₁ z + ψ₂ z - ψ₃ z = 0 := by linear_combination h0z + h1z
    simp only [ψ₁, ψ₂, ψ₃, logDerivDiff_def, sub_zero] at hsum
    have hf1' : f₀ z - 1 ≠ 0 := sub_ne_zero.mpr hf1z
    have hfc' : f₀ z - c ≠ 0 := sub_ne_zero.mpr hfcz
    have hg1' : g₀ z - 1 ≠ 0 := sub_ne_zero.mpr hg1z
    have hgc' : g₀ z - c ≠ 0 := sub_ne_zero.mpr hgcz
    apply eq_of_sub_eq_zero; field_simp [hf0z, hf1', hfc', hg0z, hg1', hgc'] at hsum ⊢
    linear_combination hsum
  have hdf₀_ne := ne_zero_codiscrete_of_not_zero hf₀.deriv fun hd0 ↦
    hnf₀ (eventuallyEq_const_of_deriv_eventuallyEq_zero hf₀ hd0)
  have hdg₀_ne := ne_zero_codiscrete_of_not_zero hg₀.deriv fun hd0 ↦
    hng₀ (eventuallyEq_const_of_deriv_eventuallyEq_zero hg₀ hd0)
  have hpoly_eq : (fun z ↦ 2 * f₀ z * g₀ z - f₀ z - g₀ z) =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hlog_FG, hlog_u f₀ hf₀ hnf₀, hlog_u g₀ hg₀ hng₀, hH₀, hH₁, hdf₀_ne, hdg₀_ne,
      ne_const_codiscrete_of_not_const hf₀ hnf₀ 0, ne_const_codiscrete_of_not_const hf₀ hnf₀ 1,
      ne_const_codiscrete_of_not_const hf₀ hnf₀ c,
      ne_const_codiscrete_of_not_const hg₀ hng₀ 0, ne_const_codiscrete_of_not_const hg₀ hng₀ 1,
      ne_const_codiscrete_of_not_const hg₀ hng₀ c,
      ne_zero_codiscrete_of_not_zero (hf₀.fun_sub hg₀) fun h0 ↦
        hfg₀_ne (h0.mono fun _ hw ↦ sub_eq_zero.mp hw)]
      with z hfg_log hlf hlg h0z h1z hdf hdg hf0z hf1z hfcz hg0z hg1z hgcz hfgz
    rw [hlf, hlg] at hfg_log
    dsimp only [Pi.zero_apply] at h0z h1z
    have hf1' : f₀ z - 1 ≠ 0 := sub_ne_zero.mpr hf1z
    have hfc' : f₀ z - c ≠ 0 := sub_ne_zero.mpr hfcz
    have hg1' : g₀ z - 1 ≠ 0 := sub_ne_zero.mpr hg1z
    have hgc' : g₀ z - c ≠ 0 := sub_ne_zero.mpr hgcz
    have hII : deriv f₀ z * ((2 * c - 1) * f₀ z - c) / (f₀ z * (f₀ z - 1)) =
        deriv g₀ z * ((2 * c - 1) * g₀ z - c) / (g₀ z * (g₀ z - 1)) := by
      have hc_eq' : c * ψ₁ z - (1 - c) * ψ₂ z = 0 := by linear_combination c * h1z - (1 - c) * h0z
      simp only [ψ₁, ψ₂, logDerivDiff_def, sub_zero] at hc_eq'
      apply eq_of_sub_eq_zero; field_simp [hf0z, hf1', hg0z, hg1'] at hc_eq' ⊢
      linear_combination hc_eq'
    have hcross : ((2 * c - 1) * g₀ z - c) * (f₀ z ^ 2 - 2 * c * f₀ z + c) * (g₀ z - c) -
        ((2 * c - 1) * f₀ z - c) * (g₀ z ^ 2 - 2 * c * g₀ z + c) * (f₀ z - c) = 0 := by
      have hmul : (deriv f₀ z * ((2 * c - 1) * f₀ z - c) / (f₀ z * (f₀ z - 1))) *
            (deriv g₀ z * (g₀ z ^ 2 - 2 * c * g₀ z + c) / (g₀ z * (g₀ z - 1) * (g₀ z - c))) =
          (deriv g₀ z * ((2 * c - 1) * g₀ z - c) / (g₀ z * (g₀ z - 1))) *
            (deriv f₀ z * (f₀ z ^ 2 - 2 * c * f₀ z + c) / (f₀ z * (f₀ z - 1) * (f₀ z - c))) := by
        rw [hII, hfg_log]
      field_simp [hdf, hdg, hf0z, hf1', hfc', hg0z, hg1', hgc'] at hmul
      linear_combination -hmul
    rw [show ((2 * c - 1) * g₀ z - c) * (f₀ z ^ 2 - 2 * c * f₀ z + c) * (g₀ z - c) -
        ((2 * c - 1) * f₀ z - c) * (g₀ z ^ 2 - 2 * c * g₀ z + c) * (f₀ z - c) =
        c * (c - 1) * (f₀ z - g₀ z) * (2 * f₀ z * g₀ z - f₀ z - g₀ z) by ring] at hcross
    exact (mul_eq_zero.mp hcross).resolve_left
      (mul_ne_zero (mul_ne_zero hc0 (sub_ne_zero.mpr hc1)) hfgz)
  refine hpull (α₂ := 1) (β₂ := 0) (γ₂ := 2) (δ₂ := -1) (by norm_num) ?_
  filter_upwards [hpoly_eq, ne_const_codiscrete_of_not_const hg₀ hng₀ (1 / 2 : ℂ)] with z hz hg2
  have hz' : 2 * f₀ z * g₀ z - f₀ z - g₀ z = 0 := hz
  have hden : 2 * g₀ z + -1 ≠ 0 := fun h0 ↦ hg2 <| by linear_combination (1 / 2 : ℂ) * h0
  change f₀ z = (1 * g₀ z + 0) / (2 * g₀ z + -1)
  rw [one_mul, add_zero, eq_div_iff hden]; linear_combination hz'

/-- Convenience 4-argument form of `ValueDistribution.nevanlinna_four_value_theorem`. -/
theorem nevanlinna_four_value_theorem' {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (a₁ a₂ a₃ a₄ : WithTop ℂ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₁₄ : a₁ ≠ a₄)
    (h₂₃ : a₂ ≠ a₃) (h₂₄ : a₂ ≠ a₄) (h₃₄ : a₃ ≠ a₄)
    (hs₁ : ShareValueWithWeight f g a₁ ⊤) (hs₂ : ShareValueWithWeight f g a₂ ⊤)
    (hs₃ : ShareValueWithWeight f g a₃ ⊤) (hs₄ : ShareValueWithWeight f g a₄ ⊤) :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      ∀ᶠ z in codiscrete ℂ, f z = (α * g z + β) / (γ * g z + δ) := by
  let a : Fin 4 → WithTop ℂ := ![a₁, a₂, a₃, a₄]
  have ha : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  exact nevanlinna_four_value_theorem hf hg hnf hng ha fun i ↦ by fin_cases i <;> assumption

end FourValueTheorem

end ValueDistribution
