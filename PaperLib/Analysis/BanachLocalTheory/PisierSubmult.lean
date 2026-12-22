module

public import PaperLib.Analysis.BanachLocalTheory.TypeCotype

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic

/-!
# Pisier Submultiplicativity for Generalized Steinhaus Moments

This module develops generalized `G`-Steinhaus second moments and Pisier's submultiplicative type
and cotype constants `a_n`, `b_n` over arbitrary `[RCLike 𝕜]` normed spaces (`ℝ` and `ℂ`), proving:

* equivalence between `ZMod (4 * M)`-Steinhaus and Rademacher second moments with universal factor
  `2` (independent of `M`);
* submultiplicativity `a_{mn} ≤ a_m * a_n` and `b_{mn} ≤ b_m * b_n`, monotonicity, near-extremal
  witness extraction, and the power growth bound `submult_power_bound`.
-/

public section

noncomputable section

open Finset Real
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Generalized Steinhaus second moments and character equivalence -/

section SteinhausMoment

variable {𝕜 X G ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Fintype G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `G`-Steinhaus second moment `(𝔼_{ω : ι → G} ‖∑ i, χ (ω i) • y i‖²)^(1/2)` associated to a
character `χ : G → 𝕜`. -/
def steinhausSecondMoment (χ : G → 𝕜) (y : ι → X) : ℝ :=
  √(𝔼 ω : ι → G, ‖∑ i, χ (ω i) • y i‖ ^ 2)

lemma steinhausSecondMoment_nonneg (χ : G → 𝕜) (y : ι → X) :
    0 ≤ steinhausSecondMoment χ y :=
  Real.sqrt_nonneg _

lemma steinhausSecondMoment_sq (χ : G → 𝕜) (y : ι → X) :
    steinhausSecondMoment χ y ^ 2 = 𝔼 ω : ι → G, ‖∑ i, χ (ω i) • y i‖ ^ 2 := by
  rw [steinhausSecondMoment]
  exact Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)

lemma steinhausSecondMoment_le_of_sq_le {χ : G → 𝕜} {y : ι → X} {c : ℝ} (hc : 0 ≤ c)
    (h : 𝔼 ω : ι → G, ‖∑ i, χ (ω i) • y i‖ ^ 2 ≤ c ^ 2) :
    steinhausSecondMoment χ y ≤ c := by
  rw [steinhausSecondMoment]
  exact Real.sqrt_le_iff.2 ⟨hc, h⟩

lemma steinhausSecondMoment_smul (χ : G → 𝕜) (c : 𝕜) (y : ι → X) :
    steinhausSecondMoment χ (fun i ↦ c • y i) = ‖c‖ * steinhausSecondMoment χ y := by
  have hs (ω : ι → G) : ∑ i, χ (ω i) • c • y i = c • ∑ i, χ (ω i) • y i := by
    rw [smul_sum]
    exact sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [steinhausSecondMoment, steinhausSecondMoment]
  simp_rw [hs, norm_smul, mul_pow, ← mul_expect]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma steinhausSecondMoment_comp_equiv (χ : G → 𝕜) (e : κ ≃ ι) (y : ι → X) :
    steinhausSecondMoment χ (y ∘ e) = steinhausSecondMoment χ y := by
  rw [steinhausSecondMoment, steinhausSecondMoment]
  congr 1
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl G)) _ _ fun δ ↦ ?_
  rw [← e.sum_comp]
  simp

lemma steinhausSecondMoment_sumElim_zero [Nonempty G] (χ : G → 𝕜) (y : ι → X) :
    steinhausSecondMoment χ (Sum.elim y (0 : κ → X)) = steinhausSecondMoment χ y := by
  rw [steinhausSecondMoment, steinhausSecondMoment]
  congr 1
  rw [← Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow ι κ G).symm
    (fun ω ↦ ‖∑ i, χ (ω.1 i) • y i‖ ^ 2) _ fun ⟨a, b⟩ ↦ by
      simp [Fintype.sum_sum_type, Equiv.sumArrowEquivProdArrow_symm_apply_inl]]
  rw [← univ_product_univ, expect_product]
  simp

lemma steinhausSecondMoment_single [Nonempty G] (χ : G → 𝕜)
    (hχ_norm : ∀ g, ‖χ g‖ = 1) (i : ι) (v : X) :
    steinhausSecondMoment χ (Pi.single (M := fun _ ↦ X) i v) = ‖v‖ := by
  rw [steinhausSecondMoment]
  have h1 (ω : ι → G) :
      ‖∑ j, χ (ω j) • Pi.single (M := fun _ ↦ X) i v j‖ ^ 2 = ‖v‖ ^ 2 := by
    have hsum : ∑ j, χ (ω j) • Pi.single (M := fun _ ↦ X) i v j = χ (ω i) • v := by
      rw [← Fintype.sum_ite_eq' i (fun j ↦ χ (ω j) • v)]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hsum, norm_smul, hχ_norm, one_mul]
  simp_rw [h1]
  rw [expect_const univ_nonempty, Real.sqrt_sq (norm_nonneg _)]

lemma steinhausSecondMoment_le_sum_norm [Nonempty G] (χ : G → 𝕜)
    (hχ_norm : ∀ g, ‖χ g‖ = 1) (y : ι → X) :
    steinhausSecondMoment χ y ≤ ∑ i, ‖y i‖ := by
  refine steinhausSecondMoment_le_of_sq_le (sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  refine expect_le univ_nonempty fun ω _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (norm_sum_le _ _).trans_eq
    (sum_congr rfl fun i _ ↦ by rw [norm_smul, hχ_norm, one_mul])

lemma norm_le_steinhausSecondMoment [AddCommGroup G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (h₀ : G) (hh₀ : χ h₀ = -1)
    (y : ι → X) (i : ι) :
    ‖y i‖ ≤ steinhausSecondMoment χ y := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  rw [steinhausSecondMoment]
  refine Real.le_sqrt_of_sq_le ?_
  let shift : ι → G := fun j ↦ if j = i then 0 else h₀
  let σ : (ι → G) ≃ (ι → G) := Equiv.addRight shift
  have hσ (ω : ι → G) :
      ∑ j, χ (ω j) • y j + ∑ j, χ (σ ω j) • y j = ((2 : ℝ) : 𝕜) • χ (ω i) • y i := by
    rw [← sum_add_distrib, ← Fintype.sum_ite_eq' i fun j ↦ ((2 : ℝ) : 𝕜) • χ (ω j) • y j]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [σ, Equiv.coe_addRight, Pi.add_apply, shift, ↓reduceIte, add_zero]
      rw [← add_smul, show χ (ω j) + χ (ω j) = ((2 : ℝ) : 𝕜) * χ (ω j) by push_cast; ring,
        mul_smul]
    · simp only [σ, Equiv.coe_addRight, Pi.add_apply, shift, hj, ↓reduceIte, hχ_add, hh₀,
        mul_neg_one, neg_smul, add_neg_cancel]
  have hle (ω : ι → G) :
      4 * ‖y i‖ ^ 2 ≤ 2 * ‖∑ j, χ (ω j) • y j‖ ^ 2 + 2 * ‖∑ j, χ (σ ω j) • y j‖ ^ 2 := by
    have h2 : ‖((2 : ℝ) : 𝕜) • χ (ω i) • y i‖ = 2 * ‖y i‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos two_pos, norm_smul, hχ_norm, one_mul]
    have htri := norm_add_le (∑ j, χ (ω j) • y j) (∑ j, χ (σ ω j) • y j)
    rw [hσ, h2] at htri
    nlinarith [sq_nonneg (‖∑ j, χ (ω j) • y j‖ - ‖∑ j, χ (σ ω j) • y j‖), norm_nonneg (y i)]
  have hσe : 𝔼 ω : ι → G, ‖∑ j, χ (σ ω j) • y j‖ ^ 2 =
      𝔼 ω : ι → G, ‖∑ j, χ (ω j) • y j‖ ^ 2 :=
    Fintype.expect_equiv σ (fun ω ↦ ‖∑ j, χ (σ ω j) • y j‖ ^ 2)
      (fun ω ↦ ‖∑ j, χ (ω j) • y j‖ ^ 2) fun _ ↦ rfl
  have hexp := expect_le_expect (s := univ) fun ω (_ : ω ∈ univ) ↦ hle ω
  rw [expect_const univ_nonempty, expect_add_distrib, ← mul_expect, ← mul_expect, hσe] at hexp
  linarith

/-- Jensen's inequality for finite averages of vectors in a real normed space. -/
private lemma norm_expect_sq_le {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [Nonempty α] (f : α → E) :
    ‖(Fintype.card α : ℝ)⁻¹ • (∑ a : α, f a)‖ ^ 2 ≤ 𝔼 a : α, ‖f a‖ ^ 2 := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ‖(Fintype.card α : ℝ)⁻¹ • (∑ a : α, f a)‖ ≤ 𝔼 a : α, ‖f a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcard), Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hcard.le)
  have hcs : (𝔼 a : α, ‖f a‖) ^ 2 ≤ 𝔼 a : α, ‖f a‖ ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow]
    have hsq := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset α)) (f := fun _ ↦ (1 : ℝ))
      (g := fun a ↦ ‖f a‖)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsq
    rw [div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]
    nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

/-- Restricting a Steinhaus sum to a subset `S ⊆ ι` does not increase its second moment. -/
lemma steinhausSecondMoment_subset_le [AddCommGroup G] (χ : G → 𝕜)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (h₀ : G) (hh₀ : χ h₀ = -1)
    (y : ι → X) (S : Finset ι) :
    steinhausSecondMoment χ (fun i : S ↦ y i) ≤ steinhausSecondMoment χ y := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  have hmean : ∑ g : G, χ g = 0 := by
    have hshift : ∑ g : G, χ (g + h₀) = ∑ g : G, χ g :=
      Fintype.sum_equiv (Equiv.addRight h₀) _ _ fun _ ↦ rfl
    have hneg : ∑ g : G, χ (g + h₀) = -∑ g : G, χ g := by
      simp_rw [hχ_add, hh₀, mul_neg_one, sum_neg_distrib]
    have h2 : (2 : 𝕜) * ∑ g : G, χ g = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 (hshift.symm.trans hneg)
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [steinhausSecondMoment, steinhausSecondMoment]
  refine Real.sqrt_le_sqrt ?_
  let e : (S → G) × ({i : ι // i ∉ S} → G) ≃ (ι → G) :=
    { toFun := fun p i ↦ if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      invFun := fun ω ↦ (fun i ↦ ω i.val, fun i ↦ ω i.val)
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.property])
        (funext fun i ↦ by simp [i.property])
      right_inv := fun ω ↦ funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi] }
  have hrhs : 𝔼 ω : ι → G, ‖∑ i, χ (ω i) • y i‖ ^ 2 =
      𝔼 a : S → G, 𝔼 b : {i : ι // i ∉ S} → G,
        ‖∑ i : S, χ (a i) • y i.val + ∑ i : {i : ι // i ∉ S}, χ (b i) • y i.val‖ ^ 2 := by
    rw [← Fintype.expect_equiv e
      (fun p ↦ ‖∑ i : S, χ (p.1 i) • y i.val + ∑ i : {i : ι // i ∉ S}, χ (p.2 i) • y i.val‖ ^ 2)
      (fun ω ↦ ‖∑ i, χ (ω i) • y i‖ ^ 2) fun p ↦ ?_]
    · rw [← univ_product_univ, expect_product]
    · congr 2
      rw [← sum_filter_add_sum_filter_not univ (fun i ↦ i ∈ S)]
      congr 1
      · rw [filter_mem_eq_inter, univ_inter, ← sum_coe_sort S (fun i ↦ χ (e p i) • y i)]
        exact sum_congr rfl fun i _ ↦ by simp [e, i.property]
      · rw [← sum_coe_sort (univ.filter (fun i ↦ i ∉ S)) (fun i ↦ χ (e p i) • y i)]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun i ↦ ?_
        simp [e, i.property]
  rw [hrhs]
  refine expect_le_expect fun a _ ↦ ?_
  have hcompl_zero : ∑ b : {i : ι // i ∉ S} → G,
      ∑ i : {i : ι // i ∉ S}, χ (b i) • y i.val = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [← sum_smul]
    have hcoeff : ∑ b : {i : ι // i ∉ S} → G, χ (b i) = 0 := by
      let ev : ({j : ι // j ∉ S} → G) ≃ G × ({j : {j : ι // j ∉ S} // j ≠ i} → G) :=
        { toFun := fun b ↦ (b i, fun j ↦ b j.val)
          invFun := fun p j ↦ if hj : j = i then p.1 else p.2 ⟨j, hj⟩
          left_inv := fun b ↦ funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
          right_inv := fun ⟨g, f⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.property]) }
      rw [← Fintype.sum_equiv ev.symm (fun p ↦ χ p.1) (fun b ↦ χ (b i)) fun p ↦ by simp [ev]]
      rw [Fintype.sum_prod_type]
      simp_rw [sum_const, Finset.card_univ, ← smul_sum, hmean, smul_zero]
    rw [hcoeff, zero_smul]
  have havg : ∑ i : S, χ (a i) • y i.val =
      (Fintype.card ({i : ι // i ∉ S} → G) : ℝ)⁻¹ •
        ∑ b : {i : ι // i ∉ S} → G,
          (∑ i : S, χ (a i) • y i.val + ∑ i : {i : ι // i ∉ S}, χ (b i) • y i.val) := by
    rw [sum_add_distrib, hcompl_zero, add_zero, sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  conv_lhs => rw [havg]
  exact norm_expect_sq_le _

/-- Minkowski's triangle inequality for `steinhausSecondMoment` on finite sums of families. -/
lemma steinhausSecondMoment_sum_le {α : Type*} (χ : G → 𝕜) (s : Finset α) (y : α → ι → X) :
    steinhausSecondMoment χ (fun i ↦ ∑ a ∈ s, y a i) ≤
      ∑ a ∈ s, steinhausSecondMoment χ (y a) := by
  have hpoint (ω : ι → G) :
      ‖∑ i, χ (ω i) • ∑ a ∈ s, y a i‖ ≤ ∑ a ∈ s, ‖∑ i, χ (ω i) • y a i‖ := by
    have hrew : ∑ i, χ (ω i) • ∑ a ∈ s, y a i = ∑ a ∈ s, ∑ i, χ (ω i) • y a i := by
      simp_rw [smul_sum]; exact sum_comm
    rw [hrew]; exact norm_sum_le _ _
  have hL2 : ∀ (s : Finset α) (f : α → (ι → G) → ℝ), (∀ a ∈ s, ∀ ω, 0 ≤ f a ω) →
      √(𝔼 ω : ι → G, (∑ a ∈ s, f a ω) ^ 2) ≤ ∑ a ∈ s, √(𝔼 ω : ι → G, f a ω ^ 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a s ha ih =>
      intro f hf
      rw [sum_insert ha]
      have hsub : ∀ ω, (∑ b ∈ insert a s, f b ω) ^ 2 =
          f a ω ^ 2 + 2 * (f a ω * ∑ b ∈ s, f b ω) + (∑ b ∈ s, f b ω) ^ 2 := fun ω ↦ by
        rw [sum_insert ha]; ring
      simp_rw [hsub]
      rw [expect_add_distrib, expect_add_distrib, ← mul_expect]
      set A := √(𝔼 ω : ι → G, f a ω ^ 2)
      set B := √(𝔼 ω : ι → G, (∑ b ∈ s, f b ω) ^ 2)
      have hA : 0 ≤ A := Real.sqrt_nonneg _
      have hB : 0 ≤ B := Real.sqrt_nonneg _
      have hcs : 𝔼 ω : ι → G, f a ω * ∑ b ∈ s, f b ω ≤ A * B := by
        have hsq : (𝔼 ω : ι → G, f a ω * ∑ b ∈ s, f b ω) ^ 2 ≤
            (𝔼 ω : ι → G, f a ω ^ 2) * (𝔼 ω : ι → G, (∑ b ∈ s, f b ω) ^ 2) := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
            Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
          exact div_le_div_of_nonneg_right
            (sum_mul_sq_le_sq_mul_sq univ (fun ω ↦ f a ω) (fun ω ↦ ∑ b ∈ s, f b ω))
            (sq_nonneg _)
        have hAB : (A * B) ^ 2 = (𝔼 ω : ι → G, f a ω ^ 2) *
            (𝔼 ω : ι → G, (∑ b ∈ s, f b ω) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)]
        nlinarith [mul_nonneg hA hB, expect_nonneg fun ω (_ : ω ∈ univ) ↦
          mul_nonneg (hf a (mem_insert_self a s) ω)
            (sum_nonneg fun b hb ↦ hf b (mem_insert_of_mem hb) ω)]
      have hsq_le : 𝔼 ω : ι → G, f a ω ^ 2 + 2 * (𝔼 ω : ι → G, f a ω * ∑ b ∈ s, f b ω) +
          𝔼 ω : ι → G, (∑ b ∈ s, f b ω) ^ 2 ≤ (A + B) ^ 2 := by
        have hA2 : A ^ 2 = 𝔼 ω : ι → G, f a ω ^ 2 :=
          Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)
        have hB2 : B ^ 2 = 𝔼 ω : ι → G, (∑ b ∈ s, f b ω) ^ 2 :=
          Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)
        nlinarith
      calc √(𝔼 ω : ι → G, f a ω ^ 2 + 2 * (𝔼 ω : ι → G, f a ω * ∑ b ∈ s, f b ω) +
              𝔼 ω : ι → G, (∑ b ∈ s, f b ω) ^ 2)
          ≤ A + B := Real.sqrt_le_iff.2 ⟨add_nonneg hA hB, hsq_le⟩
        _ ≤ A + ∑ b ∈ s, √(𝔼 ω : ι → G, f b ω ^ 2) :=
            add_le_add le_rfl (ih f fun b hb ↦ hf b (mem_insert_of_mem hb))
  calc steinhausSecondMoment χ (fun i ↦ ∑ a ∈ s, y a i)
      ≤ √(𝔼 ω : ι → G, (∑ a ∈ s, ‖∑ i, χ (ω i) • y a i‖) ^ 2) := by
        rw [steinhausSecondMoment]
        refine Real.sqrt_le_sqrt (expect_le_expect fun ω _ ↦ ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (hpoint ω) 2
    _ ≤ ∑ a ∈ s, √(𝔼 ω : ι → G, ‖∑ i, χ (ω i) • y a i‖ ^ 2) :=
        hL2 s (fun a ω ↦ ‖∑ i, χ (ω i) • y a i‖) fun _ _ _ ↦ norm_nonneg _

/-- Elementary Rademacher contraction principle for real scalars in `[-1, 1]`:
`R₂(cᵢ yᵢ) ≤ R₂(y)` whenever `|cᵢ| ≤ 1` for all `i`. -/
lemma rademacherSecondMoment_real_contraction (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1)
    (y : ι → X) :
    rademacherSecondMoment (fun i ↦ ((c i : ℝ) : 𝕜) • y i) ≤ rademacherSecondMoment y := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  let w : (ι → ℤˣ) → ℝ := fun η ↦ ∏ i : ι, (1 + ((η i : ℤ) : ℝ) * c i) / 2
  have hw_nn (η : ι → ℤˣ) : 0 ≤ w η := by
    refine prod_nonneg fun i _ ↦ div_nonneg ?_ zero_le_two
    have hi := abs_le.1 (hc i)
    rcases Int.units_eq_one_or (η i) with h | h <;> simp [h] <;> linarith
  have huniv_units : (univ : Finset ℤˣ) = {1, -1} := by
    ext s; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact Int.units_eq_one_or s
  have hw_sum : ∑ η : ι → ℤˣ, w η = 1 := by
    have hprod : ∑ η : ι → ℤˣ, ∏ i : ι, (1 + ((η i : ℤ) : ℝ) * c i) / 2 =
        ∏ i : ι, ∑ s : ℤˣ, (1 + ((s : ℤ) : ℝ) * c i) / 2 :=
      (Fintype.prod_sum (fun i (s : ℤˣ) ↦ (1 + ((s : ℤ) : ℝ) * c i) / 2)).symm
    rw [show ∑ η : ι → ℤˣ, w η = _ from hprod]
    refine prod_eq_one fun i _ ↦ ?_
    rw [huniv_units, sum_pair (by decide)]
    norm_num; ring
  have hw_coord (j : ι) : ∑ η : ι → ℤˣ, w η * ((η j : ℤ) : ℝ) = c j := by
    have hmul (η : ι → ℤˣ) : w η * ((η j : ℤ) : ℝ) =
        ∏ i : ι, ((1 + ((η i : ℤ) : ℝ) * c i) / 2 *
          if i = j then ((η i : ℤ) : ℝ) else 1) := by
      rw [prod_mul_distrib, Fintype.prod_ite_eq' j (fun i ↦ ((η i : ℤ) : ℝ))]
    simp_rw [hmul]
    rw [← Fintype.prod_sum (fun i (s : ℤˣ) ↦
      (1 + ((s : ℤ) : ℝ) * c i) / 2 * if i = j then ((s : ℤ) : ℝ) else 1)]
    have hterm (i : ι) : ∑ s : ℤˣ,
        ((1 + ((s : ℤ) : ℝ) * c i) / 2 * if i = j then ((s : ℤ) : ℝ) else 1) =
        if i = j then c j else 1 := by
      rw [huniv_units, sum_pair (by decide)]
      split_ifs with hij
      · subst hij; norm_num; ring
      · norm_num; ring
    simp_rw [hterm]
    rw [Fintype.prod_ite_eq' j (fun _ ↦ c j)]
  refine rademacherSecondMoment_le_of_sq_le (rademacherSecondMoment_nonneg y) ?_
  rw [rademacherSecondMoment_sq]
  have hpoint (ε : ι → ℤˣ) :
      ‖∑ i, ε i • ((c i : ℝ) : 𝕜) • y i‖ ^ 2 ≤
        ∑ η : ι → ℤˣ, w η * ‖∑ i, (ε i * η i) • y i‖ ^ 2 := by
    have hcomb : ∑ i, ε i • ((c i : ℝ) : 𝕜) • y i =
        ∑ η : ι → ℤˣ, w η • ∑ i, (ε i * η i) • y i := by
      simp_rw [smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      have hterm (η : ι → ℤˣ) :
          w η • (ε i * η i) • y i = (w η * ((η i : ℤ) : ℝ)) • (ε i • y i) := by
        rw [mul_comm (ε i), mul_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      simp_rw [hterm, ← sum_smul, hw_coord i, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
        smul_comm (ε i)]
    have hnorm : ‖∑ i, ε i • ((c i : ℝ) : 𝕜) • y i‖ ≤
        ∑ η : ι → ℤˣ, w η * ‖∑ i, (ε i * η i) • y i‖ := by
      rw [hcomb]
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun η _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn η)]
    have hjensen : (∑ η : ι → ℤˣ, w η * ‖∑ i, (ε i * η i) • y i‖) ^ 2 ≤
        ∑ η : ι → ℤˣ, w η * ‖∑ i, (ε i * η i) • y i‖ ^ 2 := by
      have hcs := sum_mul_sq_le_sq_mul_sq univ (fun η ↦ √(w η))
        (fun η ↦ √(w η) * ‖∑ i, (ε i * η i) • y i‖)
      have hlhs : ∑ η : ι → ℤˣ, √(w η) * (√(w η) * ‖∑ i, (ε i * η i) • y i‖) =
          ∑ η : ι → ℤˣ, w η * ‖∑ i, (ε i * η i) • y i‖ :=
        sum_congr rfl fun η _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn η)]
      have hrhs1 : ∑ η : ι → ℤˣ, √(w η) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (hw_nn _)]; exact hw_sum
      have hrhs2 : ∑ η : ι → ℤˣ, (√(w η) * ‖∑ i, (ε i * η i) • y i‖) ^ 2 =
          ∑ η : ι → ℤˣ, w η * ‖∑ i, (ε i * η i) • y i‖ ^ 2 :=
        sum_congr rfl fun η _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn η)]
      rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
      exact hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hjensen
  calc 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • ((c i : ℝ) : 𝕜) • y i‖ ^ 2
      ≤ 𝔼 ε : ι → ℤˣ, ∑ η : ι → ℤˣ, w η * ‖∑ i, (ε i * η i) • y i‖ ^ 2 :=
        expect_le_expect fun ε _ ↦ hpoint ε
    _ = ∑ η : ι → ℤˣ, w η * 𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i * η i) • y i‖ ^ 2 := by
        rw [expect_sum_comm]; refine sum_congr rfl fun η _ ↦ (mul_expect ..).symm
    _ = ∑ η : ι → ℤˣ, w η * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2 := by
        refine sum_congr rfl fun η _ ↦ congrArg (w η * ·) ?_
        exact Fintype.expect_equiv (Equiv.mulRight η) _ _ fun _ ↦ rfl
    _ = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2 := by rw [← sum_mul, hw_sum, one_mul]

end SteinhausMoment

section Characters

/-- The real Rademacher character on `ZMod 2`. -/
def rademacherChar (𝕜 : Type*) [RCLike 𝕜] : ZMod 2 → 𝕜 :=
  fun g ↦ if g = 0 then 1 else -1

/-- The `(4 * M)`-th roots of unity character on `ZMod (4 * M)` for `[RCLike 𝕜]` with `I ≠ 0`. -/
def rootsChar (𝕜 : Type*) [RCLike 𝕜] (M : ℕ) : ZMod (4 * M) → 𝕜 :=
  fun g ↦ (Real.cos (2 * π * (g.val : ℝ) / (4 * M : ℝ)) : 𝕜) +
    (Real.sin (2 * π * (g.val : ℝ) / (4 * M : ℝ)) : 𝕜) * RCLike.I

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Fintype ι] [DecidableEq ι]

lemma rademacherChar_apply (g : ZMod 2) :
    rademacherChar 𝕜 g = if g = 0 then 1 else -1 := by
  rw [rademacherChar]

private lemma zmod_two_eq_zero_or_one (g : ZMod 2) : g = 0 ∨ g = 1 := by
  fin_cases g
  · left; rfl
  · right; rfl

@[simp]
lemma rademacherChar_norm (g : ZMod 2) : ‖rademacherChar 𝕜 g‖ = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_eq_zero_or_one g with rfl | rfl
  · simp [rademacherChar]
  · simp [rademacherChar, h10]

lemma rademacherChar_add (g h : ZMod 2) :
    rademacherChar 𝕜 (g + h) = rademacherChar 𝕜 g * rademacherChar 𝕜 h := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_eq_zero_or_one g with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one h with rfl | rfl <;>
    simp [rademacherChar, h10, h11]

@[simp]
lemma rademacherChar_one : rademacherChar 𝕜 (1 : ZMod 2) = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [rademacherChar, h10]

lemma steinhausSecondMoment_rademacherChar (y : ι → X) :
    steinhausSecondMoment (rademacherChar 𝕜) y = rademacherSecondMoment y := by
  rw [← Real.sqrt_sq (steinhausSecondMoment_nonneg _ _),
    ← Real.sqrt_sq (rademacherSecondMoment_nonneg _),
    steinhausSecondMoment_sq, rademacherSecondMoment_sq]
  congr 1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
  let e : (ι → ZMod 2) ≃ (ι → ℤˣ) :=
    Equiv.arrowCongr (Equiv.refl ι)
      { toFun := fun g ↦ if g = 0 then 1 else -1
        invFun := fun s ↦ if s = 1 then 0 else 1
        left_inv := fun g ↦ by
          rcases zmod_two_eq_zero_or_one g with rfl | rfl
          · simp
          · simp [h10, hneg1]
        right_inv := fun s ↦ by
          rcases Int.units_eq_one_or s with rfl | rfl
          · simp
          · simp [h10, hneg1] }
  refine Fintype.expect_equiv e _ _ fun ω ↦ ?_
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (ω i) with h0 | h1
  · simp [rademacherChar, e, h0]
  · simp [rademacherChar, e, h1, h10]

lemma rootsChar_apply (M : ℕ) (g : ZMod (4 * M)) :
    rootsChar 𝕜 M g = (Real.cos (2 * π * (g.val : ℝ) / (4 * M : ℝ)) : 𝕜) +
      (Real.sin (2 * π * (g.val : ℝ) / (4 * M : ℝ)) : 𝕜) * RCLike.I := by
  rw [rootsChar]

lemma rootsChar_norm (hI : (RCLike.I : 𝕜) ≠ 0) (M : ℕ) (g : ZMod (4 * M)) :
    ‖rootsChar 𝕜 M g‖ = 1 := by
  have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
    RCLike.I_eq_zero_or_im_I_eq_one.resolve_left hI
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, RCLike.norm_sq_eq_def]
  simp only [rootsChar, map_add, RCLike.ofReal_re, RCLike.ofReal_im, RCLike.re_ofReal_mul,
    RCLike.im_ofReal_mul, RCLike.I_re, himI, mul_zero, add_zero, zero_add, mul_one, ← sq]
  exact Real.cos_sq_add_sin_sq _

lemma rootsChar_add (hI : (RCLike.I : 𝕜) ≠ 0) (M : ℕ) [NeZero M] (g h : ZMod (4 * M)) :
    rootsChar 𝕜 M (g + h) = rootsChar 𝕜 M g * rootsChar 𝕜 M h := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hMpos.ne'
  have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I.resolve_left hI
  have hval : ((g + h).val : ℝ) = (g.val : ℝ) + (h.val : ℝ) -
      (((g.val + h.val) / (4 * M) : ℕ) : ℝ) * (4 * M : ℝ) := by
    have hdiv := Nat.div_add_mod (g.val + h.val) (4 * M)
    have hmod : (g + h).val = (g.val + h.val) % (4 * M) := ZMod.val_add g h
    have hcast : ((4 * M : ℕ) : ℝ) * (((g.val + h.val) / (4 * M) : ℕ) : ℝ) +
        ((g + h).val : ℝ) = (g.val : ℝ) + (h.val : ℝ) := by
      rw [hmod]; exact_mod_cast hdiv
    push_cast at hcast ⊢
    linarith
  set θ₁ := 2 * π * (g.val : ℝ) / (4 * M : ℝ)
  set θ₂ := 2 * π * (h.val : ℝ) / (4 * M : ℝ)
  set k : ℕ := (g.val + h.val) / (4 * M)
  have hθ : 2 * π * ((g + h).val : ℝ) / (4 * M : ℝ) = θ₁ + θ₂ - k * (2 * π) := by
    rw [hval]; dsimp [θ₁, θ₂, k]; field_simp [hMr]
  simp only [rootsChar, hθ, Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi,
    Real.cos_add, Real.sin_add]
  push_cast
  linear_combination -(Real.sin θ₁ : 𝕜) * (Real.sin θ₂ : 𝕜) * hI2

lemma rootsChar_half (M : ℕ) [NeZero M] :
    rootsChar 𝕜 M ((2 * M : ℕ) : ZMod (4 * M)) = -1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hlt : 2 * M < 4 * M := by omega
  have hval : (((2 * M : ℕ) : ZMod (4 * M)).val) = 2 * M := ZMod.val_natCast_of_lt hlt
  simp only [rootsChar, hval]
  have harg : 2 * π * ((2 * M : ℕ) : ℝ) / (4 * M : ℝ) = π := by
    have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    push_cast; field_simp [hMr]; ring
  rw [harg, Real.cos_pi, Real.sin_pi]
  simp

lemma rootsChar_neg (M : ℕ) [NeZero M] (g : ZMod (4 * M)) :
    RCLike.re (rootsChar 𝕜 M (-g)) = RCLike.re (rootsChar 𝕜 M g) ∧
    RCLike.im (rootsChar 𝕜 M (-g)) = -RCLike.im (rootsChar 𝕜 M g) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  by_cases hg : g = 0
  · subst hg
    simp [rootsChar]
  · have hpos : 0 < g.val := Nat.pos_of_ne_zero (fun h ↦ hg ((ZMod.val_eq_zero g).1 h))
    have hlt : g.val < 4 * M := g.val_lt
    have hval : ((-g).val : ℝ) = (4 * M : ℝ) - (g.val : ℝ) := by
      have h1 : (-g).val = 4 * M - g.val := by
        rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.cast_sub hlt.le]; push_cast; rfl
    have harg : 2 * π * ((-g).val : ℝ) / (4 * M : ℝ) =
        2 * π - 2 * π * (g.val : ℝ) / (4 * M : ℝ) := by
      rw [hval]; field_simp [hMr]
    rw [rootsChar, rootsChar, harg, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    simp

/-- Equivalence `R₂(y) / 2 ≤ S₂(rootsChar, y) ≤ 2 * R₂(y)` with universal factor `2` independent
of `M ≥ 1`. -/
lemma steinhausSecondMoment_rootsChar_equiv (hI : (RCLike.I : 𝕜) ≠ 0) (M : ℕ) [NeZero M]
    (y : ι → X) :
    (1 / 2 : ℝ) * rademacherSecondMoment y ≤ steinhausSecondMoment (rootsChar 𝕜 M) y ∧
      steinhausSecondMoment (rootsChar 𝕜 M) y ≤ 2 * rademacherSecondMoment y := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let G := ZMod (4 * M)
  let χ : G → 𝕜 := rootsChar 𝕜 M
  let h₀ : G := ((2 * M : ℕ) : G)
  have hh₀ : χ h₀ = -1 := rootsChar_half M
  have hχ_add : ∀ g h : G, χ (g + h) = χ g * χ h := rootsChar_add hI M
  have hχ_norm : ∀ g : G, ‖χ g‖ = 1 := rootsChar_norm hI M
  have hχ_neg : ∀ g : G, RCLike.re (χ (-g)) = RCLike.re (χ g) ∧
      RCLike.im (χ (-g)) = -RCLike.im (χ g) := rootsChar_neg M
  have hsign_avg : 𝔼 ω : ι → G, ‖∑ i, χ (ω i) • y i‖ ^ 2 =
      𝔼 ω : ι → G, 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • χ (ω i) • y i‖ ^ 2 := by
    rw [expect_comm]
    have hinner (ε : ι → ℤˣ) :
        𝔼 ω : ι → G, ‖∑ i, ε i • χ (ω i) • y i‖ ^ 2 =
          𝔼 ω : ι → G, ‖∑ i, χ (ω i) • y i‖ ^ 2 := by
      let shift : ι → G := fun i ↦ if ε i = 1 then 0 else h₀
      refine Fintype.expect_equiv (Equiv.addRight shift) _ _ fun ω ↦ ?_
      congr 2
      refine sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h | h
      · simp [shift, h]
      · simp only [shift, h, Equiv.coe_addRight, Pi.add_apply, Units.neg_smul, one_smul]
        rw [ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1), hχ_add, hh₀, mul_neg_one, neg_smul]
    simp_rw [hinner, expect_const univ_nonempty]
  constructor
  · let sgn : G → ℤˣ := fun g ↦ if 0 ≤ RCLike.re (χ g) then 1 else -1
    let cM : ℝ := 𝔼 g : G, |RCLike.re (χ g)|
    have hquarter (g : G) : RCLike.re (χ (g + ((M : ℕ) : G))) = -RCLike.im (χ g) := by
      have hargM : 2 * π * (((M : ℕ) : G).val : ℝ) / (4 * M : ℝ) = π / 2 := by
        have hlt : M < 4 * M := by omega
        rw [ZMod.val_natCast_of_lt hlt]
        have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        field_simp [hMr]; ring
      have hχM : χ ((M : ℕ) : G) = RCLike.I := by
        simp only [χ, rootsChar, hargM, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      rw [hχ_add, hχM]
      have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I.resolve_left hI
      conv_lhs => rw [← RCLike.re_add_im (χ g)]
      rw [add_mul, mul_assoc, hI2, mul_neg_one, map_add, RCLike.re_ofReal_mul, RCLike.I_re,
        mul_zero, zero_add, map_neg, RCLike.ofReal_re]
    have hcM_ge : (1 / 2 : ℝ) ≤ cM := by
      have him_eq : 𝔼 g : G, |RCLike.im (χ g)| = cM := by
        refine Fintype.expect_equiv (Equiv.addRight ((M : ℕ) : G)) _ _ fun g ↦ ?_
        simp only [Equiv.coe_addRight, hquarter g, abs_neg]
      have hsum : 2 * cM = 𝔼 g : G, (|RCLike.re (χ g)| + |RCLike.im (χ g)|) := by
        rw [expect_add_distrib, him_eq]; ring
      have hge1 : 1 ≤ 𝔼 g : G, (|RCLike.re (χ g)| + |RCLike.im (χ g)|) := by
        rw [← expect_const (s := (univ : Finset G)) univ_nonempty (1 : ℝ)]
        refine expect_le_expect fun g _ ↦ ?_
        have h1 : RCLike.re (χ g) ^ 2 + RCLike.im (χ g) ^ 2 = 1 := by
          have := RCLike.norm_sq_eq_def (z := χ g)
          rw [hχ_norm g, one_pow] at this
          linarith [sq (RCLike.re (χ g)), sq (RCLike.im (χ g))]
        have hre_le : |RCLike.re (χ g)| ≤ 1 := by
          nlinarith [sq_abs (RCLike.re (χ g)), sq_nonneg (RCLike.im (χ g))]
        have him_le : |RCLike.im (χ g)| ≤ 1 := by
          nlinarith [sq_abs (RCLike.im (χ g)), sq_nonneg (RCLike.re (χ g))]
        nlinarith [sq_abs (RCLike.re (χ g)), sq_abs (RCLike.im (χ g)),
          abs_nonneg (RCLike.re (χ g)), abs_nonneg (RCLike.im (χ g))]
      linarith
    have havg_χ : (Fintype.card G : ℝ)⁻¹ • ∑ g : G, sgn g • χ g = (cM : 𝕜) := by
      have hre_part : RCLike.re ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, sgn g • χ g) = cM := by
        dsimp only [cM]
        rw [RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, map_sum,
          Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        congr 1
        refine sum_congr rfl fun g _ ↦ ?_
        dsimp [sgn]
        split_ifs with h
        · simp [abs_of_nonneg h]
        · push Not at h; simp [abs_of_neg h]
      have him_part : RCLike.im ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, sgn g • χ g) = 0 := by
        rw [RCLike.real_smul_eq_coe_mul, RCLike.im_ofReal_mul, map_sum]
        have hzero : ∑ g : G, RCLike.im (sgn g • χ g) = 0 := by
          have hneg : ∑ g : G, RCLike.im (sgn (-g) • χ (-g)) =
              -∑ g : G, RCLike.im (sgn g • χ g) := by
            rw [← sum_neg_distrib]
            refine sum_congr rfl fun g _ ↦ ?_
            have hsgn : sgn (-g) = sgn g := by simp only [sgn, (hχ_neg g).1]
            rw [hsgn]
            rcases Int.units_eq_one_or (sgn g) with h | h <;>
              simp [h, (hχ_neg g).2]
          have heq : ∑ g : G, RCLike.im (sgn (-g) • χ (-g)) =
              ∑ g : G, RCLike.im (sgn g • χ g) :=
            Fintype.sum_equiv (Equiv.neg G) _ _ fun _ ↦ rfl
          linarith
        rw [hzero, mul_zero]
      rw [← RCLike.re_add_im ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, sgn g • χ g),
        hre_part, him_part]
      simp
    have hpoint (ε : ι → ℤˣ) :
        cM ^ 2 * ‖∑ i, ε i • y i‖ ^ 2 ≤
          𝔼 ω : ι → G, ‖∑ i, (ε i * sgn (ω i)) • χ (ω i) • y i‖ ^ 2 := by
      have hexp_eq : cM • ∑ i, ε i • y i =
          (Fintype.card (ι → G) : ℝ)⁻¹ • ∑ ω : ι → G,
            ∑ i, (ε i * sgn (ω i)) • χ (ω i) • y i := by
        rw [sum_comm, smul_sum, smul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hsum_i : (Fintype.card (ι → G) : ℝ)⁻¹ •
            ∑ ω : ι → G, (ε i * sgn (ω i)) • χ (ω i) • y i =
            ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, sgn g • χ g) • (ε i • y i) := by
          let ev : (ι → G) ≃ G × ({j : ι // j ≠ i} → G) :=
            { toFun := fun ω ↦ (ω i, fun j ↦ ω j.val)
              invFun := fun p j ↦ if hj : j = i then p.1 else p.2 ⟨j, hj⟩
              left_inv := fun ω ↦ funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
              right_inv := fun ⟨g, f⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.property]) }
          have hcard_prod : (Fintype.card (ι → G) : ℝ) =
              (Fintype.card G : ℝ) * (Fintype.card ({j : ι // j ≠ i} → G) : ℝ) := by
            rw [Fintype.card_congr ev, Fintype.card_prod, Nat.cast_mul]
          rw [← Fintype.sum_equiv ev.symm (fun p ↦ (ε i * sgn p.1) • χ p.1 • y i)
            (fun ω ↦ (ε i * sgn (ω i)) • χ (ω i) • y i) fun p ↦ by simp [ev]]
          rw [Fintype.sum_prod_type]
          simp only [sum_const, Finset.card_univ]
          have hterm (g : G) :
              Fintype.card ({j : ι // j ≠ i} → G) • ((ε i * sgn g) • χ g • y i) =
              (Fintype.card ({j : ι // j ≠ i} → G) : ℝ) • ((sgn g • χ g) • (ε i • y i)) := by
            rw [← Nat.cast_smul_eq_nsmul ℝ]
            congr 1
            rw [mul_smul, ← smul_assoc (sgn g) (χ g), smul_comm (ε i) (sgn g • χ g)]
          have hne_c : (Fintype.card ({j : ι // j ≠ i} → G) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 Fintype.card_ne_zero
          simp_rw [hterm, ← smul_sum, ← sum_smul]
          rw [hcard_prod, mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ hne_c, mul_one,
            smul_assoc]
        rw [hsum_i, havg_χ, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      have hjen := norm_expect_sq_le (fun ω : ι → G ↦
        ∑ i, (ε i * sgn (ω i)) • χ (ω i) • y i)
      rw [← hexp_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_pow] at hjen
      exact hjen
    have hsq : cM ^ 2 * rademacherSecondMoment y ^ 2 ≤ steinhausSecondMoment χ y ^ 2 := by
      rw [rademacherSecondMoment_sq, steinhausSecondMoment_sq, hsign_avg, mul_expect]
      calc 𝔼 ε : ι → ℤˣ, cM ^ 2 * ‖∑ i, ε i • y i‖ ^ 2
          ≤ 𝔼 ε : ι → ℤˣ, 𝔼 ω : ι → G,
              ‖∑ i, (ε i * sgn (ω i)) • χ (ω i) • y i‖ ^ 2 :=
            expect_le_expect fun ε _ ↦ hpoint ε
        _ = 𝔼 ω : ι → G, 𝔼 ε : ι → ℤˣ,
              ‖∑ i, (ε i * sgn (ω i)) • χ (ω i) • y i‖ ^ 2 := expect_comm _ _ _
        _ = 𝔼 ω : ι → G, 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • χ (ω i) • y i‖ ^ 2 := by
            refine expect_congr rfl fun ω _ ↦ ?_
            exact Fintype.expect_equiv (Equiv.mulRight (fun i ↦ sgn (ω i))) _ _ fun _ ↦ rfl
    have hcM_le : cM * rademacherSecondMoment y ≤ steinhausSecondMoment χ y := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ cM) (rademacherSecondMoment_nonneg y),
        steinhausSecondMoment_nonneg χ y]
    calc (1 / 2 : ℝ) * rademacherSecondMoment y
        ≤ cM * rademacherSecondMoment y :=
          mul_le_mul_of_nonneg_right hcM_ge (rademacherSecondMoment_nonneg y)
      _ ≤ steinhausSecondMoment χ y := hcM_le
  · refine steinhausSecondMoment_le_of_sq_le
      (mul_nonneg zero_le_two (rademacherSecondMoment_nonneg y)) ?_
    rw [hsign_avg]
    have hbound (ω : ι → G) :
        𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • χ (ω i) • y i‖ ^ 2 ≤ (2 * rademacherSecondMoment y) ^ 2 := by
      have hsplit (ε : ι → ℤˣ) :
          ‖∑ i, ε i • χ (ω i) • y i‖ ^ 2 ≤
            2 * ‖∑ i, ε i • ((RCLike.re (χ (ω i)) : ℝ) : 𝕜) • y i‖ ^ 2 +
            2 * ‖∑ i, ε i • ((RCLike.im (χ (ω i)) : ℝ) : 𝕜) • y i‖ ^ 2 := by
        have hdecomp : ∑ i, ε i • χ (ω i) • y i =
            ∑ i, ε i • ((RCLike.re (χ (ω i)) : ℝ) : 𝕜) • y i +
            (RCLike.I : 𝕜) • ∑ i, ε i • ((RCLike.im (χ (ω i)) : ℝ) : 𝕜) • y i := by
          rw [smul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [← RCLike.re_add_im (χ (ω i))]
          rw [add_smul, smul_add, mul_smul, smul_comm (RCLike.I : 𝕜),
            smul_comm (RCLike.I : 𝕜) ((RCLike.im (χ (ω i)) : ℝ) : 𝕜)]
        have hnormI : ‖(RCLike.I : 𝕜)‖ = 1 := by simp [RCLike.norm_I, hI]
        have htri := norm_add_le (∑ i, ε i • ((RCLike.re (χ (ω i)) : ℝ) : 𝕜) • y i)
          ((RCLike.I : 𝕜) • ∑ i, ε i • ((RCLike.im (χ (ω i)) : ℝ) : 𝕜) • y i)
        rw [← hdecomp, norm_smul, hnormI, one_mul] at htri
        nlinarith [sq_nonneg (‖∑ i, ε i • ((RCLike.re (χ (ω i)) : ℝ) : 𝕜) • y i‖ -
          ‖∑ i, ε i • ((RCLike.im (χ (ω i)) : ℝ) : 𝕜) • y i‖),
          norm_nonneg (∑ i, ε i • χ (ω i) • y i)]
      have hre_c (i : ι) : |RCLike.re (χ (ω i))| ≤ 1 :=
        (RCLike.abs_re_le_norm (χ (ω i))).trans_eq (hχ_norm _)
      have him_c (i : ι) : |RCLike.im (χ (ω i))| ≤ 1 :=
        (RCLike.abs_im_le_norm (χ (ω i))).trans_eq (hχ_norm _)
      have hc1 := pow_le_pow_left₀ (rademacherSecondMoment_nonneg _)
        (rademacherSecondMoment_real_contraction (𝕜 := 𝕜) (fun i ↦ RCLike.re (χ (ω i))) hre_c y) 2
      have hc2 := pow_le_pow_left₀ (rademacherSecondMoment_nonneg _)
        (rademacherSecondMoment_real_contraction (𝕜 := 𝕜) (fun i ↦ RCLike.im (χ (ω i))) him_c y) 2
      rw [rademacherSecondMoment_sq, rademacherSecondMoment_sq] at hc1 hc2
      calc 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • χ (ω i) • y i‖ ^ 2
          ≤ 𝔼 ε : ι → ℤˣ, (2 * ‖∑ i, ε i • ((RCLike.re (χ (ω i)) : ℝ) : 𝕜) • y i‖ ^ 2 +
              2 * ‖∑ i, ε i • ((RCLike.im (χ (ω i)) : ℝ) : 𝕜) • y i‖ ^ 2) :=
            expect_le_expect fun ε _ ↦ hsplit ε
        _ = 2 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • ((RCLike.re (χ (ω i)) : ℝ) : 𝕜) • y i‖ ^ 2) +
            2 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • ((RCLike.im (χ (ω i)) : ℝ) : 𝕜) • y i‖ ^ 2) := by
            rw [expect_add_distrib, ← mul_expect, ← mul_expect]
        _ ≤ 2 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2) +
            2 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2) := by linarith
        _ = (2 * rademacherSecondMoment y) ^ 2 := by
            rw [mul_pow, rademacherSecondMoment_sq]; ring
    exact expect_le univ_nonempty fun ω _ ↦ hbound ω

end Characters

/-! ### Section 2: Pisier submultiplicative constants `a_n`, `b_n` -/

section PisierConstants

/-- Pisier's `n`-vector Steinhaus type constant `a_n(χ, X)`. -/
def steinhausTypeConst {𝕜 G : Type*} [RCLike 𝕜] [Fintype G] (χ : G → 𝕜)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ y : Fin n → X,
    steinhausSecondMoment χ y ≤ C * √(∑ i : Fin n, ‖y i‖ ^ 2)}

/-- Pisier's `n`-vector Steinhaus cotype constant `b_n(χ, X)`. -/
def steinhausCotypeConst {𝕜 G : Type*} [RCLike 𝕜] [Fintype G] (χ : G → 𝕜)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ y : Fin n → X,
    √(∑ i : Fin n, ‖y i‖ ^ 2) ≤ C * steinhausSecondMoment χ y}

variable {𝕜 X G : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype G]

private lemma steinhausTypeConst_mem_sqrt [Nonempty G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (n : ℕ) :
    √(n : ℝ) ∈ {C : ℝ | 0 ≤ C ∧ ∀ y : Fin n → X,
      steinhausSecondMoment χ y ≤ C * √(∑ i : Fin n, ‖y i‖ ^ 2)} := by
  refine ⟨Real.sqrt_nonneg _, fun y ↦ ?_⟩
  refine (steinhausSecondMoment_le_sum_norm χ hχ_norm y).trans ?_
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (Fin n)))
    (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ ‖y i‖)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma steinhausCotypeConst_mem_sqrt [AddCommGroup G] (χ : G → 𝕜)
    (hχ_norm : ∀ g, ‖χ g‖ = 1) (hχ_add : ∀ g h, χ (g + h) = χ g * χ h)
    (h₀ : G) (hh₀ : χ h₀ = -1) (n : ℕ) :
    √(n : ℝ) ∈ {C : ℝ | 0 ≤ C ∧ ∀ y : Fin n → X,
      √(∑ i : Fin n, ‖y i‖ ^ 2) ≤ C * steinhausSecondMoment χ y} := by
  refine ⟨Real.sqrt_nonneg _, fun y ↦ ?_⟩
  rw [← Real.sqrt_sq (steinhausSecondMoment_nonneg χ y), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖y i‖ ^ 2
      ≤ ∑ _i : Fin n, steinhausSecondMoment χ y ^ 2 :=
        sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_steinhausSecondMoment χ hχ_norm hχ_add h₀ hh₀ y i) 2
    _ = (n : ℝ) * steinhausSecondMoment χ y ^ 2 := by
        simp [sum_const, nsmul_eq_mul]

lemma steinhausTypeConst_spec [Nonempty G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1) {n : ℕ}
    (y : Fin n → X) :
    steinhausSecondMoment χ y ≤ steinhausTypeConst χ X n * √(∑ i : Fin n, ‖y i‖ ^ 2) := by
  set S := {C : ℝ | 0 ≤ C ∧ ∀ z : Fin n → X,
    steinhausSecondMoment χ z ≤ C * √(∑ i : Fin n, ‖z i‖ ^ 2)}
  have hne : S.Nonempty := ⟨√(n : ℝ), steinhausTypeConst_mem_sqrt χ hχ_norm n⟩
  by_cases h0 : √(∑ i : Fin n, ‖y i‖ ^ 2) = 0
  · have hy0 : ∀ i, y i = 0 := fun i ↦ by
      have hsq : ∑ j : Fin n, ‖y j‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (sum_nonneg fun _ _ ↦ sq_nonneg _)).1 h0
      have hle : ‖y i‖ ^ 2 ≤ 0 := by
        rw [← hsq]
        exact single_le_sum (f := fun j ↦ ‖y j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _)))
    have hs0 : steinhausSecondMoment χ y = 0 := by
      simp [steinhausSecondMoment, hy0]
    rw [hs0, h0, mul_zero]
  · have hpos : 0 < √(∑ i : Fin n, ‖y i‖ ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    rw [steinhausTypeConst, ← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).2 (hC.2 y)

lemma steinhausCotypeConst_spec [AddCommGroup G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (h₀ : G) (hh₀ : χ h₀ = -1) {n : ℕ}
    (y : Fin n → X) :
    √(∑ i : Fin n, ‖y i‖ ^ 2) ≤ steinhausCotypeConst χ X n * steinhausSecondMoment χ y := by
  set S := {C : ℝ | 0 ≤ C ∧ ∀ z : Fin n → X,
    √(∑ i : Fin n, ‖z i‖ ^ 2) ≤ C * steinhausSecondMoment χ z}
  have hne : S.Nonempty := ⟨√(n : ℝ), steinhausCotypeConst_mem_sqrt χ hχ_norm hχ_add h₀ hh₀ n⟩
  by_cases h0 : steinhausSecondMoment χ y = 0
  · have hy0 : ∀ i, y i = 0 := fun i ↦ by
      have := norm_le_steinhausSecondMoment χ hχ_norm hχ_add h₀ hh₀ y i
      rw [h0] at this
      exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))
    simp [hy0, h0]
  · have hpos : 0 < steinhausSecondMoment χ y :=
      lt_of_le_of_ne (steinhausSecondMoment_nonneg χ y) (Ne.symm h0)
    rw [steinhausCotypeConst, ← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).2 (hC.2 y)

lemma steinhausTypeConst_le_sqrt [Nonempty G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1) (n : ℕ) :
    steinhausTypeConst χ X n ≤ √(n : ℝ) :=
  csInf_le ⟨0, fun _ hC ↦ hC.1⟩ (steinhausTypeConst_mem_sqrt χ hχ_norm n)

lemma steinhausCotypeConst_le_sqrt [AddCommGroup G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (h₀ : G) (hh₀ : χ h₀ = -1) (n : ℕ) :
    steinhausCotypeConst χ X n ≤ √(n : ℝ) :=
  csInf_le ⟨0, fun _ hC ↦ hC.1⟩ (steinhausCotypeConst_mem_sqrt χ hχ_norm hχ_add h₀ hh₀ n)

lemma one_le_steinhausTypeConst [Nontrivial X] [Nonempty G] (χ : G → 𝕜)
    (hχ_norm : ∀ g, ‖χ g‖ = 1) {n : ℕ} (hn : 0 < n) :
    1 ≤ steinhausTypeConst χ X n := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let i₀ : Fin n := ⟨0, hn⟩
  let y : Fin n → X := Pi.single (M := fun _ ↦ X) i₀ v
  have hs := steinhausTypeConst_spec χ hχ_norm y
  rw [steinhausSecondMoment_single χ hχ_norm i₀ v] at hs
  have hsum : √(∑ i : Fin n, ‖y i‖ ^ 2) = ‖v‖ := by
    have h1 : ∑ i : Fin n, ‖y i‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← Fintype.sum_ite_eq' i₀ (fun _ ↦ ‖v‖ ^ 2)]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [y]
      · simp [y, hi]
    rw [h1, Real.sqrt_sq (norm_nonneg v)]
  rw [hsum] at hs
  nlinarith

lemma one_le_steinhausCotypeConst [Nontrivial X] [AddCommGroup G] (χ : G → 𝕜)
    (hχ_norm : ∀ g, ‖χ g‖ = 1) (hχ_add : ∀ g h, χ (g + h) = χ g * χ h)
    (h₀ : G) (hh₀ : χ h₀ = -1) {n : ℕ} (hn : 0 < n) :
    1 ≤ steinhausCotypeConst χ X n := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let i₀ : Fin n := ⟨0, hn⟩
  let y : Fin n → X := Pi.single (M := fun _ ↦ X) i₀ v
  have hs := steinhausCotypeConst_spec χ hχ_norm hχ_add h₀ hh₀ y
  rw [steinhausSecondMoment_single χ hχ_norm i₀ v] at hs
  have hsum : √(∑ i : Fin n, ‖y i‖ ^ 2) = ‖v‖ := by
    have h1 : ∑ i : Fin n, ‖y i‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← Fintype.sum_ite_eq' i₀ (fun _ ↦ ‖v‖ ^ 2)]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [y]
      · simp [y, hi]
    rw [h1, Real.sqrt_sq (norm_nonneg v)]
  rw [hsum] at hs
  nlinarith

lemma steinhausTypeConst_nonneg (χ : G → 𝕜) (n : ℕ) :
    0 ≤ steinhausTypeConst χ X n :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

lemma steinhausCotypeConst_nonneg (χ : G → 𝕜) (n : ℕ) :
    0 ≤ steinhausCotypeConst χ X n :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Near-extremal normalized witness for `steinhausTypeConst`. -/
lemma exists_steinhausTypeConst_gt (χ : G → 𝕜)
    {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < steinhausTypeConst χ X n) :
    ∃ y : Fin n → X, (∑ i : Fin n, ‖y i‖ ^ 2) = 1 ∧ t < steinhausSecondMoment χ y := by
  set S : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ y : Fin n → X,
    steinhausSecondMoment χ y ≤ C * √(∑ i : Fin n, ‖y i‖ ^ 2)}
  have hnot : t ∉ S := fun hm ↦ not_lt_of_ge (csInf_le (s := S) ⟨0, fun _ hC ↦ hC.1⟩ hm) ht
  simp only [S, Set.mem_ofPred_eq, ht0, true_and, not_forall, not_le] at hnot
  obtain ⟨y, hy⟩ := hnot
  have hL_pos : 0 < √(∑ i : Fin n, ‖y i‖ ^ 2) := by
    by_contra! hle
    have h0 : √(∑ i : Fin n, ‖y i‖ ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
    have hy0 : ∀ i, y i = 0 := fun i ↦ by
      have hsq : ∑ j : Fin n, ‖y j‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (sum_nonneg fun _ _ ↦ sq_nonneg _)).1 h0
      have hle' : ‖y i‖ ^ 2 ≤ 0 := by
        rw [← hsq]
        exact single_le_sum (f := fun j ↦ ‖y j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle' (sq_nonneg _)))
    have hs0 : steinhausSecondMoment χ y = 0 := by simp [steinhausSecondMoment, hy0]
    rw [hs0, h0, mul_zero] at hy
    exact lt_irrefl 0 hy
  set L := √(∑ i : Fin n, ‖y i‖ ^ 2)
  refine ⟨fun i ↦ ((L⁻¹ : ℝ) : 𝕜) • y i, ?_, ?_⟩
  · have hL2 : L ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp_rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hL_pos), mul_pow, ← mul_sum,
      ← hL2, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hL_pos).ne']
  · rw [steinhausSecondMoment_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hL_pos)]
    exact (lt_inv_mul_iff₀ hL_pos).2 (by linarith)

/-- Near-extremal normalized witness for `steinhausCotypeConst`. -/
lemma exists_steinhausCotypeConst_gt [AddCommGroup G] (χ : G → 𝕜)
    (hχ_norm : ∀ g, ‖χ g‖ = 1) (hχ_add : ∀ g h, χ (g + h) = χ g * χ h)
    (h₀ : G) (hh₀ : χ h₀ = -1) {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < steinhausCotypeConst χ X n) :
    ∃ y : Fin n → X, steinhausSecondMoment χ y = 1 ∧ t < √(∑ i : Fin n, ‖y i‖ ^ 2) := by
  set S : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ y : Fin n → X,
    √(∑ i : Fin n, ‖y i‖ ^ 2) ≤ C * steinhausSecondMoment χ y}
  have hnot : t ∉ S := fun hm ↦ not_lt_of_ge (csInf_le (s := S) ⟨0, fun _ hC ↦ hC.1⟩ hm) ht
  simp only [S, Set.mem_ofPred_eq, ht0, true_and, not_forall, not_le] at hnot
  obtain ⟨y, hy⟩ := hnot
  have hS_pos : 0 < steinhausSecondMoment χ y := by
    by_contra! hle
    have h0 : steinhausSecondMoment χ y = 0 :=
      le_antisymm hle (steinhausSecondMoment_nonneg χ y)
    have hy0 : ∀ i, y i = 0 := fun i ↦ by
      have := norm_le_steinhausSecondMoment χ hχ_norm hχ_add h₀ hh₀ y i
      rw [h0] at this
      exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))
    simp [hy0, h0] at hy
  set Sval := steinhausSecondMoment χ y
  refine ⟨fun i ↦ ((Sval⁻¹ : ℝ) : 𝕜) • y i, ?_, ?_⟩
  · rw [steinhausSecondMoment_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hS_pos),
      inv_mul_cancel₀ hS_pos.ne']
  · simp_rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hS_pos), mul_pow, ← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hS_pos).le]
    exact (lt_inv_mul_iff₀ hS_pos).2 (by linarith)

lemma steinhausTypeConst_mono [Nonempty G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    {m n : ℕ} (hmn : m ≤ n) :
    steinhausTypeConst χ X m ≤ steinhausTypeConst χ X n := by
  refine csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨steinhausTypeConst_nonneg χ n, fun y ↦ ?_⟩
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  let y' : Fin n → X := Sum.elim y (0 : Fin (n - m) → X) ∘ e.symm
  have h1 : steinhausSecondMoment χ y' = steinhausSecondMoment χ y := by
    rw [steinhausSecondMoment_comp_equiv, steinhausSecondMoment_sumElim_zero]
  have h2 : ∑ i : Fin n, ‖y' i‖ ^ 2 = ∑ i : Fin m, ‖y i‖ ^ 2 := by
    rw [← e.sum_comp]
    simp [y', Fintype.sum_sum_type]
  have hs := steinhausTypeConst_spec χ hχ_norm y'
  rwa [h1, h2] at hs

lemma steinhausCotypeConst_mono [AddCommGroup G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (h₀ : G) (hh₀ : χ h₀ = -1)
    {m n : ℕ} (hmn : m ≤ n) :
    steinhausCotypeConst χ X m ≤ steinhausCotypeConst χ X n := by
  refine csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨steinhausCotypeConst_nonneg χ n, fun y ↦ ?_⟩
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  let y' : Fin n → X := Sum.elim y (0 : Fin (n - m) → X) ∘ e.symm
  have h1 : steinhausSecondMoment χ y' = steinhausSecondMoment χ y := by
    rw [steinhausSecondMoment_comp_equiv, steinhausSecondMoment_sumElim_zero]
  have h2 : ∑ i : Fin n, ‖y' i‖ ^ 2 = ∑ i : Fin m, ‖y i‖ ^ 2 := by
    rw [← e.sum_comp]
    simp [y', Fintype.sum_sum_type]
  have hs := steinhausCotypeConst_spec χ hχ_norm hχ_add h₀ hh₀ y'
  rwa [h1, h2] at hs

/-- Block-averaging identity underlying Pisier's submultiplicativity:
`S₂(χ, y)² = 𝔼_η S₂(χ, z(η))²` where `z_j(η) = ∑_k χ(η(j, k)) y(j, k)`. -/
lemma steinhausSecondMoment_prod_sq [AddCommGroup G] (χ : G → 𝕜)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) {m n : ℕ} (y : Fin m × Fin n → X) :
    steinhausSecondMoment χ y ^ 2 =
      𝔼 η : Fin m × Fin n → G,
        steinhausSecondMoment χ (fun j : Fin m ↦ ∑ k : Fin n, χ (η (j, k)) • y (j, k)) ^ 2 := by
  rw [steinhausSecondMoment_sq]
  simp_rw [steinhausSecondMoment_sq]
  rw [expect_comm]
  have hinner (θ : Fin m → G) :
      𝔼 η : Fin m × Fin n → G,
          ‖∑ j : Fin m, χ (θ j) • ∑ k : Fin n, χ (η (j, k)) • y (j, k)‖ ^ 2 =
        𝔼 η : Fin m × Fin n → G, ‖∑ p : Fin m × Fin n, χ (η p) • y p‖ ^ 2 := by
    let shift : Fin m × Fin n → G := fun p ↦ θ p.1
    refine Fintype.expect_equiv (Equiv.addLeft shift) _ _ fun η ↦ ?_
    congr 2
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [shift, hχ_add, mul_smul]
  simp_rw [hinner, expect_const univ_nonempty]

/-- Coordinatewise marginal expectation for a product family `Fin m × Fin n → G`. -/
lemma expect_prod_block_sq [Nonempty G] (χ : G → 𝕜) {m n : ℕ} (y : Fin m × Fin n → X) (j : Fin m) :
    𝔼 η : Fin m × Fin n → G, ‖∑ k : Fin n, χ (η (j, k)) • y (j, k)‖ ^ 2 =
      steinhausSecondMoment χ (fun k : Fin n ↦ y (j, k)) ^ 2 := by
  rw [steinhausSecondMoment_sq]
  let e : (Fin m × Fin n → G) ≃ (Fin n → G) × ({p : Fin m × Fin n // p.1 ≠ j} → G) :=
    { toFun := fun η ↦ (fun k ↦ η (j, k), fun p ↦ η p.val)
      invFun := fun q p ↦ if hp : p.1 = j then q.1 p.2 else q.2 ⟨p, hp⟩
      left_inv := fun η ↦ funext fun ⟨j', k⟩ ↦ by
        by_cases hj : j' = j
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext (funext fun k ↦ by simp)
        (funext fun p ↦ by simp [p.property]) }
  rw [← Fintype.expect_equiv e.symm (fun q ↦ ‖∑ k : Fin n, χ (q.1 k) • y (j, k)‖ ^ 2)
    (fun η ↦ ‖∑ k : Fin n, χ (η (j, k)) • y (j, k)‖ ^ 2) fun q ↦ by simp [e]]
  rw [← univ_product_univ, expect_product]
  simp

/-- **Pisier submultiplicativity for type constants**: `a_{mn} ≤ a_m * a_n`. -/
lemma steinhausTypeConst_mul_le [AddCommGroup G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (m n : ℕ) :
    steinhausTypeConst χ X (m * n) ≤
      steinhausTypeConst χ X m * steinhausTypeConst χ X n := by
  refine csInf_le ⟨0, fun _ hC ↦ hC.1⟩
    ⟨mul_nonneg (steinhausTypeConst_nonneg χ m) (steinhausTypeConst_nonneg χ n), fun y ↦ ?_⟩
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let y' : Fin m × Fin n → X := y ∘ e
  have hS : steinhausSecondMoment χ y = steinhausSecondMoment χ y' :=
    (steinhausSecondMoment_comp_equiv χ e y).symm
  have hL : ∑ i : Fin (m * n), ‖y i‖ ^ 2 = ∑ j : Fin m, ∑ k : Fin n, ‖y' (j, k)‖ ^ 2 := by
    rw [← e.sum_comp, Fintype.sum_prod_type]; rfl
  rw [hS, hL]
  refine steinhausSecondMoment_le_of_sq_le
    (mul_nonneg (mul_nonneg (steinhausTypeConst_nonneg χ m) (steinhausTypeConst_nonneg χ n))
      (Real.sqrt_nonneg _)) ?_
  rw [← steinhausSecondMoment_sq, steinhausSecondMoment_prod_sq χ hχ_add y']
  have h1 (η : Fin m × Fin n → G) :
      steinhausSecondMoment χ (fun j : Fin m ↦ ∑ k : Fin n, χ (η (j, k)) • y' (j, k)) ^ 2 ≤
        steinhausTypeConst χ X m ^ 2 *
          ∑ j : Fin m, ‖∑ k : Fin n, χ (η (j, k)) • y' (j, k)‖ ^ 2 := by
    have hs := steinhausTypeConst_spec χ hχ_norm
      (fun j : Fin m ↦ ∑ k : Fin n, χ (η (j, k)) • y' (j, k))
    have hsq := pow_le_pow_left₀ (steinhausSecondMoment_nonneg _ _) hs 2
    rwa [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  have h2 (j : Fin m) :
      steinhausSecondMoment χ (fun k : Fin n ↦ y' (j, k)) ^ 2 ≤
        steinhausTypeConst χ X n ^ 2 * ∑ k : Fin n, ‖y' (j, k)‖ ^ 2 := by
    have hs := steinhausTypeConst_spec χ hχ_norm (fun k : Fin n ↦ y' (j, k))
    have hsq := pow_le_pow_left₀ (steinhausSecondMoment_nonneg _ _) hs 2
    rwa [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  calc 𝔼 η : Fin m × Fin n → G,
        steinhausSecondMoment χ (fun j : Fin m ↦ ∑ k : Fin n, χ (η (j, k)) • y' (j, k)) ^ 2
      ≤ 𝔼 η : Fin m × Fin n → G, steinhausTypeConst χ X m ^ 2 *
          ∑ j : Fin m, ‖∑ k : Fin n, χ (η (j, k)) • y' (j, k)‖ ^ 2 :=
        expect_le_expect fun η _ ↦ h1 η
    _ = steinhausTypeConst χ X m ^ 2 *
          ∑ j : Fin m, steinhausSecondMoment χ (fun k : Fin n ↦ y' (j, k)) ^ 2 := by
        rw [← mul_expect, expect_sum_comm]
        congr 1; exact sum_congr rfl fun j _ ↦ expect_prod_block_sq χ y' j
    _ ≤ steinhausTypeConst χ X m ^ 2 *
          ∑ j : Fin m, steinhausTypeConst χ X n ^ 2 * ∑ k : Fin n, ‖y' (j, k)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ h2 j) (sq_nonneg _)
    _ = (steinhausTypeConst χ X m * steinhausTypeConst χ X n *
          √(∑ j : Fin m, ∑ k : Fin n, ‖y' (j, k)‖ ^ 2)) ^ 2 := by
        rw [← mul_sum, mul_pow, mul_pow,
          Real.sq_sqrt (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)]
        ring

/-- **Pisier submultiplicativity for cotype constants**: `b_{mn} ≤ b_m * b_n`. -/
lemma steinhausCotypeConst_mul_le [AddCommGroup G] (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (h₀ : G) (hh₀ : χ h₀ = -1) (m n : ℕ) :
    steinhausCotypeConst χ X (m * n) ≤
      steinhausCotypeConst χ X m * steinhausCotypeConst χ X n := by
  refine csInf_le ⟨0, fun _ hC ↦ hC.1⟩
    ⟨mul_nonneg (steinhausCotypeConst_nonneg χ m) (steinhausCotypeConst_nonneg χ n), fun y ↦ ?_⟩
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let y' : Fin m × Fin n → X := y ∘ e
  have hS : steinhausSecondMoment χ y = steinhausSecondMoment χ y' :=
    (steinhausSecondMoment_comp_equiv χ e y).symm
  have hL : ∑ i : Fin (m * n), ‖y i‖ ^ 2 = ∑ j : Fin m, ∑ k : Fin n, ‖y' (j, k)‖ ^ 2 := by
    rw [← e.sum_comp, Fintype.sum_prod_type]; rfl
  rw [hS, hL]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg
      (mul_nonneg (steinhausCotypeConst_nonneg χ m) (steinhausCotypeConst_nonneg χ n))
      (steinhausSecondMoment_nonneg χ y'), ?_⟩
  have h1 (η : Fin m × Fin n → G) :
      ∑ j : Fin m, ‖∑ k : Fin n, χ (η (j, k)) • y' (j, k)‖ ^ 2 ≤
        steinhausCotypeConst χ X m ^ 2 *
          steinhausSecondMoment χ (fun j : Fin m ↦ ∑ k : Fin n, χ (η (j, k)) • y' (j, k)) ^ 2 := by
    have hs := steinhausCotypeConst_spec χ hχ_norm hχ_add h₀ hh₀
      (fun j : Fin m ↦ ∑ k : Fin n, χ (η (j, k)) • y' (j, k))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rwa [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  have h2 (j : Fin m) :
      ∑ k : Fin n, ‖y' (j, k)‖ ^ 2 ≤
        steinhausCotypeConst χ X n ^ 2 *
          steinhausSecondMoment χ (fun k : Fin n ↦ y' (j, k)) ^ 2 := by
    have hs := steinhausCotypeConst_spec χ hχ_norm hχ_add h₀ hh₀ (fun k : Fin n ↦ y' (j, k))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rwa [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  calc ∑ j : Fin m, ∑ k : Fin n, ‖y' (j, k)‖ ^ 2
      ≤ ∑ j : Fin m, steinhausCotypeConst χ X n ^ 2 *
          steinhausSecondMoment χ (fun k : Fin n ↦ y' (j, k)) ^ 2 :=
        sum_le_sum fun j _ ↦ h2 j
    _ = steinhausCotypeConst χ X n ^ 2 *
          𝔼 η : Fin m × Fin n → G, ∑ j : Fin m, ‖∑ k : Fin n, χ (η (j, k)) • y' (j, k)‖ ^ 2 := by
        rw [← mul_sum, expect_sum_comm]
        congr 1; exact sum_congr rfl fun j _ ↦ (expect_prod_block_sq χ y' j).symm
    _ ≤ steinhausCotypeConst χ X n ^ 2 *
          𝔼 η : Fin m × Fin n → G, steinhausCotypeConst χ X m ^ 2 *
            steinhausSecondMoment χ
              (fun j : Fin m ↦ ∑ k : Fin n, χ (η (j, k)) • y' (j, k)) ^ 2 :=
        mul_le_mul_of_nonneg_left (expect_le_expect fun η _ ↦ h1 η) (sq_nonneg _)
    _ = (steinhausCotypeConst χ X m * steinhausCotypeConst χ X n *
          steinhausSecondMoment χ y') ^ 2 := by
        rw [← mul_expect, ← steinhausSecondMoment_prod_sq χ hχ_add y', mul_pow, mul_pow]
        ring

/-- Power growth bound from a submultiplicative, monotone sequence `f : ℕ → ℝ` satisfying
`f n₀ ≤ n₀ ^ α` at some `n₀ ≥ 2`. -/
lemma submult_power_bound {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf_mono : ∀ {m n}, m ≤ n → f m ≤ f n) (hf_mul : ∀ m n, f (m * n) ≤ f m * f n)
    {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {α : ℝ} (hα : 0 ≤ α) (hle : f n₀ ≤ (n₀ : ℝ) ^ α) :
    ∀ n : ℕ, 1 ≤ n → f n ≤ (n₀ : ℝ) ^ α * (n : ℝ) ^ α := by
  have hpow : ∀ k : ℕ, f (n₀ ^ (k + 1)) ≤ ((n₀ : ℝ) ^ α) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using hle
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (hf_mul (n₀ ^ (k + 1)) n₀).trans
        (mul_le_mul ih hle (hf_nn n₀) (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n₀) _) _))
  intro n hn
  let k := Nat.log n₀ n
  have hk_le : n₀ ^ k ≤ n := Nat.pow_log_le_self n₀ (by omega)
  have hk_lt : n < n₀ ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have h1 : f n ≤ ((n₀ : ℝ) ^ α) ^ (k + 1) := (hf_mono hk_lt.le).trans (hpow k)
  have h2 : ((n₀ : ℝ) ^ α) ^ (k + 1) = (n₀ : ℝ) ^ α * ((n₀ ^ k : ℕ) : ℝ) ^ α := by
    rw [pow_succ, mul_comm, Nat.cast_pow, ← Real.rpow_natCast ((n₀ : ℝ) ^ α) k,
      ← Real.rpow_natCast (n₀ : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg n₀),
      ← Real.rpow_mul (Nat.cast_nonneg n₀), mul_comm α (k : ℝ)]
  have h3 : ((n₀ ^ k : ℕ) : ℝ) ^ α ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk_le) hα
  calc f n ≤ (n₀ : ℝ) ^ α * ((n₀ ^ k : ℕ) : ℝ) ^ α := h1.trans_eq h2
    _ ≤ (n₀ : ℝ) ^ α * (n : ℝ) ^ α :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (Nat.cast_nonneg n₀) _)

end PisierConstants

end TauCeti

end
