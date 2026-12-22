module

public import PaperLib.Analysis.Interpolation.JFunctional

import TauCeti.Analysis.Normed.Interpolation.Exponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Peetre's Discrete `J`-Method and Equivalence with the `K`-Method

Building on `JFunctional`, we develop the discrete `J`-method space `(X₀, X₁)_{θ, q; J}` on a
compatible couple `(X₀, X₁)`, prove Peetre's fundamental decomposition lemma and equivalence
`(X₀, X₁)_{θ, q; J} = (X₀, X₁)_{θ, q}` (`JMethodSpace.equivKMethodSpace`) for `θ ∈ (0, 1)` and
`q ∈ [1, ∞]`, and characterize the boundary collapse of `(X, X)_{θ, q}` outside `(0, 1)`.

## Main declarations

- `TauCeti.CompatibleCouple.IsJRep`, `TauCeti.CompatibleCouple.jSeqENorm`,
  `TauCeti.CompatibleCouple.jMethodENorm`, `TauCeti.CompatibleCouple.jKernelSum`,
  `TauCeti.CompatibleCouple.kMethodENorm_le_mul_jMethodENorm`, `TauCeti.CompatibleCouple.jMethod`,
  `TauCeti.CompatibleCouple.JMethodSpace`, `TauCeti.CompatibleCouple.JMethodSpace.equivKMethodSpace`
- `TauCeti.CompatibleCouple.exists_jFunctional_le_of_tendsto_zero`,
  `TauCeti.CompatibleCouple.exists_isJRep_jFunctional_le`,
  `TauCeti.CompatibleCouple.jMethodENorm_le_mul_kMethodENorm`,
  `TauCeti.CompatibleCouple.jMethod_eq_kMethod`, `TauCeti.CompatibleCouple.kMethod_refl_eq_bot_iff`
-/

public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace TauCeti.CompatibleCouple

/-! ### 1. Discrete `J`-Method Representations, Extended Norm, and Normed Space -/

/-- Geometric kernel sum `S_θ = (1 - 2 ^ (-θ))⁻¹ + 2 ^ (θ - 1) * (1 - 2 ^ (θ - 1))⁻¹`. -/
def jKernelSum (θ : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-θ))⁻¹ + (2 : ℝ) ^ (θ - 1) * (1 - (2 : ℝ) ^ (θ - 1))⁻¹

/-- Definitional unfolding of `jKernelSum`. -/
theorem jKernelSum_def (θ : ℝ) :
    jKernelSum θ = (1 - (2 : ℝ) ^ (-θ))⁻¹ + (2 : ℝ) ^ (θ - 1) * (1 - (2 : ℝ) ^ (θ - 1))⁻¹ := (rfl)

/-- For `θ ∈ (0, 1)`, `jKernelSum θ > 0`. -/
theorem jKernelSum_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1) : 0 < jKernelSum θ :=
  add_pos (inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_lt_zero.2 hθ.1)))) (mul_pos (by positivity) (inv_pos.2 (sub_pos.2
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hθ.2)))))

private theorem hasSum_min_rpow_jKernelSum {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    HasSum (fun k : ℤ ↦ min ((2 : ℝ) ^ (θ * (k : ℝ))) ((2 : ℝ) ^ ((θ - 1) * (k : ℝ))))
      (jKernelSum θ) := by
  have h1 : HasSum (fun n : ℕ ↦ min ((2 : ℝ) ^ (θ * (n : ℝ))) ((2 : ℝ) ^ ((θ - 1) * (n : ℝ))))
      ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hθ.2))).congr_fun fun n ↦ by
        rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hθ.1, hθ.2])),
          ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have h2 : HasSum (fun n : ℕ ↦ min ((2 : ℝ) ^ (θ * (-(n + 1 : ℕ) : ℝ)))
      ((2 : ℝ) ^ ((θ - 1) * (-(n + 1 : ℕ) : ℝ)))) ((2 : ℝ) ^ (-θ) * (1 - (2 : ℝ) ^ (-θ))⁻¹) :=
    ((hasSum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hθ.1))).mul_left _).congr_fun
      fun n ↦ by
        push_cast
        rw [min_eq_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hθ.1, hθ.2])),
          ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; ring_nf
  convert HasSum.int_rec h1 h2 using 1
  · ext (n | n) <;> simp [Int.negSucc_eq]
  · rw [jKernelSum_def]
    have hne1 : 1 - (2 : ℝ) ^ (-θ) ≠ 0 :=
      (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hθ.1))).ne'
    have hne2 : 1 - (2 : ℝ) ^ (θ - 1) ≠ 0 :=
      (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hθ.2))).ne'
    field_simp; linear_combination

section JSeq
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V)
/-- Weighted `ℓ^q(ℤ)` norm `‖(2 ^ (-m θ) J(2 ^ m, v_m))_{m ∈ ℤ}‖_{ℓ^q(ℤ)}` in `[0, ∞]`. -/
def jSeqENorm (θ : ℝ) (q : ℝ≥0∞) (v : ℤ → C.inter) : ℝ≥0∞ :=
  eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m))
    q Measure.count

/-- Definitional unfolding of `jSeqENorm`. -/
theorem jSeqENorm_def (θ : ℝ) (q : ℝ≥0∞) (v : ℤ → C.inter) : C.jSeqENorm θ q v =
    eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m))
      q Measure.count := (rfl)
variable {C}
@[simp, grind =] theorem jSeqENorm_zero (θ : ℝ) (q : ℝ≥0∞) : C.jSeqENorm θ q 0 = 0 := by
  simp [jSeqENorm_def]

/-- `jSeqENorm θ q (c • v) = ‖c‖ₑ * jSeqENorm θ q v`. -/
theorem jSeqENorm_smul (θ : ℝ) (q : ℝ≥0∞) (c : 𝕜) (v : ℤ → C.inter) :
    C.jSeqENorm θ q (c • v) = ‖c‖ₑ * C.jSeqENorm θ q v := by
  have heq : (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) *
        C.jFunctional ((2 : ℝ) ^ (m : ℝ)) ((c • v) m)) =
      ‖c‖ • fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m) := by
    ext m; rw [Pi.smul_apply, Pi.smul_apply, jFunctional_smul, smul_eq_mul]; ring
  rw [jSeqENorm_def, heq, eLpNorm_const_smul, eNorm_norm, jSeqENorm_def]

private theorem jSeqENorm_add_le_eLpNorm {θ : ℝ} {q : ℝ≥0∞} (v₁ v₂ : ℤ → C.inter) :
    C.jSeqENorm θ q (v₁ + v₂) ≤ eLpNorm
      ((fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v₁ m)) +
        fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v₂ m))
      q Measure.count :=
  eLpNorm_mono_ae_real .of_discrete (Filter.Eventually.of_forall fun m ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (jFunctional_nonneg _)), Pi.add_apply,
      Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (jFunctional_add_le (by positivity) _ _) (by positivity))

/-- For `1 ≤ q`, `jSeqENorm` satisfies the triangle inequality. -/
theorem jSeqENorm_add_le {θ : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (v₁ v₂ : ℤ → C.inter) :
    C.jSeqENorm θ q (v₁ + v₂) ≤ C.jSeqENorm θ q v₁ + C.jSeqENorm θ q v₂ :=
  (jSeqENorm_add_le_eLpNorm v₁ v₂).trans (eLpNorm_add_le hq)

private theorem jSeqENorm_single {θ : ℝ} {q : ℝ≥0∞} (hq : q ≠ 0) (x : C.inter) :
    C.jSeqENorm θ q (fun m : ℤ ↦ if m = 0 then x else 0) = ‖x‖ₑ := by
  have heq : (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) *
        C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (if m = 0 then x else 0)) =
      ({0} : Set ℤ).indicator (fun _ ↦ ‖x‖) := by ext m; by_cases hm : m = 0 <;> simp [hm]
  rw [jSeqENorm_def, heq]; rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_count_top]
    refine le_antisymm (iSup_le fun m ↦ ?_)
      (le_iSup_of_le 0 (by rw [indicator_of_mem (mem_singleton 0), eNorm_norm]))
    by_cases hm : m = 0
    · rw [indicator_of_mem (mem_singleton_iff.2 hm), eNorm_norm]
    · simp [hm]
  · rw [eLpNorm_indicator_const (measurableSet_singleton (0 : ℤ)).nullMeasurableSet hq hq_top,
      Measure.count_singleton, ENNReal.one_rpow, mul_one, eNorm_norm]
end JSeq

section Main
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] (C : CompatibleCouple 𝕜 X₀ X₁ V)
/-- Discrete `J`-representation: `v : ℤ → X₀ ∩ X₁` has unconditional sum `u` in `X₀ + X₁`. -/
def IsJRep (u : C.SumSpace) (v : ℤ → C.inter) : Prop :=
  HasSum (fun m : ℤ ↦ C.fstToSum (C.interFst (v m))) u

/-- Definitional unfolding of `IsJRep`. -/
theorem isJRep_def (u : C.SumSpace) (v : ℤ → C.inter) :
    C.IsJRep u v = HasSum (fun m : ℤ ↦ C.fstToSum (C.interFst (v m))) u := (rfl)

@[simp, grind =] theorem isJRep_iff {u : C.SumSpace} {v : ℤ → C.inter} :
    C.IsJRep u v ↔ HasSum (fun m : ℤ ↦ C.fstToSum (C.interFst (v m))) u := Iff.rfl
variable {C}
/-- Zero sequence represents `0`. -/
theorem IsJRep.zero : C.IsJRep 0 0 := by simp [isJRep_iff]

/-- Termwise addition of `J`-representations represents `u₁ + u₂`. -/
theorem IsJRep.add {u₁ u₂ : C.SumSpace} {v₁ v₂ : ℤ → C.inter}
    (h₁ : C.IsJRep u₁ v₁) (h₂ : C.IsJRep u₂ v₂) : C.IsJRep (u₁ + u₂) (v₁ + v₂) := by
  rw [isJRep_iff] at h₁ h₂ ⊢; simpa only [Pi.add_apply, map_add] using HasSum.add h₁ h₂

/-- Scalar multiple of a `J`-representation represents `c • u`. -/
theorem IsJRep.smul (c : 𝕜) {u : C.SumSpace} {v : ℤ → C.inter} (hv : C.IsJRep u v) :
    C.IsJRep (c • u) (c • v) := by
  rw [isJRep_iff] at hv ⊢; simpa only [Pi.smul_apply, map_smul] using HasSum.const_smul c hv

/-- Single-term sequence supported at `m₀` representing `ι_∩(x) ∈ X₀ + X₁`. -/
theorem IsJRep.single (m₀ : ℤ) (x : C.inter) :
    C.IsJRep (C.fstToSum (C.interFst x)) (fun m : ℤ ↦ if m = m₀ then x else 0) := by
  simpa [isJRep_iff] using hasSum_single m₀
    (f := fun m : ℤ ↦ C.fstToSum (C.interFst (if m = m₀ then x else 0))) fun m hm ↦ by simp [hm]

variable (C) in
/-- Extended discrete `J`-method norm `‖u‖_{θ, q; J} ∈ [0, ∞]` on `X₀ + X₁`. -/
def jMethodENorm (θ : ℝ) (q : ℝ≥0∞) (u : C.SumSpace) : ℝ≥0∞ :=
  ⨅ (v : ℤ → C.inter) (_ : C.IsJRep u v), C.jSeqENorm θ q v

/-- Definitional unfolding of `jMethodENorm`. -/
theorem jMethodENorm_def (θ : ℝ) (q : ℝ≥0∞) (u : C.SumSpace) :
    C.jMethodENorm θ q u = ⨅ (v : ℤ → C.inter) (_ : C.IsJRep u v), C.jSeqENorm θ q v := (rfl)

/-- Any `J`-representation bounds `jMethodENorm` from above. -/
theorem jMethodENorm_le_of_isJRep {θ : ℝ} {q : ℝ≥0∞} {u : C.SumSpace} {v : ℤ → C.inter}
    (hv : C.IsJRep u v) : C.jMethodENorm θ q u ≤ C.jSeqENorm θ q v := iInf₂_le v hv

@[simp, grind =] theorem jMethodENorm_zero (θ : ℝ) (q : ℝ≥0∞) : C.jMethodENorm θ q 0 = 0 :=
  le_antisymm ((jMethodENorm_le_of_isJRep IsJRep.zero).trans_eq (jSeqENorm_zero θ q)) bot_le

/-- `‖c • u‖_{θ, q; J} = ‖c‖ₑ * ‖u‖_{θ, q; J}`. -/
theorem jMethodENorm_smul (θ : ℝ) (q : ℝ≥0∞) (c : 𝕜) (u : C.SumSpace) :
    C.jMethodENorm θ q (c • u) = ‖c‖ₑ * C.jMethodENorm θ q u := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  have hle {c' : 𝕜} (hc' : c' ≠ 0) (u' : C.SumSpace) :
      C.jMethodENorm θ q (c' • u') ≤ ‖c'‖ₑ * C.jMethodENorm θ q u' := by
    have hc'_pos : 0 < ‖c'‖ₑ := eNorm_pos.2 hc'
    rw [← ENNReal.inv_mul_le_iff hc'_pos.ne' eNorm_ne_top, jMethodENorm_def]
    refine le_iInf₂ fun v hv ↦ ?_
    rw [ENNReal.inv_mul_le_iff hc'_pos.ne' eNorm_ne_top, ← jSeqENorm_smul]
    exact jMethodENorm_le_of_isJRep (hv.smul c')
  exact le_antisymm (hle hc u) <| (by rw [inv_smul_smul₀ hc] : ‖c‖ₑ * C.jMethodENorm θ q u =
    ‖c‖ₑ * C.jMethodENorm θ q (c⁻¹ • c • u)).le.trans <| (mul_le_mul_right
      (hle (inv_ne_zero hc) (c • u)) ‖c‖ₑ).trans_eq (by
        rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul])

@[simp, grind =] theorem jMethodENorm_neg (θ : ℝ) (q : ℝ≥0∞) (u : C.SumSpace) :
    C.jMethodENorm θ q (-u) = C.jMethodENorm θ q u := by
  rw [← neg_one_smul 𝕜 u, jMethodENorm_smul, eNorm_neg, eNorm_one, one_mul]

/-- For `1 ≤ q`, `jMethodENorm` satisfies the triangle inequality. -/
theorem jMethodENorm_add_le {θ : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (u₁ u₂ : C.SumSpace) :
    C.jMethodENorm θ q (u₁ + u₂) ≤ C.jMethodENorm θ q u₁ + C.jMethodENorm θ q u₂ := by
  rcases eq_or_ne (C.jMethodENorm θ q u₁) ∞ with h₁ | h₁; · simp [h₁]
  rcases eq_or_ne (C.jMethodENorm θ q u₂) ∞ with h₂ | h₂; · simp [h₂]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofNat_ne_top
  have hlt₁ := ENNReal.lt_add_right h₁ hε2.ne'; conv_lhs at hlt₁ => rw [jMethodENorm_def]
  have hlt₂ := ENNReal.lt_add_right h₂ hε2.ne'; conv_lhs at hlt₂ => rw [jMethodENorm_def]
  obtain ⟨v₁, hv₁'⟩ := iInf_lt_iff.1 hlt₁; obtain ⟨hv₁, hv₁_le⟩ := iInf_lt_iff.1 hv₁'
  obtain ⟨v₂, hv₂'⟩ := iInf_lt_iff.1 hlt₂; obtain ⟨hv₂, hv₂_le⟩ := iInf_lt_iff.1 hv₂'
  exact (jMethodENorm_le_of_isJRep (hv₁.add hv₂)).trans <| (jSeqENorm_add_le hq v₁ v₂).trans <|
    (add_le_add hv₁_le.le hv₂_le.le).trans_eq (by rw [add_add_add_comm, ENNReal.add_halves])

/-- For `q ≠ 0` and `x ∈ X₀ ∩ X₁`, `‖ι_∩(x)‖_{θ, q; J} ≤ ‖x‖_{X₀ ∩ X₁}`. -/
theorem jMethodENorm_fstToSum_interFst_le {θ : ℝ} {q : ℝ≥0∞} (hq : q ≠ 0) (x : C.inter) :
    C.jMethodENorm θ q (C.fstToSum (C.interFst x)) ≤ ‖x‖ₑ :=
  (jMethodENorm_le_of_isJRep (IsJRep.single 0 x)).trans_eq (jSeqENorm_single hq x)

/-- For `θ ∈ (0, 1)` and `q ≠ 0`, `C.jSeqENorm θ q v < ∞` implies sum-norm summability with sum
at most `jKernelSum θ * (C.jSeqENorm θ q v).toReal`. -/
theorem summable_norm_fstToSum_of_jSeqENorm_lt_top {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) {v : ℤ → C.inter} (hv : C.jSeqENorm θ q v < ∞) :
    Summable (fun m : ℤ ↦ ‖C.fstToSum (C.interFst (v m))‖) ∧
      ∑' m : ℤ, ‖C.fstToSum (C.interFst (v m))‖ ≤ jKernelSum θ * (C.jSeqENorm θ q v).toReal := by
  set B := (C.jSeqENorm θ q v).toReal; have hker := (hasSum_min_rpow_jKernelSum hθ).mul_right B
  have hdom (m : ℤ) : ‖C.fstToSum (C.interFst (v m))‖ ≤
      min ((2 : ℝ) ^ (θ * (m : ℝ))) ((2 : ℝ) ^ ((θ - 1) * (m : ℝ))) * B := by
    set a : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ (-θ * (k : ℝ)) * C.jFunctional ((2 : ℝ) ^ (k : ℝ)) (v k)
    have ha0 : 0 ≤ a m := mul_nonneg (by positivity) (jFunctional_nonneg _)
    have hle : ENNReal.ofReal (a m) ≤ C.jSeqENorm θ q v := by
      rw [← Real.eNorm_of_nonneg ha0]; exact eNorm_le_eLpNorm_count a m hq
    have ha_le : a m ≤ B := by
      simpa only [ENNReal.toReal_ofReal ha0] using ENNReal.toReal_mono hv.ne hle
    refine (norm_fstToSum_interFst_le_jFunctional (s := (2 : ℝ) ^ (m : ℝ)) (by positivity)
      (v m)).trans ?_
    have hid : min 1 (((2 : ℝ) ^ (m : ℝ))⁻¹) =
        min ((2 : ℝ) ^ (θ * (m : ℝ))) ((2 : ℝ) ^ ((θ - 1) * (m : ℝ))) *
          (2 : ℝ) ^ (-θ * (m : ℝ)) := by
      rw [min_mul_of_nonneg _ _ (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_neg two_pos.le, show θ * (m : ℝ) + -θ * (m : ℝ) = 0 by ring, Real.rpow_zero]
      congr 2; ring
    rw [hid, mul_assoc]; exact mul_le_mul_of_nonneg_left ha_le (by positivity)
  have hsum := hker.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  exact ⟨hsum, (hsum.tsum_le_tsum hdom hker.summable).trans_eq hker.tsum_eq⟩

private theorem kFunctional_le_tsum_of_hasSum {t : ℝ} (ht : 0 ≤ t) {f : ℤ → C.SumSpace}
    {u : C.SumSpace} (hf : HasSum f u) (hsum : Summable fun m : ℤ ↦ C.kFunctional t (f m)) :
    C.kFunctional t u ≤ ∑' m : ℤ, C.kFunctional t (f m) := by
  have h1 : Tendsto (fun s : Finset ℤ ↦ C.kFunctional t (∑ m ∈ s, f m)) atTop
      (𝓝 (C.kFunctional t u)) := ((continuous_kFunctional ht).tendsto u).comp hf
  refine le_of_tendsto_of_tendsto h1 hsum.hasSum (Filter.Eventually.of_forall fun s ↦ ?_)
  classical
  induction s using Finset.induction_on with
  | empty => simp [kFunctional_zero ht]
  | insert a s ha ih =>
    dsimp only at ih ⊢; rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (kFunctional_add_le ht _ _).trans (add_le_add_right ih _)

/-- For `θ ∈ (0, 1)` and `1 ≤ q`,
`‖u‖_{θ, q} ≤ 2 * (log 2) ^ (1 / q) * 2 ^ |θ| * jKernelSum θ * ‖u‖_{θ, q; J}`. -/
theorem kMethodENorm_le_mul_jMethodENorm {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (u : C.SumSpace) : C.kMethodENorm θ q u ≤
    ENNReal.ofReal (2 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ| * jKernelSum θ) *
      C.jMethodENorm θ q u := by
  have hS_pos : 0 < jKernelSum θ := jKernelSum_pos hθ
  have hM0 : ENNReal.ofReal (2 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ| * jKernelSum θ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (mul_pos (mul_pos two_pos
      (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)) (by positivity)) hS_pos)).ne'
  rw [← ENNReal.inv_mul_le_iff hM0 ENNReal.ofReal_ne_top, jMethodENorm_def]
  refine le_iInf₂ fun v hrep ↦ ?_; rw [ENNReal.inv_mul_le_iff hM0 ENNReal.ofReal_ne_top]
  rcases eq_or_ne (C.jSeqENorm θ q v) ∞ with hv_top | hv_fin
  · rw [hv_top, ENNReal.mul_top hM0]; exact le_top
  obtain ⟨hsum_norm, -⟩ := summable_norm_fstToSum_of_jSeqENorm_lt_top hθ
    (zero_lt_one.trans_le hq).ne' (lt_top_iff_ne_top.2 hv_fin)
  set ker : ℤ → ℝ := fun k ↦ min ((2 : ℝ) ^ (θ * (k : ℝ))) ((2 : ℝ) ^ ((θ - 1) * (k : ℝ)))
  have hker_tsum : ∑' k : ℤ, ENNReal.ofReal (ker k) = ENNReal.ofReal (jKernelSum θ) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_min (by positivity) (by positivity))
      (hasSum_min_rpow_jKernelSum hθ).summable, (hasSum_min_rpow_jKernelSum hθ).tsum_eq]
  set k : ℤ → ℤ → ℝ≥0∞ := fun n m ↦ ENNReal.ofReal (ker (m - n))
  set a : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m)
  have hpt (n : ℤ) : ‖(2 : ℝ) ^ (-θ * (n : ℝ)) * C.kFunctional ((2 : ℝ) ^ (n : ℝ)) u‖ₑ ≤
      ‖∫⁻ m : ℤ, k n m * ‖a m‖ₑ ∂Measure.count‖ₑ := by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ (n : ℝ) := by positivity
    have hsum_k : Summable fun m : ℤ ↦
        C.kFunctional ((2 : ℝ) ^ (n : ℝ)) (C.fstToSum (C.interFst (v m))) :=
      (hsum_norm.mul_left (max 1 ((2 : ℝ) ^ (n : ℝ)))).of_nonneg_of_le
        (fun _ ↦ kFunctional_nonneg h2n.le) fun m ↦ kFunctional_le_max_one_mul_norm h2n.le _
    rw [eNorm_eq_self, lintegral_count,
      Real.eNorm_of_nonneg (mul_nonneg (by positivity) (kFunctional_nonneg h2n.le))]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (kFunctional_le_tsum_of_hasSum h2n.le hrep hsum_k) (by positivity))).trans ?_
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (by positivity) (kFunctional_nonneg h2n.le)) (hsum_k.mul_left _)]
    refine tsum_le_tsum fun m ↦ ?_
    rw [Real.eNorm_of_nonneg (mul_nonneg (by positivity) (jFunctional_nonneg _)),
      ← ENNReal.ofReal_mul (le_min (by positivity) (by positivity))]
    have hker_id : (2 : ℝ) ^ (-θ * (n : ℝ)) * min 1 ((2 : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ (m : ℝ)) =
        ker (m - n) * (2 : ℝ) ^ (-θ * (m : ℝ)) := by
      rw [← Real.rpow_sub two_pos, mul_min_of_nonneg _ _ (by positivity),
        min_mul_of_nonneg _ _ (by positivity), mul_one, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      simp only [Int.cast_sub]; congr 2 <;> ring
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (kFunctional_fstToSum_interFst_le_jFunctional
        (s := (2 : ℝ) ^ (m : ℝ)) (by positivity) h2n.le (v m)) (by positivity)).trans_eq
        (by rw [← mul_assoc, hker_id, mul_assoc]))
  have hschur : eLpNorm (fun n : ℤ ↦ (2 : ℝ) ^ (-θ * (n : ℝ)) *
      C.kFunctional ((2 : ℝ) ^ (n : ℝ)) u) q Measure.count ≤
      ENNReal.ofReal (jKernelSum θ) * C.jSeqENorm θ q v :=
    (eLpNorm_mono_eNorm_ae .of_discrete (Filter.Eventually.of_forall hpt)).trans <|
      (TauCeti.eLpNorm_lintegral_mul_le Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable hq
        (Filter.Eventually.of_forall fun n ↦ by
          rw [lintegral_count]
          exact ((Equiv.subRight n).tsum_eq fun m ↦ ENNReal.ofReal (ker m)).trans_le hker_tsum.le)
        (Filter.Eventually.of_forall fun m ↦ by
          rw [lintegral_count]
          exact ((Equiv.subLeft m).tsum_eq fun n ↦ ENNReal.ofReal (ker n)).trans_le hker_tsum.le)
      ).trans_eq <| by
        rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hS_pos).ne' ENNReal.ofReal_ne_top,
          sub_add_cancel, ENNReal.rpow_one, eLpNorm_eNorm _ .of_discrete, jSeqENorm_def]
  exact ((kMethodENorm_le_ofReal_mul_eLpNorm_dyadic θ (zero_lt_one.trans_le hq).ne' u).trans
    (mul_le_mul_right hschur _)).trans_eq <| by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg (Real.log_pos one_lt_two).le _)) (by positivity))]

/-- For `θ ∈ (0, 1)`, `1 ≤ q`, and `T₁` ambient space `V`, `‖u‖_{θ, q; J} = 0` iff `u = 0`. -/
theorem jMethodENorm_eq_zero_iff [T1Space V] {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {u : C.SumSpace} : C.jMethodENorm θ q u = 0 ↔ u = 0 :=
  ⟨fun h ↦ (kMethodENorm_eq_zero_iff (zero_lt_one.trans_le hq).ne').1 <| nonpos_iff_eq_zero.1 <|
    (kMethodENorm_le_mul_jMethodENorm hθ hq u).trans_eq (by rw [h, mul_zero]),
    fun h ↦ h ▸ jMethodENorm_zero θ q⟩

variable (C) in
/-- Discrete `J`-method interpolation space `(X₀, X₁)_{θ, q; J}` as a submodule of `X₀ + X₁`. -/
def jMethod (θ : ℝ) (q : ℝ≥0∞) : Submodule 𝕜 C.SumSpace where
  carrier := {u | C.jMethodENorm θ q u < ∞}
  zero_mem' := by simp
  add_mem' {u₁ u₂} hu₁ hu₂ := by
    rw [mem_ofPred_eq, jMethodENorm_def, iInf_lt_iff] at hu₁ hu₂
    obtain ⟨v₁, hv₁_lt⟩ := hu₁; obtain ⟨hv₁, hv₁_fin⟩ := iInf_lt_iff.1 hv₁_lt
    obtain ⟨v₂, hv₂_lt⟩ := hu₂; obtain ⟨hv₂, hv₂_fin⟩ := iInf_lt_iff.1 hv₂_lt
    exact (jMethodENorm_le_of_isJRep (hv₁.add hv₂)).trans_lt
      ((jSeqENorm_add_le_eLpNorm v₁ v₂).trans_lt (eLpNorm_add_lt_top hv₁_fin hv₂_fin))
  smul_mem' c u hu := by
    simp only [mem_ofPred_eq, jMethodENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hu

@[simp, grind =] theorem mem_jMethod_iff {θ : ℝ} {q : ℝ≥0∞} {u : C.SumSpace} :
    u ∈ C.jMethod θ q ↔ C.jMethodENorm θ q u < ∞ := Iff.rfl

/-- Submodule inclusion `(X₀, X₁)_{θ, q; J} ≤ (X₀, X₁)_{θ, q}` for `θ ∈ (0, 1)` and `1 ≤ q`. -/
theorem jMethod_le_kMethod {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    C.jMethod θ q ≤ C.kMethod θ q := fun u hu ↦
  mem_kMethod_iff.2 ((kMethodENorm_le_mul_jMethodENorm hθ hq u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_jMethod_iff.1 hu)))

/-! ### 2. Peetre's Fundamental Lemma and Equivalence Theorem -/

private theorem rpow_neg_mul_kFunctional_le_of_mem_kMethod {θ : ℝ} {q : ℝ≥0∞} (hq : q ≠ 0)
    {u : C.SumSpace} (hu : u ∈ C.kMethod θ q) {t : ℝ} (ht : 0 < t) :
    t ^ (-θ) * C.kFunctional t u ≤ ((kMethodConst θ q)⁻¹ * C.kMethodENorm θ q u).toReal := by
  have hle := kMethodConst_mul_ofReal_rpow_kFunctional_le (θ := θ) (p := q) ht u
  have hc0 : kMethodConst θ q ≠ 0 := kMethodConst_ne_zero θ hq
  rcases eq_or_ne (kMethodConst θ q) ∞ with hctop | hctop
  · refine (ENNReal.ofReal_eq_zero.1 ?_).trans ENNReal.toReal_nonneg
    by_contra hz; rw [hctop, ENNReal.top_mul hz] at hle
    exact (mem_kMethod_iff.1 hu).ne (top_le_iff.1 hle)
  · have hfin := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) (mem_kMethod_iff.1 hu).ne
    have hle' : ENNReal.ofReal (t ^ (-θ) * C.kFunctional t u) ≤
        (kMethodConst θ q)⁻¹ * C.kMethodENorm θ q u := by
      rw [← one_mul (ENNReal.ofReal _), ← ENNReal.inv_mul_cancel hc0 hctop, mul_assoc]; gcongr
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg ht.le _)
      (kFunctional_nonneg ht.le))] using ENNReal.toReal_mono hfin hle'

/-- For `θ > 0`, `q ≠ 0`, and `u ∈ (X₀, X₁)_{θ, q}`, `K(t, u) → 0` as `t → 0⁺`. -/
theorem tendsto_kFunctional_nhdsGT_zero {θ : ℝ} {q : ℝ≥0∞} (hθ : 0 < θ) (hq : q ≠ 0)
    {u : C.SumSpace} (hu : u ∈ C.kMethod θ q) :
    Tendsto (fun t ↦ C.kFunctional t u) (𝓝[>] 0) (𝓝 0) := by
  set M := ((kMethodConst θ q)⁻¹ * C.kMethodENorm θ q u).toReal
  have h1 := (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto.const_mul M
  rw [Real.zero_rpow hθ.ne', mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds h1)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ kFunctional_nonneg ht.le)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  rw [mul_comm M, show C.kFunctional t u = t ^ θ * (t ^ (-θ) * C.kFunctional t u) by
    rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]]
  exact mul_le_mul_of_nonneg_left (rpow_neg_mul_kFunctional_le_of_mem_kMethod hq hu ht)
    (Real.rpow_nonneg ht.le _)

/-- For `θ < 1`, `q ≠ 0`, and `u ∈ (X₀, X₁)_{θ, q}`, `t⁻¹ * K(t, u) → 0` as `t → ∞`. -/
theorem tendsto_inv_mul_kFunctional_atTop {θ : ℝ} {q : ℝ≥0∞} (hθ : θ < 1) (hq : q ≠ 0)
    {u : C.SumSpace} (hu : u ∈ C.kMethod θ q) :
    Tendsto (fun t ↦ t⁻¹ * C.kFunctional t u) atTop (𝓝 0) := by
  set M := ((kMethodConst θ q)⁻¹ * C.kMethodENorm θ q u).toReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.2 hθ)).const_mul M)
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
      mul_nonneg (inv_nonneg.2 ht.le) (kFunctional_nonneg ht.le))
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  rw [mul_comm M, show t⁻¹ * C.kFunctional t u = t ^ (-(1 - θ)) * (t ^ (-θ) * C.kFunctional t u) by
    rw [← mul_assoc, ← Real.rpow_add ht, show -(1 - θ) + -θ = -1 by ring, Real.rpow_neg_one]]
  exact mul_le_mul_of_nonneg_left (rpow_neg_mul_kFunctional_le_of_mem_kMethod hq hu ht)
    (Real.rpow_nonneg ht.le _)

/-- **Peetre's fundamental decomposition lemma.** If `V` is `T₁`, `K(t, u) → 0` as `t → 0⁺`, and
`t⁻¹ K(t, u) → 0` as `t → ∞`, then for every `δ > 0` there exists `v : ℤ → X₀ ∩ X₁` with bilateral
sums converging to `u` in `X₀ + X₁` and `J(2 ^ m, v_m) ≤ (3 + δ) K(2 ^ m, u)` for all `m ∈ ℤ`. -/
theorem exists_jFunctional_le_of_tendsto_zero [T1Space V] {u : C.SumSpace}
    (h0 : Tendsto (fun t ↦ C.kFunctional t u) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun t ↦ t⁻¹ * C.kFunctional t u) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℤ → C.inter,
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), C.fstToSum (C.interFst (v m)))
        atTop (𝓝 u) ∧
      ∀ m : ℤ, C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m) ≤
        (3 + δ) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u := by
  by_cases hu : u = 0
  · subst hu; exact ⟨0, by simp, fun m ↦ by
      rw [Pi.zero_apply, jFunctional_zero, kFunctional_zero (by positivity), mul_zero]⟩
  have hk_pos (m : ℤ) : 0 < C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u :=
    lt_of_le_of_ne (kFunctional_nonneg (by positivity))
      (Ne.symm ((kFunctional_eq_zero_iff (by positivity)).not.2 hu))
  choose x₀ x₁ hp_eq hp_lt using fun m : ℤ ↦ (kFunctional_lt_iff (by positivity)).1
    (lt_mul_of_one_lt_left (hk_pos m) (show 1 < 1 + δ / 3 by linarith))
  have hinter (m : ℤ) : (x₀ m - x₀ (m - 1), x₁ (m - 1) - x₁ m) ∈ C.inter := by
    rw [mem_inter_iff]; simp only [map_sub]
    have h1 := congr_arg C.sumSpaceEmbed (hp_eq m)
    have h2 := congr_arg C.sumSpaceEmbed (hp_eq (m - 1))
    simp only [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum] at h1 h2
    calc C.embed₀ (x₀ m) - C.embed₀ (x₀ (m - 1))
        = (C.embed₀ (x₀ m) + C.embed₁ (x₁ m)) - (C.embed₀ (x₀ (m - 1)) + C.embed₁ (x₁ (m - 1))) +
            (C.embed₁ (x₁ (m - 1)) - C.embed₁ (x₁ m)) := by abel
      _ = C.embed₁ (x₁ (m - 1)) - C.embed₁ (x₁ m) := by rw [h1, h2, sub_self, zero_add]
  set v : ℤ → C.inter := fun m ↦ ⟨(x₀ m - x₀ (m - 1), x₁ (m - 1) - x₁ m), hinter m⟩
  refine ⟨v, tendsto_iff_norm_sub_tendsto_zero.2 ?_, fun m ↦ ?_⟩
  · have h2_zero : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℝ) - 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨?_, Filter.Eventually.of_forall fun N ↦ by rw [mem_Ioi]; positivity⟩
      have heq : (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℝ) - 1)) = fun N : ℕ ↦ 2⁻¹ * ((2 : ℝ)⁻¹) ^ N := by
        ext N; rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg_one, mul_comm,
          Real.rpow_neg two_pos.le, ← Real.inv_rpow two_pos.le, Real.rpow_natCast]
      rw [heq]; simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul (2 : ℝ)⁻¹
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using ((h0.comp h2_zero).add
      (hinf.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))).const_mul (1 + δ / 3))
    have htel : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), C.fstToSum (C.interFst (v m)) =
        C.fstToSum (x₀ N) - C.fstToSum (x₀ (-(N : ℤ) - 1)) := by
      simp only [v, interFst_apply, map_sub]; rw [Int.Icc_eq_finset_map, Finset.sum_map,
        show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]
      convert Finset.sum_range_sub (fun k : ℕ ↦ C.fstToSum (x₀ (-(N : ℤ) - 1 + k))) (2 * N + 1)
        using 2 with k
      · simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
        congr 1; · congr 2; omega
        · congr 2; omega
      · congr 2; omega
      · simp
    rw [norm_sub_rev, show u - ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), C.fstToSum (C.interFst (v m)) =
      C.fstToSum (x₀ (-(N : ℤ) - 1)) + C.sndToSum (x₁ N) by rw [htel, ← hp_eq N]; abel]
    have hstep0 := hp_lt (-(N : ℤ) - 1)
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at hstep0
    have hposM : 0 ≤ (2 : ℝ) ^ (-(N : ℝ) - 1) * ‖x₁ (-(N : ℤ) - 1)‖ := by positivity
    have hn0 : ‖C.fstToSum (x₀ (-(N : ℤ) - 1))‖ ≤
        (1 + δ / 3) * C.kFunctional ((2 : ℝ) ^ (-(N : ℝ) - 1)) u :=
      (C.norm_fstToSum_le _).trans (by linarith)
    have hstep1 := hp_lt N; simp only [Int.cast_natCast, Real.rpow_natCast] at hstep1
    have hp2 : ‖x₁ N‖ ≤ ((2 : ℝ) ^ N)⁻¹ * ((1 + δ / 3) * C.kFunctional ((2 : ℝ) ^ N) u) := by
      rw [le_inv_mul_iff₀ (by positivity)]; linarith [norm_nonneg (x₀ N)]
    have hn1 : ‖C.sndToSum (x₁ N)‖ ≤
        (1 + δ / 3) * (((2 : ℝ) ^ N)⁻¹ * C.kFunctional ((2 : ℝ) ^ N) u) :=
      (C.norm_sndToSum_le (x₁ N)).trans (hp2.trans_eq (by ring))
    exact (norm_add_le _ _).trans (by linarith)
  · have hk_le : C.kFunctional ((2 : ℝ) ^ ((m - 1 : ℤ) : ℝ)) u ≤
        C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u :=
      kFunctional_mono (by positivity) (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by exact_mod_cast (Int.sub_one_lt_of_le le_rfl).le)) u
    have hm := hp_lt m; have hm1 := hp_lt (m - 1)
    have hpos_m : 0 ≤ (2 : ℝ) ^ (m : ℝ) * ‖x₁ m‖ := by positivity
    have hpos_m1 : 0 ≤ (2 : ℝ) ^ ((m - 1 : ℤ) : ℝ) * ‖x₁ (m - 1)‖ := by positivity
    rw [jFunctional_def]; refine max_le ?_ ?_
    · have h2 : ‖x₀ (m - 1)‖ ≤ (1 + δ / 3) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u :=
        (by linarith : ‖x₀ (m - 1)‖ ≤ _).trans (mul_le_mul_of_nonneg_left hk_le (by linarith))
      have htri : ‖C.interFst (v m)‖ ≤ ‖x₀ m‖ + ‖x₀ (m - 1)‖ := by
        simpa [v] using norm_sub_le (x₀ m) (x₀ (m - 1))
      exact htri.trans (by nlinarith [hk_pos m])
    · have hpow : (2 : ℝ) ^ (m : ℝ) = 2 * (2 : ℝ) ^ ((m - 1 : ℤ) : ℝ) := by
        rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg_one]
        ring
      have h1 : (2 : ℝ) ^ (m : ℝ) * ‖x₁ m‖ ≤
          (1 + δ / 3) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u := by linarith [norm_nonneg (x₀ m)]
      have h2' : (2 : ℝ) ^ ((m - 1 : ℤ) : ℝ) * ‖x₁ (m - 1)‖ ≤
          (1 + δ / 3) * C.kFunctional ((2 : ℝ) ^ ((m - 1 : ℤ) : ℝ)) u := by
        linarith [norm_nonneg (x₀ (m - 1))]
      have h2 : (2 : ℝ) ^ (m : ℝ) * ‖x₁ (m - 1)‖ ≤
          2 * ((1 + δ / 3) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u) := by
        calc (2 : ℝ) ^ (m : ℝ) * ‖x₁ (m - 1)‖
            = 2 * ((2 : ℝ) ^ ((m - 1 : ℤ) : ℝ) * ‖x₁ (m - 1)‖) := by rw [hpow, mul_assoc]
          _ ≤ 2 * ((1 + δ / 3) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u) :=
              mul_le_mul_of_nonneg_left (h2'.trans (mul_le_mul_of_nonneg_left hk_le (by linarith)))
                zero_le_two
      have htri : (2 : ℝ) ^ (m : ℝ) * ‖C.interSnd (v m)‖ ≤
          (2 : ℝ) ^ (m : ℝ) * (‖x₁ (m - 1)‖ + ‖x₁ m‖) := by
        simpa [v] using mul_le_mul_of_nonneg_left (norm_sub_le (x₁ (m - 1)) (x₁ m))
          (show 0 ≤ (2 : ℝ) ^ (m : ℝ) by positivity)
      exact htri.trans (by linarith)

private theorem jSeqENorm_le_four_mul_dyadic {θ : ℝ} {q : ℝ≥0∞} {u : C.SumSpace} {v : ℤ → C.inter}
    (hJ4 : ∀ m : ℤ, C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m) ≤
      4 * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u) :
    C.jSeqENorm θ q v ≤ ENNReal.ofReal 4 *
      eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)
        q Measure.count := by
  rw [jSeqENorm_def, (Real.eNorm_of_nonneg (by positivity) : ‖(4 : ℝ)‖ₑ = ENNReal.ofReal 4).symm,
    ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae_real .of_discrete (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (jFunctional_nonneg _)), Pi.smul_apply,
    smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hJ4 m) (by positivity)).trans_eq (by ring)

/-- For `θ ∈ (0, 1)`, `q ≠ 0`, and `u ∈ (X₀, X₁)_{θ, q}`, there exists `v : ℤ → X₀ ∩ X₁` with
`C.IsJRep u v` and `J(2 ^ m, v_m) ≤ 4 * K(2 ^ m, u)` for all `m ∈ ℤ`. -/
theorem exists_isJRep_jFunctional_le [T1Space V] {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) {u : C.SumSpace} (hu : u ∈ C.kMethod θ q) :
    ∃ v : ℤ → C.inter, C.IsJRep u v ∧
      ∀ m : ℤ, C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m) ≤
        4 * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u := by
  obtain ⟨v, htend, hJ⟩ := exists_jFunctional_le_of_tendsto_zero
    (tendsto_kFunctional_nhdsGT_zero hθ.1 hq hu)
    (tendsto_inv_mul_kFunctional_atTop hθ.2 hq hu) one_pos
  have hJ4 (m : ℤ) : C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m) ≤
      4 * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u := by
    simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using hJ m
  have hj_fin : C.jSeqENorm θ q v < ∞ := (jSeqENorm_le_four_mul_dyadic hJ4).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((mem_kMethod_iff_eLpNorm_dyadic_lt_top hq).1 hu))
  set f : ℤ → C.SumSpace := fun m ↦ C.fstToSum (C.interFst (v m))
  have hf : Summable fun m : ℤ ↦ ‖f m‖ :=
    (summable_norm_fstToSum_of_jSeqENorm_lt_top hθ hq hj_fin).1
  refine ⟨v, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hJ4⟩
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hf.hasSum (ε / 2) (half_pos hε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htend (ε / 2) (half_pos hε))
  set N := max (s₀.sup Int.natAbs) N₁
  refine eventually_atTop.2 ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), fun s hs ↦ ?_⟩
  have hsN : s₀ ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun m hm ↦ Finset.mem_Icc.2 (abs_le.1 <| by
    rw [← Int.natCast_natAbs]; exact_mod_cast (Finset.le_sup hm).trans (le_max_left _ _))
  have h1 := hs₀ _ hsN
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hf.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)),
    neg_sub] at h1
  have h2 := hf.sum_le_tsum s fun _ _ ↦ norm_nonneg _
  rw [← Finset.union_sdiff_of_subset hs, Finset.sum_union Finset.disjoint_sdiff] at h2
  exact (dist_triangle _ (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m) _).trans_lt
    ((add_lt_add (by rw [dist_eq_norm, ← Finset.sum_sdiff_eq_sub hs]
                     exact (norm_sum_le _ _).trans_lt (by linarith))
      (hN₁ N (le_max_right _ _))).trans_eq (add_halves ε))

/-- For `θ ∈ (0, 1)`, `q ≠ 0`, and `T₁` ambient space `V`,
`‖u‖_{θ, q; J} ≤ 4 * (log 2) ^ (-1 / q) * 2 ^ |θ| * ‖u‖_{θ, q}`. -/
theorem jMethodENorm_le_mul_kMethodENorm [T1Space V] {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) (u : C.SumSpace) : C.jMethodENorm θ q u ≤
    ENNReal.ofReal (4 * (Real.log 2) ^ (-q.toReal⁻¹) * (2 : ℝ) ^ |θ|) * C.kMethodENorm θ q u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_ne (C.kMethodENorm θ q u) ∞ with hu_top | hu_fin
  · rw [hu_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  obtain ⟨v, hrep, hJ4⟩ :=
    exists_isJRep_jFunctional_le hθ hq (mem_kMethod_iff.2 (lt_top_iff_ne_top.2 hu_fin))
  set L := ENNReal.ofReal ((Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ (-|θ|))
  have hL_pos : 0 < (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ (-|θ|) := by positivity
  have hLinv : ENNReal.ofReal 4 * L⁻¹ =
      ENNReal.ofReal (4 * (Real.log 2) ^ (-q.toReal⁻¹) * (2 : ℝ) ^ |θ|) := by
    rw [← ENNReal.ofReal_inv_of_pos hL_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_inv, ← Real.rpow_neg hlog2.le, ← Real.rpow_neg two_pos.le, neg_neg]; ring
  calc C.jMethodENorm θ q u ≤ ENNReal.ofReal 4 *
        eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)
          q Measure.count :=
        (jMethodENorm_le_of_isJRep hrep).trans (jSeqENorm_le_four_mul_dyadic hJ4)
    _ = (ENNReal.ofReal 4 * L⁻¹) * (L * eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) *
          C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u) q Measure.count) := by
        rw [mul_assoc, ← mul_assoc L⁻¹, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hL_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by rw [hLinv]; gcongr; exact ofReal_mul_eLpNorm_dyadic_le_kMethodENorm θ hq u

/-- **Peetre's equivalence theorem (submodule equality).** For `θ ∈ (0, 1)` and `1 ≤ q`,
`(X₀, X₁)_{θ, q; J} = (X₀, X₁)_{θ, q}` as `𝕜`-submodules of `X₀ + X₁`. -/
theorem jMethod_eq_kMethod [T1Space V] {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    C.jMethod θ q = C.kMethod θ q :=
  le_antisymm (jMethod_le_kMethod hθ hq) fun u hu ↦ mem_jMethod_iff.2 <|
    (jMethodENorm_le_mul_kMethodENorm hθ (zero_lt_one.trans_le hq).ne' u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_kMethod_iff.1 hu))

variable (C) in
/-- The discrete `J`-method interpolation space `(X₀, X₁)_{θ, q; J}` as a type. -/
def JMethodSpace (θ : ℝ) (q : ℝ≥0∞) : Type _ := ↥(C.jMethod θ q)

namespace JMethodSpace
section Algebraic
variable {θ : ℝ} {q : ℝ≥0∞}
/-- Additive commutative group structure on `(X₀, X₁)_{θ, q; J}`. -/
instance instAddCommGroup : AddCommGroup (C.JMethodSpace θ q) :=
  inferInstanceAs (AddCommGroup ↥(C.jMethod θ q))

/-- `𝕜`-module structure on `(X₀, X₁)_{θ, q; J}`. -/
instance instModule : Module 𝕜 (C.JMethodSpace θ q) :=
  inferInstanceAs (Module 𝕜 ↥(C.jMethod θ q))

/-- Constructs an element of `(X₀, X₁)_{θ, q; J}` from `u ∈ X₀ + X₁` with finite `J`-method norm. -/
def mk (u : C.SumSpace) (hu : u ∈ C.jMethod θ q) : C.JMethodSpace θ q :=
  (⟨u, hu⟩ : ↥(C.jMethod θ q))

/-- Linear inclusion of `(X₀, X₁)_{θ, q; J}` into `X₀ + X₁`. -/
def toSumₗ : C.JMethodSpace θ q →ₗ[𝕜] C.SumSpace := (C.jMethod θ q).subtype

@[simp, grind =] theorem toSumₗ_mk (u : C.SumSpace) (hu : u ∈ C.jMethod θ q) :
    toSumₗ (mk u hu) = u := (rfl)

/-- Every element of `JMethodSpace θ q` maps into `C.jMethod θ q`. -/
theorem toSumₗ_mem (u : C.JMethodSpace θ q) : toSumₗ u ∈ C.jMethod θ q := (C.jMethod θ q).coe_mem u

@[simp] theorem ext_iff {u v : C.JMethodSpace θ q} : u = v ↔ toSumₗ u = toSumₗ v :=
  Subtype.ext_iff

/-- Extensionality for `JMethodSpace` via `toSumₗ`. -/
@[ext] theorem ext {u v : C.JMethodSpace θ q} (h : toSumₗ u = toSumₗ v) : u = v := ext_iff.2 h
end Algebraic

section Normed
variable {θ : ℝ} {q : ℝ≥0∞} [T1Space V] [hq : Fact (1 ≤ q)] [hθ0 : Fact (0 < θ)]
  [hθ1 : Fact (θ < 1)]
private theorem theta_mem_Ioo : θ ∈ Ioo 0 1 := ⟨hθ0.out, hθ1.out⟩

private theorem q_ne_zero : q ≠ 0 := (zero_lt_one.trans_le hq.out).ne'

/-- Normed group structure on `(X₀, X₁)_{θ, q; J}` given by `‖u‖_{θ, q; J}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (C.JMethodSpace θ q) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun u := (C.jMethodENorm θ q (toSumₗ u)).toReal
      map_zero' := by simp
      add_le' u v := by
        rw [map_add, ← ENNReal.toReal_add (toSumₗ_mem u).ne (toSumₗ_mem v).ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(toSumₗ_mem u).ne, (toSumₗ_mem v).ne⟩)
          (jMethodENorm_add_le hq.out _ _)
      neg' u := by simp
      eq_zero_of_map_eq_zero' u hu := by
        rw [ENNReal.toReal_eq_zero_iff, or_iff_left (toSumₗ_mem u).ne,
          jMethodENorm_eq_zero_iff theta_mem_Ioo hq.out] at hu
        exact ext (hu.trans (map_zero _).symm) }

/-- Definitional formula for the norm on `JMethodSpace θ q`. -/
theorem norm_def (u : C.JMethodSpace θ q) : ‖u‖ = (C.jMethodENorm θ q (toSumₗ u)).toReal := (rfl)

@[simp, grind =] theorem norm_mk (u : C.SumSpace) (hu : u ∈ C.jMethod θ q) :
    ‖mk u hu‖ = (C.jMethodENorm θ q u).toReal := (rfl)

/-- Normed `𝕜`-vector space structure on `(X₀, X₁)_{θ, q; J}`. -/
instance instNormedSpace : NormedSpace 𝕜 (C.JMethodSpace θ q) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, map_smul, jMethodENorm_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Continuous linear embedding `(X₀, X₁)_{θ, q; J} →L[𝕜] (X₀, X₁)_{θ, q}`. -/
def toKMethod : C.JMethodSpace θ q →L[𝕜] C.KMethodSpace θ q :=
  LinearMap.mkContinuous
    { toFun u := KMethodSpace.mk (toSumₗ u) (jMethod_le_kMethod theta_mem_Ioo hq.out (toSumₗ_mem u))
      map_add' u v := by ext; simp
      map_smul' c u := by ext; simp }
    (2 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ| * jKernelSum θ) fun u ↦ by
      have hpos : 0 ≤ 2 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ| * jKernelSum θ :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
          (Real.rpow_nonneg (Real.log_pos one_lt_two).le _)) (by positivity))
          (jKernelSum_pos theta_mem_Ioo).le
      rw [LinearMap.coe_mk, AddHom.coe_mk, KMethodSpace.norm_mk, norm_def,
        ← ENNReal.toReal_ofReal hpos, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (toSumₗ_mem u).ne)
        (kMethodENorm_le_mul_jMethodENorm theta_mem_Ioo hq.out _)

@[simp, grind =] theorem toSumₗ_toKMethod (u : C.JMethodSpace θ q) :
    KMethodSpace.toSumₗ (toKMethod u) = toSumₗ u := by simp [toKMethod]

/-- Continuous linear inclusion of `(X₀, X₁)_{θ, q; J}` into `X₀ + X₁`. -/
def toSum : C.JMethodSpace θ q →L[𝕜] C.SumSpace := KMethodSpace.toSum.comp toKMethod

@[simp, grind =] theorem toSum_apply (u : C.JMethodSpace θ q) : toSum u = toSumₗ u := by
  simp [toSum]

private theorem norm_mk_fstToSum_interFst_le (x : C.inter) :
    ‖mk (θ := θ) (q := q) (C.fstToSum (C.interFst x))
      ((jMethodENorm_fstToSum_interFst_le q_ne_zero x).trans_lt eNorm_lt_top)‖ ≤ ‖x‖ :=
  toReal_eNorm x ▸ ENNReal.toReal_mono eNorm_ne_top (jMethodENorm_fstToSum_interFst_le q_ne_zero x)

variable (C θ q) in
/-- Continuous contractive linear inclusion `X₀ ∩ X₁ →L[𝕜] (X₀, X₁)_{θ, q; J}`. -/
def ofInter : C.inter →L[𝕜] C.JMethodSpace θ q :=
  LinearMap.mkContinuous
    { toFun x := mk (C.fstToSum (C.interFst x))
        ((jMethodENorm_fstToSum_interFst_le q_ne_zero x).trans_lt eNorm_lt_top)
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp }
    1 fun x ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_mk_fstToSum_interFst_le x

@[simp, grind =] theorem toSumₗ_ofInter (x : C.inter) :
    toSumₗ (ofInter C θ q x) = C.fstToSum (C.interFst x) := (rfl)

/-- `‖ofInter C θ q x‖ ≤ ‖x‖`. -/
theorem norm_ofInter_le (x : C.inter) : ‖ofInter C θ q x‖ ≤ ‖x‖ := norm_mk_fstToSum_interFst_le x

private def ofKMethod : C.KMethodSpace θ q →L[𝕜] C.JMethodSpace θ q :=
  LinearMap.mkContinuous
    { toFun u := mk (KMethodSpace.toSumₗ u)
        ((jMethod_eq_kMethod (C := C) (theta_mem_Ioo (θ := θ)) hq.out).symm ▸
          KMethodSpace.toSumₗ_mem u)
      map_add' u v := by ext; simp
      map_smul' c u := by ext; simp }
    (4 * (Real.log 2) ^ (-q.toReal⁻¹) * (2 : ℝ) ^ |θ|) fun u ↦ by
      have hpos : 0 ≤ 4 * (Real.log 2) ^ (-q.toReal⁻¹) * (2 : ℝ) ^ |θ| :=
        mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (Real.log_pos one_lt_two).le _)) (by positivity)
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_mk, KMethodSpace.norm_def,
        ← ENNReal.toReal_ofReal hpos, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u)).ne)
        (jMethodENorm_le_mul_kMethodENorm (theta_mem_Ioo (θ := θ)) (q_ne_zero (q := q)) _)

/-- **Peetre's equivalence theorem (topological linear isomorphism).** For `θ ∈ (0, 1)` and
`q ∈ [1, ∞]`, `(X₀, X₁)_{θ, q; J} ≃L[𝕜] (X₀, X₁)_{θ, q}` commuting with `toSum`. -/
def equivKMethodSpace : C.JMethodSpace θ q ≃L[𝕜] C.KMethodSpace θ q :=
  ContinuousLinearEquiv.ofContinuousLinearMap toKMethod ofKMethod
    (ContinuousLinearMap.ext fun _ ↦ by ext; simp [ofKMethod])
    (ContinuousLinearMap.ext fun _ ↦ by ext; simp [ofKMethod])

@[simp, grind =] theorem equivKMethodSpace_apply (u : C.JMethodSpace θ q) :
    equivKMethodSpace u = toKMethod u := (rfl)

/-- `equivKMethodSpace` commutes with `toSum`. -/
theorem toSum_equivKMethodSpace (u : C.JMethodSpace θ q) :
    KMethodSpace.toSum (equivKMethodSpace u) = toSum u := by simp [equivKMethodSpace]

@[simp, grind =] theorem toSumₗ_equivKMethodSpace_symm (u : C.KMethodSpace θ q) :
    toSumₗ (equivKMethodSpace.symm u) = KMethodSpace.toSumₗ u := by
  simp [equivKMethodSpace, ofKMethod]

/-- `equivKMethodSpace.symm` commutes with `toSum`. -/
theorem toSum_equivKMethodSpace_symm (u : C.KMethodSpace θ q) :
    toSum (equivKMethodSpace.symm u) = KMethodSpace.toSum u := by simp

/-- When `X₀` and `X₁` are Banach spaces, `(X₀, X₁)_{θ, q; J}` is a Banach space. -/
instance instCompleteSpace [CompleteSpace X₀] [CompleteSpace X₁] :
    CompleteSpace (C.JMethodSpace θ q) := by
  set e : C.JMethodSpace θ q ≃L[𝕜] C.KMethodSpace θ q := equivKMethodSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  exact ⟨e.symm y, ((e.symm.continuous.tendsto y).comp hy).congr fun n ↦ e.symm_apply_apply (u n)⟩
end Normed
end JMethodSpace
end Main

/-! ### 3. Boundary Degeneracy Outside `(0, 1)` and Nontrivial Witnesses -/

section BoundaryAndWitnesses
private theorem aestronglyMeasurable_rpow_neg_mul_min_exp (θ : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-θ) * min 1 t) (volume.map Real.exp) :=
  map_volume_exp ▸ ((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
    (continuous_const.min continuous_id).continuousOn).aestronglyMeasurable_multHaar

/-- Whenever `θ ∉ (0, 1)` and `0 < q < ∞`, `kMethodConst θ q = ∞`. -/
theorem kMethodConst_eq_top_of_notMem_Ioo {θ : ℝ} (hθ : θ ∉ Ioo 0 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq : q ≠ ∞) : kMethodConst θ q = ∞ := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hg := aestronglyMeasurable_rpow_neg_mul_min_exp θ
  rw [kMethodConst_def, ← map_volume_exp, eLpNorm_map_measure hg Real.measurable_exp.aemeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq
      (hg.comp_aemeasurable Real.measurable_exp.aemeasurable), ENNReal.rpow_eq_top_iff]
  have hex : ∃ S : Set ℝ, MeasurableSet S ∧ volume S = ∞ ∧
      ∀ s ∈ S, 1 ≤ Real.exp s ^ (-θ) * min 1 (Real.exp s) := by
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · exact ⟨Ioi 0, measurableSet_Ioi, Real.volume_Ioi, fun s hs ↦ by
        rw [min_eq_left (Real.one_le_exp (mem_Ioi.1 hs).le), mul_one]
        exact Real.one_le_rpow (Real.one_le_exp (mem_Ioi.1 hs).le) (neg_nonneg.2 hθ0)⟩
    · exact ⟨Iic 0, measurableSet_Iic, Real.volume_Iic, fun s hs ↦ by
        have hθ1 : 1 ≤ θ := not_lt.1 fun hlt ↦ hθ ⟨hθ0, hlt⟩
        rw [min_eq_right (Real.exp_le_one_iff.2 (mem_Iic.1 hs)),
          ← Real.rpow_add_one (Real.exp_pos s).ne']
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (Real.exp_pos s)
          (Real.exp_le_one_iff.2 (mem_Iic.1 hs)) (by linarith)⟩
  obtain ⟨S, hSm, hSvol, hS1⟩ := hex
  refine Or.inr ⟨eq_top_iff.2 ((by simp [hSvol] : ∞ = ∫⁻ _ in S, (1 : ℝ≥0∞)).le.trans
    ((setLIntegral_mono' hSm fun s hs ↦ ENNReal.one_le_rpow ?_ hr).trans
      (setLIntegral_le_lintegral _ _))), one_div_pos.2 hr⟩
  rw [Function.comp_apply, Real.eNorm_of_nonneg (zero_le_one.trans (hS1 s hs)),
    ENNReal.one_le_ofReal]; exact hS1 s hs

/-- Whenever `θ ∉ [0, 1]`, `kMethodConst θ ∞ = ∞`. -/
theorem kMethodConst_top_eq_top_of_notMem_Icc {θ : ℝ} (hθ : θ ∉ Icc 0 1) :
    kMethodConst θ ∞ = ∞ := by
  have hg := aestronglyMeasurable_rpow_neg_mul_min_exp θ
  have hcont : Continuous fun s : ℝ ↦ ‖Real.exp s ^ (-θ) * min 1 (Real.exp s)‖ₑ :=
    ((Real.continuous_exp.rpow_const fun s ↦ Or.inl (Real.exp_pos s).ne').mul
      (continuous_const.min Real.continuous_exp)).eNorm
  rw [kMethodConst_def, ← map_volume_exp, eLpNorm_map_measure hg Real.measurable_exp.aemeasurable,
    eLpNorm_exponent_top (hg.comp_aemeasurable Real.measurable_exp.aemeasurable), eLpNormEssSup,
    Function.comp_def, ← iSup_eq_essSup fun s _ hs ↦
      (isOpen_lt continuous_const hcont).measure_ne_zero volume ⟨s, hs⟩]
  refine ENNReal.eq_top_of_forall_nnreal_le fun b ↦ ?_
  have hb1 : 0 < (b : ℝ) + 1 := add_pos_of_nonneg_of_pos b.coe_nonneg one_pos
  have hex : ∃ s : ℝ, (b : ℝ) ≤ Real.exp s ^ (-θ) * min 1 (Real.exp s) := by
    rcases lt_or_ge θ 0 with hθ0 | hθ0
    · set s := max (0 : ℝ) (Real.log ((b : ℝ) + 1) / (-θ)) + 1; refine ⟨s, ?_⟩
      rw [min_eq_left (Real.one_le_exp (by positivity)), mul_one, ← Real.exp_mul]
      have h1 : Real.log ((b : ℝ) + 1) < s * -θ := (div_lt_iff₀ (neg_pos.2 hθ0)).1
        ((le_max_right (0 : ℝ) _).trans_lt (lt_add_one _))
      exact (le_add_of_nonneg_right zero_le_one).trans
        ((Real.exp_log hb1).symm.le.trans (Real.exp_le_exp.2 h1.le))
    · have hθ1 : 1 < θ := not_le.1 fun hle ↦ hθ ⟨hθ0, hle⟩
      set u := max (0 : ℝ) (Real.log ((b : ℝ) + 1) / (θ - 1)) + 1; refine ⟨-u, ?_⟩
      rw [min_eq_right (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))),
        ← Real.rpow_add_one (Real.exp_pos _).ne', ← Real.exp_mul]
      have h1 : Real.log ((b : ℝ) + 1) < u * (θ - 1) := (div_lt_iff₀ (sub_pos.2 hθ1)).1
        ((le_max_right (0 : ℝ) _).trans_lt (lt_add_one _))
      exact (le_add_of_nonneg_right zero_le_one).trans
        ((Real.exp_log hb1).symm.le.trans (Real.exp_le_exp.2 (by linarith)))
  obtain ⟨s, hs⟩ := hex; exact le_iSup_of_le s (by
    rw [Real.eNorm_of_nonneg (b.coe_nonneg.trans hs), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hs)

private theorem kMethod_refl_eq_bot_of_const_eq_top {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {θ : ℝ} {q : ℝ≥0∞} (hc : kMethodConst θ q = ∞) :
    (refl 𝕜 X).kMethod θ q = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  rw [mem_kMethod_iff, kMethodENorm_refl, hc] at hu; by_contra hu0
  have hne : ‖u‖ₑ ≠ 0 := fun h0 ↦
    hu0 (norm_eq_zero.1 (by rw [← toReal_eNorm, h0, ENNReal.toReal_zero]))
  rw [ENNReal.top_mul hne] at hu; exact lt_irrefl _ hu

/-- For `0 < q < ∞` and `θ ∉ (0, 1)`, `(X, X)_{θ, q} = ⊥`. -/
theorem kMethod_refl_eq_bot_of_notMem_Ioo {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {θ : ℝ} (hθ : θ ∉ Ioo 0 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    (refl 𝕜 X).kMethod θ q = ⊥ :=
  kMethod_refl_eq_bot_of_const_eq_top (kMethodConst_eq_top_of_notMem_Ioo hθ hq0 hq)

/-- For `θ ∉ [0, 1]`, `(X, X)_{θ, ∞} = ⊥`. -/
theorem kMethod_refl_top_eq_bot_of_notMem_Icc {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {θ : ℝ} (hθ : θ ∉ Icc 0 1) :
    (refl 𝕜 X).kMethod θ ∞ = ⊥ :=
  kMethod_refl_eq_bot_of_const_eq_top (kMethodConst_top_eq_top_of_notMem_Icc hθ)

/-- On a nontrivial normed space `X` with `0 < q < ∞`, `(X, X)_{θ, q} = ⊥ ↔ θ ∉ (0, 1)`. -/
theorem kMethod_refl_eq_bot_iff {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] {θ : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    (refl 𝕜 X).kMethod θ q = ⊥ ↔ θ ∉ Ioo 0 1 := by
  refine ⟨fun hbot hθ ↦ ?_, fun hθ ↦ kMethod_refl_eq_bot_of_notMem_Ioo hθ hq0 hq⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hmem : (refl 𝕜 X).fstToSum x ∈ (refl 𝕜 X).kMethod θ q := by
    rw [kMethod_refl_eq_top hθ]; exact Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at hmem
  exact hx ((refl 𝕜 X).fstToSum_injective (hmem.trans (map_zero _).symm))

/-- On a nontrivial normed space `X` with `0 < q < ∞`, `(X, X)_{θ, q} = ⊤ ↔ θ ∈ (0, 1)`. -/
theorem kMethod_refl_eq_top_iff {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] {θ : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    (refl 𝕜 X).kMethod θ q = ⊤ ↔ θ ∈ Ioo 0 1 := by
  refine ⟨fun htop ↦ by_contra fun hθ ↦ ?_, fun hθ ↦ kMethod_refl_eq_top hθ⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hbot : (refl 𝕜 X).fstToSum x ∈ (⊥ : Submodule 𝕜 (refl 𝕜 X).SumSpace) := by
    rw [← kMethod_refl_eq_bot_of_notMem_Ioo hθ hq0 hq, htop]; exact Submodule.mem_top
  exact hx ((refl 𝕜 X).fstToSum_injective ((Submodule.mem_bot _).1 hbot |>.trans (map_zero _).symm))

/-- For `θ ∈ (0, 1)` and `1 ≤ q`, `(X, X)_{θ, q; J} = ⊤`. -/
theorem jMethod_refl_eq_top {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞} (hq : 1 ≤ q) : (refl 𝕜 X).jMethod θ q = ⊤ := by
  rw [jMethod_eq_kMethod hθ hq, kMethod_refl_eq_top hθ]

/-- Nontriviality of `(X, X)_{θ, q; J}` for `[Nontrivial X]`, `θ ∈ (0, 1)`, and `1 ≤ q`. -/
instance instNontrivialReflJMethodSpace {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] {θ : ℝ} {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] [hθ0 : Fact (0 < θ)]
    [hθ1 : Fact (θ < 1)] : Nontrivial ((refl 𝕜 X).JMethodSpace θ q) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hmem : (refl 𝕜 X).fstToSum x ∈ (refl 𝕜 X).jMethod θ q := by
    rw [jMethod_refl_eq_top ⟨hθ0.out, hθ1.out⟩ hq.out]; exact Submodule.mem_top
  exact ⟨⟨JMethodSpace.mk _ hmem, 0, fun h ↦
    hx ((refl 𝕜 X).fstToSum_injective ((congr_arg JMethodSpace.toSumₗ h).trans (map_zero _).symm))⟩⟩

/-- Non-vacuity witness on `(ℝ, ℝ)`: exhibits `u ≠ 0` with both `IsJRep` and `¬ IsJRep` sequences,
lying in `jMethod (1 / 2) 1` while `u ∉ kMethod 0 1`. -/
theorem exists_nontrivial_jMethod_witness :
    ∃ (u : (refl ℝ ℝ).SumSpace) (v_pos v_neg : ℤ → (refl ℝ ℝ).inter),
      u ≠ 0 ∧ (refl ℝ ℝ).IsJRep u v_pos ∧ ¬ (refl ℝ ℝ).IsJRep u v_neg ∧
        u ∈ (refl ℝ ℝ).jMethod (1 / 2) 1 ∧ u ∉ (refl ℝ ℝ).kMethod 0 1 := by
  set x : (refl ℝ ℝ).inter := ⟨(1, 1), by simp⟩
  set u : (refl ℝ ℝ).SumSpace := (refl ℝ ℝ).fstToSum ((refl ℝ ℝ).interFst x)
  have hu0 : u ≠ 0 := fun h ↦ one_ne_zero <| (refl ℝ ℝ).fstToSum_injective <|
    (by simp [u, x] : (refl ℝ ℝ).fstToSum 1 = u).trans (h.trans (map_zero _).symm)
  refine ⟨u, fun m ↦ if m = 0 then x else 0, 0, hu0, IsJRep.single 0 x, fun h ↦ ?_,
    (jMethodENorm_fstToSum_interFst_le one_ne_zero x).trans_lt eNorm_lt_top, ?_⟩
  · have h0 : (refl ℝ ℝ).IsJRep 0 0 := IsJRep.zero
    rw [isJRep_iff] at h h0; exact hu0 (h.unique h0)
  · rw [kMethod_refl_eq_bot_of_notMem_Ioo (by simp) one_ne_zero ENNReal.one_ne_top,
      Submodule.mem_bot]; exact hu0
end BoundaryAndWitnesses
end TauCeti.CompatibleCouple
