module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildSemiflow
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterGrid
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall

/-!
# $L^2$ Uniform Continuity and Elementary Helpers for Whole-Line Mild SHE

This module establishes elementary weighted Cauchy–Schwarz and Riemann-sum estimates together with
compact-box $L^2(\mu)$ uniform continuity of random-initial mild SHE solutions on
$[\varepsilon, T] \times [-K, K]$.

## Main declarations

* `integrable_exp_neg_abs`, `sq_integral_mul_le_of_weighted`, `integral_Ioc_inv_sqrt_sub_le`,
  `sum_trotter_inv_sqrt_filter_le`: elementary integral and discrete Volterra sum helpers.
* `randomInitMildShe_L2_unifCont`: uniform $L^2(\mu)$ continuity of any
  `IsRandomInitMildSheSolution` on $[\varepsilon, T] \times [-K, K]$.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section ElementaryComparisonHelpers

/-- The exponential weight $y \mapsto e^{-|y|}$ is integrable on $\mathbb{R}$. -/
public lemma integrable_exp_neg_abs : Integrable (fun y : ℝ ↦ Real.exp (-|y|)) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-|y|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic zero_lt_one 0).congr_fun (fun y hy ↦ by
      dsimp only; rw [one_mul, abs_of_nonpos hy, neg_neg]) measurableSet_Iic
  have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-|y|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) 0).congr_fun (fun y hy ↦ by
      dsimp only; rw [abs_of_pos hy, neg_one_mul]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

/-- Exponentially weighted Cauchy–Schwarz inequality on $\mathbb{R}$. -/
public lemma sq_integral_mul_le_of_weighted {w : ℝ} {f g : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun z ↦ f z ^ 2 * Real.exp (w * |z|)))
    (hg : Integrable (fun z ↦ g z ^ 2 * Real.exp (-(w * |z|)))) :
    Integrable (fun z ↦ f z * g z) ∧
    (∫ z, f z * g z) ^ 2 ≤
      (∫ z, f z ^ 2 * Real.exp (w * |z|)) * ∫ z, g z ^ 2 * Real.exp (-(w * |z|)) := by
  let a : ℝ → ℝ := fun z ↦ f z * Real.exp ((w / 2) * |z|)
  let b : ℝ → ℝ := fun z ↦ g z * Real.exp (-((w / 2) * |z|))
  have hab : ∀ z, a z * b z = f z * g z := fun z ↦ by
    dsimp only [a, b]
    calc f z * Real.exp ((w / 2) * |z|) * (g z * Real.exp (-((w / 2) * |z|)))
        = f z * g z * (Real.exp ((w / 2) * |z|) * Real.exp (-((w / 2) * |z|))) := by ring
      _ = f z * g z := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have ha2 : (fun z ↦ a z ^ 2) = fun z ↦ f z ^ 2 * Real.exp (w * |z|) := by
    ext z; dsimp only [a]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  have hb2 : (fun z ↦ b z ^ 2) = fun z ↦ g z ^ 2 * Real.exp (-(w * |z|)) := by
    ext z; dsimp only [b]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  have ha_int : Integrable (fun z ↦ a z ^ 2) := ha2.symm ▸ hf
  have hb_int : Integrable (fun z ↦ b z ^ 2) := hb2.symm ▸ hg
  have hfg_int : Integrable (fun z ↦ f z * g z) := by
    refine (ha_int.add hb_int).mono' (hfm.mul hgm) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, ← hab z, abs_mul]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|a z| - |b z|), sq_abs (a z), sq_abs (b z)]
  refine ⟨hfg_int, ?_⟩
  rw [← ha2, ← hb2]
  set A : ℝ := ∫ z, a z ^ 2
  set B : ℝ := ∫ z, b z ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have ha0 : (fun z ↦ a z ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) ha_int).mp hA0.symm
    have hfg0 : (fun z ↦ f z * g z) =ᵐ[volume] 0 := by
      filter_upwards [ha0] with z hz
      have h0 : a z = 0 := sq_eq_zero_iff.mp hz
      rw [← hab z, h0, zero_mul]; rfl
    rw [integral_congr_ae hfg0]
    simp only [Pi.zero_apply, integral_zero, zero_pow two_ne_zero]
    exact mul_nonneg hA_nn (integral_nonneg fun _ ↦ sq_nonneg _)
  · let r : ℝ := (∫ z, f z * g z) / A
    have hexp : (fun z ↦ (r * a z - b z) ^ 2) =
        fun z ↦ r ^ 2 * a z ^ 2 - 2 * r * (f z * g z) + b z ^ 2 := by
      ext z; rw [sub_sq, mul_pow, show 2 * (r * a z) * b z = 2 * r * (a z * b z) by ring, hab z]
    have hnn : 0 ≤ ∫ z, (r * a z - b z) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have h12 : Integrable (fun z ↦ r ^ 2 * a z ^ 2 - 2 * r * (f z * g z)) :=
      (ha_int.const_mul (r ^ 2)).sub (hfg_int.const_mul (2 * r))
    rw [hexp, integral_add h12 hb_int,
      integral_sub (ha_int.const_mul (r ^ 2)) (hfg_int.const_mul (2 * r)),
      integral_const_mul, integral_const_mul] at hnn
    have hrA : r * A = ∫ z, f z * g z := div_mul_cancel₀ _ hApos.ne'
    have hquad : 0 ≤ A * B - (∫ z, f z * g z) ^ 2 := by
      have hmul := mul_nonneg hApos.le hnn
      have hid : A * (r ^ 2 * A - 2 * r * (∫ z, f z * g z) + B) =
          A * B - (∫ z, f z * g z) ^ 2 := by
        calc A * (r ^ 2 * A - 2 * r * (∫ z, f z * g z) + B)
            = (r * A) ^ 2 - 2 * (r * A) * (∫ z, f z * g z) + A * B := by ring
          _ = (∫ z, f z * g z) ^ 2 - 2 * (∫ z, f z * g z) * (∫ z, f z * g z) + A * B := by
              rw [hrA]
          _ = A * B - (∫ z, f z * g z) ^ 2 := by ring
      linarith
    linarith

/-- Upper bound $\int_a^b (t - s)^{-1/2}\,ds \le 2\sqrt{b - a}$ for $a \le b \le t$. -/
public lemma integral_Ioc_inv_sqrt_sub_le {t a b : ℝ} (hab : a ≤ b) (hbt : b ≤ t) :
    ∫ s in Ioc a b, (√(t - s))⁻¹ ≤ 2 * √(b - a) := by
  have hshift : ∫ s in Ioc a b, (√(t - s))⁻¹ = ∫ u in Ioc 0 (b - a), (√((t - a) - u))⁻¹ := by
    have h1 := integral_add_right_eq_self (μ := volume) (fun u : ℝ ↦ (Ioc 0 (b - a)).indicator
      (fun u ↦ (√((t - a) - u))⁻¹) u) (-a)
    have h2 : (fun s : ℝ ↦ (Ioc 0 (b - a)).indicator (fun u ↦ (√((t - a) - u))⁻¹) (s + -a)) =
        (Ioc a b).indicator (fun s ↦ (√(t - s))⁻¹) := by
      ext s
      by_cases hs : s ∈ Ioc a b
      · have hs' : s + -a ∈ Ioc 0 (b - a) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [indicator_of_mem hs', indicator_of_mem hs, show (t - a) - (s + -a) = t - s by ring]
      · have hs' : s + -a ∉ Ioc 0 (b - a) := fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hs', indicator_of_notMem hs]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc, ← h2]
    exact h1
  rw [hshift, integral_Ioc_eq_integral_Ioo, ← integral_Ioo_inv_sqrt_sub (sub_nonneg.mpr hab)]
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ (√((b - a) - u))⁻¹) (Ioo 0 (b - a)) :=
    integrableOn_inv_sqrt_sub (sub_nonneg.mpr hab)
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ (√((t - a) - u))⁻¹) (Ioo 0 (b - a)) := by
    refine hint_rhs.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hu.2]))
      (Real.sqrt_le_sqrt (by linarith [hbt]))
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun u hu ↦ ?_
  exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hu.2]))
    (Real.sqrt_le_sqrt (by linarith [hbt]))

/-- Rearrangement bound for any subset $S \subseteq \{0, \dots, m - 1\}$:
$\sum_{k \in S} \Delta t / \sqrt{(m - k)\Delta t} \le 2\sqrt{|S|\,\Delta t}$. -/
public lemma sum_trotter_inv_sqrt_filter_le {Δt : ℝ} (hΔ : 0 < Δt) {m : ℕ}
    (S : Finset ℕ) (hS : S ⊆ Finset.range m) :
    ∑ k ∈ S, Δt / √(((m - k : ℕ) : ℝ) * Δt) ≤ 2 * √((S.card : ℝ) * Δt) := by
  let f : ℕ → ℝ := fun r ↦ Δt / √((r : ℝ) * Δt)
  have hf_anti : ∀ r₁ r₂ : ℕ, 1 ≤ r₁ → r₁ ≤ r₂ → f r₂ ≤ f r₁ := fun r₁ r₂ h1 h12 ↦ by
    dsimp only [f]
    exact div_le_div_of_nonneg_left hΔ.le (Real.sqrt_pos.mpr (mul_pos (by positivity) hΔ))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h12) hΔ.le))
  let A : Finset ℕ := S.image (fun k ↦ m - k)
  have hsum_A : ∑ k ∈ S, f (m - k) = ∑ r ∈ A, f r := by
    symm
    refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
    have h1 := Finset.mem_range.mp (hS hk₁)
    have h2 := Finset.mem_range.mp (hS hk₂)
    omega
  have hA_card : A.card = S.card := Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 := Finset.mem_range.mp (hS hk₁)
    have h2 := Finset.mem_range.mp (hS hk₂)
    omega
  have hA_pos : ∀ r ∈ A, 1 ≤ r := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    have := Finset.mem_range.mp (hS hk); omega
  let p : ℕ := S.card
  rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hp0
    simp [hSe]
  · let I : Finset ℕ := Finset.Icc 1 p
    have hI_card : I.card = p := by simp [I]
    let A₁ : Finset ℕ := A ∩ I
    let A₂ : Finset ℕ := A \ I
    let B₂ : Finset ℕ := I \ A
    have hcard_eq : A₂.card = B₂.card := by
      have h1 : A₁.card + A₂.card = p := by rw [Finset.card_inter_add_card_sdiff, hA_card]
      have h2 : A₁.card + B₂.card = p := by
        rw [show A₁ = I ∩ A from Finset.inter_comm _ _, Finset.card_inter_add_card_sdiff, hI_card]
      omega
    have hA₂_le : ∑ r ∈ A₂, f r ≤ (B₂.card : ℝ) * f p := by
      rw [← hcard_eq]
      calc ∑ r ∈ A₂, f r ≤ ∑ _r ∈ A₂, f p := Finset.sum_le_sum fun r hr ↦ by
            have hrA : r ∈ A := (Finset.mem_sdiff.mp hr).1
            have hrnI : r ∉ I := (Finset.mem_sdiff.mp hr).2
            have h1 := hA_pos r hrA
            have hgt : p < r := by
              by_contra hle; exact hrnI (Finset.mem_Icc.mpr ⟨h1, Nat.le_of_not_lt hle⟩)
            exact hf_anti p r hp_pos hgt.le
        _ = (A₂.card : ℝ) * f p := by simp
    have hB₂_ge : (B₂.card : ℝ) * f p ≤ ∑ r ∈ B₂, f r := by
      calc (B₂.card : ℝ) * f p = ∑ _r ∈ B₂, f p := by simp
        _ ≤ ∑ r ∈ B₂, f r := Finset.sum_le_sum fun r hr ↦ by
            have hrI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr).1
            exact hf_anti r p hrI.1 hrI.2
    have hsplitA : ∑ r ∈ A, f r = ∑ r ∈ A₁, f r + ∑ r ∈ A₂, f r := by
      have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun r hr1 hr2 ↦
        (Finset.mem_sdiff.mp hr2).2 (Finset.mem_inter.mp hr1).2
      rw [← Finset.sum_union hdisj]
      congr 1; ext r
      simp only [A₁, A₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hsplitI : ∑ r ∈ I, f r = ∑ r ∈ A₁, f r + ∑ r ∈ B₂, f r := by
      have hdisj : Disjoint (I ∩ A) B₂ := Finset.disjoint_left.mpr fun r hr1 hr2 ↦
        (Finset.mem_sdiff.mp hr2).2 (Finset.mem_inter.mp hr1).2
      rw [show A₁ = I ∩ A from Finset.inter_comm _ _, ← Finset.sum_union hdisj]
      congr 1; ext r; simp only [B₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hle_I : ∑ r ∈ A, f r ≤ ∑ r ∈ I, f r := by
      rw [hsplitA, hsplitI]; linarith
    change ∑ k ∈ S, f (m - k) ≤ 2 * √((p : ℝ) * Δt)
    rw [hsum_A]
    exact hle_I.trans (trotter_riemann_sum_inv_sqrt_le hΔ p)

end ElementaryComparisonHelpers

section L2UniformContinuity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma caloric_L2_unifCont {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α T C c : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hc : 0 ≤ c)
    {Z₀ : Ω × ℝ → ℝ} (hZ₀_m : Measurable Z₀)
    (hZ₀_bd : ∀ y : ℝ, MemLp (fun om ↦ Z₀ (om, y)) 2 μ ∧
      ∫ om, Z₀ (om, y) ^ 2 ∂μ ≤ C * Real.exp (c * |y|))
    {ε K δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ t₁ ∈ Icc ε T, ∀ t₂ ∈ Icc ε T,
      ∀ x₁ ∈ Icc (-K) K, ∀ x₂ ∈ Icc (-K) K,
        |t₁ - t₂| ≤ ρ → |x₁ - x₂| ≤ ρ →
          ∫ om, (lineHeatPropagator α t₁ (fun z ↦ Z₀ (om, z)) x₁ -
            lineHeatPropagator α t₂ (fun z ↦ Z₀ (om, z)) x₂) ^ 2 ∂μ ≤ δ := by
  let Iexp : ℝ := ∫ z : ℝ, Real.exp (-|z|)
  have hIexp_nn : 0 ≤ Iexp := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hZ₀_w_lint : ∫⁻ om, (∫⁻ z : ℝ, ENNReal.ofReal
      (Z₀ (om, z) ^ 2 * Real.exp (-((c + 1) * |z|)))) ∂μ ≤ ENNReal.ofReal (C * Iexp) := by
    have hFm : Measurable (fun p : Ω × ℝ ↦ Z₀ p ^ 2 * Real.exp (-((c + 1) * |p.2|))) :=
      (hZ₀_m.pow_const 2).mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (continuous_abs.measurable.comp measurable_snd)).neg))
    rw [lintegral_lintegral_swap hFm.ennreal_ofReal.aemeasurable]
    have hinner : ∀ z : ℝ, ∫⁻ om, ENNReal.ofReal
        (Z₀ (om, z) ^ 2 * Real.exp (-((c + 1) * |z|))) ∂μ ≤
        ENNReal.ofReal (C * Real.exp (-|z|)) := fun z ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hZ₀_bd z).1.integrable_sq.mul_const _)
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), integral_mul_const]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (∫ om, Z₀ (om, z) ^ 2 ∂μ) * Real.exp (-((c + 1) * |z|))
          ≤ (C * Real.exp (c * |z|)) * Real.exp (-((c + 1) * |z|)) :=
            mul_le_mul_of_nonneg_right (hZ₀_bd z).2 (Real.exp_pos _).le
        _ = C * (Real.exp (c * |z|) * Real.exp (-((c + 1) * |z|))) := by ring
        _ = C * Real.exp (-|z|) := by rw [← Real.exp_add]; congr 2; ring
    calc ∫⁻ z : ℝ, ∫⁻ om, ENNReal.ofReal (Z₀ (om, z) ^ 2 * Real.exp (-((c + 1) * |z|))) ∂μ
        ≤ ∫⁻ z : ℝ, ENNReal.ofReal (C * Real.exp (-|z|)) := lintegral_mono hinner
      _ = ENNReal.ofReal (C * Iexp) := by
          rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
            (integrable_exp_neg_abs.const_mul C)
            (.of_forall fun _ ↦ mul_nonneg hC (Real.exp_pos _).le)]
  have hae_Z₀_int : ∀ᵐ om ∂μ,
      Integrable (fun z : ℝ ↦ Z₀ (om, z) ^ 2 * Real.exp (-((c + 1) * |z|))) := by
    have hFm : Measurable (fun p : Ω × ℝ ↦ Z₀ p ^ 2 * Real.exp (-((c + 1) * |p.2|))) :=
      (hZ₀_m.pow_const 2).mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (continuous_abs.measurable.comp measurable_snd)).neg))
    have hfin := ae_lt_top (Measurable.lintegral_prod_right' hFm.ennreal_ofReal)
      (hZ₀_w_lint.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hfin] with om hom
    refine ⟨(hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact hom
  let Ctot : ℝ := C * Iexp + 1
  have hCtot_pos : 0 < Ctot := by positivity
  let Ctail : ℝ := 4 * (Real.exp ((c + 2) ^ 2 * α * T / 4) / √(Real.pi * α * ε)) *
    Real.exp ((c + 2) * K)
  have hCtail_pos : 0 < Ctail := by positivity
  let M : ℝ := max 1 (Real.log (2 * Ctot * Ctail / δ) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_le : Ctot * (Ctail * Real.exp (-M)) ≤ δ / 2 := by
    have hlog : Real.log (2 * Ctot * Ctail / δ) < M := by
      have := le_max_right (1 : ℝ) (Real.log (2 * Ctot * Ctail / δ) + 1); linarith
    have hexp : 2 * Ctot * Ctail / δ < Real.exp M := by
      rw [← Real.exp_log (by positivity : 0 < 2 * Ctot * Ctail / δ)]
      exact Real.exp_lt_exp.mpr hlog
    rw [Real.exp_neg]
    have hmul : 2 * Ctot * Ctail * (Real.exp M)⁻¹ ≤ δ :=
      (mul_inv_le_iff₀ (Real.exp_pos M)).mpr (by linarith [(div_lt_iff₀ hδ).mp hexp])
    linarith
  obtain ⟨L, hL_nn, hLip⟩ := abs_lineHeatKernel_sub_le_of_ge hα hε
  let Cbox : ℝ := Ctot * ((2 * M) * Real.exp ((c + 1) * M) * (2 * (L + 1)) ^ 2)
  have hCbox_pos : 0 < Cbox := by positivity
  let ρ : ℝ := √(δ / (2 * Cbox))
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨ρ, hρ_pos, fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ hdt hdx ↦ ?_⟩
  have ht₁_pos : 0 < t₁ := hε.trans_le ht₁.1
  have ht₂_pos : 0 < t₂ := hε.trans_le ht₂.1
  let f : ℝ → ℝ := fun z ↦ lineHeatKernel α t₁ (x₁ - z) - lineHeatKernel α t₂ (x₂ - z)
  have hfm : Measurable f :=
    ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
      ((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id)))
  have hf_int : Integrable (fun z ↦ f z ^ 2 * Real.exp ((c + 1) * |z|)) := by
    have hdom := ((integrable_lineHeatKernel_sq_mul_exp_abs hα ht₁_pos (c + 1) x₁).const_mul 2).add
      ((integrable_lineHeatKernel_sq_mul_exp_abs hα ht₂_pos (c + 1) x₂).const_mul 2)
    refine hdom.mono' ((hfm.pow_const 2).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul continuous_abs.measurable))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    dsimp only [Pi.add_apply]
    have hsq : f z ^ 2 ≤ 2 * lineHeatKernel α t₁ (x₁ - z) ^ 2 +
        2 * lineHeatKernel α t₂ (x₂ - z) ^ 2 := by
      dsimp only [f]
      nlinarith [sq_nonneg (lineHeatKernel α t₁ (x₁ - z) + lineHeatKernel α t₂ (x₂ - z))]
    have := mul_le_mul_of_nonneg_right hsq (Real.exp_pos ((c + 1) * |z|)).le
    linarith
  have hdet_le : ∫ z, f z ^ 2 * Real.exp ((c + 1) * |z|) ≤
      Ctail * Real.exp (-M) + (2 * M) * Real.exp ((c + 1) * M) * (2 * (L + 1)) ^ 2 * ρ ^ 2 := by
    let g_box : ℝ → ℝ := (Icc (-M) M).indicator fun z ↦ f z ^ 2 * Real.exp ((c + 1) * |z|)
    let g_tail : ℝ → ℝ := (Icc (-M) M)ᶜ.indicator fun z ↦ f z ^ 2 * Real.exp ((c + 1) * |z|)
    have hsplit : (fun z ↦ f z ^ 2 * Real.exp ((c + 1) * |z|)) = fun z ↦ g_box z + g_tail z := by
      ext z; by_cases hz : z ∈ Icc (-M) M <;> simp [g_box, g_tail, hz]
    have hg_box_int : Integrable g_box := hf_int.indicator measurableSet_Icc
    have hg_tail_int : Integrable g_tail := hf_int.indicator measurableSet_Icc.compl
    have hbox_le : ∫ z, g_box z ≤ (2 * M) * Real.exp ((c + 1) * M) * (2 * (L + 1)) ^ 2 * ρ ^ 2 := by
      rw [integral_indicator measurableSet_Icc]
      let Bconst : ℝ := Real.exp ((c + 1) * M) * (2 * (L + 1)) ^ 2 * ρ ^ 2
      have hpt : ∀ z ∈ Icc (-M) M, f z ^ 2 * Real.exp ((c + 1) * |z|) ≤ Bconst := fun z hz ↦ by
        have hz_abs : |z| ≤ M := abs_le.mpr hz
        have hfl : |f z| ≤ 2 * (L + 1) * ρ := by
          calc |f z| ≤ L * (|t₁ - t₂| + |(x₁ - z) - (x₂ - z)|) := hLip t₁ t₂ _ _ ht₁.1 ht₂.1
            _ = L * (|t₁ - t₂| + |x₁ - x₂|) := by rw [show (x₁ - z) - (x₂ - z) = x₁ - x₂ by ring]
            _ ≤ (L + 1) * (ρ + ρ) := mul_le_mul (by linarith) (add_le_add hdt hdx) (by positivity)
                (by positivity)
            _ = 2 * (L + 1) * ρ := by ring
        have hfsq : f z ^ 2 ≤ (2 * (L + 1)) ^ 2 * ρ ^ 2 := by
          rw [← sq_abs (f z)]
          calc |f z| ^ 2 ≤ (2 * (L + 1) * ρ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfl 2
            _ = (2 * (L + 1)) ^ 2 * ρ ^ 2 := by ring
        calc f z ^ 2 * Real.exp ((c + 1) * |z|)
            ≤ ((2 * (L + 1)) ^ 2 * ρ ^ 2) * Real.exp ((c + 1) * M) :=
              mul_le_mul hfsq
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_abs (by positivity)))
                (Real.exp_pos _).le (by positivity)
          _ = Bconst := by dsimp only [Bconst]; ring
      calc ∫ z in Icc (-M) M, f z ^ 2 * Real.exp ((c + 1) * |z|)
          ≤ ∫ _z in Icc (-M) M, Bconst :=
            setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp))
              measurableSet_Icc hpt
        _ = (2 * M) * Bconst := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]; ring
        _ = _ := by dsimp only [Bconst]; ring
    have htail_int_le : ∫ z, g_tail z ≤ Ctail * Real.exp (-M) := by
      let dom : ℝ → ℝ := fun z ↦ Real.exp (-M) *
        (2 * (lineHeatKernel α t₁ (x₁ - z) ^ 2 * Real.exp ((c + 2) * |z|)) +
          2 * (lineHeatKernel α t₂ (x₂ - z) ^ 2 * Real.exp ((c + 2) * |z|)))
      have hdom_int : Integrable dom :=
        (((integrable_lineHeatKernel_sq_mul_exp_abs hα ht₁_pos (c + 2) x₁).const_mul 2).add
          ((integrable_lineHeatKernel_sq_mul_exp_abs hα ht₂_pos (c + 2) x₂).const_mul 2)).const_mul
            _
      have hpt : ∀ z, g_tail z ≤ dom z := fun z ↦ by
        dsimp only [g_tail, dom]
        by_cases hz : z ∈ (Icc (-M) M)ᶜ
        · rw [indicator_of_mem hz]
          have hMle : M ≤ |z| := by
            by_contra hlt; exact hz (abs_le.mp (lt_of_not_ge hlt).le)
          have hexp_le : Real.exp ((c + 1) * |z|) ≤ Real.exp (-M) * Real.exp ((c + 2) * |z|) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          have hsq : f z ^ 2 ≤ 2 * lineHeatKernel α t₁ (x₁ - z) ^ 2 +
              2 * lineHeatKernel α t₂ (x₂ - z) ^ 2 := by
            dsimp only [f]
            nlinarith [sq_nonneg (lineHeatKernel α t₁ (x₁ - z) + lineHeatKernel α t₂ (x₂ - z))]
          calc f z ^ 2 * Real.exp ((c + 1) * |z|)
              ≤ (2 * lineHeatKernel α t₁ (x₁ - z) ^ 2 + 2 * lineHeatKernel α t₂ (x₂ - z) ^ 2) *
                  (Real.exp (-M) * Real.exp ((c + 2) * |z|)) :=
                mul_le_mul hsq hexp_le (Real.exp_pos _).le (by positivity)
            _ = _ := by ring
        · rw [indicator_of_notMem hz]; positivity
      have hker_bd : ∀ t ∈ Icc ε T, ∀ x ∈ Icc (-K) K,
          ∫ z, lineHeatKernel α t (x - z) ^ 2 * Real.exp ((c + 2) * |z|) ≤
            (Real.exp ((c + 2) ^ 2 * α * T / 4) / √(Real.pi * α * ε)) *
              Real.exp ((c + 2) * K) := fun t ht x hx ↦ by
        have hk := integral_lineHeatKernel_sq_mul_exp_abs_le hα (hε.trans_le ht.1)
          (by positivity : 0 ≤ c + 2) x
        refine hk.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (abs_le.mpr hx) (by positivity))) (Real.exp_pos _).le (by positivity))
        exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht.2 (by positivity)) (by norm_num)))
          (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.1 (by positivity)))
      calc ∫ z, g_tail z ≤ ∫ z, dom z := integral_mono hg_tail_int hdom_int hpt
        _ = Real.exp (-M) *
              (2 * (∫ z, lineHeatKernel α t₁ (x₁ - z) ^ 2 * Real.exp ((c + 2) * |z|)) +
              2 * ∫ z, lineHeatKernel α t₂ (x₂ - z) ^ 2 * Real.exp ((c + 2) * |z|)) := by
            dsimp only [dom]
            rw [integral_const_mul, integral_add
              ((integrable_lineHeatKernel_sq_mul_exp_abs hα ht₁_pos (c + 2) x₁).const_mul 2)
              ((integrable_lineHeatKernel_sq_mul_exp_abs hα ht₂_pos (c + 2) x₂).const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ Real.exp (-M) * (2 * ((Real.exp ((c + 2) ^ 2 * α * T / 4) / √(Real.pi * α * ε)) *
              Real.exp ((c + 2) * K)) +
              2 * ((Real.exp ((c + 2) ^ 2 * α * T / 4) / √(Real.pi * α * ε)) *
                Real.exp ((c + 2) * K))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (hker_bd t₁ ht₁ x₁ hx₁) zero_le_two)
              (mul_le_mul_of_nonneg_left (hker_bd t₂ ht₂ x₂ hx₂) zero_le_two)) (Real.exp_pos _).le
        _ = Ctail * Real.exp (-M) := by dsimp only [Ctail]; ring
    rw [hsplit, integral_add hg_box_int hg_tail_int]; linarith
  let D : ℝ := ∫ z, f z ^ 2 * Real.exp ((c + 1) * |z|)
  have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hdiff_m : Measurable (fun om ↦ lineHeatPropagator α t₁ (fun z ↦ Z₀ (om, z)) x₁ -
      lineHeatPropagator α t₂ (fun z ↦ Z₀ (om, z)) x₂) := by
    simp_rw [lineHeatPropagator_def]
    exact (measurable_integral_right (((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_snd))).mul hZ₀_m)).sub
      (measurable_integral_right (((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_snd))).mul hZ₀_m))
  have hlint_diff : ∫⁻ om, ENNReal.ofReal
      ((lineHeatPropagator α t₁ (fun z ↦ Z₀ (om, z)) x₁ -
        lineHeatPropagator α t₂ (fun z ↦ Z₀ (om, z)) x₂) ^ 2) ∂μ ≤
      ENNReal.ofReal (D * (C * Iexp)) := by
    have hpt : ∀ᵐ om ∂μ, ENNReal.ofReal
        ((lineHeatPropagator α t₁ (fun z ↦ Z₀ (om, z)) x₁ -
          lineHeatPropagator α t₂ (fun z ↦ Z₀ (om, z)) x₂) ^ 2) ≤
        ENNReal.ofReal D * ∫⁻ z : ℝ, ENNReal.ofReal
          (Z₀ (om, z) ^ 2 * Real.exp (-((c + 1) * |z|))) := by
      filter_upwards [hae_Z₀_int] with om hint_om
      have hgm : AEStronglyMeasurable (fun z ↦ Z₀ (om, z)) volume :=
        (hZ₀_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hK1m : AEStronglyMeasurable (fun z ↦ lineHeatKernel α t₁ (x₁ - z)) volume :=
        ((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
      have hK2m : AEStronglyMeasurable (fun z ↦ lineHeatKernel α t₂ (x₂ - z)) volume :=
        ((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
      have hi1 := (sq_integral_mul_le_of_weighted hK1m hgm
        (integrable_lineHeatKernel_sq_mul_exp_abs hα ht₁_pos (c + 1) x₁) hint_om).1
      have hi2 := (sq_integral_mul_le_of_weighted hK2m hgm
        (integrable_lineHeatKernel_sq_mul_exp_abs hα ht₂_pos (c + 1) x₂) hint_om).1
      have hsub_eq : lineHeatPropagator α t₁ (fun z ↦ Z₀ (om, z)) x₁ -
          lineHeatPropagator α t₂ (fun z ↦ Z₀ (om, z)) x₂ = ∫ z, f z * Z₀ (om, z) := by
        rw [lineHeatPropagator_def, lineHeatPropagator_def, ← integral_sub hi1 hi2]
        refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only [f]; ring
      rw [hsub_eq]
      have hcs := (sq_integral_mul_le_of_weighted hfm.aestronglyMeasurable hgm hf_int hint_om).2
      refine (ENNReal.ofReal_le_ofReal hcs).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hD_nn, ofReal_integral_eq_lintegral_ofReal hint_om
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hFm : Measurable (fun p : Ω × ℝ ↦ Z₀ p ^ 2 * Real.exp (-((c + 1) * |p.2|))) :=
      (hZ₀_m.pow_const 2).mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (continuous_abs.measurable.comp measurable_snd)).neg))
    calc _ ≤ ∫⁻ om, (ENNReal.ofReal D * ∫⁻ z : ℝ, ENNReal.ofReal
              (Z₀ (om, z) ^ 2 * Real.exp (-((c + 1) * |z|)))) ∂μ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal D * ∫⁻ om, (∫⁻ z : ℝ, ENNReal.ofReal
              (Z₀ (om, z) ^ 2 * Real.exp (-((c + 1) * |z|)))) ∂μ :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right' hFm.ennreal_ofReal)
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (C * Iexp) :=
            mul_le_mul_of_nonneg_left hZ₀_w_lint zero_le
      _ = ENNReal.ofReal (D * (C * Iexp)) := (ENNReal.ofReal_mul hD_nn).symm
  have hsq_int : Integrable (fun om ↦ (lineHeatPropagator α t₁ (fun z ↦ Z₀ (om, z)) x₁ -
      lineHeatPropagator α t₂ (fun z ↦ Z₀ (om, z)) x₂) ^ 2) μ := by
    refine ⟨(hdiff_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_diff.trans_lt ENNReal.ofReal_lt_top
  have hfinal_le : ∫ om, (lineHeatPropagator α t₁ (fun z ↦ Z₀ (om, z)) x₁ -
      lineHeatPropagator α t₂ (fun z ↦ Z₀ (om, z)) x₂) ^ 2 ∂μ ≤ D * (C * Iexp) := by
    have hof := ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hof.symm ▸ hlint_diff)
  have hρ_sq : ρ ^ 2 = δ / (2 * Cbox) := Real.sq_sqrt (by positivity)
  have hbox_half :
      Ctot * ((2 * M) * Real.exp ((c + 1) * M) * (2 * (L + 1)) ^ 2 * ρ ^ 2) = δ / 2 := by
    rw [hρ_sq]
    have hne : Cbox ≠ 0 := hCbox_pos.ne'
    calc Ctot * ((2 * M) * Real.exp ((c + 1) * M) * (2 * (L + 1)) ^ 2 * (δ / (2 * Cbox)))
        = Cbox * (δ / (2 * Cbox)) := by dsimp only [Cbox]; ring
      _ = δ / 2 := by field_simp [hne]
  calc ∫ om, (lineHeatPropagator α t₁ (fun z ↦ Z₀ (om, z)) x₁ -
          lineHeatPropagator α t₂ (fun z ↦ Z₀ (om, z)) x₂) ^ 2 ∂μ
      ≤ D * (C * Iexp) := hfinal_le
    _ ≤ D * Ctot := mul_le_mul_of_nonneg_left (by dsimp only [Ctot]; linarith) hD_nn
    _ ≤ (Ctail * Real.exp (-M) +
          (2 * M) * Real.exp ((c + 1) * M) * (2 * (L + 1)) ^ 2 * ρ ^ 2) * Ctot :=
        mul_le_mul_of_nonneg_right hdet_le hCtot_pos.le
    _ = Ctot * (Ctail * Real.exp (-M)) +
          Ctot * ((2 * M) * Real.exp ((c + 1) * M) * (2 * (L + 1)) ^ 2 * ρ ^ 2) := by ring
    _ ≤ δ / 2 + δ / 2 := add_le_add htail_le hbox_half.le
    _ = δ := by ring

private lemma measurable_lineHeatKernel_sub (α r x : ℝ) :
    Measurable fun z : ℝ ↦ lineHeatKernel α r (x - z) :=
  (measurable_lineHeatKernel α).comp (measurable_const.prodMk (measurable_const.sub measurable_id))

private lemma walsh_tail_lintegral_le {α T lam C c M K : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) (hc : 0 ≤ c) {t : Icc (0 : ℝ) T} {x : ℝ} (hx : x ∈ Icc (-K) K) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (if s ≤ t.val then
      2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
        (lineHeatKernel α (t.val - s) (x - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0) ≤
    ENNReal.ofReal (4 * √T * (lam ^ 2 + 1) * (C + 1) *
      (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
      Real.exp ((c + 1) * K) * Real.exp (-M)) := by
  have hsub : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (if s ≤ t.val then
      2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
        (lineHeatKernel α (t.val - s) (x - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0) ≤
      (Ioo (0 : ℝ) t.val).indicator (fun s ↦ ENNReal.ofReal
        (2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
          (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
          Real.exp ((c + 1) * K) * (√(t.val - s))⁻¹)) s := fun s hs ↦ by
    by_cases hlt : s < t.val
    · rw [indicator_of_mem (show s ∈ Ioo (0 : ℝ) t.val from ⟨hs, hlt⟩)]
      have hts : 0 < t.val - s := sub_pos.mpr hlt
      simp_rw [ite_eq_left hlt.le]
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts (c + 1) x).const_mul _)
        (.of_forall fun _ ↦ by positivity), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts (by positivity : 0 ≤ c + 1) x
      have hk' : (Real.exp ((c + 1) ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α * (t.val - s))) *
          Real.exp ((c + 1) * |x|) ≤
          (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp ((c + 1) * K) * (√(t.val - s))⁻¹ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
        have hex1 : Real.exp ((c + 1) ^ 2 * α * (t.val - s) / 4) ≤
            Real.exp ((c + 1) ^ 2 * α * T / 4) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hs.out, t.property.2]) (by positivity))
            (by norm_num))
        have hex2 : Real.exp ((c + 1) * |x|) ≤ Real.exp ((c + 1) * K) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity))
        calc (Real.exp ((c + 1) ^ 2 * α * (t.val - s) / 4) /
                (√(Real.pi * α) * √(t.val - s))) * Real.exp ((c + 1) * |x|)
            = (Real.exp ((c + 1) ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α)) *
                Real.exp ((c + 1) * |x|) * (√(t.val - s))⁻¹ := by ring
          _ ≤ (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
                Real.exp ((c + 1) * K) * (√(t.val - s))⁻¹ := by gcongr
      calc _ ≤ 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
              ((Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
                Real.exp ((c + 1) * K) * (√(t.val - s))⁻¹) :=
            mul_le_mul_of_nonneg_left (hk.trans hk') (by positivity)
        _ = _ := by ring
    · by_cases heq : s = t.val
      · rw [heq]; simp [lineHeatKernel_of_time_nonpos]
      · have hnot : ¬ s ≤ t.val := fun h ↦ hlt (lt_of_le_of_ne h heq)
        simp [hnot]
  calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (if s ≤ t.val then
          2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
            (lineHeatKernel α (t.val - s) (x - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0)
      ≤ ∫⁻ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) t.val).indicator (fun s ↦ ENNReal.ofReal
          (2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
            (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp ((c + 1) * K) * (√(t.val - s))⁻¹)) s :=
        setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hsub)
    _ ≤ ∫⁻ s : ℝ, (Ioo (0 : ℝ) t.val).indicator (fun s ↦ ENNReal.ofReal
          (2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
            (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp ((c + 1) * K) * (√(t.val - s))⁻¹)) s := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s in Ioo (0 : ℝ) t.val, ENNReal.ofReal
          (2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
            (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp ((c + 1) * K) * (√(t.val - s))⁻¹) :=
        lintegral_indicator measurableSet_Ioo _
    _ = ENNReal.ofReal (2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
          (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
          Real.exp ((c + 1) * K) * (2 * √t.val)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_inv_sqrt_sub t.property.1).const_mul _)
          (.of_forall fun _ ↦ by positivity), integral_const_mul,
          integral_Ioo_inv_sqrt_sub t.property.1]
    _ ≤ ENNReal.ofReal (4 * √T * (lam ^ 2 + 1) * (C + 1) *
          (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
          Real.exp ((c + 1) * K) * Real.exp (-M)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsqt : √t.val ≤ √T := Real.sqrt_le_sqrt t.property.2
        have : 0 ≤ Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
            (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
            Real.exp ((c + 1) * K) := by positivity
        nlinarith

private lemma walsh_space_lintegral_le {α CM t x₁ x₂ : ℝ}
    (hα : 0 < α) (hCM : 0 ≤ CM) (ht : 0 ≤ t) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (if s ≤ t then
      CM * (lineHeatKernel α (t - s) (x₁ - z) -
        lineHeatKernel α (t - s) (x₂ - z)) ^ 2 else 0) ≤
    ENNReal.ofReal (CM * (9 / (2 * α * √(2 * Real.pi))) * |x₁ - x₂|) := by
  have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ z : ℝ,
      (lineHeatKernel α (t - s) (x₁ - z) -
        lineHeatKernel α (t - s) (x₂ - z)) ^ 2) (Ioc 0 t) := by
    have hdom_s : IntegrableOn (fun s : ℝ ↦ 2 / √(Real.pi * α) * (√(t - s))⁻¹) (Ioc 0 t) :=
      IntegrableOn.congr_set_ae ((integrableOn_inv_sqrt_sub ht).const_mul _) Ioo_ae_eq_Ioc.symm
    refine hdom_s.mono' ?_ ?_
    · exact (measurable_integral_right ((((measurable_lineHeatKernel α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).sub
        ((measurable_lineHeatKernel α).comp
          ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd)))).pow_const 2)).aestronglyMeasurable
    · have hae_ne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae hae_ne] with s hs hne
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hi1 := integrable_lineHeatKernel_sq hα hts x₁
      have hi2 := integrable_lineHeatKernel_sq hα hts x₂
      have hdom : Integrable (fun z ↦ 2 * lineHeatKernel α (t - s) (x₁ - z) ^ 2 +
          2 * lineHeatKernel α (t - s) (x₂ - z) ^ 2) :=
        (hi1.const_mul 2).add (hi2.const_mul 2)
      have hm_sq : Measurable (fun z : ℝ ↦
          (lineHeatKernel α (t - s) (x₁ - z) - lineHeatKernel α (t - s) (x₂ - z)) ^ 2) :=
        ((measurable_lineHeatKernel_sub α (t - s) x₁).sub
          (measurable_lineHeatKernel_sub α (t - s) x₂)).pow_const 2
      have hle := integral_mono (hdom.mono' hm_sq.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (lineHeatKernel α (t - s) (x₁ - z) +
          lineHeatKernel α (t - s) (x₂ - z))])) hdom fun z ↦ by
        nlinarith [sq_nonneg (lineHeatKernel α (t - s) (x₁ - z) +
          lineHeatKernel α (t - s) (x₂ - z))]
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
        integral_const_mul, integral_lineHeatKernel_sq hα hts x₁,
        integral_lineHeatKernel_sq hα hts x₂, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
        at hle
      have h1 : √(Real.pi * α) ≠ 0 := by positivity
      have h2 : √(t - s) ≠ 0 := by positivity
      calc _ ≤ 2 * (2 * (√(Real.pi * α) * √(t - s)))⁻¹ +
              2 * (2 * (√(Real.pi * α) * √(t - s)))⁻¹ := hle
        _ = 2 / √(Real.pi * α) * (√(t - s))⁻¹ := by field_simp [h1, h2]; ring
  have hcongr : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (if s ≤ t then
        CM * (lineHeatKernel α (t - s) (x₁ - z) -
          lineHeatKernel α (t - s) (x₂ - z)) ^ 2 else 0) =
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (CM * ∫ z : ℝ,
        (lineHeatKernel α (t - s) (x₁ - z) -
          lineHeatKernel α (t - s) (x₂ - z)) ^ 2) := by
    have h1 : (fun s : ℝ ↦ ∫⁻ z : ℝ, ENNReal.ofReal (if s ≤ t then
        CM * (lineHeatKernel α (t - s) (x₁ - z) -
          lineHeatKernel α (t - s) (x₂ - z)) ^ 2 else 0)) =
        (Iic t).indicator fun s ↦ ∫⁻ z : ℝ, ENNReal.ofReal
          (CM * (lineHeatKernel α (t - s) (x₁ - z) -
            lineHeatKernel α (t - s) (x₂ - z)) ^ 2) := by
      ext s; by_cases hs : s ≤ t <;> simp [hs]
    rw [h1, setLIntegral_indicator measurableSet_Iic, inter_comm,
      show Ioi (0 : ℝ) ∩ Iic t = Ioc 0 t from rfl]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    have hae_ne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := ae_iff.mpr (by simp)
    filter_upwards [hae_ne] with s hne hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    have hdom : Integrable (fun z ↦ 2 * lineHeatKernel α (t - s) (x₁ - z) ^ 2 +
        2 * lineHeatKernel α (t - s) (x₂ - z) ^ 2) :=
      ((integrable_lineHeatKernel_sq hα hts x₁).const_mul 2).add
        ((integrable_lineHeatKernel_sq hα hts x₂).const_mul 2)
    have hm_sq : Measurable (fun z : ℝ ↦
        (lineHeatKernel α (t - s) (x₁ - z) - lineHeatKernel α (t - s) (x₂ - z)) ^ 2) :=
      ((measurable_lineHeatKernel_sub α (t - s) x₁).sub
        (measurable_lineHeatKernel_sub α (t - s) x₂)).pow_const 2
    have hi : Integrable (fun z ↦ (lineHeatKernel α (t - s) (x₁ - z) -
        lineHeatKernel α (t - s) (x₂ - z)) ^ 2) :=
      hdom.mono' hm_sq.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (lineHeatKernel α (t - s) (x₁ - z) +
          lineHeatKernel α (t - s) (x₂ - z))])
    rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul CM)
      (.of_forall fun _ ↦ by positivity)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint_s.const_mul CM)
    (.of_forall fun _ ↦ mul_nonneg hCM (integral_nonneg fun _ ↦ sq_nonneg _)),
    integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (by
    have hsp := integral_lineHeatKernel_spatial_inc_le hα ht x₁ x₂
    calc CM * _ ≤ CM * ((9 / (2 * α * √(2 * Real.pi))) * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_left hsp hCM
      _ = _ := by ring)

private lemma walsh_time_lintegral_le {α CM t₁ t₂ x₁ : ℝ}
    (hα : 0 < α) (hCM : 0 ≤ CM) (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal
      (if s ≤ t₁ then CM * (lineHeatKernel α (t₂ - s) (x₁ - z) -
        lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2
       else if s ≤ t₂ then CM * lineHeatKernel α (t₂ - s) (x₁ - z) ^ 2 else 0) ≤
    ENNReal.ofReal (CM * (√2 / √(Real.pi * α)) * √(t₂ - t₁)) := by
  have ht₂ : 0 ≤ t₂ := ht₁.le.trans h12
  have hsplit_fn : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal
        (if s ≤ t₁ then CM * (lineHeatKernel α (t₂ - s) (x₁ - z) -
          lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2
         else if s ≤ t₂ then CM * lineHeatKernel α (t₂ - s) (x₁ - z) ^ 2 else 0) =
      (Iic t₁).indicator (fun s ↦ ∫⁻ z : ℝ, ENNReal.ofReal
        (CM * (lineHeatKernel α (t₂ - s) (x₁ - z) -
          lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2)) s +
      (Ioc t₁ t₂).indicator (fun s ↦ ∫⁻ z : ℝ, ENNReal.ofReal
        (CM * lineHeatKernel α (t₂ - s) (x₁ - z) ^ 2)) s := fun s _ ↦ by
    by_cases h1 : s ≤ t₁
    · have hnot : s ∉ Ioc t₁ t₂ := fun h ↦ not_lt.mpr h1 h.1
      simp [h1, hnot]
    · by_cases h2 : s ≤ t₂
      · have hmem : s ∈ Ioc t₁ t₂ := ⟨lt_of_not_ge h1, h2⟩
        simp [h1, h2, hmem]
      · have hnot : s ∉ Ioc t₁ t₂ := fun h ↦ h2 h.2
        simp [h1, h2, hnot]
  rw [setLIntegral_congr_fun measurableSet_Ioi hsplit_fn,
    lintegral_add_left (by
      refine Measurable.indicator ?_ measurableSet_Iic
      exact Measurable.lintegral_prod_right' (measurable_const.mul
        ((((measurable_lineHeatKernel α).comp ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).sub
          ((measurable_lineHeatKernel α).comp ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd)))).pow_const 2)).ennreal_ofReal),
    setLIntegral_indicator measurableSet_Iic, setLIntegral_indicator measurableSet_Ioc,
    inter_comm (Iic t₁), show Ioi (0 : ℝ) ∩ Iic t₁ = Ioc 0 t₁ from rfl,
    inter_comm (Ioc t₁ t₂),
    show Ioi (0 : ℝ) ∩ Ioc t₁ t₂ = Ioc t₁ t₂ from
      inter_eq_right.mpr fun _ h ↦ ht₁.trans h.1]
  have hint1 : IntegrableOn (fun s : ℝ ↦ ∫ z : ℝ,
      (lineHeatKernel α (t₂ - s) (x₁ - z) -
        lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2) (Ioc 0 t₁) := by
    have hdom1 : IntegrableOn (fun s : ℝ ↦ 2 / √(Real.pi * α) * (√(t₁ - s))⁻¹) (Ioc 0 t₁) :=
      IntegrableOn.congr_set_ae ((integrableOn_inv_sqrt_sub ht₁.le).const_mul _)
        Ioo_ae_eq_Ioc.symm
    refine hdom1.mono' ?_ ?_
    · exact (measurable_integral_right ((((measurable_lineHeatKernel α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).sub
        ((measurable_lineHeatKernel α).comp
          ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd)))).pow_const 2)).aestronglyMeasurable
    · have hae_ne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₁ := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae hae_ne] with s hs hne
      have h1s : 0 < t₁ - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
      have h2s : 0 < t₂ - s := h1s.trans_le (sub_le_sub_right h12 s)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hi1 := integrable_lineHeatKernel_sq hα h2s x₁
      have hi2 := integrable_lineHeatKernel_sq hα h1s x₁
      have hdom : Integrable (fun z : ℝ ↦ 2 * lineHeatKernel α (t₂ - s) (x₁ - z) ^ 2 +
          2 * lineHeatKernel α (t₁ - s) (x₁ - z) ^ 2) := (hi1.const_mul 2).add (hi2.const_mul 2)
      have hm_sq : Measurable (fun z : ℝ ↦
          (lineHeatKernel α (t₂ - s) (x₁ - z) - lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2) :=
        ((measurable_lineHeatKernel_sub α (t₂ - s) x₁).sub
          (measurable_lineHeatKernel_sub α (t₁ - s) x₁)).pow_const 2
      have hle := integral_mono (hdom.mono' hm_sq.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (lineHeatKernel α (t₂ - s) (x₁ - z) +
          lineHeatKernel α (t₁ - s) (x₁ - z))])) hdom fun z ↦ by
        nlinarith [sq_nonneg (lineHeatKernel α (t₂ - s) (x₁ - z) +
          lineHeatKernel α (t₁ - s) (x₁ - z))]
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
        integral_const_mul, integral_lineHeatKernel_sq hα h2s x₁,
        integral_lineHeatKernel_sq hα h1s x₁, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α),
        Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)] at hle
      have hinv : (√(t₂ - s))⁻¹ ≤ (√(t₁ - s))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr h1s) (Real.sqrt_le_sqrt (by linarith))
      have h1p : √(Real.pi * α) ≠ 0 := by positivity
      have h2p : √(t₂ - s) ≠ 0 := by positivity
      have h3p : √(t₁ - s) ≠ 0 := by positivity
      calc _ ≤ (√(Real.pi * α))⁻¹ * (√(t₂ - s))⁻¹ +
              (√(Real.pi * α))⁻¹ * (√(t₁ - s))⁻¹ := by
            refine hle.trans (le_of_eq ?_); field_simp [h1p, h2p, h3p]
        _ ≤ (√(Real.pi * α))⁻¹ * (√(t₁ - s))⁻¹ +
              (√(Real.pi * α))⁻¹ * (√(t₁ - s))⁻¹ := by gcongr
        _ = 2 / √(Real.pi * α) * (√(t₁ - s))⁻¹ := by ring
  have hint2 : IntegrableOn (fun s : ℝ ↦ ∫ z : ℝ,
      lineHeatKernel α (t₂ - s) (x₁ - z) ^ 2) (Ioc t₁ t₂) := by
    have hdom2 : IntegrableOn (fun s : ℝ ↦ 1 / (2 * √(Real.pi * α)) * (√(t₂ - s))⁻¹)
        (Ioc t₁ t₂) :=
      (IntegrableOn.congr_set_ae ((integrableOn_inv_sqrt_sub ht₂).const_mul _)
        Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc ht₁.le le_rfl)
    refine hdom2.mono' ?_ ?_
    · exact (measurable_integral_right (((measurable_lineHeatKernel α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).pow_const 2)).aestronglyMeasurable
    · have hae_ne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₂ := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae hae_ne] with s hs hne
      have h2s : 0 < t₂ - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
        integral_lineHeatKernel_sq hα h2s x₁, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
      have h1p : √(Real.pi * α) ≠ 0 := by positivity
      have h2p : √(t₂ - s) ≠ 0 := by positivity
      exact le_of_eq (by field_simp [h1p, h2p])
  have hc1 : ∫⁻ s in Ioc 0 t₁, ∫⁻ z : ℝ, ENNReal.ofReal
        (CM * (lineHeatKernel α (t₂ - s) (x₁ - z) -
          lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2) =
      ENNReal.ofReal (CM * ∫ s in Ioc 0 t₁, ∫ z : ℝ,
        (lineHeatKernel α (t₂ - s) (x₁ - z) -
          lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint1.const_mul CM)
      (.of_forall fun _ ↦ mul_nonneg hCM (integral_nonneg fun _ ↦ sq_nonneg _))]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    have hae_ne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₁ := ae_iff.mpr (by simp)
    filter_upwards [hae_ne] with s hne hs
    have h1s : 0 < t₁ - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    have h2s : 0 < t₂ - s := h1s.trans_le (sub_le_sub_right h12 s)
    have hdom : Integrable (fun z : ℝ ↦ 2 * lineHeatKernel α (t₂ - s) (x₁ - z) ^ 2 +
        2 * lineHeatKernel α (t₁ - s) (x₁ - z) ^ 2) :=
      ((integrable_lineHeatKernel_sq hα h2s x₁).const_mul 2).add
        ((integrable_lineHeatKernel_sq hα h1s x₁).const_mul 2)
    have hm_sq : Measurable (fun z : ℝ ↦
        (lineHeatKernel α (t₂ - s) (x₁ - z) - lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2) :=
      ((measurable_lineHeatKernel_sub α (t₂ - s) x₁).sub
        (measurable_lineHeatKernel_sub α (t₁ - s) x₁)).pow_const 2
    have hi : Integrable (fun z ↦ (lineHeatKernel α (t₂ - s) (x₁ - z) -
        lineHeatKernel α (t₁ - s) (x₁ - z)) ^ 2) :=
      hdom.mono' hm_sq.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (lineHeatKernel α (t₂ - s) (x₁ - z) +
          lineHeatKernel α (t₁ - s) (x₁ - z))])
    rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul CM)
      (.of_forall fun _ ↦ by positivity)]
  have hc2 : ∫⁻ s in Ioc t₁ t₂, ∫⁻ z : ℝ, ENNReal.ofReal
        (CM * lineHeatKernel α (t₂ - s) (x₁ - z) ^ 2) =
      ENNReal.ofReal (CM * ∫ s in Ioc t₁ t₂, ∫ z : ℝ,
        lineHeatKernel α (t₂ - s) (x₁ - z) ^ 2) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint2.const_mul CM)
      (.of_forall fun _ ↦ mul_nonneg hCM (integral_nonneg fun _ ↦ sq_nonneg _))]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    have hae_ne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₂ := ae_iff.mpr (by simp)
    filter_upwards [hae_ne] with s hne hs
    have h2s : 0 < t₂ - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_lineHeatKernel_sq hα h2s x₁).const_mul CM)
      (.of_forall fun _ ↦ by positivity)]
  rw [hc1, hc2, ← ENNReal.ofReal_add
    (mul_nonneg hCM (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg hCM (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (by
    have htm := integral_lineHeatKernel_temporal_inc_le hα ht₁.le h12 x₁
    calc CM * _ ≤ CM * ((√2 / √(Real.pi * α)) * √(t₂ - t₁)) :=
          mul_le_mul_of_nonneg_left htm hCM
      _ = _ := by ring)

private lemma walsh_L2_unifCont {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z)
    {K δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (t₁ t₂ : Icc (0 : ℝ) T), 0 < t₁.val → 0 < t₂.val →
      ∀ x₁ ∈ Icc (-K) K, ∀ x₂ ∈ Icc (-K) K,
        |t₁.val - t₂.val| ≤ ρ → |x₁ - x₂| ≤ ρ →
          ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
            J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2 ∂μ ≤ δ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases hZ.growth with ⟨C, hC, c, hc, hbd⟩
  let ν := posHalfLineSpaceTimeMeasure
  let Ctail : ℝ := 8 * √T * (lam ^ 2 + 1) * (C + 1) *
    (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp ((c + 1) * K)
  have hCtail_pos : 0 < Ctail := by positivity
  let M : ℝ := max 1 (Real.log (2 * Ctail / δ) + 1)
  have htail_le : Ctail * Real.exp (-M) ≤ δ / 2 := by
    have hlog : Real.log (2 * Ctail / δ) < M := by
      have := le_max_right (1 : ℝ) (Real.log (2 * Ctail / δ) + 1); linarith
    have hexp : 2 * Ctail / δ < Real.exp M := by
      rw [← Real.exp_log (by positivity : 0 < 2 * Ctail / δ)]
      exact Real.exp_lt_exp.mpr hlog
    rw [Real.exp_neg]
    have hmul : 2 * Ctail * (Real.exp M)⁻¹ ≤ δ :=
      (mul_inv_le_iff₀ (Real.exp_pos M)).mpr (by linarith [(div_lt_iff₀ hδ).mp hexp])
    linarith
  let CM : ℝ := 2 * (lam ^ 2 + 1) * (C + 1) * Real.exp (c * M)
  have hCM_pos : 0 < CM := by positivity
  let Cs : ℝ := 9 / (2 * α * √(2 * Real.pi))
  let Ct : ℝ := √2 / √(Real.pi * α)
  have hCs_pos : 0 < Cs := by positivity
  have hCt_pos : 0 < Ct := by positivity
  let ρ : ℝ := min (δ / (4 * CM * Cs)) ((δ / (4 * CM * Ct)) ^ 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hle_ordered : ∀ (t₁ t₂ : Icc (0 : ℝ) T), 0 < t₁.val → 0 < t₂.val → t₁.val ≤ t₂.val →
      ∀ x₁ ∈ Icc (-K) K, ∀ x₂ ∈ Icc (-K) K, |t₁.val - t₂.val| ≤ ρ → |x₁ - x₂| ≤ ρ →
        ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
          J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2 ∂μ ≤ δ := by
    intro t₁ t₂ ht₁ ht₂ h12 x₁ hx₁ x₂ hx₂ hdt hdx
    obtain ⟨hp1, _⟩ := hZ.mild_eq t₁ ht₁ x₁
    obtain ⟨hp2, _⟩ := hZ.mild_eq t₂ ht₂ x₂
    have hsub_ae := hJ.map_sub hp1 hp2
    have hiso := (hJ.isometry _ (hp1.sub hp2)).2.2
    have hEq : ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
        J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2 ∂μ =
        ∫ p, (lineSheMildIntegrand α lam Z t₁ x₁ p.1 p.2 -
          lineSheMildIntegrand α lam Z t₂ x₂ p.1 p.2) ^ 2 ∂(ν.prod μ) := by
      have h1 : ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
          J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2 ∂μ =
          ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁ -
            lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2 ∂μ :=
        integral_congr_ae (hsub_ae.mono fun om hom ↦ by dsimp only; rw [hom]; rfl)
      rw [h1, hiso]
      rfl
    let H1 := lineSheMildIntegrand α lam Z t₁ x₁
    let H2 := lineSheMildIntegrand α lam Z t₂ x₂
    have hdiff_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ H1 p.1 p.2 - H2 p.1 p.2) 2 (ν.prod μ) :=
      (hp1.sub hp2).memLp
    have hof : ENNReal.ofReal (∫ om, (J H1 om - J H2 om) ^ 2 ∂μ) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ,
          ∫⁻ om, ENNReal.ofReal ((H1 (s, z) om - H2 (s, z) om) ^ 2) ∂μ := by
      rw [hEq, ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _),
        lintegral_prod _ hdiff_lp.integrable_sq.aemeasurable.ennreal_ofReal]
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
      exact lintegral_prod _
        (AEMeasurable.lintegral_prod_right' hdiff_lp.integrable_sq.aemeasurable.ennreal_ofReal)
    have hinner_bd : ∀ s : ℝ, 0 < s → ∀ z : ℝ,
        ∫⁻ om, ENNReal.ofReal ((H1 (s, z) om - H2 (s, z) om) ^ 2) ∂μ ≤
          ENNReal.ofReal (
            (if s ≤ t₁.val then 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
              (lineHeatKernel α (t₁.val - s) (x₁ - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0) +
            (if s ≤ t₂.val then 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
              (lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0) +
            (if s ≤ t₂.val then CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
              lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 else 0) +
            (if s ≤ t₁.val then CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
              lineHeatKernel α (t₁.val - s) (x₁ - z)) ^ 2
             else if s ≤ t₂.val then CM * lineHeatKernel α (t₂.val - s) (x₁ - z) ^ 2 else 0)) := by
      intro s hs z
      by_cases hs2 : s ≤ t₂.val
      · have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.le, hs2.trans t₂.property.2⟩
        let st : Icc (0 : ℝ) T := ⟨s, hsT⟩
        have hZ_s := hbd st z
        by_cases hzM : |z| ≤ M
        · have hEZ : ∫ om, (Z om st z) ^ 2 ∂μ ≤ (C + 1) * Real.exp (c * M) :=
            hZ_s.2.trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hzM hc)) (Real.exp_pos _).le (by positivity))
          by_cases hs1 : s ≤ t₁.val
          · have hfn : ∀ om, (H1 (s, z) om - H2 (s, z) om) ^ 2 =
                (lam ^ 2 * (lineHeatKernel α (t₁.val - s) (x₁ - z) -
                  lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2) * (Z om st z) ^ 2 := fun om ↦ by
              dsimp only [H1, H2]
              rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def,
                dite_eq_left ⟨hs, hs1⟩, dite_eq_left ⟨hs, hs2⟩]; ring
            simp_rw [hfn]
            rw [← ofReal_integral_eq_lintegral_ofReal (hZ_s.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)), integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [ite_eq_left hs1, ite_eq_left hs2, ite_eq_left hs2, ite_eq_left hs1]
            have hker_sq : (lineHeatKernel α (t₁.val - s) (x₁ - z) -
                lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 ≤
                2 * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                  lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 +
                2 * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                  lineHeatKernel α (t₁.val - s) (x₁ - z)) ^ 2 := by
              set a := lineHeatKernel α (t₁.val - s) (x₁ - z) - lineHeatKernel α (t₂.val -
                  s) (x₁ - z)
              set b := lineHeatKernel α (t₂.val - s) (x₁ - z) - lineHeatKernel α (t₂.val -
                  s) (x₂ - z)
              have : lineHeatKernel α (t₁.val - s) (x₁ - z) - lineHeatKernel α (t₂.val -
                  s) (x₂ - z) =
                  a + b := by dsimp only [a, b]; ring
              rw [this]; nlinarith [sq_nonneg (a - b), show (-a) ^ 2 = a ^ 2 by ring]
            have h1 : lam ^ 2 * (lineHeatKernel α (t₁.val - s) (x₁ - z) -
                lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 * ∫ om, (Z om st z) ^ 2 ∂μ ≤
                CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                  lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 +
                CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                  lineHeatKernel α (t₁.val - s) (x₁ - z)) ^ 2 := by
              calc _ ≤ ((lam ^ 2 + 1) * (2 * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                        lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 +
                      2 * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                        lineHeatKernel α (t₁.val - s) (x₁ - z)) ^ 2)) *
                    ((C + 1) * Real.exp (c * M)) :=
                  mul_le_mul (mul_le_mul (by linarith) hker_sq (sq_nonneg _) (by positivity)) hEZ
                    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
                _ = _ := by dsimp only [CM]; ring
            have hnn1 : 0 ≤ 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
                (lineHeatKernel α (t₁.val - s) (x₁ - z) ^ 2 * Real.exp ((c + 1) * |z|)) := by
              positivity
            have hnn2 : 0 ≤ 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
                (lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 * Real.exp ((c + 1) * |z|)) := by
              positivity
            linarith
          · have hfn : ∀ om, (H1 (s, z) om - H2 (s, z) om) ^ 2 =
                (lam ^ 2 * lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2) *
                  (Z om st z) ^ 2 := fun om ↦ by
              dsimp only [H1, H2]
              rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def,
                dite_eq_right (fun h ↦ hs1 h.2), dite_eq_left ⟨hs, hs2⟩]; ring
            simp_rw [hfn]
            rw [← ofReal_integral_eq_lintegral_ofReal (hZ_s.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)), integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [ite_eq_right hs1, ite_eq_left hs2, ite_eq_left hs2, ite_eq_right hs1,
              ite_eq_left hs2]
            have hker_sq : lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 ≤
                2 * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                  lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 +
                2 * lineHeatKernel α (t₂.val - s) (x₁ - z) ^ 2 := by
              set u := lineHeatKernel α (t₂.val - s) (x₁ - z)
              set v := lineHeatKernel α (t₂.val - s) (x₂ - z)
              nlinarith [sq_nonneg (2 * u - v)]
            have h1 : lam ^ 2 * lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 *
                ∫ om, (Z om st z) ^ 2 ∂μ ≤
                CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                  lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 +
                CM * lineHeatKernel α (t₂.val - s) (x₁ - z) ^ 2 := by
              calc _ ≤ ((lam ^ 2 + 1) * (2 * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                        lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 +
                      2 * lineHeatKernel α (t₂.val - s) (x₁ - z) ^ 2)) *
                    ((C + 1) * Real.exp (c * M)) :=
                  mul_le_mul (mul_le_mul (by linarith) hker_sq (sq_nonneg _) (by positivity)) hEZ
                    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
                _ = _ := by dsimp only [CM]; ring
            have hnn2 : 0 ≤ 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
                (lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 * Real.exp ((c + 1) * |z|)) := by
              positivity
            linarith
        · have hMlt : M < |z| := lt_of_not_ge hzM
          have hEZ : ∫ om, (Z om st z) ^ 2 ∂μ ≤
              Real.exp (-M) * (C + 1) * Real.exp ((c + 1) * |z|) := by
            calc ∫ om, (Z om st z) ^ 2 ∂μ
                ≤ (C + 1) * Real.exp (c * |z|) :=
                  hZ_s.2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
              _ ≤ (C + 1) * (Real.exp (-M) * Real.exp ((c + 1) * |z|)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
              _ = _ := by ring
          by_cases hs1 : s ≤ t₁.val
          · have hfn : ∀ om, (H1 (s, z) om - H2 (s, z) om) ^ 2 =
                (lam ^ 2 * (lineHeatKernel α (t₁.val - s) (x₁ - z) -
                  lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2) * (Z om st z) ^ 2 := fun om ↦ by
              dsimp only [H1, H2]
              rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def,
                dite_eq_left ⟨hs, hs1⟩, dite_eq_left ⟨hs, hs2⟩]; ring
            simp_rw [hfn]
            rw [← ofReal_integral_eq_lintegral_ofReal (hZ_s.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)), integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [ite_eq_left hs1, ite_eq_left hs2, ite_eq_left hs2, ite_eq_left hs1]
            have hsq : (lineHeatKernel α (t₁.val - s) (x₁ - z) -
                lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 ≤
                2 * lineHeatKernel α (t₁.val - s) (x₁ - z) ^ 2 +
                2 * lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 := by
              nlinarith [sq_nonneg (lineHeatKernel α (t₁.val - s) (x₁ - z) +
                lineHeatKernel α (t₂.val - s) (x₂ - z))]
            have h1 := mul_le_mul (mul_le_mul (by linarith : lam ^ 2 ≤ lam ^ 2 + 1) hsq
              (sq_nonneg _) (by positivity)) hEZ (integral_nonneg fun _ ↦ sq_nonneg _)
              (by positivity)
            have hnn3 : 0 ≤ CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 := by positivity
            have hnn4 : 0 ≤ CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                lineHeatKernel α (t₁.val - s) (x₁ - z)) ^ 2 := by positivity
            linarith
          · have hfn : ∀ om, (H1 (s, z) om - H2 (s, z) om) ^ 2 =
                (lam ^ 2 * lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2) *
                  (Z om st z) ^ 2 := fun om ↦ by
              dsimp only [H1, H2]
              rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def,
                dite_eq_right (fun h ↦ hs1 h.2), dite_eq_left ⟨hs, hs2⟩]; ring
            simp_rw [hfn]
            rw [← ofReal_integral_eq_lintegral_ofReal (hZ_s.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)), integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [ite_eq_right hs1, ite_eq_left hs2, ite_eq_left hs2, ite_eq_right hs1,
              ite_eq_left hs2]
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : lam ^ 2 ≤ lam ^ 2 + 1)
              (sq_nonneg (lineHeatKernel α (t₂.val - s) (x₂ - z)))) hEZ
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
            have hnn2 : 0 ≤ Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
                (lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 * Real.exp ((c + 1) * |z|)) := by
              positivity
            have hnn3 : 0 ≤ CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
                lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 := by positivity
            have hnn4 : 0 ≤ CM * lineHeatKernel α (t₂.val - s) (x₁ - z) ^ 2 := by positivity
            linarith
      · have hs1 : ¬ s ≤ t₁.val := fun h ↦ hs2 (h.trans h12)
        have hzero : ∀ om, (H1 (s, z) om - H2 (s, z) om) ^ 2 = 0 := fun om ↦ by
          dsimp only [H1, H2]
          rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def,
            dite_eq_right (fun h ↦ hs1 h.2), dite_eq_right (fun h ↦ hs2 h.2)]; ring
        simp_rw [hzero]; simp [hs1, hs2]
    have htotal_lint : ENNReal.ofReal (∫ om, (J H1 om - J H2 om) ^ 2 ∂μ) ≤
        ENNReal.ofReal (Ctail * Real.exp (-M) + CM * Cs * |x₁ - x₂| +
          CM * Ct * √(t₂.val - t₁.val)) := by
      rw [hof]
      have hmono := setLIntegral_mono_ae' (μ := (volume : Measure ℝ)) measurableSet_Ioi
        (.of_forall fun s hs ↦ lintegral_mono (μ := (volume : Measure ℝ))
          fun z ↦ hinner_bd s hs z)
      let T1 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (if p.1 ≤ t₁.val then
        2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
          (lineHeatKernel α (t₁.val - p.1) (x₁ - p.2) ^ 2 * Real.exp ((c + 1) * |p.2|)) else 0)
      let T2 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (if p.1 ≤ t₂.val then
        2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
          (lineHeatKernel α (t₂.val - p.1) (x₂ - p.2) ^ 2 * Real.exp ((c + 1) * |p.2|)) else 0)
      let T3 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (if p.1 ≤ t₂.val then
        CM * (lineHeatKernel α (t₂.val - p.1) (x₁ - p.2) -
          lineHeatKernel α (t₂.val - p.1) (x₂ - p.2)) ^ 2 else 0)
      let T4 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
        (if p.1 ≤ t₁.val then CM * (lineHeatKernel α (t₂.val - p.1) (x₁ - p.2) -
          lineHeatKernel α (t₁.val - p.1) (x₁ - p.2)) ^ 2
         else if p.1 ≤ t₂.val then CM * lineHeatKernel α (t₂.val - p.1) (x₁ - p.2) ^ 2 else 0)
      have hadd4 : ∀ s z, ENNReal.ofReal (
            (if s ≤ t₁.val then 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
              (lineHeatKernel α (t₁.val - s) (x₁ - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0) +
            (if s ≤ t₂.val then 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
              (lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0) +
            (if s ≤ t₂.val then CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
              lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 else 0) +
            (if s ≤ t₁.val then CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
              lineHeatKernel α (t₁.val - s) (x₁ - z)) ^ 2
             else if s ≤ t₂.val then CM * lineHeatKernel α (t₂.val - s) (x₁ - z) ^ 2 else 0)) =
          T1 (s, z) + T2 (s, z) + T3 (s, z) + T4 (s, z) := fun s z ↦ by
        have ha : 0 ≤ (if s ≤ t₁.val then 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
            (lineHeatKernel α (t₁.val - s) (x₁ - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0) := by
          split_ifs <;> positivity
        have hb : 0 ≤ (if s ≤ t₂.val then 2 * Real.exp (-M) * (lam ^ 2 + 1) * (C + 1) *
            (lineHeatKernel α (t₂.val - s) (x₂ - z) ^ 2 * Real.exp ((c + 1) * |z|)) else 0) := by
          split_ifs <;> positivity
        have hc' : 0 ≤ (if s ≤ t₂.val then CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
            lineHeatKernel α (t₂.val - s) (x₂ - z)) ^ 2 else 0) := by split_ifs <;> positivity
        have hd' : 0 ≤ (if s ≤ t₁.val then CM * (lineHeatKernel α (t₂.val - s) (x₁ - z) -
            lineHeatKernel α (t₁.val - s) (x₁ - z)) ^ 2
           else if s ≤ t₂.val then CM * lineHeatKernel α (t₂.val - s) (x₁ - z) ^ 2 else 0) := by
          split_ifs <;> positivity
        dsimp only [T1, T2, T3, T4]
        rw [ENNReal.ofReal_add (add_nonneg (add_nonneg ha hb) hc') hd',
          ENNReal.ofReal_add (add_nonneg ha hb) hc', ENNReal.ofReal_add ha hb]
      simp_rw [hadd4] at hmono
      have hm1 : Measurable T1 :=
        (Measurable.ite (measurableSet_le measurable_fst measurable_const)
          (measurable_const.mul ((((measurable_lineHeatKernel α).comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd))).pow_const 2).mul
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))))
          measurable_const).ennreal_ofReal
      have hm2 : Measurable T2 :=
        (Measurable.ite (measurableSet_le measurable_fst measurable_const)
          (measurable_const.mul ((((measurable_lineHeatKernel α).comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd))).pow_const 2).mul
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))))
          measurable_const).ennreal_ofReal
      have hm3 : Measurable T3 :=
        (Measurable.ite (measurableSet_le measurable_fst measurable_const)
          (measurable_const.mul ((((measurable_lineHeatKernel α).comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd))).sub
            ((measurable_lineHeatKernel α).comp
              ((measurable_const.sub measurable_fst).prodMk
                (measurable_const.sub measurable_snd)))).pow_const 2))
          measurable_const).ennreal_ofReal
      have h123 : ∀ s : ℝ,
          ∫⁻ z : ℝ, (T1 (s, z) + T2 (s, z) + T3 (s, z) + T4 (s, z)) =
            (∫⁻ z : ℝ, T1 (s, z)) + (∫⁻ z : ℝ, T2 (s, z)) +
            (∫⁻ z : ℝ, T3 (s, z)) + (∫⁻ z : ℝ, T4 (s, z)) := fun s ↦ by
        have m1 : Measurable (fun z : ℝ ↦ T1 (s, z)) :=
          hm1.comp (measurable_const.prodMk measurable_id)
        have m2 : Measurable (fun z : ℝ ↦ T2 (s, z)) :=
          hm2.comp (measurable_const.prodMk measurable_id)
        have m3 : Measurable (fun z : ℝ ↦ T3 (s, z)) :=
          hm3.comp (measurable_const.prodMk measurable_id)
        have m12 : Measurable (fun z : ℝ ↦ T1 (s, z) + T2 (s, z)) := m1.add m2
        have m123 : Measurable (fun z : ℝ ↦ T1 (s, z) + T2 (s, z) + T3 (s, z)) := m12.add m3
        rw [lintegral_add_left m123, lintegral_add_left m12, lintegral_add_left m1]
      have hsplit_int : ∫⁻ s in Ioi (0 : ℝ),
            ∫⁻ z : ℝ, (T1 (s, z) + T2 (s, z) + T3 (s, z) + T4 (s, z)) =
          (∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, T1 (s, z)) +
          (∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, T2 (s, z)) +
          (∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, T3 (s, z)) +
          (∫⁻ s in Ioi (0 : ℝ), ∫⁻ z : ℝ, T4 (s, z)) := by
        simp_rw [h123]
        have s1 : Measurable (fun s : ℝ ↦ ∫⁻ z : ℝ, T1 (s, z)) :=
          Measurable.lintegral_prod_right' hm1
        have s2 : Measurable (fun s : ℝ ↦ ∫⁻ z : ℝ, T2 (s, z)) :=
          Measurable.lintegral_prod_right' hm2
        have s3 : Measurable (fun s : ℝ ↦ ∫⁻ z : ℝ, T3 (s, z)) :=
          Measurable.lintegral_prod_right' hm3
        have s12 : Measurable (fun s : ℝ ↦ (∫⁻ z : ℝ, T1 (s, z)) + ∫⁻ z : ℝ, T2 (s, z)) :=
          s1.add s2
        have s123 : Measurable (fun s : ℝ ↦
            ((∫⁻ z : ℝ, T1 (s, z)) + ∫⁻ z : ℝ, T2 (s, z)) + ∫⁻ z : ℝ, T3 (s, z)) :=
          s12.add s3
        rw [lintegral_add_left s123, lintegral_add_left s12, lintegral_add_left s1]
      refine hmono.trans ?_
      rw [hsplit_int]
      have ht1_bd := walsh_tail_lintegral_le (lam := lam) (M := M) hα hC hc (t := t₁) hx₁
      have ht2_bd := walsh_tail_lintegral_le (lam := lam) (M := M) hα hC hc (t := t₂) hx₂
      have hsp_bd := walsh_space_lintegral_le hα hCM_pos.le t₂.property.1 (x₁ := x₁) (x₂ := x₂)
      have htm_bd := walsh_time_lintegral_le hα hCM_pos.le ht₁ h12 (x₁ := x₁)
      calc _ ≤ ENNReal.ofReal (4 * √T * (lam ^ 2 + 1) * (C + 1) *
                (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
                Real.exp ((c + 1) * K) * Real.exp (-M)) +
              ENNReal.ofReal (4 * √T * (lam ^ 2 + 1) * (C + 1) *
                (Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) *
                Real.exp ((c + 1) * K) * Real.exp (-M)) +
              ENNReal.ofReal (CM * Cs * |x₁ - x₂|) +
              ENNReal.ofReal (CM * Ct * √(t₂.val - t₁.val)) :=
            add_le_add (add_le_add (add_le_add ht1_bd ht2_bd) hsp_bd) htm_bd
        _ = ENNReal.ofReal (Ctail * Real.exp (-M) + CM * Cs * |x₁ - x₂| +
              CM * Ct * √(t₂.val - t₁.val)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp only [Ctail]; ring
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htotal_lint
    have hsp_le : CM * Cs * |x₁ - x₂| ≤ δ / 4 := by
      have h1 : |x₁ - x₂| ≤ δ / (4 * CM * Cs) := hdx.trans (min_le_left _ _)
      have hne : CM * Cs ≠ 0 := by positivity
      calc CM * Cs * |x₁ - x₂| ≤ CM * Cs * (δ / (4 * CM * Cs)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ / 4 := by field_simp [hne]
    have htm_le : CM * Ct * √(t₂.val - t₁.val) ≤ δ / 4 := by
      have h1 : t₂.val - t₁.val ≤ (δ / (4 * CM * Ct)) ^ 2 := by
        have habs : |t₁.val - t₂.val| = t₂.val - t₁.val := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [← habs]; exact hdt.trans (min_le_right _ _)
      have hsq : √(t₂.val - t₁.val) ≤ δ / (4 * CM * Ct) :=
        (Real.sqrt_le_sqrt h1).trans (le_of_eq (Real.sqrt_sq (by positivity)))
      have hne : CM * Ct ≠ 0 := by positivity
      calc CM * Ct * √(t₂.val - t₁.val) ≤ CM * Ct * (δ / (4 * CM * Ct)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = δ / 4 := by field_simp [hne]
    linarith
  refine ⟨ρ, hρ_pos, fun t₁ t₂ ht₁ ht₂ x₁ hx₁ x₂ hx₂ hdt hdx ↦ ?_⟩
  rcases le_total t₁.val t₂.val with h12 | h21
  · exact hle_ordered t₁ t₂ ht₁ ht₂ h12 x₁ hx₁ x₂ hx₂ hdt hdx
  · have hswap : (fun om ↦ (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
        J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2) = fun om ↦
        (J (lineSheMildIntegrand α lam Z t₂ x₂) om -
          J (lineSheMildIntegrand α lam Z t₁ x₁) om) ^ 2 := by ext om; ring
    rw [hswap]
    exact hle_ordered t₂ t₁ ht₂ ht₁ h21 x₂ hx₂ x₁ hx₁
      (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])

/-- Uniform $L^2(\mu)$ continuity of any random-initial mild SHE solution on
$[\varepsilon, T] \times [-K, K]$. -/
public theorem randomInitMildShe_L2_unifCont {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z)
    {ε K δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (t₁ t₂ : Icc (0 : ℝ) T), ε ≤ t₁.val → ε ≤ t₂.val →
      ∀ x₁ ∈ Icc (-K) K, ∀ x₂ ∈ Icc (-K) K,
        |t₁.val - t₂.val| ≤ ρ → |x₁ - x₂| ≤ ρ →
          ∫ om, (Z om t₁ x₁ - Z om t₂ x₂) ^ 2 ∂μ ≤ δ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases hZ.growth with ⟨C, hC, c, hc, hbd⟩
  let t0 : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let Z₀ : Ω × ℝ → ℝ := fun p ↦ Z p.1 t0 p.2
  have hZ₀_m : Measurable Z₀ :=
    (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
      ((((continuous_eval_const t0).measurable.comp hZ.measurable).comp measurable_fst).prodMk
        measurable_snd)
  obtain ⟨ρ₁, hρ₁, hcal⟩ := caloric_L2_unifCont hα hC hc hZ₀_m (fun y ↦ hbd t0 y) hε
    (by positivity : 0 < δ / 4)
  obtain ⟨ρ₂, hρ₂, hwal⟩ := walsh_L2_unifCont hα hT hJ hZ (by positivity : 0 < δ / 4)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun t₁ t₂ ht₁ ht₂ x₁ hx₁ x₂ hx₂ hdt hdx ↦ ?_⟩
  have ht₁_pos : 0 < t₁.val := hε.trans_le ht₁
  have ht₂_pos : 0 < t₂.val := hε.trans_le ht₂
  obtain ⟨hp1, hm1⟩ := hZ.mild_eq t₁ ht₁_pos x₁
  obtain ⟨hp2, hm2⟩ := hZ.mild_eq t₂ ht₂_pos x₂
  have hcal_le := hcal t₁.val ⟨ht₁, t₁.property.2⟩ t₂.val ⟨ht₂, t₂.property.2⟩ x₁ hx₁ x₂ hx₂
    (hdt.trans (min_le_left _ _)) (hdx.trans (min_le_left _ _))
  have hwal_le := hwal t₁ t₂ ht₁_pos ht₂_pos x₁ hx₁ x₂ hx₂
    (hdt.trans (min_le_right _ _)) (hdx.trans (min_le_right _ _))
  have hZdiff_lp : MemLp (fun om ↦ Z om t₁ x₁ - Z om t₂ x₂) 2 μ :=
    (hbd t₁ x₁).1.sub (hbd t₂ x₂).1
  have hJdiff_lp : MemLp (fun om ↦ J (lineSheMildIntegrand α lam Z t₁ x₁) om -
      J (lineSheMildIntegrand α lam Z t₂ x₂) om) 2 μ :=
    (hJ.isometry _ hp1).1.sub (hJ.isometry _ hp2).1
  have hPdiff_lp : MemLp (fun om ↦ lineHeatPropagator α t₁.val (fun z ↦ Z₀ (om, z)) x₁ -
      lineHeatPropagator α t₂.val (fun z ↦ Z₀ (om, z)) x₂) 2 μ := by
    refine (hZdiff_lp.sub hJdiff_lp).ae_eq ?_
    filter_upwards [hm1, hm2] with om h1 h2
    have h1' : Z om t₁ x₁ = lineHeatPropagator α t₁.val (fun z ↦ Z₀ (om, z)) x₁ +
        J (lineSheMildIntegrand α lam Z t₁ x₁) om := h1
    have h2' : Z om t₂ x₂ = lineHeatPropagator α t₂.val (fun z ↦ Z₀ (om, z)) x₂ +
        J (lineSheMildIntegrand α lam Z t₂ x₂) om := h2
    dsimp only [Pi.sub_apply]
    linarith
  have hae_le : ∀ᵐ om ∂μ, (Z om t₁ x₁ - Z om t₂ x₂) ^ 2 ≤
      2 * (lineHeatPropagator α t₁.val (fun z ↦ Z₀ (om, z)) x₁ -
        lineHeatPropagator α t₂.val (fun z ↦ Z₀ (om, z)) x₂) ^ 2 +
      2 * (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
        J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2 := by
    filter_upwards [hm1, hm2] with om h1 h2
    have h1' : Z om t₁ x₁ = lineHeatPropagator α t₁.val (fun z ↦ Z₀ (om, z)) x₁ +
        J (lineSheMildIntegrand α lam Z t₁ x₁) om := h1
    have h2' : Z om t₂ x₂ = lineHeatPropagator α t₂.val (fun z ↦ Z₀ (om, z)) x₂ +
        J (lineSheMildIntegrand α lam Z t₂ x₂) om := h2
    set P := lineHeatPropagator α t₁.val (fun z ↦ Z₀ (om, z)) x₁ -
      lineHeatPropagator α t₂.val (fun z ↦ Z₀ (om, z)) x₂
    set Q := J (lineSheMildIntegrand α lam Z t₁ x₁) om -
      J (lineSheMildIntegrand α lam Z t₂ x₂) om
    have hsum : Z om t₁ x₁ - Z om t₂ x₂ = P + Q := by dsimp only [P, Q]; linarith
    rw [hsum]; nlinarith [sq_nonneg (P - Q)]
  calc ∫ om, (Z om t₁ x₁ - Z om t₂ x₂) ^ 2 ∂μ
      ≤ ∫ om, (2 * (lineHeatPropagator α t₁.val (fun z ↦ Z₀ (om, z)) x₁ -
            lineHeatPropagator α t₂.val (fun z ↦ Z₀ (om, z)) x₂) ^ 2 +
          2 * (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
            J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2) ∂μ :=
        integral_mono_ae hZdiff_lp.integrable_sq
          ((hPdiff_lp.integrable_sq.const_mul 2).add (hJdiff_lp.integrable_sq.const_mul 2)) hae_le
    _ = 2 * (∫ om, (lineHeatPropagator α t₁.val (fun z ↦ Z₀ (om, z)) x₁ -
            lineHeatPropagator α t₂.val (fun z ↦ Z₀ (om, z)) x₂) ^ 2 ∂μ) +
          2 * ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
            J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ 2 ∂μ := by
        rw [integral_add (hPdiff_lp.integrable_sq.const_mul 2)
            (hJdiff_lp.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (δ / 4) + 2 * (δ / 4) := add_le_add
        (mul_le_mul_of_nonneg_left hcal_le zero_le_two)
        (mul_le_mul_of_nonneg_left hwal_le zero_le_two)
    _ = δ := by ring

end L2UniformContinuity

end ProbabilityTheory
