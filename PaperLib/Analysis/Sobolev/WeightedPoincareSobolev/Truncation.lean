module

public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Subrepresentation
public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.WeakRiesz
public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Dyadic Level-Slice Truncations and Truncation Upgrades on Open Cubes

This module develops Section 4 of the weighted Poincaré--Sobolev infrastructure on open cubes in
$\mathbb{R}^n$:

* **Dyadic level-slice truncations**:
  Defines `TauCeti.W1p.dyadicTruncation` via `TauCeti.W1p.clamp` (`[0, b - a]`) and
  `TauCeti.W1p.posPartAbove`, establishing its decomposition into positive parts, zero-trace
  preservation, and almost-everywhere value and gradient formulas.
* **Lorentz and strong $L^q$ truncation upgrades**:
  Proves `[CPZ Thm 2.3]` (`TauCeti.W1p.eLorentzNorm_sub_setAverage_openCube_le_of_truncation`, with
  constant bounded as `q → p⁺`) and `[LoristWagenaar Prop A.1]`
  (`TauCeti.W1p.eLpNorm_sub_setAverage_openCube_le_of_truncation`) using
  `MeasureTheory.eLorentzNorm_rpow_eq_lintegral_meas_lt`.
* **Weighted $A_r$ cube Poincaré--Sobolev inequalities and sharpness witnesses**:
  Combines the truncation upgrades with `MeasureTheory.eLorentzNorm_rieszPotential_openCube_le`,
  `TauCeti.W1p.ae_enorm_sub_setAverage_le_rieszPotential_openCube`, and
  `MeasureTheory.setLAverage_openCube_enorm_le`, and provides positive non-vacuity and negative
  mean-subtraction sharpness witnesses on `openCube 0 1`.

## Main declarations

* `TauCeti.W1p.dyadicTruncation`, `TauCeti.W1p.dyadicTruncation_def`,
  `TauCeti.W1p.dyadicTruncation_eq_sub_posPartAbove`,
  `TauCeti.W1p.dyadicTruncation_mem_w1p0Submodule`, `TauCeti.W1p.value_dyadicTruncation_ae`,
  `TauCeti.W1p.gradient_dyadicTruncation_ae`, `TauCeti.W1p.norm_gradient_dyadicTruncation_ae`.
* `TauCeti.W1p.eLorentzNorm_sub_setAverage_openCube_le_of_truncation`,
  `TauCeti.W1p.eLpNorm_sub_setAverage_openCube_le_of_truncation`,
  `TauCeti.W1p.eLorentzNorm_sub_setAverage_openCube_le_of_muckenhoupt`,
  `TauCeti.W1p.eLpNorm_sub_setAverage_openCube_le_of_muckenhoupt`.
* `TauCeti.W1p.exists_openCube_w11_pos_oscillation_and_gradient`,
  `TauCeti.W1p.not_exists_openCube_w11_without_mean`.

## References

* Cong Hoang, Kabe Moen, Carlos Pérez, *A new look at subrepresentation formulas*,
  arXiv:2406.13772 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace MeasureTheory

instance isFiniteMeasure_restrict_openCube {n : ℕ} (c : Fin n → ℝ) (R : ℝ) :
    IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (openCube c R : Set _)) :=
  isFiniteMeasure_restrict.2 (isBounded_openCube c R).measure_lt_top.ne

end MeasureTheory

namespace TauCeti

section TruncationUpgrades

open MeasureTheory

/-- Dyadic level-slice truncation `T_{0, b - a}((u - a)⁺) = (u - a)⁺ - (u - b)⁺` in
`W^{1,p}(Ω, μ)` for `0 ≤ a ≤ b`. -/
def W1p.dyadicTruncation {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu Omega p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : W1p mu Omega p :=
  W1p.clamp hp le_rfl (sub_nonneg.2 hab) (W1p.posPartAbove hp ha u)

theorem W1p.dyadicTruncation_def {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu Omega p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    W1p.dyadicTruncation hp u ha hab =
      W1p.clamp hp le_rfl (sub_nonneg.2 hab) (W1p.posPartAbove hp ha u) := rfl

private lemma scalar_clamp_posPartAbove_eq {a b t : ℝ} (hab : a ≤ b) :
    min (max (max (t - a) 0) 0) (b - a) = max (t - a) 0 - max (t - b) 0 := by
  rw [max_eq_left (le_max_right _ _)]
  rcases le_or_gt t a with hta | hta
  · rw [max_eq_right (sub_nonpos.2 hta), max_eq_right (sub_nonpos.2 (hta.trans hab)), sub_zero,
      min_eq_left (sub_nonneg.2 hab)]
  · rcases le_or_gt t b with htb | htb
    · rw [max_eq_left (sub_nonneg.2 hta.le), max_eq_right (sub_nonpos.2 htb), sub_zero,
        min_eq_left (sub_le_sub_right htb a)]
    · rw [max_eq_left (sub_nonneg.2 hta.le), max_eq_left (sub_nonneg.2 htb.le),
        min_eq_right (sub_le_sub_right htb.le a)]; ring

theorem W1p.dyadicTruncation_eq_sub_posPartAbove {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (u : W1p mu Omega p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    W1p.dyadicTruncation hp u ha hab =
      W1p.posPartAbove hp ha u - W1p.posPartAbove hp (ha.trans hab) u := by
  refine W1p.ext_value (Lp.ext ?_); rw [W1p.dyadicTruncation_def]
  filter_upwards [W1p.value_clamp_ae hp le_rfl (sub_nonneg.2 hab) (W1p.posPartAbove hp ha u),
    W1p.value_sub_ae (W1p.posPartAbove hp ha u) (W1p.posPartAbove hp (ha.trans hab) u),
    W1p.value_posPartAbove_ae hp ha u,
    W1p.value_posPartAbove_ae hp (ha.trans hab) u] with x hcl hsub ha1 hb1
  rw [hcl, hsub, Pi.sub_apply, ha1, hb1]; exact scalar_clamp_posPartAbove_eq hab

theorem W1p.dyadicTruncation_mem_w1p0Submodule {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    W1p.dyadicTruncation hp u ha hab ∈ w1p0Submodule mu Omega p :=
  W1p.clamp_mem_w1p0Submodule hp le_rfl (sub_nonneg.2 hab)
    (W1p.posPartAbove_mem_w1p0Submodule hp ha hu)

theorem W1p.value_dyadicTruncation_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu Omega p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ⇑(W1p.value (W1p.dyadicTruncation hp u ha hab)) =ᵐ[mu.restrict Omega]
      fun x ↦ max (W1p.value u x - a) 0 - max (W1p.value u x - b) 0 := by
  rw [W1p.dyadicTruncation_eq_sub_posPartAbove]
  filter_upwards [W1p.value_sub_ae (W1p.posPartAbove hp ha u)
      (W1p.posPartAbove hp (ha.trans hab) u),
    W1p.value_posPartAbove_ae hp ha u,
    W1p.value_posPartAbove_ae hp (ha.trans hab) u] with x hsub ha1 hb1
  rw [hsub, Pi.sub_apply, ha1, hb1]

theorem W1p.gradient_dyadicTruncation_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu Omega p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ⇑(W1p.gradient (W1p.dyadicTruncation hp u ha hab)) =ᵐ[mu.restrict Omega]
      fun x ↦ {y | a < W1p.value u y ∧ W1p.value u y ≤ b}.indicator (⇑(W1p.gradient u)) x := by
  rw [W1p.dyadicTruncation_eq_sub_posPartAbove, map_sub]
  filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.posPartAbove hp ha u))
      (W1p.gradient (W1p.posPartAbove hp (ha.trans hab) u)),
    W1p.gradient_posPartAbove_ae hp ha u,
    W1p.gradient_posPartAbove_ae hp (ha.trans hab) u] with x hsub hga hgb
  rw [hsub, Pi.sub_apply, hga, hgb]
  by_cases h1 : a < W1p.value u x <;> by_cases h2 : b < W1p.value u x
  · simp [h1, h2, not_le.2 h2]
  · simp [h1, h2, le_of_not_gt h2]
  · exact absurd (hab.trans_lt h2) h1
  · simp [h1, h2]

theorem W1p.norm_gradient_dyadicTruncation_ae {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (u : W1p mu Omega p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient (W1p.dyadicTruncation hp u ha hab) x‖ₑ =
        {y | a < W1p.value u y ∧ W1p.value u y ≤ b}.indicator
          (fun y ↦ ‖W1p.gradient u y‖ₑ) x := by
  filter_upwards [W1p.gradient_dyadicTruncation_ae hp u ha hab] with x hx
  rw [hx]; by_cases hmem : a < W1p.value u x ∧ W1p.value u x ≤ b <;> simp [hmem]

private lemma rpow_add_le_two_mul_add_rpow {a b : ℝ≥0∞} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (a + b) ^ s ≤ 2 * (a ^ s + b ^ s) := by
  have hle : a + b ≤ 2 * max a b :=
    (add_le_add (le_max_left a b) (le_max_right a b)).trans_eq (two_mul _).symm
  have h2s : (2 : ℝ≥0∞) ^ s ≤ 2 :=
    (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hs1).trans_eq
      (ENNReal.rpow_one 2)
  have hmax : max a b ^ s ≤ a ^ s + b ^ s := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  calc (a + b) ^ s ≤ (2 * max a b) ^ s := ENNReal.rpow_le_rpow hle hs0
    _ = 2 ^ s * max a b ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs0
    _ ≤ 2 * (a ^ s + b ^ s) := mul_le_mul' h2s hmax

private lemma dyadic_le_succ {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (k : ℕ) : t₀ * 2 ^ k ≤ t₀ * 2 ^ (k + 1) := by
  rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

private lemma normalized_withDensity_ac_restrict_openCube {n : ℕ} (c : Fin n → ℝ) (R : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    let Q := openCube c R
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
    ((ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)) ≪ volume.restrict (Q : Set _) :=
  Measure.AbsolutelyContinuous.mk fun _ _ h0 ↦ by
    rw [smul_apply, smul_eq_mul, restrict_withDensity (openCube c R).isOpen.measurableSet,
      withDensity_absolutelyContinuous (volume.restrict (openCube c R : Set _)) w h0, mul_zero]

private lemma ioc_dyadic_cover {t₀ : ℝ} (ht₀_pos : 0 < t₀) :
    Ioi (0 : ℝ) ⊆ Ioc 0 (2 * t₀) ∪ ⋃ k : ℕ, Ioc (t₀ * 2 ^ (k + 1)) (t₀ * 2 ^ (k + 2)) := by
  intro t ht
  rcases le_or_gt t (2 * t₀) with hle | hgt
  · exact Or.inl ⟨ht, hle⟩
  · right
    have h_arch : ∃ k : ℕ, t ≤ t₀ * 2 ^ (k + 2) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / t₀) one_lt_two
      exact ⟨k, ((div_lt_iff₀ ht₀_pos).1 hk).le.trans (by
        rw [mul_comm t₀]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (by omega)) ht₀_pos.le)⟩
    refine mem_iUnion.2 ⟨Nat.find h_arch, ?_, Nat.find_spec h_arch⟩
    match hk : Nat.find h_arch with
    | 0 => simpa [pow_one, mul_comm t₀ 2] using hgt
    | m + 1 =>
        have hnot := Nat.find_min h_arch (by rw [hk]; exact Nat.lt_succ_self m)
        push Not at hnot; simpa [Nat.succ_eq_add_one] using hnot

private lemma truncation_dyadic_tail_bound {n : ℕ} (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {p q : ℝ} (hp1 : 1 ≤ p) (hpq : p < q)
    (u : W1p volume (openCube c R) 1) {B C_w : ℝ≥0∞} (hB0 : B ≠ 0) (hBtop : B ≠ ∞)
    (havg : ⨍⁻ x in (openCube c R : Set _),
      ‖W1p.value u x - ⨍ y in (openCube c R : Set _), W1p.value u y ∂volume‖ₑ ∂volume ≤ B)
    (htrunc : ∀ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b),
      let Q := openCube c R
      let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
      let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
      let u_Q := ⨍ y in (Q : Set _), W1p.value u y ∂volume
      let v := W1p.dyadicTruncation ENNReal.one_ne_top
        (W1p.abs ENNReal.one_ne_top (u - W1p.const u_Q)) ha hab
      eLorentzNorm (fun x ↦ W1p.value v x - ⨍ y in (Q : Set _), W1p.value v y ∂volume)
          (ENNReal.ofReal q) ∞ μ_w ≤
        C_w * (∫⁻ x in (Q : Set _), ‖W1p.gradient v x‖ₑ ^ p ∂μ_w) ^ (1 / p)) :
    let Q := openCube c R
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
    let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
    let u_Q := ⨍ y in (Q : Set _), W1p.value u y ∂volume
    let t₀ : ℝ := 4 * B.toReal
    let g := W1p.abs ENNReal.one_ne_top (u - W1p.const u_Q)
    (∀ k : ℕ, μ_w {x | ENNReal.ofReal (t₀ * 2 ^ (k + 1)) < ‖W1p.value u x - u_Q‖ₑ} ^ (1 / q) *
        ENNReal.ofReal (t₀ * 2 ^ k / 2) ≤
      C_w * (∫⁻ x in (Q : Set _), ‖W1p.gradient (W1p.dyadicTruncation ENNReal.one_ne_top g
        (by positivity : 0 ≤ t₀ * 2 ^ k)
        (dyadic_le_succ (by positivity : 0 ≤ t₀) k)) x‖ₑ ^ p ∂μ_w) ^ (1 / p)) ∧
    (∑' k : ℕ, ∫⁻ x in (Q : Set _), ‖W1p.gradient (W1p.dyadicTruncation ENNReal.one_ne_top g
        (by positivity : 0 ≤ t₀ * 2 ^ k)
        (dyadic_le_succ (by positivity : 0 ≤ t₀) k)) x‖ₑ ^ p ∂μ_w ≤
      ∫⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂μ_w) := by
  intro Q ν μ_w u_Q t₀ g
  have ht₀_pos : 0 < t₀ := mul_pos (by norm_num) (ENNReal.toReal_pos hB0 hBtop)
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := hp0.trans hpq
  have hQ0 : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) ≠ 0 := by
    dsimp only [Q]; rw [volume_openCube c hR]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hQtop : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) ≠ ∞ :=
    (isBounded_openCube c R).measure_lt_top.ne
  have hμ_ac : μ_w ≪ volume.restrict (Q : Set _) :=
    normalized_withDensity_ac_restrict_openCube c R w
  have hg_val : ⇑(W1p.value g) =ᵐ[volume.restrict (Q : Set _)]
      fun x ↦ |W1p.value u x - u_Q| := by
    have hc : ⇑(W1p.value (W1p.const u_Q : W1p volume Q 1)) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Q : Set _)] fun _ ↦ u_Q := by
      rw [W1p.value_const]; exact Lp.coeFn_const 1 _ u_Q
    filter_upwards [W1p.value_abs_ae ENNReal.one_ne_top (u - W1p.const u_Q),
      W1p.value_sub_ae u (W1p.const u_Q), hc] with x habs hsub hcx
    rw [habs, hsub, Pi.sub_apply, hcx]
  have havg_real : ⨍ y in (Q : Set _), |W1p.value u y - u_Q| ∂volume ≤ B.toReal := by
    have hint : IntegrableOn (fun y ↦ W1p.value u y - u_Q) (Q : Set _) volume :=
      (Lp.memLp (W1p.value u)).integrable Fact.out |>.sub (integrableOn_const hQtop)
    have havg_eq : ENNReal.ofReal (⨍ y in (Q : Set _), |W1p.value u y - u_Q| ∂volume) =
        ⨍⁻ y in (Q : Set _), ‖W1p.value u y - u_Q‖ₑ ∂volume := by
      rw [setAverage_eq, setLAverage_eq, smul_eq_mul,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg), measureReal_def,
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hQ0 hQtop),
        ENNReal.ofReal_toReal hQtop, ENNReal.div_eq_inv_mul]; rfl
    have havg_nn : 0 ≤ ⨍ y in (Q : Set _), |W1p.value u y - u_Q| ∂volume := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ ↦ abs_nonneg _)
    exact (ENNReal.toReal_mono hBtop (havg_eq.symm ▸ havg)).trans_eq'
      (ENNReal.toReal_ofReal havg_nn)
  refine ⟨fun k ↦ ?_, ?_⟩
  · let a_k : ℝ := t₀ * 2 ^ k
    let b_k : ℝ := t₀ * 2 ^ (k + 1)
    have hak : 0 ≤ a_k := by positivity
    have hab : a_k ≤ b_k := dyadic_le_succ ht₀_pos.le k
    have ha_pos : 0 < a_k := by positivity
    have hb_pos : 0 < b_k := by dsimp only [b_k]; positivity
    let v_k := W1p.dyadicTruncation ENNReal.one_ne_top g hak hab
    have hv_val : ⇑(W1p.value v_k) =ᵐ[volume.restrict (Q : Set _)]
        fun x ↦ max (|W1p.value u x - u_Q| - a_k) 0 - max (|W1p.value u x - u_Q| - b_k) 0 := by
      filter_upwards [W1p.value_dyadicTruncation_ae ENNReal.one_ne_top g hak hab, hg_val]
        with x hx hgx; rw [hx, hgx]
    have hv_le : ∀ᵐ x ∂volume.restrict (Q : Set _), W1p.value v_k x ≤ |W1p.value u x - u_Q| :=
      hv_val.mono fun x hx ↦ by
        rw [hx]; dsimp only
        rcases le_or_gt |W1p.value u x - u_Q| a_k with h1 | h1
        · rw [max_eq_right (sub_nonpos.2 h1), max_eq_right (sub_nonpos.2 (h1.trans hab)), sub_zero]
          exact abs_nonneg _
        · rcases le_or_gt |W1p.value u x - u_Q| b_k with h2 | h2
          · rw [max_eq_left (sub_nonneg.2 h1.le), max_eq_right (sub_nonpos.2 h2), sub_zero]
            linarith
          · rw [max_eq_left (sub_nonneg.2 h1.le), max_eq_left (sub_nonneg.2 h2.le)]
            have : b_k = 2 * a_k := by dsimp only [a_k, b_k]; ring
            linarith
    have hv_avg_le : ⨍ y in (Q : Set _), W1p.value v_k y ∂volume ≤ a_k / 4 := by
      have hv_int : IntegrableOn (W1p.value v_k) (Q : Set _) volume :=
        (Lp.memLp (W1p.value v_k)).integrable Fact.out
      have hu_int : IntegrableOn (fun y ↦ |W1p.value u y - u_Q|) (Q : Set _) volume :=
        ((Lp.memLp (W1p.value u)).integrable Fact.out |>.sub (integrableOn_const hQtop)).norm
      have h1 : ⨍ y in (Q : Set _), W1p.value v_k y ∂volume ≤
          ⨍ y in (Q : Set _), |W1p.value u y - u_Q| ∂volume := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (integral_mono_ae hv_int hu_int hv_le)
          (inv_nonneg.2 measureReal_nonneg)
      have h2 : B.toReal ≤ a_k / 4 := by
        have h1pow : (1 : ℝ) ≤ 2 ^ k := by norm_cast; exact Nat.one_le_pow k 2 (by norm_num)
        dsimp only [a_k, t₀]; nlinarith
      exact h1.trans (havg_real.trans h2)
    have hsub_ae : ∀ᵐ x ∂μ_w, ENNReal.ofReal (t₀ * 2 ^ (k + 1)) < ‖W1p.value u x - u_Q‖ₑ →
        ENNReal.ofReal (a_k / 2) <
          ‖W1p.value v_k x - ⨍ y in (Q : Set _), W1p.value v_k y ∂volume‖ₑ := by
      filter_upwards [hμ_ac.ae_le hv_val] with x hvx hxlt
      rw [← ofReal_norm, Real.norm_eq_abs] at hxlt
      have hreal_lt : b_k < |W1p.value u x - u_Q| :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb_pos.le).1 hxlt
      have hb_eq : b_k = 2 * a_k := by dsimp only [a_k, b_k]; ring
      have hval_eq : W1p.value v_k x = a_k := by
        rw [hvx, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      have hlt_real : a_k / 2 <
          |W1p.value v_k x - ⨍ y in (Q : Set _), W1p.value v_k y ∂volume| :=
        (calc a_k / 2 < a_k - a_k / 4 := by linarith
          _ ≤ W1p.value v_k x - ⨍ y in (Q : Set _), W1p.value v_k y ∂volume := by
            linarith [hv_avg_le, hval_eq]).trans_le (le_abs_self _)
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (half_pos ha_pos) hlt_real)).2 hlt_real
    have hmeas_le : μ_w {x | ENNReal.ofReal (t₀ * 2 ^ (k + 1)) < ‖W1p.value u x - u_Q‖ₑ} ≤
        μ_w {x | ENNReal.ofReal (a_k / 2) <
          ‖W1p.value v_k x - ⨍ y in (Q : Set _), W1p.value v_k y ∂volume‖ₑ} :=
      measure_mono_ae (hsub_ae.mono fun _ h ↦ h)
    have hweak : ENNReal.ofReal (a_k / 2) * μ_w {x | ENNReal.ofReal (a_k / 2) <
          ‖W1p.value v_k x - ⨍ y in (Q : Set _), W1p.value v_k y ∂volume‖ₑ} ^ (1 / q) ≤
        eLorentzNorm (fun x ↦ W1p.value v_k x - ⨍ y in (Q : Set _), W1p.value v_k y ∂volume)
          (ENNReal.ofReal q) ∞ μ_w := by
      rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le, one_div]
      exact le_iSup₂_of_le (a_k / 2) (half_pos ha_pos) le_rfl
    calc μ_w {x | ENNReal.ofReal (t₀ * 2 ^ (k + 1)) < ‖W1p.value u x - u_Q‖ₑ} ^ (1 / q) *
          ENNReal.ofReal (t₀ * 2 ^ k / 2)
        ≤ ENNReal.ofReal (a_k / 2) * μ_w {x | ENNReal.ofReal (a_k / 2) <
            ‖W1p.value v_k x - ⨍ y in (Q : Set _), W1p.value v_k y ∂volume‖ₑ} ^ (1 / q) := by
          rw [mul_comm]; exact mul_le_mul_right (ENNReal.rpow_le_rpow hmeas_le (by positivity)) _
      _ ≤ _ := hweak.trans (htrunc hak hab)
  · have hgrad_g : ∀ᵐ x ∂volume.restrict (Q : Set _),
        ‖W1p.gradient g x‖ₑ = ‖W1p.gradient u x‖ₑ := by
      filter_upwards [W1p.norm_gradient_abs_ae ENNReal.one_ne_top (u - W1p.const u_Q)] with x hx
      rw [← ofReal_norm, hx, map_sub, W1p.gradient_const, sub_zero, ofReal_norm]
    let S_k : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
      {y | t₀ * 2 ^ k < |W1p.value u y - u_Q| ∧ |W1p.value u y - u_Q| ≤ t₀ * 2 ^ (k + 1)}
    have hcongr_k : ∀ k : ℕ, ∫⁻ x in (Q : Set _), ‖W1p.gradient (W1p.dyadicTruncation
        ENNReal.one_ne_top g (by positivity : 0 ≤ t₀ * 2 ^ k)
        (dyadic_le_succ ht₀_pos.le k)) x‖ₑ ^ p ∂μ_w =
        ∫⁻ x in (Q : Set _), (S_k k).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ ^ p) x ∂μ_w :=
      fun k ↦ by
        refine setLIntegral_congr_fun_ae Q.isOpen.measurableSet ?_
        filter_upwards [hμ_ac.ae_le (W1p.norm_gradient_dyadicTruncation_ae ENNReal.one_ne_top g
          (by positivity : 0 ≤ t₀ * 2 ^ k) (dyadic_le_succ ht₀_pos.le k)),
          hμ_ac.ae_le hg_val, hμ_ac.ae_le hgrad_g] with x hgk hgx hgg _
        rw [hgk, indicator_apply]; simp only [mem_ofPred_eq, hgx, hgg, S_k]
        split_ifs with hm <;> simp [hm, ENNReal.zero_rpow_of_pos hp0]
    have hpt_sum : ∀ x, (∑' k : ℕ,
        (S_k k).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ ^ p) x) ≤ ‖W1p.gradient u x‖ₑ ^ p :=
      fun x ↦ by
        have hdisj : ∀ j k, j ≠ k → Disjoint (S_k j) (S_k k) := fun j k hjk ↦ by
          rw [Set.disjoint_left]; intro y ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have h2le : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_one_le_of_lt hlt)
            linarith [mul_le_mul_of_nonneg_left h2le ht₀_pos.le]
          · have h2le : (2 : ℝ) ^ (k + 1) ≤ 2 ^ j :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_one_le_of_lt hgt)
            linarith [mul_le_mul_of_nonneg_left h2le ht₀_pos.le]
        by_cases hex : ∃ k : ℕ, x ∈ S_k k
        · obtain ⟨k, hk⟩ := hex
          rw [tsum_eq_single k fun j hj ↦ indicator_of_notMem
            (fun h ↦ (hdisj j k hj).le_bot ⟨h, hk⟩) _, indicator_of_mem hk]
        · push Not at hex; simp [hex]
    have hm_ind : ∀ k : ℕ, AEMeasurable (fun x ↦
        (S_k k).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ ^ p) x) (μ_w.restrict (Q : Set _)) :=
      fun k ↦ by
        have h_val_m : Measurable (fun y ↦ |W1p.value u y - u_Q|) :=
          continuous_abs.measurable.comp
            ((Lp.stronglyMeasurable (W1p.value u)).measurable.sub_const u_Q)
        have hS_m : MeasurableSet (S_k k) :=
          (measurableSet_lt measurable_const h_val_m).inter
            (measurableSet_le h_val_m measurable_const)
        exact (((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
          Measure.restrict_le_self).mono_ac (hμ_ac.restrict _)).eNorm.pow_const p |>.indicator hS_m
    simp_rw [hcongr_k]; rw [← lintegral_tsum hm_ind]; exact lintegral_mono hpt_sum

private lemma dyadic_tail_lintegral_bound {m : ℝ → ℝ≥0∞}
    (hm_anti : ∀ ⦃t₁ t₂ : ℝ⦄, 0 < t₁ → t₁ ≤ t₂ → m t₂ ≤ m t₁) (hm_le1 : ∀ t : ℝ, m t ≤ 1)
    {B C_w : ℝ≥0∞} (hB0 : B ≠ 0) (hBtop : B ≠ ∞) {q s θ : ℝ} (hq0 : 0 < q) (hs0 : 0 < s)
    (hθ0 : 0 ≤ θ) (g : ℕ → ℝ≥0∞)
    (htail : ∀ k : ℕ, m (4 * B.toReal * 2 ^ (k + 1)) ^ θ *
      ENNReal.ofReal ((4 * B.toReal * 2 ^ k / 2) ^ s) ≤ (C_w * g k) ^ s) :
    ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1)) * m t ^ θ ≤
      ENNReal.ofReal (q / s) * ((8 * B) ^ s + 8 ^ s * ∑' k : ℕ, (C_w * g k) ^ s) := by
  let t₀ : ℝ := 4 * B.toReal
  have ht₀_pos : 0 < t₀ := mul_pos (by norm_num) (ENNReal.toReal_pos hB0 hBtop)
  have hB_eq : ENNReal.ofReal B.toReal = B := ENNReal.ofReal_toReal hBtop
  have hlow : ∫⁻ t in Ioc 0 (2 * t₀), ENNReal.ofReal (t ^ (s - 1)) * m t ^ θ ≤
      ENNReal.ofReal ((8 * B.toReal) ^ s / s) := by
    calc ∫⁻ t in Ioc 0 (2 * t₀), ENNReal.ofReal (t ^ (s - 1)) * m t ^ θ
        ≤ ∫⁻ t in Ioc 0 (2 * t₀), ENNReal.ofReal (t ^ (s - 1)) * 1 :=
          setLIntegral_mono' measurableSet_Ioc fun t _ ↦
            mul_le_mul_right ((ENNReal.rpow_le_rpow (hm_le1 t) hθ0).trans_eq (ENNReal.one_rpow θ)) _
      _ = ∫⁻ t in Ioo 0 (2 * t₀), ENNReal.ofReal (t ^ (s - 1)) := by
          simp_rw [mul_one]; exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
      _ = ENNReal.ofReal ((8 * B.toReal) ^ s / s) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) (by positivity), sub_add_cancel]
          congr 1; dsimp only [t₀]; ring_nf
  have hdyad : ∀ k : ℕ, ∫⁻ t in Ioc (t₀ * 2 ^ (k + 1)) (t₀ * 2 ^ (k + 2)),
      ENNReal.ofReal (t ^ (s - 1)) * m t ^ θ ≤ ENNReal.ofReal (8 ^ s / s) * (C_w * g k) ^ s := by
    intro k
    let m_k := m (t₀ * 2 ^ (k + 1))
    have hm_top : m_k ^ θ ≠ ∞ :=
      ((ENNReal.rpow_le_rpow (hm_le1 _) hθ0).trans_eq (ENNReal.one_rpow θ) |>.trans_lt
        ENNReal.one_lt_top).ne
    have hvol : ∫⁻ t in Ioc (t₀ * 2 ^ (k + 1)) (t₀ * 2 ^ (k + 2)), ENNReal.ofReal (t ^ (s - 1)) ≤
        ENNReal.ofReal ((t₀ * 2 ^ (k + 2)) ^ s / s) := by
      refine (lintegral_mono_set (Ioc_subset_Ioc_left (by positivity))).trans_eq ?_
      rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm,
        TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) (by positivity), sub_add_cancel]
    have hpow_eq : ENNReal.ofReal ((t₀ * 2 ^ (k + 2)) ^ s / s) =
        ENNReal.ofReal (8 ^ s / s) * ENNReal.ofReal ((t₀ * 2 ^ k / 2) ^ s) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      rw [show t₀ * 2 ^ (k + 2) = 8 * (t₀ * 2 ^ k / 2) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]; ring
    calc ∫⁻ t in Ioc (t₀ * 2 ^ (k + 1)) (t₀ * 2 ^ (k + 2)), ENNReal.ofReal (t ^ (s - 1)) * m t ^ θ
        ≤ ∫⁻ t in Ioc (t₀ * 2 ^ (k + 1)) (t₀ * 2 ^ (k + 2)),
            ENNReal.ofReal (t ^ (s - 1)) * m_k ^ θ :=
          setLIntegral_mono' measurableSet_Ioc fun t ht ↦
            mul_le_mul_right (ENNReal.rpow_le_rpow (hm_anti (by positivity) ht.1.le) hθ0) _
      _ = (∫⁻ t in Ioc (t₀ * 2 ^ (k + 1)) (t₀ * 2 ^ (k + 2)),
            ENNReal.ofReal (t ^ (s - 1))) * m_k ^ θ := lintegral_mul_const' _ _ hm_top
      _ ≤ ENNReal.ofReal ((t₀ * 2 ^ (k + 2)) ^ s / s) * m_k ^ θ := mul_le_mul_left hvol _
      _ = ENNReal.ofReal (8 ^ s / s) * (m_k ^ θ * ENNReal.ofReal ((t₀ * 2 ^ k / 2) ^ s)) := by
          rw [hpow_eq]; ring
      _ ≤ ENNReal.ofReal (8 ^ s / s) * (C_w * g k) ^ s := mul_le_mul_right (htail k) _
  have hs_inv : ENNReal.ofReal q * ENNReal.ofReal s⁻¹ = ENNReal.ofReal (q / s) := by
    rw [← ENNReal.ofReal_mul hq0.le, div_eq_mul_inv]
  have h8s : ENNReal.ofReal (8 ^ s) = (8 : ℝ≥0∞) ^ s := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 8), show ENNReal.ofReal 8 = 8 by simp]
  calc ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1)) * m t ^ θ
      ≤ ENNReal.ofReal q * ((∫⁻ t in Ioc 0 (2 * t₀), ENNReal.ofReal (t ^ (s - 1)) * m t ^ θ) +
          ∑' k : ℕ, ∫⁻ t in Ioc (t₀ * 2 ^ (k + 1)) (t₀ * 2 ^ (k + 2)),
            ENNReal.ofReal (t ^ (s - 1)) * m t ^ θ) :=
        mul_le_mul_right ((lintegral_mono_set (ioc_dyadic_cover ht₀_pos)).trans
          ((lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_iUnion_le _ _)))) _
    _ ≤ ENNReal.ofReal q * (ENNReal.ofReal ((8 * B.toReal) ^ s / s) +
          ∑' k : ℕ, ENNReal.ofReal (8 ^ s / s) * (C_w * g k) ^ s) :=
        mul_le_mul_right (add_le_add hlow (tsum_le_tsum hdyad)) _
    _ = ENNReal.ofReal q * (ENNReal.ofReal ((8 * B.toReal) ^ s) * ENNReal.ofReal s⁻¹) +
          ENNReal.ofReal q * (ENNReal.ofReal (8 ^ s) * ENNReal.ofReal s⁻¹ *
            ∑' k : ℕ, (C_w * g k) ^ s) := by
        rw [ENNReal.tsum_mul_left, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_add]
    _ = ENNReal.ofReal (q / s) * (8 * B) ^ s +
          ENNReal.ofReal (q / s) * (8 ^ s * ∑' k : ℕ, (C_w * g k) ^ s) := by
        congr 1
        · rw [mul_left_comm (ENNReal.ofReal q), hs_inv, mul_comm,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le,
            ENNReal.ofReal_mul (by norm_num), hB_eq, show ENNReal.ofReal 8 = 8 by simp, mul_comm]
        · rw [← mul_assoc (ENNReal.ofReal q), mul_left_comm (ENNReal.ofReal q), hs_inv, h8s]; ring
    _ = ENNReal.ofReal (q / s) * ((8 * B) ^ s + 8 ^ s * ∑' k : ℕ, (C_w * g k) ^ s) := by
        rw [← mul_add]

private lemma rpow_eight_add_rpow_le {B C_w G : ℝ≥0∞} {s : ℝ} (hs1 : 1 ≤ s) :
    ((8 * B) ^ s + (8 * C_w) ^ s * G ^ s) ^ (1 / s) ≤ 16 * (B + C_w * G) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hadd := rpow_add_le_two_mul_add_rpow (a := (8 * B) ^ s) (b := (8 * C_w) ^ s * G ^ s)
    (by positivity) ((div_le_one hs0).2 hs1)
  rw [ENNReal.mul_rpow_of_nonneg ((8 * C_w) ^ s) (G ^ s) (by positivity)] at hadd
  simp_rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one] at hadd
  exact hadd.trans_eq (by rw [show (16 : ℝ≥0∞) = 2 * 8 by norm_num]; ring)

private lemma ae_zero_of_setLAverage_le_zero {n : ℕ} (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (u : W1p volume (openCube c R) 1)
    (havg : ⨍⁻ x in (openCube c R : Set _),
      ‖W1p.value u x - ⨍ y in (openCube c R : Set _), W1p.value u y ∂volume‖ₑ ∂volume ≤ 0) :
    let Q := openCube c R
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
    ∀ᵐ x ∂((ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)),
      ‖W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume‖ₑ = 0 := by
  intro Q ν
  have hQ0 : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) ≠ 0 := by
    dsimp only [Q]; rw [volume_openCube c hR]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hQtop : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) ≠ ∞ :=
    (isBounded_openCube c R).measure_lt_top.ne
  rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hQ0) (.inl hQtop), zero_mul,
    nonpos_iff_eq_zero] at havg
  have hm : AEMeasurable
      (fun x ↦ ‖W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume‖ₑ)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Q : Set _)) :=
    ((Lp.aestronglyMeasurable (W1p.value u)).sub aestronglyMeasurable_const).eNorm
  exact (normalized_withDensity_ac_restrict_openCube c R w).ae_le
    ((lintegral_eq_zero_iff' hm).1 havg)

/-- **Lorentz `L^{q, p}` truncation upgrade on open cubes (`[CPZ Thm 2.3]`).** -/
theorem W1p.eLorentzNorm_sub_setAverage_openCube_le_of_truncation {n : ℕ}
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hνQ0 : 0 < (volume.withDensity w) (openCube c R : Set _))
    (hνQtop : (volume.withDensity w) (openCube c R : Set _) < ∞)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpq : p < q) (u : W1p volume (openCube c R) 1) {B C_w : ℝ≥0∞}
    (havg : ⨍⁻ x in (openCube c R : Set _),
      ‖W1p.value u x - ⨍ y in (openCube c R : Set _), W1p.value u y ∂volume‖ₑ ∂volume ≤ B)
    (htrunc : ∀ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b),
      let Q := openCube c R
      let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
      let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
      let u_Q := ⨍ y in (Q : Set _), W1p.value u y ∂volume
      let v := W1p.dyadicTruncation ENNReal.one_ne_top
        (W1p.abs ENNReal.one_ne_top (u - W1p.const u_Q)) ha hab
      eLorentzNorm (fun x ↦ W1p.value v x - ⨍ y in (Q : Set _), W1p.value v y ∂volume)
        (ENNReal.ofReal q) ∞ μ_w ≤
        C_w * (∫⁻ x in (Q : Set _), ‖W1p.gradient v x‖ₑ ^ p ∂μ_w) ^ (1 / p)) :
    let Q := openCube c R
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
    let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
    eLorentzNorm (fun x ↦ W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume)
        (ENNReal.ofReal q) (ENNReal.ofReal p) μ_w ≤
      ENNReal.ofReal (16 * (q / p) ^ (1 / p)) *
        (B + C_w * (∫⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂μ_w) ^ (1 / p)) := by
  intro Q ν μ_w
  set u_Q := ⨍ y in (Q : Set _), W1p.value u y ∂volume
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := hp0.trans hpq
  rcases eq_or_ne B ∞ with rfl | hBtop
  · rw [top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  rcases eq_or_ne B 0 with rfl | hB0
  · have hae0 := ae_zero_of_setLAverage_le_zero c hR w u havg
    have hzero : eLorentzNorm (fun x ↦ W1p.value u x - u_Q) (ENNReal.ofReal q) (ENNReal.ofReal p)
        μ_w = 0 :=
      (eLorentzNorm_congr_ae (f₁ := fun x ↦ W1p.value u x - u_Q) (f₂ := fun _ ↦ (0 : ℝ))
        (hae0.mono fun x hx ↦ by simpa only [eNorm_eq_zero] using hx)
        (ENNReal.ofReal q) (ENNReal.ofReal p)).trans
        (eLorentzNorm_zero (E := ℝ) (ENNReal.ofReal q) (ENNReal.ofReal p) μ_w)
    rw [hzero]; exact zero_le
  have hμ_univ : μ_w univ = 1 := by
    dsimp only [μ_w]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.inv_mul_cancel hνQ0.ne' hνQtop.ne]
  obtain ⟨htail, hgrad_sum⟩ := truncation_dyadic_tail_bound c hR hp1 hpq u hB0 hBtop havg htrunc
  let t₀ : ℝ := 4 * B.toReal
  let g_k : ℕ → ℝ≥0∞ := fun k ↦ (∫⁻ x in (Q : Set _), ‖W1p.gradient (W1p.dyadicTruncation
    ENNReal.one_ne_top (W1p.abs ENNReal.one_ne_top (u - W1p.const u_Q))
    (by positivity : 0 ≤ t₀ * 2 ^ k) (dyadic_le_succ (by positivity) k)) x‖ₑ ^ p ∂μ_w) ^ (1 / p)
  have htail_p : ∀ k : ℕ,
      μ_w {y | ENNReal.ofReal (t₀ * 2 ^ (k + 1)) < ‖W1p.value u y - u_Q‖ₑ} ^ (p / q) *
        ENNReal.ofReal ((t₀ * 2 ^ k / 2) ^ p) ≤ (C_w * g_k k) ^ p := fun k ↦ by
    have hpow := ENNReal.rpow_le_rpow (htail k) hp0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at hpow
  have hdyad := dyadic_tail_lintegral_bound
    (m := fun t ↦ μ_w {y | ENNReal.ofReal t < ‖W1p.value u y - u_Q‖ₑ})
    (fun _ _ _ h12 ↦ measure_mono fun y hy ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h12) hy)
    (fun _ ↦ (measure_mono (subset_univ _)).trans_eq hμ_univ) hB0 hBtop hq0 hp0 (by positivity)
    g_k htail_p
  rw [← eLorentzNorm_rpow_eq_lintegral_meas_lt _ hq0 hp0 μ_w] at hdyad
  have hsum_p : ∑' k : ℕ, (C_w * g_k k) ^ p ≤
      C_w ^ p * ∫⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂μ_w := by
    have heq : ∀ k : ℕ, (C_w * g_k k) ^ p = C_w ^ p * ∫⁻ x in (Q : Set _),
        ‖W1p.gradient (W1p.dyadicTruncation ENNReal.one_ne_top
          (W1p.abs ENNReal.one_ne_top (u - W1p.const u_Q)) (by positivity : 0 ≤ t₀ * 2 ^ k)
          (dyadic_le_succ (by positivity) k)) x‖ₑ ^ p ∂μ_w := fun k ↦ by
      dsimp only [g_k]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
    simp_rw [heq, ENNReal.tsum_mul_left]; exact mul_le_mul_right hgrad_sum _
  have h_p_pow : eLorentzNorm (fun x ↦ W1p.value u x - u_Q) (ENNReal.ofReal q) (ENNReal.ofReal p)
      μ_w ^ p ≤ ENNReal.ofReal (q / p) * ((8 * B) ^ p + (8 * C_w) ^ p *
        ((∫⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂μ_w) ^ (1 / p)) ^ p) := by
    refine hdyad.trans (mul_le_mul_right (add_le_add le_rfl ?_) _)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    exact (mul_le_mul_right hsum_p _).trans_eq (by ring)
  have hrpow := ENNReal.rpow_le_rpow h_p_pow (by positivity : 0 ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hrpow
  refine hrpow.trans ((mul_le_mul_right (rpow_eight_add_rpow_le hp1) _).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_pos (div_pos hq0 hp0), show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm ((q / p) ^ (1 / p)) 16]

/-- **Strong `L^q` truncation upgrade on open cubes (`[LoristWagenaar Prop A.1]`).** -/
theorem W1p.eLpNorm_sub_setAverage_openCube_le_of_truncation {n : ℕ}
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hνQ0 : 0 < (volume.withDensity w) (openCube c R : Set _))
    (hνQtop : (volume.withDensity w) (openCube c R : Set _) < ∞)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpq : p < q) (u : W1p volume (openCube c R) 1) {B C_w : ℝ≥0∞}
    (havg : ⨍⁻ x in (openCube c R : Set _),
      ‖W1p.value u x - ⨍ y in (openCube c R : Set _), W1p.value u y ∂volume‖ₑ ∂volume ≤ B)
    (htrunc : ∀ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b),
      let Q := openCube c R
      let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
      let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
      let u_Q := ⨍ y in (Q : Set _), W1p.value u y ∂volume
      let v := W1p.dyadicTruncation ENNReal.one_ne_top
        (W1p.abs ENNReal.one_ne_top (u - W1p.const u_Q)) ha hab
      eLorentzNorm (fun x ↦ W1p.value v x - ⨍ y in (Q : Set _), W1p.value v y ∂volume)
        (ENNReal.ofReal q) ∞ μ_w ≤
        C_w * (∫⁻ x in (Q : Set _), ‖W1p.gradient v x‖ₑ ^ p ∂μ_w) ^ (1 / p)) :
    let Q := openCube c R
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
    let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
    (∫⁻ x in (Q : Set _), ‖W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume‖ₑ ^ q ∂μ_w) ^
        (1 / q) ≤
      16 * (B + C_w * (∫⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂μ_w) ^ (1 / p)) := by
  intro Q ν μ_w
  set u_Q := ⨍ y in (Q : Set _), W1p.value u y ∂volume
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := hp0.trans hpq
  have hq1 : 1 ≤ q := hp1.trans hpq.le
  rcases eq_or_ne B ∞ with rfl | hBtop
  · rw [top_add, ENNReal.mul_top (by norm_num)]; exact le_top
  rcases eq_or_ne B 0 with rfl | hB0
  · have hae0 := ae_zero_of_setLAverage_le_zero c hR w u havg
    have h0 : ∫⁻ x in (Q : Set _), ‖W1p.value u x - u_Q‖ₑ ^ q ∂μ_w = 0 :=
      (setLIntegral_congr_fun_ae Q.isOpen.measurableSet (hae0.mono fun x hx _ ↦ by
        rw [hx, ENNReal.zero_rpow_of_pos hq0])).trans (by simp)
    rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  have hμ_res : μ_w.restrict (Q : Set _) = μ_w := by
    dsimp only [μ_w]; rw [Measure.restrict_smul, Measure.restrict_restrict Q.isOpen.measurableSet,
      inter_self]
  have hμ_univ : μ_w univ = 1 := by
    dsimp only [μ_w]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.inv_mul_cancel hνQ0.ne' hνQtop.ne]
  obtain ⟨htail, hgrad_sum⟩ := truncation_dyadic_tail_bound c hR hp1 hpq u hB0 hBtop havg htrunc
  let t₀ : ℝ := 4 * B.toReal
  let g_k : ℕ → ℝ≥0∞ := fun k ↦ (∫⁻ x in (Q : Set _), ‖W1p.gradient (W1p.dyadicTruncation
    ENNReal.one_ne_top (W1p.abs ENNReal.one_ne_top (u - W1p.const u_Q))
    (by positivity : 0 ≤ t₀ * 2 ^ k) (dyadic_le_succ (by positivity) k)) x‖ₑ ^ p ∂μ_w) ^ (1 / p)
  have htail_q : ∀ k : ℕ,
      μ_w {y | ENNReal.ofReal (t₀ * 2 ^ (k + 1)) < ‖W1p.value u y - u_Q‖ₑ} ^ (1 : ℝ) *
        ENNReal.ofReal ((t₀ * 2 ^ k / 2) ^ q) ≤ (C_w * g_k k) ^ q := fun k ↦ by
    have hpow := ENNReal.rpow_le_rpow (htail k) hq0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le] at hpow
  have hdyad := dyadic_tail_lintegral_bound
    (m := fun t ↦ μ_w {y | ENNReal.ofReal t < ‖W1p.value u y - u_Q‖ₑ})
    (fun _ _ _ h12 ↦ measure_mono fun y hy ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h12) hy)
    (fun _ ↦ (measure_mono (subset_univ _)).trans_eq hμ_univ) hB0 hBtop hq0 hq0 zero_le_one
    g_k htail_q
  have hmeas_u : AEMeasurable (fun x ↦ ‖W1p.value u x - u_Q‖ₑ) μ_w :=
    (((Lp.aestronglyMeasurable (W1p.value u)).mono_ac
      (normalized_withDensity_ac_restrict_openCube c R w)).sub aestronglyMeasurable_const).eNorm
  have hlayer : ∫⁻ x in (Q : Set _), ‖W1p.value u x - u_Q‖ₑ ^ q ∂μ_w =
      ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 1)) *
        μ_w {y | ENNReal.ofReal t < ‖W1p.value u y - u_Q‖ₑ} ^ (1 : ℝ) := by
    have hl := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (μ_w.restrict (Q : Set _))
      (hmeas_u.mono_measure Measure.restrict_le_self) hq0
    nth_rw 2 [hμ_res] at hl
    rw [hl]; congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [ENNReal.rpow_one, mul_comm]
  rw [← hlayer, div_self hq0.ne', ENNReal.ofReal_one, one_mul] at hdyad
  have htsum_lq : ∑' k : ℕ, (C_w * g_k k) ^ q ≤
      (C_w * (∫⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂μ_w) ^ (1 / p)) ^ q := by
    have h_lqp : (∑' k : ℕ, g_k k ^ q) ^ (1 / q) ≤ (∑' k : ℕ, g_k k ^ p) ^ (1 / p) :=
      ENNReal.Lq_le_Lp_tsum g_k hp0 hpq.le
    have h_sum_p : (∑' k : ℕ, g_k k ^ p) ^ (1 / p) ≤
        (∫⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂μ_w) ^ (1 / p) := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have heq : ∀ k : ℕ, g_k k ^ p = ∫⁻ x in (Q : Set _), ‖W1p.gradient (W1p.dyadicTruncation
          ENNReal.one_ne_top (W1p.abs ENNReal.one_ne_top (u - W1p.const u_Q))
          (by positivity : 0 ≤ t₀ * 2 ^ k) (dyadic_le_succ (by positivity) k)) x‖ₑ ^ p ∂μ_w :=
        fun k ↦ by
          dsimp only [g_k]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      simp_rw [heq]; exact hgrad_sum
    have h_lq_pow := ENNReal.rpow_le_rpow (h_lqp.trans h_sum_p) hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h_lq_pow
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.tsum_mul_left]
    exact mul_le_mul_right h_lq_pow (C_w ^ q)
  have h_q_pow : ∫⁻ x in (Q : Set _), ‖W1p.value u x - u_Q‖ₑ ^ q ∂μ_w ≤
      (8 * B) ^ q + (8 * C_w) ^ q *
        ((∫⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂μ_w) ^ (1 / p)) ^ q :=
    hdyad.trans (add_le_add le_rfl ((mul_le_mul_right htsum_lq _).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]; ring)))
  exact (ENNReal.rpow_le_rpow h_q_pow (by positivity : 0 ≤ 1 / q)).trans
    (rpow_eight_add_rpow_le hq1)

private lemma setLIntegral_normalized_openCube_eq {n : ℕ} (c : Fin n → ℝ) (R : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    let Q := openCube c R
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w
    let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
    ∫⁻ x in (Q : Set _), g x ∂μ_w = ⨍⁻ x in (Q : Set _), g x ∂ν := by
  intro Q ν μ_w; dsimp only [μ_w]
  rw [Measure.restrict_smul, Measure.restrict_restrict Q.isOpen.measurableSet, inter_self,
    lintegral_smul_measure, setLAverage_eq, ENNReal.div_eq_inv_mul, smul_eq_mul]

private lemma muckenhoupt_openCube_avg_and_trunc_le {n : ℕ} [NeZero n] {c_n : ℝ≥0}
    (hriesz : ∀ {α p r q_r : ℝ}, 0 < α → α < n → 1 ≤ p → p < n / α → 1 ≤ r → r ≤ p →
      1 / p - 1 / q_r = α / (n * r) → ∀ (c : Fin n → ℝ) {R : ℝ}, 0 < R →
      ∀ {w : (Fin n → ℝ) → ℝ≥0∞}, IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w →
      ∀ {F : Type} [TopologicalSpace F] [ESeminormedAddMonoid F]
        (f : EuclideanSpace ℝ (Fin n) → F),
      let Q := openCube c R
      let w_eucl := w ∘ WithLp.ofLp
      let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
      let μ_w := (ν (Q : Set (EuclideanSpace ℝ (Fin n))))⁻¹ •
        ν.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))
      eLorentzNorm (TauCeti.rieszPotential volume α ((Q : Set _).indicator f))
          (ENNReal.ofReal q_r) ∞ μ_w ≤
        ENNReal.ofReal ((c_n / α) * (n * p / (n - α * p)) * (2 * R) ^ α) *
          muckenhouptArConst volume r w ^ (1 / p) *
          (⨍⁻ x in (Q : Set _), ‖f x‖ₑ ^ p ∂ν) ^ (1 / p))
    {p r q_r : ℝ} (hp1 : 1 ≤ p) (hp_lt : p < n) (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (hqr : 1 / p - 1 / q_r = 1 / (n * r)) (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    {w : (Fin n → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w)
    (u : W1p volume (openCube c R) 1) :
    let Q := openCube c R
    let w_eucl := w ∘ WithLp.ofLp
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
    let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
    let K := muckenhouptArConst (volume : Measure (Fin n → ℝ)) r w
    let G := (⨍⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂ν) ^ (1 / p)
    let C₀ : ℝ := 2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) + 2 * (Real.sqrt n) ^ n * c_n
    0 < ν (Q : Set _) ∧ ν (Q : Set _) < ∞ ∧ p < q_r ∧
    (⨍⁻ x in (Q : Set _), ‖W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume‖ₑ
        ∂volume ≤ ENNReal.ofReal (2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) * R) * K ^ (1 / p) * G) ∧
    (∀ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b),
      let v := W1p.dyadicTruncation ENNReal.one_ne_top (W1p.abs ENNReal.one_ne_top
        (u - W1p.const (⨍ y in (Q : Set _), W1p.value u y ∂volume))) ha hab
      eLorentzNorm (fun x ↦ W1p.value v x - ⨍ y in (Q : Set _), W1p.value v y ∂volume)
          (ENNReal.ofReal q_r) ∞ μ_w ≤
        (ENNReal.ofReal (2 * (Real.sqrt n) ^ n * c_n * (p / (n - p)) * R) * K ^ (1 / p)) *
          (∫⁻ x in (Q : Set _), ‖W1p.gradient v x‖ₑ ^ p ∂μ_w) ^ (1 / p)) ∧
    ENNReal.ofReal (2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) * R) * K ^ (1 / p) * G +
        ENNReal.ofReal (2 * (Real.sqrt n) ^ n * c_n * (p / (n - p)) * R) * K ^ (1 / p) * G ≤
      ENNReal.ofReal (C₀ * (n / (n - p)) * R) * K ^ (1 / p) * G := by
  intro Q w_eucl ν μ_w K G C₀
  have hwe := hw.comp_ofLp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hqr_inv : 1 / q_r = 1 / p - 1 / (n * r) := by linarith
  have hqr_pos : 0 < q_r := one_div_pos.1 (by
    rw [hqr_inv, sub_pos]
    exact one_div_lt_one_div_of_lt hp0 (hp_lt.trans_le (le_mul_of_one_le_right hn_pos.le hr1)))
  have hpq : p < q_r := by
    rw [← one_div_lt_one_div hqr_pos hp0, hqr_inv]; exact sub_lt_self _ (by positivity)
  have hQ0 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) := by
    dsimp only [Q]; rw [volume_openCube c hR]; exact ENNReal.ofReal_pos.2 (by positivity)
  have hQtop : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) < ∞ :=
    (isBounded_openCube c R).measure_lt_top
  have hνQ0 : 0 < ν (Q : Set _) := lt_of_lt_of_le
    (withDensity_ball_pos hwe.aemeasurable (hwe.ae_pos_lt_top.mono fun _ h ↦ h.1)
      (measure_ball_pos volume _ hR)) (measure_mono (ball_subset_openCube c R))
  have hνQtop : ν (Q : Set _) < ∞ := by
    have : IsLocallyFiniteMeasure ν := hwe.isLocallyFiniteMeasure_withDensity
    exact (isBounded_openCube c R).measure_lt_top
  refine ⟨hνQ0, hνQtop, hpq, ?_, ?_, ?_⟩
  · have hpw := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex
      (convex_openCube c R) (isBounded_openCube c R) Subset.rfl hQ0.ne' u
    have hmeas_diff : AEStronglyMeasurable
        (fun x ↦ W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Q : Set _)) :=
      (Lp.aestronglyMeasurable (W1p.value u)).sub aestronglyMeasurable_const
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas_diff, Lp.eNorm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (W1p.gradient u)),
      finrank_euclideanSpace_fin] at hpw
    have hgrad_le : ∫⁻ y in (Q : Set _), ‖W1p.gradient u y‖ₑ ∂volume ≤
        (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) * (K ^ (1 / p) * G) := by
      have havg_g := setLAverage_openCube_enorm_le hp1 hr1 hrp c hR hw
        (fun y ↦ W1p.gradient u y)
      dsimp only at havg_g
      rwa [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hQ0.ne') (.inl hQtop.ne),
        mul_comm _ ((volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _))] at havg_g
    have hconst : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        diam (Q : Set (EuclideanSpace ℝ (Fin n))) ^ (n + 1) /
        volume.real (Q : Set (EuclideanSpace ℝ (Fin n))) ≤
        2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) * R := by
      have hvolQ : volume.real (Q : Set (EuclideanSpace ℝ (Fin n))) = (2 * R) ^ n := by
        dsimp only [Q]
        rw [measureReal_def, volume_openCube c hR, ENNReal.toReal_ofReal (by positivity)]
      rw [hvolQ]
      have hω := real_volume_ball_unit_le_two_pow n; have hd := diam_openCube_le c hR.le
      calc volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            diam (Q : Set (EuclideanSpace ℝ (Fin n))) ^ (n + 1) / (2 * R) ^ n
          ≤ 2 ^ n * (2 * Real.sqrt n * R) ^ (n + 1) / (2 * R) ^ n := by gcongr
        _ = 2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) * R := by
            rw [show 2 * Real.sqrt n * R = Real.sqrt n * (2 * R) by ring, mul_pow,
              pow_succ (2 * R) n]
            have h2R0 : (2 * R) ^ n ≠ 0 := pow_ne_zero n (by positivity)
            field_simp [h2R0]; ring
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hQ0.ne') (.inl hQtop.ne)]
    exact (hpw.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) hgrad_le)).trans_eq (by ring)
  · intro a b ha hab v
    have hsub : ∀ᵐ x ∂μ_w, ‖W1p.value v x - ⨍ y in (Q : Set _), W1p.value v y ∂volume‖ₑ ≤
        ENNReal.ofReal ((Real.sqrt n) ^ n / n) * rieszPotential volume 1
          ((Q : Set _).indicator (fun y ↦ ‖W1p.gradient v y‖ₑ)) x :=
      (normalized_withDensity_ac_restrict_openCube c R w_eucl).ae_le
        (W1p.ae_enorm_sub_setAverage_le_rieszPotential_openCube c hR ENNReal.one_ne_top v)
    let A : ℝ := (Real.sqrt n) ^ n / n
    have hA_pos : 0 < A := by positivity
    have hq0' : ENNReal.ofReal q_r ≠ 0 := (ENNReal.ofReal_pos.2 hqr_pos).ne'
    have hlor : eLorentzNorm (fun x ↦ W1p.value v x - ⨍ y in (Q : Set _), W1p.value v y ∂volume)
        (ENNReal.ofReal q_r) ∞ μ_w ≤ ENNReal.ofReal A * eLorentzNorm
        (TauCeti.rieszPotential volume 1 ((Q : Set _).indicator (fun y ↦ ‖W1p.gradient v y‖ₑ)))
        (ENNReal.ofReal q_r) ∞ μ_w := by
      rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0' ENNReal.ofReal_ne_top,
        eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0' ENNReal.ofReal_ne_top]
      simp_rw [ENNReal.mul_iSup]
      refine iSup₂_le fun t ht ↦ le_trans ?_ (le_iSup₂_of_le (t / A) (div_pos ht hA_pos) le_rfl)
      have hmeas : μ_w {x | ENNReal.ofReal t <
            ‖W1p.value v x - ⨍ y in (Q : Set _), W1p.value v y ∂volume‖ₑ} ≤
          μ_w {x | ENNReal.ofReal (t / A) <
            ‖TauCeti.rieszPotential volume 1
              ((Q : Set _).indicator (fun y ↦ ‖W1p.gradient v y‖ₑ)) x‖ₑ} := by
        refine measure_mono_ae (hsub.mono fun x hx hlt ↦ ?_)
        simp only [mem_ofPred_eq, eNorm_eq_self] at hlt ⊢
        rw [ENNReal.ofReal_div_of_pos hA_pos,
          ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.2 hA_pos).ne') (.inl ENNReal.ofReal_ne_top),
          mul_comm]
        exact hlt.trans_le hx
      rw [← mul_assoc, ← ENNReal.ofReal_mul hA_pos.le, mul_div_cancel₀ _ hA_pos.ne']
      exact mul_le_mul_right (ENNReal.rpow_le_rpow hmeas ENNReal.toReal_nonneg) _
    have hpot := hriesz (α := 1) (p := p) (r := r) (q_r := q_r) zero_lt_one
      (by exact_mod_cast (hp1.trans_lt hp_lt)) hp1 (by simpa using hp_lt) hr1 hrp
      (by simpa using hqr) c hR hw (fun y ↦ ‖W1p.gradient v y‖ₑ)
    simp only [eNorm_eq_self] at hpot
    refine hlor.trans ((mul_le_mul_right hpot _).trans_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      setLIntegral_normalized_openCube_eq c R w_eucl (fun x ↦ ‖W1p.gradient v x‖ₑ ^ p)]
    have hnp : (0 : ℝ) < n - p := sub_pos.2 hp_lt
    congr 2; dsimp only [A]; rw [Real.rpow_one]; field_simp
  · have hden_pos : 0 < n - p := sub_pos.2 hp_lt
    have hnp_ge1 : 1 ≤ n / (n - p) := (one_le_div hden_pos).2 (by linarith)
    have hp_le : p / (n - p) ≤ n / (n - p) := div_le_div_of_nonneg_right hp_lt.le hden_pos.le
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    calc 2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) * R +
          2 * (Real.sqrt n) ^ n * c_n * (p / (n - p)) * R
        ≤ (2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) * R) * (n / (n - p)) +
            2 * (Real.sqrt n) ^ n * c_n * (n / (n - p)) * R :=
          add_le_add (le_mul_of_one_le_right (by positivity) hnp_ge1) (by gcongr)
      _ = C₀ * (n / (n - p)) * R := by dsimp only [C₀]; ring

/-- **Weighted cube Lorentz `L^{q_r, p}` Poincaré--Sobolev inequality (`[CPZ Thm 2.3]` +
`[Claros25 Prop 4.4]`).** -/
theorem W1p.eLorentzNorm_sub_setAverage_openCube_le_of_muckenhoupt {n : ℕ} [NeZero n] :
    ∃ C_n : ℝ≥0, 0 < C_n ∧ ∀ {p r q_r : ℝ}, 1 ≤ p → p < n → 1 ≤ r → r ≤ p →
      1 / p - 1 / q_r = 1 / (n * r) → ∀ (c : Fin n → ℝ) {R : ℝ}, 0 < R →
      ∀ {w : (Fin n → ℝ) → ℝ≥0∞}, IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w →
      ∀ (u : W1p volume (openCube c R) 1),
      let Q := openCube c R
      let w_eucl := w ∘ WithLp.ofLp
      let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
      let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
      eLorentzNorm (fun x ↦ W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume)
          (ENNReal.ofReal q_r) (ENNReal.ofReal p) μ_w ≤
        ENNReal.ofReal (C_n * (q_r / p) ^ (1 / p) * (n / (n - p)) * R) *
          muckenhouptArConst volume r w ^ (1 / p) *
          (⨍⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂ν) ^ (1 / p) := by
  obtain ⟨c_n, hc_pos, hriesz⟩ := eLorentzNorm_rieszPotential_openCube_le.{0} (n := n)
  have hcn_pos : (0 : ℝ) < c_n := hc_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  let C₀ : ℝ := 16 * (2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) + 2 * (Real.sqrt n) ^ n * c_n)
  have hC₀_pos : 0 < C₀ := by positivity
  let C₀_nn : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
  refine ⟨C₀_nn, hC₀_pos, fun {p r q_r} hp1 hp_lt hr1 hrp hqr c R hR w hw u ↦ ?_⟩
  dsimp only
  obtain ⟨hνQ0, hνQtop, hpq, havg_pw, htrunc, hsum_le⟩ :=
    muckenhoupt_openCube_avg_and_trunc_le hriesz hp1 hp_lt hr1 hrp hqr c hR hw u
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q_r := hp0.trans hpq
  have hup := W1p.eLorentzNorm_sub_setAverage_openCube_le_of_truncation c hR hνQ0 hνQtop hp1 hpq u
    havg_pw htrunc
  simp_rw [setLIntegral_normalized_openCube_eq c R (w ∘ WithLp.ofLp)
    (fun x ↦ ‖W1p.gradient u x‖ₑ ^ p)] at hup
  refine hup.trans ((mul_le_mul_right hsum_le _).trans_eq ?_)
  have hC₀_coe : (C₀_nn : ℝ) = C₀ := rfl
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hC₀_coe]
  congr 3; dsimp only [C₀]; ring

/-- **Weighted cube strong `L^{q_r}` Poincaré--Sobolev inequality (`[LoristWagenaar Prop A.1]` +
`[Claros25 Prop 4.4]`).** -/
theorem W1p.eLpNorm_sub_setAverage_openCube_le_of_muckenhoupt {n : ℕ} [NeZero n] :
    ∃ C_n : ℝ≥0, 0 < C_n ∧ ∀ {p r q_r : ℝ}, 1 ≤ p → p < n → 1 ≤ r → r ≤ p →
      1 / p - 1 / q_r = 1 / (n * r) → ∀ (c : Fin n → ℝ) {R : ℝ}, 0 < R →
      ∀ {w : (Fin n → ℝ) → ℝ≥0∞}, IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w →
      ∀ (u : W1p volume (openCube c R) 1),
      let Q := openCube c R
      let w_eucl := w ∘ WithLp.ofLp
      let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
      let μ_w := (ν (Q : Set _))⁻¹ • ν.restrict (Q : Set _)
      (∫⁻ x in (Q : Set _), ‖W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume‖ₑ ^ q_r
          ∂μ_w) ^ (1 / q_r) ≤
        ENNReal.ofReal (C_n * (n / (n - p)) * R) * muckenhouptArConst volume r w ^ (1 / p) *
          (⨍⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂ν) ^ (1 / p) := by
  obtain ⟨c_n, hc_pos, hriesz⟩ := eLorentzNorm_rieszPotential_openCube_le.{0} (n := n)
  have hcn_pos : (0 : ℝ) < c_n := hc_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  let C₀ : ℝ := 16 * (2 ^ (n + 1) * (Real.sqrt n) ^ (n + 1) + 2 * (Real.sqrt n) ^ n * c_n)
  have hC₀_pos : 0 < C₀ := by positivity
  let C₀_nn : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
  refine ⟨C₀_nn, hC₀_pos, fun {p r q_r} hp1 hp_lt hr1 hrp hqr c R hR w hw u ↦ ?_⟩
  dsimp only
  obtain ⟨hνQ0, hνQtop, hpq, havg_pw, htrunc, hsum_le⟩ :=
    muckenhoupt_openCube_avg_and_trunc_le hriesz hp1 hp_lt hr1 hrp hqr c hR hw u
  have hup := W1p.eLpNorm_sub_setAverage_openCube_le_of_truncation c hR hνQ0 hνQtop hp1 hpq u
    havg_pw htrunc
  simp_rw [setLIntegral_normalized_openCube_eq c R (w ∘ WithLp.ofLp)
    (fun x ↦ ‖W1p.gradient u x‖ₑ ^ p)] at hup
  refine hup.trans ((mul_le_mul_right hsum_le _).trans_eq ?_)
  have hC₀_coe : (C₀_nn : ℝ) = C₀ := rfl
  rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num), hC₀_coe]
  congr 3; dsimp only [C₀]; ring

/-! ### Non-Vacuity and Sharpness Witnesses on Open Cubes -/

/-- **Positive non-vacuity witness on open cubes**: for every `n ≥ 1`, the coordinate projection
$u(x) = x_0$ on $Q(0, 1) \subset \mathbb{R}^n$ has strictly positive $L^q$-oscillation and
$L^p$-gradient average for all `p, q : ℝ`. -/
theorem W1p.exists_openCube_w11_pos_oscillation_and_gradient {n : ℕ} [NeZero n] (p q : ℝ) :
    let Q := openCube (0 : Fin n → ℝ) 1
    ∃ u : W1p volume Q 1,
      0 < (∫⁻ x in (Q : Set _), ‖W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y ∂volume‖ₑ ^ q
          ∂volume) ∧
        0 < (⨍⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂volume) := by
  intro Q
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj 0
  obtain ⟨u, hu_val', hu_grad'⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Q) (p := 1) (isBounded_openCube 0 1) ℓ
  have hu_val : (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Q : Set _)] ℓ :=
    hu_val'
  have hu_grad : (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Q : Set _)] fun _ ↦ (InnerProductSpace.toDual ℝ _).symm ℓ := hu_grad'
  have hQ0 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) := by
    dsimp only [Q]; rw [volume_openCube 0 zero_lt_one]; exact ENNReal.ofReal_pos.2 (by positivity)
  have hQtop : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) < ∞ :=
    (isBounded_openCube 0 1).measure_lt_top
  refine ⟨u, ?_, ?_⟩
  · have havg0 : ⨍ y in (Q : Set _), W1p.value u y ∂volume = 0 := by
      rw [average_congr hu_val, setAverage_eq]
      have hinv := integral_neg_eq_self ((Q : Set _).indicator ℓ) volume
      have hneg : (fun y ↦ (Q : Set _).indicator ℓ (-y)) =
          fun y ↦ -((Q : Set _).indicator ℓ y) := by
        ext y
        have hmem : (-y ∈ (Q : Set (EuclideanSpace ℝ (Fin n)))) ↔
            (y ∈ (Q : Set (EuclideanSpace ℝ (Fin n)))) := by
          rw [mem_openCube_iff_forall zero_lt_one, mem_openCube_iff_forall zero_lt_one]
          exact forall_congr' fun i ↦ by
            have hneg_i : (-y).ofLp i = -(y.ofLp i) := rfl
            rw [Pi.zero_apply, sub_zero, sub_zero, hneg_i, _root_.abs_neg]
        by_cases hy : y ∈ (Q : Set _)
        · simp [hy, hmem.2 hy]
        · simp [hy, mt hmem.1 hy]
      rw [hneg, integral_neg, integral_indicator Q.isOpen.measurableSet] at hinv
      rw [show ∫ y in (Q : Set _), ℓ y = 0 by linarith, smul_zero]
    rw [havg0]
    have hcongr : ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value u x - 0‖ₑ ^ q ∂volume =
        ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin n))), ‖x 0‖ₑ ^ q ∂volume :=
      setLIntegral_congr_fun_ae Q.isOpen.measurableSet
        ((ae_restrict_iff' Q.isOpen.measurableSet).1 hu_val |>.mono fun x hx hxQ ↦ by
          rw [sub_zero, hx hxQ]; rfl)
    rw [hcongr]
    let x₁ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 (0 : Fin n) (1 / 2 : ℝ)
    let U : Set (EuclideanSpace ℝ (Fin n)) := (Q : Set _) ∩ {x | 0 < |x 0|}
    have hUopen : IsOpen U := Q.isOpen.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin n)).continuous.abs)
    have hx₁ : x₁ ∈ U := by
      refine ⟨(mem_openCube_iff_forall zero_lt_one).2 fun i ↦ ?_, ?_⟩
      · rcases eq_or_ne i 0 with rfl | hi
        · simp [x₁]; norm_num
        · simp [x₁, hi]
      · simp [x₁]
    have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨x₁, hx₁⟩
    have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x 0‖ₑ ^ q)
        (volume.restrict (Q : Set _)) :=
      ((EuclideanSpace.proj (0 : Fin n)).continuous.aestronglyMeasurable.eNorm.pow_const q)
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have hae := (setLIntegral_eq_zero_iff' Q.isOpen.measurableSet hmeas).1 h0
    have hsub_null : U ⊆ {x : EuclideanSpace ℝ (Fin n) | ¬ (x ∈ (Q : Set _) → ‖x 0‖ₑ ^ q = 0)} := by
      intro x hxU hzx
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 (eNorm_ne_zero.2 (abs_pos.1 hxU.2)))
        eNorm_ne_top).ne' (hzx hxU.1)
    have hnull : volume U = 0 := measure_mono_null hsub_null (ae_iff.1 hae)
    exact hUpos.ne' hnull
  · have hdual_ne : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ ≠ 0 :=
      fun h0 ↦ by
        have h1 := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) h0
        simp only [LinearIsometryEquiv.apply_symm_apply, map_zero] at h1
        have h_zero : ℓ (EuclideanSpace.single 0 1) = 0 := by simp [h1]
        have h_one : ℓ (EuclideanSpace.single 0 1) = 1 := by simp [ℓ]
        linarith [h_zero, h_one]
    have hcongr : ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient u x‖ₑ ^ p ∂volume =
        ∫⁻ _ in (Q : Set (EuclideanSpace ℝ (Fin n))),
          ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ‖ₑ ^ p ∂volume :=
      setLIntegral_congr_fun_ae Q.isOpen.measurableSet
        ((ae_restrict_iff' Q.isOpen.measurableSet).1 hu_grad |>.mono fun x hx hxQ ↦ by
          rw [hx hxQ])
    rw [setLAverage_eq, hcongr, setLIntegral_const,
      ENNReal.mul_div_cancel_right hQ0.ne' hQtop.ne]
    exact ENNReal.rpow_pos (pos_iff_ne_zero.2 (eNorm_ne_zero.2 hdual_ne)) eNorm_ne_top

/-- **Negative sharpness witness (necessity of subtracting the cube average)**: on `Q(0, 1) ⊂ ℝⁿ`,
the constant Sobolev function `u ≡ 1` has zero weak gradient yet strictly positive `L^q` norm, so
no constant `C` satisfies the uncentered inequality without subtracting `u_Q`. -/
theorem W1p.not_exists_openCube_w11_without_mean {n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let Q := openCube (0 : Fin n → ℝ) 1
    ¬ ∃ C : ℝ≥0∞, ∀ u : W1p volume Q 1,
      (∫⁻ x in (Q : Set _), ‖W1p.value u x‖ₑ ^ q ∂volume) ^ (1 / q) ≤
        C * (⨍⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂volume) ^ (1 / p) := by
  intro Q ⟨C, hC⟩
  have hQ0 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) := by
    dsimp only [Q]; rw [volume_openCube 0 zero_lt_one]; exact ENNReal.ofReal_pos.2 (by positivity)
  set u : W1p volume Q 1 := W1p.const 1
  have hu := hC u
  have hgrad :
      ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient u x‖ₑ ^ p ∂volume = 0 := by
    rw [W1p.gradient_const]
    have h0 : ⇑(0 : Lp (EuclideanSpace ℝ (Fin n)) 1
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Q : Set _))) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Q : Set _)] 0 :=
      Lp.coeFn_zero _ _ _
    exact (setLIntegral_congr_fun_ae Q.isOpen.measurableSet
      ((ae_restrict_iff' Q.isOpen.measurableSet).1 h0 |>.mono fun x hx hxQ ↦ by
        rw [hx hxQ, Pi.zero_apply, eNorm_zero, ENNReal.zero_rpow_of_pos hp])).trans (by simp)
  have hrhs : C * (⨍⁻ x in (Q : Set _), ‖W1p.gradient u x‖ₑ ^ p ∂volume) ^ (1 / p) = 0 := by
    rw [setLAverage_eq, hgrad, ENNReal.zero_div, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
  have hval : ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.value u x‖ₑ ^ q ∂volume =
      volume (Q : Set (EuclideanSpace ℝ (Fin n))) := by
    have h1 : ⇑(W1p.value u) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Q : Set _)] fun _ ↦ (1 : ℝ) := by
      rw [W1p.value_const]; exact Lp.coeFn_const 1 _ (1 : ℝ)
    refine (setLIntegral_congr_fun_ae Q.isOpen.measurableSet
      ((ae_restrict_iff' Q.isOpen.measurableSet).1 h1 |>.mono fun x hx hxQ ↦ by
        rw [hx hxQ, eNorm_one, ENNReal.one_rpow])).trans ?_
    rw [setLIntegral_const, one_mul]
  rw [hrhs, hval, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hu
  rcases hu with ⟨h0, _⟩ | ⟨_, hneg⟩
  · exact hQ0.ne' h0
  · exact absurd hneg (not_lt.2 (by positivity))

end TruncationUpgrades

end TauCeti
