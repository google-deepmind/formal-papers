module

public import PaperLib.NumberTheory.Analytic.MollifiedZetaDetection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFourthMoment
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection

/-!
# Type II Mean-Value Bound for the Carlson–Ingham Zero-Density Estimate

This module proves the Type II large-values cardinality bound
`RiemannZeta.exists_carlson_type_II_card_le` used in the Carlson–Ingham zero-density theorem:
for `1`-separated zeros `ρ ∈ S₂` with `σ ≤ ρ.re ≤ 1` and `|ρ.im| ≤ T` at which the shifted
critical-line integral
`C_II * Real.log T * X^(1/2 - ρ.re) *`
`∫ v, ‖ζ(1/2 + i(ρ.im + v)) M_{X₀}(1/2 + i(ρ.im + v))‖ e^{-|v|}`
is at least `1/4`, the cardinality `#S₂` is bounded by
`C_II_card * T^((3 - 4*σ + 2*σ^2) / (2 - σ)) * (Real.log T)^6`.

## References

* Juan Manzur, Waleed Noor, *A Hardy-space operator acting on $ζ$-zeros*, arXiv:2610.03568
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Real Topology ArithmeticFunction ArithmeticFunction.Moebius
open Complex Filter MeasureTheory Set Finset

namespace RiemannZeta

private lemma carlson_type_II_exp_id {T σ : ℝ} (hT : 1 ≤ T)
    (_hlo : (1 / 2 : ℝ) ≤ σ) (hhi : σ ≤ 1) :
    0 ≤ (3 - 4 * σ + 2 * σ ^ 2) / (2 - σ) ∧
    T * (T ^ ((1 - σ) / (2 - σ))) ^ (2 * (1 / 2 - σ)) =
      T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) := by
  have hT_pos : 0 < T := by linarith
  have h2σ : 2 - σ ≠ 0 := by linarith
  have hnum_nn : 0 ≤ 3 - 4 * σ + 2 * σ ^ 2 := by nlinarith [sq_nonneg (σ - 1)]
  refine ⟨div_nonneg hnum_nn (by linarith), ?_⟩
  rw [← Real.rpow_mul hT_pos.le]
  conv_lhs => arg 1; rw [← Real.rpow_one T]
  rw [← Real.rpow_add hT_pos]
  congr 1; field_simp [h2σ]; ring

private lemma rpow_mul_exp_neg_le_general (A : ℝ) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ y : ℝ, 0 ≤ y → (1 + y) ^ A * Real.exp (-y) ≤ Ce := by
  set k : ℕ := Nat.ceil (max A 0)
  refine ⟨(2 : ℝ) ^ k * (1 + (k.factorial : ℝ)), by positivity, fun y hy ↦ ?_⟩
  have h1y_ge1 : (1 : ℝ) ≤ 1 + y := by linarith
  have hpow1 : (1 + y) ^ A ≤ (1 + y) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1y_ge1 ((le_max_left A 0).trans (Nat.le_ceil _))
  have hpow2 : (1 + y) ^ k ≤ (2 : ℝ) ^ k * (1 + y ^ k) := by
    rcases le_or_gt y 1 with hy1 | hy1
    · have : (1 + y) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      nlinarith [pow_nonneg hy k, pow_pos (by norm_num : (0 : ℝ) < 2) k]
    · have h1 : 1 + y ≤ 2 * y := by linarith
      have h2 : (1 + y) ^ k ≤ (2 * y) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      rw [mul_pow] at h2
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have hyk_exp : y ^ k ≤ (k.factorial : ℝ) * Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy (k + 1)
    have hterm : y ^ k / (k.factorial : ℝ) ≤ Real.exp y :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ y ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    simpa [mul_comm] using (div_le_iff₀ hfac).mp hterm
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
  calc (1 + y) ^ A ≤ (1 + y) ^ k := hpow1
    _ ≤ (2 : ℝ) ^ k * (1 + y ^ k) := hpow2
    _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) * Real.exp y) := by gcongr
    _ ≤ (2 : ℝ) ^ k * (1 * Real.exp y + (k.factorial : ℝ) * Real.exp y) := by
        gcongr; linarith
    _ = (2 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * Real.exp y := by ring

private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t ↦ f t ^ 2) volume a b)
    (hg : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun t ↦ f t * g t) volume a b) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  have hnonneg : ∀ r : ℝ,
      0 ≤ (∫ t in a..b, f t ^ 2) * r ^ 2 + 2 * (∫ t in a..b, f t * g t) * r +
        (∫ t in a..b, g t ^ 2) := by
    intro r
    have hpoly : (∫ t in a..b, f t ^ 2) * r ^ 2 + 2 * (∫ t in a..b, f t * g t) * r +
        (∫ t in a..b, g t ^ 2) = ∫ t in a..b, (f t * r + g t) ^ 2 := by
      have h1 : (fun t ↦ (f t * r + g t) ^ 2) =
          fun t ↦ f t ^ 2 * r ^ 2 + 2 * (f t * g t) * r + g t ^ 2 := by ext t; ring
      rw [h1,
        intervalIntegral.integral_add ((hf.mul_const _).add ((hfg.const_mul _).mul_const _)) hg,
        intervalIntegral.integral_add (hf.mul_const _) ((hfg.const_mul _).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
    rw [hpoly]
    exact intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, f t * g t
  set C := ∫ t in a..b, g t ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · rw [← hA0, zero_mul]
    by_contra hB0
    push Not at hB0
    have h := hnonneg (-(C + 1) / (2 * B))
    rw [← hA0, zero_mul, zero_add] at h
    have h2 : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by
      have hB_ne : B ≠ 0 := fun h ↦ by simp [h] at hB0
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB_ne
      field_simp [h2B]
    linarith
  · have h := hnonneg (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

private lemma sum_exp_neg_abs_sub_le_of_separated {S : Finset ℂ}
    (hsep : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|)
    {T : ℝ} (hbox : ∀ ρ ∈ S, |ρ.im| ≤ T) (t : ℝ) :
    ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ 4 := by
  set M_bd : ℝ := |t| + max T 0
  set K : ℕ := Nat.ceil M_bd + 4
  have hK_gt : ∀ ρ ∈ S, Int.natAbs (Int.floor |t - ρ.im|) < K := by
    intro ρ hρ
    have habs : |t - ρ.im| ≤ M_bd := by
      have := hbox ρ hρ
      calc |t - ρ.im| ≤ |t| + |ρ.im| := abs_sub _ _
        _ ≤ |t| + T := by linarith
        _ ≤ M_bd := by dsimp only [M_bd]; linarith [le_max_left T 0]
    have hfl_nn : 0 ≤ Int.floor |t - ρ.im| := Int.floor_nonneg.mpr (abs_nonneg _)
    have hfl_le : (Int.floor |t - ρ.im| : ℝ) ≤ (Nat.ceil M_bd : ℝ) :=
      (Int.floor_le _).trans (habs.trans (Nat.le_ceil M_bd))
    have hnat : Int.natAbs (Int.floor |t - ρ.im|) ≤ Nat.ceil M_bd := by
      have hcast : ((Int.natAbs (Int.floor |t - ρ.im|) : ℕ) : ℝ) = (Int.floor |t - ρ.im| : ℝ) := by
        rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hfl_nn]
      exact Nat.cast_le.mp (hcast ▸ hfl_le)
    dsimp only [K]; omega
  have hfib_le : ∀ k : ℕ, (S.filter fun ρ ↦ Int.floor |t - ρ.im| = (k : ℤ)).card ≤ 2 := by
    intro k
    by_contra hgt
    push Not at hgt
    obtain ⟨ρ₁, h1, ρ₂, h2, ρ₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    rw [Finset.mem_filter] at h1 h2 h3
    have hrange : ∀ ρ : ℂ, Int.floor |t - ρ.im| = (k : ℤ) →
        (k : ℝ) ≤ |t - ρ.im| ∧ |t - ρ.im| < (k : ℝ) + 1 := fun ρ hk ↦ by
      refine ⟨?_, ?_⟩
      · have := Int.floor_le |t - ρ.im|; rw [hk] at this; exact_mod_cast this
      · have := Int.lt_floor_add_one |t - ρ.im|; rw [hk] at this; exact_mod_cast this
    obtain ⟨h1_lo, h1_hi⟩ := hrange ρ₁ h1.2
    obtain ⟨h2_lo, h2_hi⟩ := hrange ρ₂ h2.2
    obtain ⟨h3_lo, h3_hi⟩ := hrange ρ₃ h3.2
    have hsame_sign : ∀ a b : ℝ, (k : ℝ) ≤ |a| → |a| < (k : ℝ) + 1 →
        (k : ℝ) ≤ |b| → |b| < (k : ℝ) + 1 → (0 ≤ a ↔ 0 ≤ b) → |a - b| < 1 := by
      intro a b ha1 ha2 hb1 hb2 hsg
      by_cases ha : 0 ≤ a
      · have hb : 0 ≤ b := hsg.mp ha
        rw [abs_of_nonneg ha] at ha1 ha2
        rw [abs_of_nonneg hb] at hb1 hb2
        rw [abs_lt]; constructor <;> linarith
      · push Not at ha
        have hb : b < 0 := lt_of_not_ge (fun hb ↦ by have := hsg.mpr hb; linarith)
        rw [abs_of_neg ha] at ha1 ha2
        rw [abs_of_neg hb] at hb1 hb2
        rw [abs_lt]; constructor <;> linarith
    by_cases hs1 : 0 ≤ t - ρ₁.im
    · by_cases hs2 : 0 ≤ t - ρ₂.im
      · have hdist := hsame_sign _ _ h1_lo h1_hi h2_lo h2_hi (iff_of_true hs1 hs2)
        have hdiff : ρ₁.im - ρ₂.im = (t - ρ₂.im) - (t - ρ₁.im) := by ring
        have := hsep ρ₁ h1.1 ρ₂ h2.1 h12
        rw [hdiff, abs_sub_comm] at this; linarith
      · by_cases hs3 : 0 ≤ t - ρ₃.im
        · have hdist := hsame_sign _ _ h1_lo h1_hi h3_lo h3_hi (iff_of_true hs1 hs3)
          have hdiff : ρ₁.im - ρ₃.im = (t - ρ₃.im) - (t - ρ₁.im) := by ring
          have := hsep ρ₁ h1.1 ρ₃ h3.1 h13
          rw [hdiff, abs_sub_comm] at this; linarith
        · have hdist := hsame_sign _ _ h2_lo h2_hi h3_lo h3_hi (iff_of_false hs2 hs3)
          have hdiff : ρ₂.im - ρ₃.im = (t - ρ₃.im) - (t - ρ₂.im) := by ring
          have := hsep ρ₂ h2.1 ρ₃ h3.1 h23
          rw [hdiff, abs_sub_comm] at this; linarith
    · by_cases hs2 : 0 ≤ t - ρ₂.im
      · by_cases hs3 : 0 ≤ t - ρ₃.im
        · have hdist := hsame_sign _ _ h2_lo h2_hi h3_lo h3_hi (iff_of_true hs2 hs3)
          have hdiff : ρ₂.im - ρ₃.im = (t - ρ₃.im) - (t - ρ₂.im) := by ring
          have := hsep ρ₂ h2.1 ρ₃ h3.1 h23
          rw [hdiff, abs_sub_comm] at this; linarith
        · have hdist := hsame_sign _ _ h1_lo h1_hi h3_lo h3_hi (iff_of_false hs1 hs3)
          have hdiff : ρ₁.im - ρ₃.im = (t - ρ₃.im) - (t - ρ₁.im) := by ring
          have := hsep ρ₁ h1.1 ρ₃ h3.1 h13
          rw [hdiff, abs_sub_comm] at this; linarith
      · have hdist := hsame_sign _ _ h1_lo h1_hi h2_lo h2_hi (iff_of_false hs1 hs2)
        have hdiff : ρ₁.im - ρ₂.im = (t - ρ₂.im) - (t - ρ₁.im) := by ring
        have := hsep ρ₁ h1.1 ρ₂ h2.1 h12
        rw [hdiff, abs_sub_comm] at this; linarith
  have hpart : ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) =
      ∑ k ∈ Finset.range K, ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor |t - ρ.im| = (k : ℤ)),
        Real.exp (-|t - ρ.im|) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext ρ; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hρ ↦ ⟨Int.natAbs (Int.floor |t - ρ.im|), hK_gt ρ hρ, hρ, ?_⟩, ?_⟩
      · exact (Int.natAbs_of_nonneg (Int.floor_nonneg.mpr (abs_nonneg _))).symm
      · rintro ⟨_, _, hρ, _⟩; exact hρ
    · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro ρ h1 h2
      rw [Finset.mem_filter] at h1 h2; omega
  calc ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)
      = ∑ k ∈ Finset.range K, ∑ ρ ∈ S.filter (fun ρ ↦ Int.floor |t - ρ.im| = (k : ℤ)),
          Real.exp (-|t - ρ.im|) := hpart
    _ ≤ ∑ k ∈ Finset.range K, ∑ _ρ ∈ S.filter (fun ρ ↦ Int.floor |t - ρ.im| = (k : ℤ)),
          Real.exp (-(k : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ρ hρ ↦ ?_
        rw [Finset.mem_filter] at hρ
        have hk_le : (k : ℝ) ≤ |t - ρ.im| := by
          have := Int.floor_le |t - ρ.im|; rw [hρ.2] at this; exact_mod_cast this
        exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ ∑ k ∈ Finset.range K, 2 * Real.exp (-(k : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((S.filter fun ρ ↦ Int.floor |t - ρ.im| = (k : ℤ)).card : ℝ) ≤ 2 := by
          exact_mod_cast hfib_le k
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = 2 * ∑ k ∈ Finset.range K, (Real.exp (-1)) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Real.exp_natCast_mul]; congr 2; ring
    _ ≤ 2 * 2 := by
        have he1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have hind : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
          intro N; induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ', pow_zero]
            simp_rw [pow_succ']
            rw [← Finset.mul_sum]
            linarith
        have hgeom : ∑ k ∈ Finset.range K, (Real.exp (-1)) ^ k ≤ 2 :=
          (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (Real.exp_pos _).le he1 k).trans (hind K)
        gcongr
    _ = 4 := by norm_num

private lemma mollifierDirichlet_eq_sum (X₀ : ℕ) (s : ℂ) :
    mollifierDirichlet X₀ s = ∑ m ∈ Finset.Icc 1 X₀, (μ m : ℂ) * (m : ℂ) ^ (-s) := rfl

private lemma continuous_mollifierDirichlet_line (X₀ : ℕ) :
    Continuous fun t : ℝ ↦ mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I) := by
  simp_rw [mollifierDirichlet_eq_sum]
  suffices hgen : ∀ S : Finset ℕ, (∀ m ∈ S, 1 ≤ m) →
      Continuous fun t : ℝ ↦
        ∑ m ∈ S, (μ m : ℂ) * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) from
    hgen (Finset.Icc 1 X₀) fun m hm ↦ (Finset.mem_Icc.mp hm).1
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simpa using continuous_const
  | insert m S hmS ih =>
    intro hpos
    simp_rw [Finset.sum_insert hmS]
    refine Continuous.add (Continuous.mul continuous_const ?_)
      (ih fun k hk ↦ hpos k (Finset.mem_insert_of_mem hk))
    have hm1 : 1 ≤ m := hpos m (Finset.mem_insert_self m S)
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact Continuous.const_cpow (by fun_prop) (Or.inl hm0)

private lemma integral_exp_neg_abs_le_two :
    ∫ v : ℝ, Real.exp (-1 * |v|) ≤ 2 := by
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_exp_neg_abs_mul zero_lt_one) tendsto_neg_atTop_atBot tendsto_id
  refine le_of_tendsto hlim (Eventually.of_forall fun R ↦ ?_)
  dsimp only [id_eq]
  by_cases hR : 0 ≤ R
  · have heq : ∫ v in (-R)..R, Real.exp (-1 * |v|) = 2 * (1 - Real.exp (-R)) := by
      have h1a : ∫ v in (-R)..0, Real.exp (-1 * |v|) = ∫ v in (-R)..0, Real.exp v := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hv
        rw [abs_of_nonpos hv.2]; ring_nf
      have h1b : ∫ v in (0 : ℝ)..R, Real.exp (-1 * |v|) = ∫ v in (0 : ℝ)..R, Real.exp (-v) := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le hR] at hv
        rw [abs_of_nonneg hv.1]; ring_nf
      have h1 : ∫ v in (-R)..R, Real.exp (-1 * |v|) =
          (∫ v in (-R)..0, Real.exp v) + ∫ v in (0 : ℝ)..R, Real.exp (-v) := by
        rw [← h1a, ← h1b]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
      have h2 : ∫ v in (0 : ℝ)..R, Real.exp (-v) = Real.exp 0 - Real.exp (-R) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun v : ℝ ↦ Real.exp v) (a := 0) (b := R)
        rw [neg_zero, integral_exp] at hcomp; exact hcomp
      rw [h1, integral_exp, h2, Real.exp_zero]; ring
    rw [heq]; linarith [Real.exp_pos (-R)]
  · push Not at hR
    rw [intervalIntegral.integral_symm R (-R)]
    have hnonneg : 0 ≤ ∫ v in R..(-R), Real.exp (-1 * |v|) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
    linarith

private lemma sum_intervalIntegral_eq {ι : Type*} (S : Finset ι)
    (F : ι → ℝ → ℝ) (a b : ℝ) (hF : ∀ i ∈ S, IntervalIntegrable (F i) volume a b) :
    ∑ i ∈ S, ∫ t in a..b, F i t = ∫ t in a..b, ∑ i ∈ S, F i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hiS ih =>
    rw [Finset.sum_insert hiS, ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]
    simp_rw [Finset.sum_insert hiS]
    refine (intervalIntegral.integral_add (hF i (Finset.mem_insert_self i S)) ?_).symm
    have hsum := IntervalIntegrable.sum S fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    convert hsum using 1
    ext t
    exact (Finset.sum_apply t S F).symm

private lemma carlson_type_II_algebra {T σ C_II K_main K_tail I_exp1 X G2 cardS : ℝ}
    (hT : 3 ≤ T) (hlogT : 200 ≤ Real.log T)
    (hσ_lo : (1 / 2 : ℝ) ≤ σ) (_hσ_hi : σ ≤ 1)
    (hC_II : 0 < C_II) (_hK_main : 0 ≤ K_main) (_hK_tail : 0 ≤ K_tail)
    (_hI_nn : 0 ≤ I_exp1) (hI_le : I_exp1 ≤ 2) (hG2_nn : 0 ≤ G2) (_hcard_nn : 0 ≤ cardS)
    (hX_gt1 : 1 < X) (hX_pow2 : (X ^ (1 / 2 - σ)) ^ 2 = X ^ (2 * (1 / 2 - σ)))
    (hid3 : T * X ^ (2 * (1 / 2 - σ)) = T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)))
    (hG2_bd : G2 ≤ K_main * T * (Real.log T) ^ 4)
    (hS_le_3T : cardS ≤ 3 * T)
    (hsum_all : cardS / 16 ≤
      2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 *
        (2 * I_exp1 * (4 * G2) + cardS * K_tail ^ 2)) :
    cardS ≤ (16 * (32 * C_II ^ 2 * K_main + 6 * C_II ^ 2 * K_tail ^ 2)) *
      T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 6 := by
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := by linarith
  have hX_le1 : X ^ (2 * (1 / 2 - σ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX_gt1.le (by linarith)
  have hlog2 : (1 : ℝ) ≤ (Real.log T) ^ 2 := by nlinarith
  have hlog4_ge1 : (1 : ℝ) ≤ (Real.log T) ^ 4 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ ((Real.log T) ^ 2) ^ 2 := pow_le_pow_left₀ zero_le_one hlog2 2
      _ = (Real.log T) ^ 4 := by ring
  have hI2 : I_exp1 / 2 ≤ 1 := by linarith
  have hterm1 : 2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 * (2 * I_exp1 * (4 * G2)) ≤
      (32 * C_II ^ 2 * K_main) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 6 := by
    have h1 : 2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 * (2 * I_exp1 * (4 * G2)) =
        (32 * C_II ^ 2 * (I_exp1 / 2)) * (Real.log T) ^ 2 * (X ^ (2 * (1 / 2 - σ)) * G2) := by
      rw [mul_pow, mul_pow, hX_pow2]; ring
    rw [h1]
    calc (32 * C_II ^ 2 * (I_exp1 / 2)) * (Real.log T) ^ 2 * (X ^ (2 * (1 / 2 - σ)) * G2)
        ≤ (32 * C_II ^ 2 * 1) * (Real.log T) ^ 2 *
            (X ^ (2 * (1 / 2 - σ)) * (K_main * T * (Real.log T) ^ 4)) := by gcongr
      _ = (32 * C_II ^ 2 * K_main) * (T * X ^ (2 * (1 / 2 - σ))) * (Real.log T) ^ 6 := by ring
      _ = (32 * C_II ^ 2 * K_main) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
            (Real.log T) ^ 6 := by rw [hid3]
  have hterm2 : 2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 * (cardS * K_tail ^ 2) ≤
      (6 * C_II ^ 2 * K_tail ^ 2) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 6 := by
    have h1 : 2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 * (cardS * K_tail ^ 2) =
        (6 * C_II ^ 2 * K_tail ^ 2) * (Real.log T) ^ 2 *
          (X ^ (2 * (1 / 2 - σ)) * (cardS / 3)) := by
      rw [mul_pow, mul_pow, hX_pow2]; ring
    rw [h1]
    have hXS : X ^ (2 * (1 / 2 - σ)) * (cardS / 3) ≤
        T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 4 := by
      calc X ^ (2 * (1 / 2 - σ)) * (cardS / 3)
          ≤ X ^ (2 * (1 / 2 - σ)) * T := by gcongr; linarith
        _ = T * X ^ (2 * (1 / 2 - σ)) := by ring
        _ = T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * 1 := by rw [hid3, mul_one]
        _ ≤ T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 4 :=
            mul_le_mul_of_nonneg_left hlog4_ge1 (Real.rpow_nonneg hT_pos.le _)
    calc (6 * C_II ^ 2 * K_tail ^ 2) * (Real.log T) ^ 2 * (X ^ (2 * (1 / 2 - σ)) * (cardS / 3))
        ≤ (6 * C_II ^ 2 * K_tail ^ 2) * (Real.log T) ^ 2 *
            (T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 4) := by gcongr
      _ = (6 * C_II ^ 2 * K_tail ^ 2) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
            (Real.log T) ^ 6 := by ring
  have hsum_bd : cardS / 16 ≤ (32 * C_II ^ 2 * K_main + 6 * C_II ^ 2 * K_tail ^ 2) *
      T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 6 := by
    calc cardS / 16
        ≤ 2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 * (2 * I_exp1 * (4 * G2)) +
            2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 * (cardS * K_tail ^ 2) := by
          linarith
      _ ≤ (32 * C_II ^ 2 * K_main) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 6 +
            (6 * C_II ^ 2 * K_tail ^ 2) * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) *
              (Real.log T) ^ 6 := add_le_add hterm1 hterm2
      _ = (32 * C_II ^ 2 * K_main + 6 * C_II ^ 2 * K_tail ^ 2) *
            T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 6 := by ring
  linarith

private lemma integral_mollifiedZeta_sq_le {C4 T : ℝ} {X₀ : ℕ}
    (hC4 : 0 < C4) (hT_pos : 0 < T) (hT_ge3 : (3 : ℝ) ≤ T) (hlogT_ge : (200 : ℝ) ≤ Real.log T)
    (hX₀1 : 1 ≤ X₀) (hX₀_T13 : (X₀ : ℝ) ≤ T ^ (1 / 3 : ℝ))
    (hζ4 : ∀ T₀ : ℝ, 2 ≤ T₀ →
      ∫ t in (-T₀)..T₀, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C4 * T₀ * (Real.log T₀) ^ 4) :
    ∫ t in (-3 * T)..(3 * T),
      (‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ *
        ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖) ^ 2 ≤
      Real.sqrt (48 * C4 * 640) * T * (Real.log T) ^ 4 := by
  have hlogT_pos : 0 < Real.log T := by linarith
  have hζ_cont : Continuous fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hne : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun t : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
      (by fun_prop : Continuous fun t : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).continuousAt
  have hM_cont : Continuous fun t : ℝ ↦ ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ :=
    (continuous_mollifierDirichlet_line X₀).norm
  have hcs := intervalIntegral_mul_sq_le (a := -3 * T) (b := 3 * T) (by linarith)
    (f := fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 2)
    (g := fun t : ℝ ↦ ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 2)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hprod_g2 : (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 2 *
      ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 2) =
      fun t : ℝ ↦ (‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ *
        ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖) ^ 2 := by
    ext t; ring
  have hpow4_1 : (fun t : ℝ ↦ (‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 2) ^ 2) =
      fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4 := by
    ext t; ring
  have hpow4_2 : (fun t : ℝ ↦ (‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 2) ^ 2) =
      fun t : ℝ ↦ ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4 := by
    ext t; ring
  rw [hprod_g2, hpow4_1, hpow4_2] at hcs
  have hζ_4 : ∫ t in (-3 * T)..(3 * T), ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4 ≤
      C4 * (3 * T) * (Real.log (3 * T)) ^ 4 := by
    have h1 := hζ4 (3 * T) (by linarith)
    rw [← neg_mul] at h1
    simpa using h1
  have hM_4 : ∫ t in (-3 * T)..(3 * T), ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4 ≤
      10 * (3 * T + (X₀ : ℝ) ^ 2) * (1 + Real.log ((X₀ : ℝ) ^ 2)) ^ 4 := by
    have h1 := integral_norm_mollifierDirichlet_pow_four_le hX₀1 (by linarith : (1 : ℝ) ≤ 3 * T)
    rwa [← neg_mul] at h1
  have hlog3T_nn : 0 ≤ Real.log (3 * T) := Real.log_nonneg (by linarith)
  have hlog3T : Real.log (3 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) hT_pos.ne']
    have : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hζ_4' : ∫ t in (-3 * T)..(3 * T), ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4 ≤
      (48 * C4) * T * (Real.log T) ^ 4 := by
    calc ∫ t in (-3 * T)..(3 * T), ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4
        ≤ C4 * (3 * T) * (Real.log (3 * T)) ^ 4 := hζ_4
      _ ≤ C4 * (3 * T) * (2 * Real.log T) ^ 4 := by gcongr
      _ = (48 * C4) * T * (Real.log T) ^ 4 := by ring
  have hX₀sq_le : (X₀ : ℝ) ^ 2 ≤ T := by
    calc (X₀ : ℝ) ^ 2 ≤ (T ^ (1 / 3 : ℝ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hX₀_T13 2
      _ = T ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = T := Real.rpow_one T
  have hM_4' : ∫ t in (-3 * T)..(3 * T), ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4 ≤
      640 * T * (Real.log T) ^ 4 := by
    have hTX : 3 * T + (X₀ : ℝ) ^ 2 ≤ 4 * T := by linarith
    have hX₀sq_ge1 : (1 : ℝ) ≤ (X₀ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hX₀1)
    have hlogX_nn : 0 ≤ 1 + Real.log ((X₀ : ℝ) ^ 2) := by
      have := Real.log_nonneg hX₀sq_ge1; linarith
    have hlogX : 1 + Real.log ((X₀ : ℝ) ^ 2) ≤ 2 * Real.log T := by
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (X₀ : ℝ) ^ 2) hX₀sq_le
      linarith
    calc ∫ t in (-3 * T)..(3 * T), ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4
        ≤ 10 * (3 * T + (X₀ : ℝ) ^ 2) * (1 + Real.log ((X₀ : ℝ) ^ 2)) ^ 4 := hM_4
      _ ≤ 10 * (4 * T) * (2 * Real.log T) ^ 4 := by gcongr
      _ = 640 * T * (Real.log T) ^ 4 := by ring
  have hsq_tot : (∫ t in (-3 * T)..(3 * T),
      (‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ *
        ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖) ^ 2) ^ 2 ≤
      (Real.sqrt (48 * C4 * 640) * T * (Real.log T) ^ 4) ^ 2 := by
    have h1 : (Real.sqrt (48 * C4 * 640) * T * (Real.log T) ^ 4) ^ 2 =
        ((48 * C4) * T * (Real.log T) ^ 4) * (640 * T * (Real.log T) ^ 4) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h1]
    exact hcs.trans (mul_le_mul hζ_4' hM_4'
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity) (by positivity))
  exact (abs_le_of_sq_le_sq' hsq_tot (by positivity)).2

private lemma tail_integral_mollifiedZeta_le {Cζ A Ce Ce_t T t₀ : ℝ} {X₀ : ℕ}
    (hCζ : 0 < Cζ) (hA : 0 ≤ A) (hCe : 0 < Ce) (hCe_t : 0 < Ce_t)
    (hT_pos : 0 < T) (hT_ge3 : (3 : ℝ) ≤ T) (ht₀ : |t₀| ≤ T) (hX₀_T : (X₀ : ℝ) ≤ T)
    (hζ_st : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Cζ * (1 + |s.im|) ^ A)
    (he_rpow : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ A * Real.exp (-y) ≤ Ce)
    (he_tail : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ (A + 1) * Real.exp (-y) ≤ Ce_t) :
    ∫ v in ({v : ℝ | 2 * T < |v|}),
      (‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ *
        ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖) * Real.exp (-|v|) ≤
      Cζ * (2 : ℝ) ^ A * Ce * ((8 : ℝ) ^ (A + 1) * Ce_t) *
        ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * |v|) := by
  have hpt_tail : ∀ v : ℝ,
      ({v : ℝ | 2 * T < |v|}).indicator
        (fun v ↦ (‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ *
          ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖) *
          Real.exp (-|v|)) v ≤
        (Cζ * (2 : ℝ) ^ A * Ce * ((8 : ℝ) ^ (A + 1) * Ce_t)) *
          Real.exp (-(1 / 4 : ℝ) * |v|) := by
    intro v
    by_cases hv : 2 * T < |v|
    · rw [Set.indicator_of_mem (show v ∈ {v : ℝ | 2 * T < |v|} from hv)]
      have him1 : 1 ≤ |(((1 / 2 : ℝ) : ℂ) + ((t₀ + v : ℝ) : ℂ) * I).im| := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        have h1 := abs_sub_abs_le_abs_sub v (-t₀)
        rw [sub_neg_eq_add, abs_neg, add_comm] at h1
        linarith
      have him_le : 1 + |t₀ + v| ≤ 2 * T * (1 + |v|) := by
        have h1 : |t₀ + v| ≤ T + |v| := (abs_add_le _ _).trans (by linarith)
        nlinarith
      have hζ_v : ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ≤
          Cζ * ((2 * T) ^ A * (1 + |v|) ^ A) := by
        have h1 := hζ_st ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)
          (by simp) (by simp; norm_num) him1
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add] at h1
        have h2 : (1 + |t₀ + v|) ^ A ≤ (2 * T * (1 + |v|)) ^ A :=
          Real.rpow_le_rpow (by positivity) him_le hA
        rw [Real.mul_rpow (by positivity) (by positivity)] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hCζ.le)
      have hM_v := norm_mollifierDirichlet_le_two_sqrt (X₀ := X₀)
        (s := ((1 / 2 : ℝ) : ℂ) + ((t₀ + v : ℝ) : ℂ) * I) (by simp)
      have hexp_split : Real.exp (-|v|) =
          Real.exp (-|v| / 4) * Real.exp (-(1 / 2 : ℝ) * |v|) * Real.exp (-(1 / 4 : ℝ) * |v|) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hexp_quarter : Real.exp (-|v| / 4) ≤ Real.exp (-T / 4) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_half : (1 + |v|) ^ A * Real.exp (-(1 / 2 : ℝ) * |v|) ≤ (2 : ℝ) ^ A * Ce := by
        have h1 : 1 + |v| ≤ 2 * (1 + (1 / 2 : ℝ) * |v|) := by linarith [abs_nonneg v]
        have h2 : (1 + |v|) ^ A ≤ (2 : ℝ) ^ A * (1 + (1 / 2 : ℝ) * |v|) ^ A := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) h1 hA
        have h3 := he_rpow ((1 / 2 : ℝ) * |v|) (by positivity)
        have hneg : -(1 / 2 * |v|) = -(1 / 2 : ℝ) * |v| := by ring
        rw [hneg] at h3
        calc (1 + |v|) ^ A * Real.exp (-(1 / 2 : ℝ) * |v|)
            ≤ ((2 : ℝ) ^ A * (1 + (1 / 2 : ℝ) * |v|) ^ A) * Real.exp (-(1 / 2 : ℝ) * |v|) := by
              gcongr
          _ = (2 : ℝ) ^ A * ((1 + (1 / 2 : ℝ) * |v|) ^ A * Real.exp (-(1 / 2 : ℝ) * |v|)) := by
              ring
          _ ≤ (2 : ℝ) ^ A * Ce := by gcongr
      have hT_part : (2 * T) ^ A * (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-T / 4) ≤
          (8 : ℝ) ^ (A + 1) * Ce_t := by
        have hX₀_sq : (X₀ : ℝ) ≤ T ^ 2 := by nlinarith
        have hsqrt : Real.sqrt (X₀ : ℝ) ≤ T :=
          (Real.sqrt_le_sqrt hX₀_sq).trans (by rw [Real.sqrt_sq hT_pos.le])
        have hTpow : (2 * T) ^ A * (2 * T) ≤ (8 : ℝ) ^ (A + 1) * (1 + T / 4) ^ (A + 1) := by
          calc (2 * T) ^ A * (2 * T)
              = (2 * T) ^ (A + 1) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
            _ ≤ (8 * (1 + T / 4)) ^ (A + 1) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
            _ = (8 : ℝ) ^ (A + 1) * (1 + T / 4) ^ (A + 1) :=
                Real.mul_rpow (by positivity) (by positivity)
        have ht := he_tail (T / 4) (by positivity)
        have hneg : -(T / 4) = -T / 4 := by ring
        rw [hneg] at ht
        calc (2 * T) ^ A * (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-T / 4)
            ≤ (2 * T) ^ A * (2 * T) * Real.exp (-T / 4) := by gcongr
          _ ≤ ((8 : ℝ) ^ (A + 1) * (1 + T / 4) ^ (A + 1)) * Real.exp (-T / 4) := by gcongr
          _ = (8 : ℝ) ^ (A + 1) * ((1 + T / 4) ^ (A + 1) * Real.exp (-T / 4)) := by ring
          _ ≤ (8 : ℝ) ^ (A + 1) * Ce_t := by gcongr
      calc (‖riemannZeta _‖ * ‖mollifierDirichlet X₀ _‖) * Real.exp (-|v|)
          ≤ (Cζ * ((2 * T) ^ A * (1 + |v|) ^ A)) * (2 * Real.sqrt (X₀ : ℝ)) *
              (Real.exp (-|v| / 4) * Real.exp (-(1 / 2 : ℝ) * |v|) *
                Real.exp (-(1 / 4 : ℝ) * |v|)) := by
            rw [hexp_split]; gcongr
        _ ≤ (Cζ * ((2 * T) ^ A * (1 + |v|) ^ A)) * (2 * Real.sqrt (X₀ : ℝ)) *
              (Real.exp (-T / 4) * Real.exp (-(1 / 2 : ℝ) * |v|) *
                Real.exp (-(1 / 4 : ℝ) * |v|)) := by gcongr
        _ = Cζ * ((2 * T) ^ A * (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-T / 4)) *
              ((1 + |v|) ^ A * Real.exp (-(1 / 2 : ℝ) * |v|)) *
              Real.exp (-(1 / 4 : ℝ) * |v|) := by ring
        _ ≤ Cζ * ((8 : ℝ) ^ (A + 1) * Ce_t) * ((2 : ℝ) ^ A * Ce) *
              Real.exp (-(1 / 4 : ℝ) * |v|) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | 2 * T < |v|} from hv)]; positivity
  have hmeas : MeasurableSet ({v : ℝ | 2 * T < |v|}) :=
    isOpen_lt continuous_const continuous_abs |>.measurableSet
  rw [← MeasureTheory.integral_indicator hmeas]
  refine (MeasureTheory.integral_mono_of_nonneg
    (Eventually.of_forall fun v ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) v)
    ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
    (Eventually.of_forall hpt_tail)).trans ?_
  rw [MeasureTheory.integral_const_mul]

/-- Type II large-values cardinality bound for the shifted critical-line integral of
`ζ(1/2 + it) M_{X₀}(1/2 + it)`. -/
theorem exists_carlson_type_II_card_le (C_II : ℝ) (hC_II : 0 < C_II) :
    ∃ C_II_card : ℝ, 0 < C_II_card ∧
      ∀ T σ : ℝ, Real.exp 200 ≤ T →
        (1 / 2 + 1 / Real.log T : ℝ) < σ → σ < 1 - 10 / Real.log T →
        let X : ℝ := T ^ ((1 - σ) / (2 - σ))
        let X₀ : ℕ := Nat.floor X
        ∀ S₂ : Finset ℂ,
          (∀ ρ₁ ∈ S₂, ∀ ρ₂ ∈ S₂, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
          (∀ ρ ∈ S₂, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
          (∀ ρ ∈ S₂, (1 / 4 : ℝ) ≤
            C_II * Real.log T * X ^ (1 / 2 - ρ.re) *
              ∫ v : ℝ,
                ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I) *
                  mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
                Real.exp (-|v|)) →
          (S₂.card : ℝ) ≤
            C_II_card * T ^ ((3 - 4 * σ + 2 * σ ^ 2) / (2 - σ)) * (Real.log T) ^ 6 := by
  obtain ⟨C4, hC4, hζ4⟩ := exists_integral_norm_riemannZeta_pow_four_le
  obtain ⟨Cζ, A, hCζ, hA, hζ_st⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) 3
  obtain ⟨Ce, hCe, he_rpow⟩ := rpow_mul_exp_neg_le_general A
  obtain ⟨Ce_t, hCe_t, he_tail⟩ := rpow_mul_exp_neg_le_general (A + 1)
  set I_exp1 : ℝ := ∫ v : ℝ, Real.exp (-1 * |v|)
  set I_exp4 : ℝ := ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * |v|)
  have hI_exp1_nn : 0 ≤ I_exp1 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hI_exp4_nn : 0 ≤ I_exp4 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set K_tail : ℝ :=
    Cζ * (2 : ℝ) ^ A * Ce * ((8 : ℝ) ^ (A + 1) * Ce_t) * I_exp4
  set K_main : ℝ := Real.sqrt (48 * C4 * 640)
  refine ⟨16 * (32 * C_II ^ 2 * K_main + 6 * C_II ^ 2 * K_tail ^ 2), by positivity, ?_⟩
  intro T σ hT hσ_lo hσ_hi X X₀ S₂ hsep hbox hII
  obtain ⟨hX_pos, hX_ge16, _, hX_T, hX₀1, _, hX₀_T13, hX₀_T, _, _⟩ :=
    carlson_scale_bounds hT hσ_lo hσ_hi
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hT_ge3 : (3 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : (200 : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by linarith
  have hσ_lo' : (1 / 2 : ℝ) ≤ σ := by have := div_pos zero_lt_one hlogT_pos; linarith
  have hσ_hi' : σ ≤ 1 := by have := div_pos (by norm_num : (0 : ℝ) < 10) hlogT_pos; linarith
  let g : ℝ → ℝ := fun t ↦
    ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ *
      ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖
  have hg_cont : Continuous g := by
    refine Continuous.mul (Continuous.norm ?_)
      (Continuous.norm (continuous_mollifierDirichlet_line X₀))
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun t : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
      (by fun_prop : Continuous fun t : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).continuousAt
  have hrow_sq : ∀ ρ ∈ S₂,
      (1 / 16 : ℝ) ≤
        2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 *
          (2 * I_exp1 * (∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|)) +
            K_tail ^ 2) := by
    intro ρ hρ
    obtain ⟨hρ_re, _, hρ_im⟩ := hbox ρ hρ
    have hX_re : X ^ (1 / 2 - ρ.re) ≤ X ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h14 := hII ρ hρ
    simp_rw [norm_mul] at h14
    have hint_dom : Integrable (fun v : ℝ ↦ g (ρ.im + v) * Real.exp (-|v|)) volume := by
      refine ((integrable_norm_riemannZeta_half_mul_exp ρ.im).const_mul
        (2 * Real.sqrt (X₀ : ℝ))).mono'
        ((hg_cont.comp (continuous_const.add continuous_id)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [g]
      have hM := norm_mollifierDirichlet_le_two_sqrt (X₀ := X₀)
        (s := ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I) (by simp)
      calc ‖riemannZeta _‖ * ‖mollifierDirichlet X₀ _‖ * Real.exp (-|v|)
          ≤ ‖riemannZeta _‖ * (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-|v|) := by gcongr
        _ = 2 * Real.sqrt (X₀ : ℝ) * (‖riemannZeta _‖ * Real.exp (-|v|)) := by ring
    have hsplit_int : ∫ v : ℝ, g (ρ.im + v) * Real.exp (-|v|) =
        (∫ v in (-2 * T)..(2 * T), g (ρ.im + v) * Real.exp (-|v|)) +
          ∫ v in ({v : ℝ | 2 * T < |v|}), g (ρ.im + v) * Real.exp (-|v|) := by
      have hcomp : ({v : ℝ | 2 * T < |v|}) = (Set.Icc (-2 * T) (2 * T))ᶜ := by
        ext v
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
        change 2 * T < |v| ↔ v < -2 * T ∨ 2 * T < v
        constructor
        · intro hv; rcases lt_abs.mp hv with h | h
          · exact Or.inr h
          · exact Or.inl (by linarith)
        · intro hv; apply lt_abs.mpr; rcases hv with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl h
      have hfull := MeasureTheory.integral_add_compl
        (measurableSet_Icc (a := -2 * T) (b := 2 * T)) hint_dom
      rw [← hcomp] at hfull
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      exact hfull.symm
    have htail_le : ∫ v in ({v : ℝ | 2 * T < |v|}), g (ρ.im + v) * Real.exp (-|v|) ≤ K_tail :=
      tail_integral_mollifiedZeta_le hCζ hA hCe hCe_t hT_pos hT_ge3 hρ_im hX₀_T
        hζ_st he_rpow he_tail
    have hmain_sq :
        (∫ v in (-2 * T)..(2 * T), g (ρ.im + v) * Real.exp (-|v|)) ^ 2 ≤
          2 * I_exp1 * ∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|) := by
      have hcs := intervalIntegral_mul_sq_le (a := -2 * T) (b := 2 * T) (by linarith)
        (f := fun v ↦ g (ρ.im + v) * Real.exp (-|v| / 2))
        (g := fun v ↦ Real.exp (-|v| / 2))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hprod_eq : (fun v : ℝ ↦ g (ρ.im + v) * Real.exp (-|v| / 2) * Real.exp (-|v| / 2)) =
          fun v ↦ g (ρ.im + v) * Real.exp (-|v|) := by
        ext v; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hsq1 : (fun v : ℝ ↦ (g (ρ.im + v) * Real.exp (-|v| / 2)) ^ 2) =
          fun v ↦ g (ρ.im + v) ^ 2 * Real.exp (-|v|) := by
        ext v; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      have hsq2 : (fun v : ℝ ↦ (Real.exp (-|v| / 2)) ^ 2) = fun v ↦ Real.exp (-1 * |v|) := by
        ext v; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [hprod_eq, hsq1, hsq2] at hcs
      have hexp1_le : ∫ v in (-2 * T)..(2 * T), Real.exp (-1 * |v|) ≤ 2 * I_exp1 := by
        have h1 : ∫ v in (-2 * T)..(2 * T), Real.exp (-1 * |v|) ≤ I_exp1 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact MeasureTheory.setIntegral_le_integral
            (integrable_exp_neg_abs_mul zero_lt_one)
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        linarith
      have hshift_var : ∫ v in (-2 * T)..(2 * T), g (ρ.im + v) ^ 2 * Real.exp (-|v|) ≤
          ∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|) := by
        obtain ⟨hρ_lo, hρ_hi⟩ := abs_le.mp hρ_im
        have hcomp := intervalIntegral.integral_comp_add_left
          (f := fun t : ℝ ↦ g t ^ 2 * Real.exp (-|t - ρ.im|)) ρ.im (a := -2 * T) (b := 2 * T)
        simp only [add_sub_cancel_left] at hcomp
        rw [hcomp, intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.setIntegral_mono_set
          (Continuous.integrableOn_Ioc (by fun_prop))
          (Eventually.of_forall fun _ ↦ by positivity)
          (MeasureTheory.ae_of_all _ fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have h1_nn : 0 ≤ ∫ v in (-2 * T)..(2 * T), g (ρ.im + v) ^ 2 * Real.exp (-|v|) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
      calc (∫ v in (-2 * T)..(2 * T), g (ρ.im + v) * Real.exp (-|v|)) ^ 2
          ≤ (∫ v in (-2 * T)..(2 * T), g (ρ.im + v) ^ 2 * Real.exp (-|v|)) *
              (∫ v in (-2 * T)..(2 * T), Real.exp (-1 * |v|)) := hcs
        _ ≤ (∫ v in (-2 * T)..(2 * T), g (ρ.im + v) ^ 2 * Real.exp (-|v|)) * (2 * I_exp1) := by
            gcongr
        _ = (2 * I_exp1) * ∫ v in (-2 * T)..(2 * T), g (ρ.im + v) ^ 2 * Real.exp (-|v|) := by ring
        _ ≤ (2 * I_exp1) * ∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|) := by
            gcongr
    set M := C_II * Real.log T * X ^ (1 / 2 - σ)
    have hM_nn : 0 ≤ M := by positivity
    have h14' : 1 / 4 ≤ M * (∫ v : ℝ, g (ρ.im + v) * Real.exp (-|v|)) := by
      have hM_le : C_II * Real.log T * X ^ (1 / 2 - ρ.re) ≤ M := by dsimp only [M]; gcongr
      calc 1 / 4 ≤ C_II * Real.log T * X ^ (1 / 2 - ρ.re) *
              ∫ v : ℝ, g (ρ.im + v) * Real.exp (-|v|) := h14
        _ ≤ M * ∫ v : ℝ, g (ρ.im + v) * Real.exp (-|v|) :=
            mul_le_mul_of_nonneg_right hM_le (integral_nonneg fun _ ↦ by positivity)
    have h16 : (1 / 16 : ℝ) ≤
        (M * ((∫ v in (-2 * T)..(2 * T), g (ρ.im + v) * Real.exp (-|v|)) +
          ∫ v in ({v : ℝ | 2 * T < |v|}), g (ρ.im + v) * Real.exp (-|v|))) ^ 2 := by
      rw [← hsplit_int]; nlinarith
    have hab_sq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
      nlinarith [sq_nonneg (a - b)]
    have htail_nn : 0 ≤ ∫ v in ({v : ℝ | 2 * T < |v|}), g (ρ.im + v) * Real.exp (-|v|) :=
      integral_nonneg fun _ ↦ by positivity
    have htail_sq : (∫ v in ({v : ℝ | 2 * T < |v|}), g (ρ.im + v) * Real.exp (-|v|)) ^ 2 ≤
        K_tail ^ 2 := pow_le_pow_left₀ htail_nn htail_le 2
    calc (1 / 16 : ℝ)
        ≤ M ^ 2 * ((∫ v in (-2 * T)..(2 * T), g (ρ.im + v) * Real.exp (-|v|)) +
            ∫ v in ({v : ℝ | 2 * T < |v|}), g (ρ.im + v) * Real.exp (-|v|)) ^ 2 := by
          rw [← mul_pow]; exact h16
      _ ≤ M ^ 2 * (2 * ((∫ v in (-2 * T)..(2 * T), g (ρ.im + v) * Real.exp (-|v|)) ^ 2 +
            (∫ v in ({v : ℝ | 2 * T < |v|}), g (ρ.im + v) * Real.exp (-|v|)) ^ 2)) := by
          gcongr; exact hab_sq _ _
      _ ≤ M ^ 2 * (2 * (2 * I_exp1 *
            (∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|)) + K_tail ^ 2)) := by
          gcongr
      _ = 2 * M ^ 2 * (2 * I_exp1 *
            (∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|)) + K_tail ^ 2) := by ring
  have hg2_bound : ∫ t in (-3 * T)..(3 * T), g t ^ 2 ≤ K_main * T * (Real.log T) ^ 4 :=
    integral_mollifiedZeta_sq_le hC4 hT_pos hT_ge3 hlogT_ge hX₀1 hX₀_T13 hζ4
  have hsum_int :
      ∑ ρ ∈ S₂, ∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|) ≤
        4 * ∫ t in (-3 * T)..(3 * T), g t ^ 2 := by
    rw [sum_intervalIntegral_eq S₂ _ (-3 * T) (3 * T)
        (fun ρ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ ?_
    rw [← Finset.mul_sum, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (sum_exp_neg_abs_sub_le_of_separated hsep (fun ρ hρ ↦ (hbox ρ hρ).2.2) t)
      (sq_nonneg _)
  have hsum_all :
      (S₂.card : ℝ) / 16 ≤
        2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 *
          (2 * I_exp1 * (4 * ∫ t in (-3 * T)..(3 * T), g t ^ 2) + (S₂.card : ℝ) * K_tail ^ 2) := by
    calc (S₂.card : ℝ) / 16
        = ∑ _ρ ∈ S₂, (1 / 16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ ρ ∈ S₂, 2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 *
            (2 * I_exp1 * (∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|)) +
              K_tail ^ 2) := Finset.sum_le_sum hrow_sq
      _ = 2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 *
            (2 * I_exp1 *
              (∑ ρ ∈ S₂, ∫ t in (-3 * T)..(3 * T), g t ^ 2 * Real.exp (-|t - ρ.im|)) +
              (S₂.card : ℝ) * K_tail ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (C_II * Real.log T * X ^ (1 / 2 - σ)) ^ 2 *
            (2 * I_exp1 * (4 * ∫ t in (-3 * T)..(3 * T), g t ^ 2) +
              (S₂.card : ℝ) * K_tail ^ 2) := by gcongr
  have hS2_le_3T : (S₂.card : ℝ) ≤ 3 * T := by
    have hinj : Set.InjOn (fun ρ : ℂ ↦ Int.floor ρ.im) (S₂ : Set ℂ) := by
      intro ρ₁ hρ₁ ρ₂ hρ₂ hfl
      dsimp only at hfl
      by_contra hne
      have h1 := Int.floor_le ρ₁.im; have h2 := Int.lt_floor_add_one ρ₁.im
      have h3 := Int.floor_le ρ₂.im; have h4 := Int.lt_floor_add_one ρ₂.im
      rw [hfl] at h1 h2
      have hdiff : |ρ₁.im - ρ₂.im| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [hsep ρ₁ hρ₁ ρ₂ hρ₂ hne]
    have hsub : S₂.image (fun ρ : ℂ ↦ Int.floor ρ.im) ⊆
        Finset.Icc (Int.floor (-T)) (Int.floor T) := by
      intro m hm
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hm
      have him := abs_le.mp (hbox ρ hρ).2.2
      exact Finset.mem_Icc.mpr ⟨Int.floor_mono him.1, Int.floor_mono him.2⟩
    have hcard1 : S₂.card ≤ (Finset.Icc (Int.floor (-T)) (Int.floor T)).card :=
      (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
    rw [Int.card_Icc] at hcard1
    have hfl_T : (Int.floor T : ℝ) ≤ T := Int.floor_le T
    have hfl_nT : -T - 1 < (Int.floor (-T) : ℝ) := Int.sub_one_lt_floor (-T)
    have hcast1 : (S₂.card : ℝ) ≤ ((Int.floor T + 1 - Int.floor (-T)).toNat : ℝ) := by
      exact_mod_cast hcard1
    have hnn : 0 ≤ Int.floor T + 1 - Int.floor (-T) := by
      have : Int.floor (-T) ≤ Int.floor T := Int.floor_mono (by linarith)
      omega
    have h1 : (((Int.floor T + 1 - Int.floor (-T)).toNat : ℤ) : ℝ) =
        ((Int.floor T + 1 - Int.floor (-T) : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [Int.cast_natCast] at h1
    rw [h1] at hcast1
    push_cast at hcast1; linarith
  have hX_pow2 : (X ^ (1 / 2 - σ)) ^ 2 = X ^ (2 * (1 / 2 - σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
  exact carlson_type_II_algebra hT_ge3 hlogT_ge hσ_lo' hσ_hi' hC_II
    (by positivity) (by positivity) hI_exp1_nn integral_exp_neg_abs_le_two
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _) (by linarith) hX_pow2
    (carlson_type_II_exp_id (by linarith) hσ_lo' hσ_hi').2
    hg2_bound hS2_le_3T hsum_all

end RiemannZeta
