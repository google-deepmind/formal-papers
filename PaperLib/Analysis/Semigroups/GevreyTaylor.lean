module

public import PaperLib.Analysis.Semigroups.GevreyClassExt
public import PaperLib.Analysis.Semigroups.GevreyContour

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# S. W. Taylor's Gevrey Semigroup Criterion on Complex Banach Spaces

This module proves S. W. Taylor's (1989) imaginary-axis resolvent decay criterion for Gevrey
regularity of strongly continuous semigroups on arbitrary complex Banach spaces under standard
Lean axioms (S. W. Taylor, Ph.D. Thesis, Chapter 5, University of Minnesota, 1989; S. Chen and
R. Triggiani, *Proc. Amer. Math. Soc.* 110 (1990), 401–415; Z. Liu and S. Zheng, *Semigroups
Associated with Dissipative Systems*, Chapman & Hall/CRC, 1999): if `S` is a complex-linear
`C₀`-semigroup on a complex Banach space `X` whose generator `A = S.complexGenerator hS` satisfies
`‖R(i b, A)‖ ≤ C₀ / |b| ^ μ` for `|b| ≥ B₀` with `0 < μ < 1`, then `S` is of Gevrey class `δ` on
`(0, ∞)` for every `δ > 1 / μ`.

## Main declarations

* `StronglyContinuousSemigroup.isGevrey_of_resolvent_imag_decay` — S. W. Taylor's theorem on
  arbitrary complex Banach spaces (`0 < μ < 1`, `1 / μ < δ`).
* `StronglyContinuousSemigroup.isGevrey_of_isBoundedUnder_resolvent_imag` —
  `Filter.IsBoundedUnder` formulation along `Filter.cocompact ℝ` when `σ(A) ∩ i ℝ = ∅`.
* `StronglyContinuousSemigroup.isGevrey_of_limsup_resolvent_imag` — asymptotic `limsup < ⊤`
  formulation along `Filter.cocompact ℝ` when `σ(A) ∩ i ℝ = ∅`.
* `lp.sublinearDampedDiagSemigroup`, `lp.sublinearDampedDiagSemigroup_apply`,
  `lp.sublinearDampedDiagSemigroup_isComplexLinear`,
  `lp.sublinearDampedDiagSemigroup_resolvent_imag`,
  `lp.sublinearDampedDiagSemigroup_isGevrey` — concrete infinite-dimensional contraction semigroup
  on `ℓ^2(ℕ, ℂ)` with eigenvalues `-(n + 1) ^ μ + i (n + 1)` (`0 < μ < 1`) inhabiting Taylor's
  hypotheses.

## References

* Matteo Caggio, Filippo Dell'Oro, *Gevrey regularity for the Euler-Bernoulli beam equation with
  localized structural damping*, arXiv:2212.07110 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Semigroups
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology lp

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### 1. Elementary Factorial and Stretched-Exponential Estimates -/

section FactorialEstimates

private lemma pow_div_exp_le_factorial : ∀ n : ℕ, ((n : ℝ) / Real.exp 1) ^ n ≤ n.factorial
  | 0 => by simp
  | n + 1 => by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using div_le_one_of_le₀ (Real.one_le_exp zero_le_one) (Real.exp_pos 1).le
    · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 :=
        (pow_le_pow_left₀ (by positivity)
          ((Real.add_one_le_exp (1 / (n : ℝ))).trans_eq' (add_comm _ _)) n).trans_eq
          (by rw [← Real.exp_natCast_mul, mul_one_div_cancel hnp.ne'])
      have hstep : (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) =
          (((n + 1 : ℕ) : ℝ) / Real.exp 1) *
            ((1 + 1 / (n : ℝ)) ^ n * ((n : ℝ) / Real.exp 1) ^ n) := by
        rw [pow_succ', ← mul_pow]; congr 2; push_cast
        have := hnp.ne'; have := (Real.exp_pos 1).ne'; field_simp
      rw [hstep, Nat.factorial_succ, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 (pow_div_exp_le_factorial n)
        (by positivity) (Real.exp_pos 1).le) (by positivity)).trans_eq
        (by have := (Real.exp_pos 1).ne'; field_simp)

private lemma pow_mul_exp_neg_two_mul_rpow_le {μ a s : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hs : 1 ≤ s) (n : ℕ) :
    s ^ n * Real.exp (-2 * a * s ^ μ) ≤
      (((Nat.floor ((n : ℝ) / μ) + 1).factorial : ℝ) / a ^ (Nat.floor ((n : ℝ) / μ) + 1)) *
        Real.exp (-a * s ^ μ) := by
  set k : ℕ := Nat.floor ((n : ℝ) / μ) + 1; have hsp : 0 < s := zero_lt_one.trans_le hs
  have hpow : s ^ n ≤ (s ^ μ) ^ k := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_natCast (s ^ μ) k, ← Real.rpow_mul hsp.le]
    exact Real.rpow_le_rpow_of_exponent_le hs
      (by linarith [(div_lt_iff₀ hμ).mp (by exact_mod_cast Nat.lt_floor_add_one ((n : ℝ) / μ))])
  have hexp := Real.pow_div_factorial_le_exp (x := a * s ^ μ)
    (mul_nonneg ha.le (Real.rpow_nonneg hsp.le μ)) k; rw [mul_pow] at hexp
  have hsmu : (s ^ μ) ^ k ≤ ((k.factorial : ℝ) / a ^ k) * Real.exp (a * s ^ μ) :=
    ((le_div_iff₀' (pow_pos ha k)).mpr
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (hpow.trans hsmu) (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

private lemma exists_pos_forall_le_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ M > (0 : ℝ), ∀ n : ℕ, u n ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1 + ∑ m ∈ Finset.range N, |u m|,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (hN n hn).le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · linarith [(le_abs_self (u n)).trans (Finset.single_le_sum (f := fun m ↦ |u m|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn))]

private lemma exists_gevrey_factorial_majorants {μ δ a Λ Z₀ θ : ℝ} (hμ : 0 < μ)
    (hδ : 1 / μ < δ) (ha : 0 < a) (hΛ : 0 < Λ) (hZ₀ : 0 < Z₀) (hθ : 0 < θ) :
    ∃ M > (0 : ℝ), ∀ n : ℕ, Z₀ ^ n ≤ M * θ ^ n * (n.factorial : ℝ) ^ δ ∧
      Λ ^ n * (((Nat.floor ((n : ℝ) / μ) + 1).factorial : ℝ) /
        a ^ (Nat.floor ((n : ℝ) / μ) + 1)) ≤ M * θ ^ n * (n.factorial : ℝ) ^ δ := by
  have hδp : 0 < δ := (one_div_pos.mpr hμ).trans hδ
  set c₃ : ℝ := θ / Real.exp δ; have hc₃p : 0 < c₃ := div_pos hθ (Real.exp_pos δ)
  have hden_ge : ∀ n : ℕ, 1 ≤ n → (c₃ * (n : ℝ) ^ δ) ^ n ≤ θ ^ n * (n.factorial : ℝ) ^ δ := by
    intro n _; have hfac := Real.rpow_le_rpow (by positivity) (pow_div_exp_le_factorial n) hδp.le
    rw [← Real.rpow_natCast ((n : ℝ) / Real.exp 1) n, ← Real.rpow_mul (by positivity),
      mul_comm (n : ℝ) δ, Real.rpow_mul (by positivity), Real.rpow_natCast,
      Real.div_rpow (Nat.cast_nonneg n) (Real.exp_pos 1).le, ← Real.exp_mul 1 δ, one_mul] at hfac
    exact (by dsimp only [c₃]; rw [mul_pow, div_pow, div_pow]; ring :
      (c₃ * (n : ℝ) ^ δ) ^ n = θ ^ n * ((n : ℝ) ^ δ / Real.exp δ) ^ n) ▸
        mul_le_mul_of_nonneg_left hfac (by positivity)
  have h_maj : ∀ {u : ℕ → ℝ} {B K α : ℝ}, 0 ≤ B → 0 < K → 0 < α →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ u n ∧
        u n ≤ B * (K * (n : ℝ) ^ (-α)) ^ n * (θ ^ n * (n.factorial : ℝ) ^ δ)) →
      ∃ M > (0 : ℝ), ∀ n : ℕ, u n ≤ M * θ ^ n * (n.factorial : ℝ) ^ δ := by
    intro u B K α hB hK hα hu
    have htend : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
      ((by simpa [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul K :
        Tendsto (fun x : ℝ ↦ K * x ^ (-α)) atTop (𝓝 0))).comp tendsto_natCast_atTop_atTop
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hhalf : Tendsto (fun n : ℕ ↦ B * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul B
    have hdp : ∀ n : ℕ, 0 < θ ^ n * (n.factorial : ℝ) ^ δ := fun n ↦
      mul_pos (pow_pos hθ n) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) δ)
    obtain ⟨M, hMp, hM⟩ := exists_pos_forall_le_of_tendsto_zero (squeeze_zero_norm'
      (eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ by
        obtain ⟨hu_nn, hu_le⟩ := hu n ((le_max_right N₀ 1).trans hn)
        rw [Real.norm_of_nonneg (div_nonneg hu_nn (hdp n).le)]
        exact ((div_le_iff₀ (hdp n)).mpr hu_le).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (hN₀ n ((le_max_left N₀ 1).trans hn)).le n) hB)⟩)
      hhalf)
    exact ⟨M, hMp, fun n ↦ ((div_le_iff₀ (hdp n)).mp (hM n)).trans_eq (mul_assoc _ _ _).symm⟩
  have hu₁ := h_maj (u := fun n ↦ Z₀ ^ n) (B := 1) (K := Z₀ / c₃) (α := δ) zero_le_one
    (div_pos hZ₀ hc₃p) hδp fun n hn1 ↦ by
      have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hid : ((Z₀ / c₃) * (n : ℝ) ^ (-δ)) * (c₃ * (n : ℝ) ^ δ) = Z₀ := by
        rw [Real.rpow_neg hnp.le]
        have := (Real.rpow_pos_of_pos hnp δ).ne'; have := hc₃p.ne'; field_simp
      refine ⟨by positivity, ?_⟩
      calc Z₀ ^ n = 1 * ((Z₀ / c₃ * (n : ℝ) ^ (-δ)) ^ n * (c₃ * (n : ℝ) ^ δ) ^ n) := by
            rw [one_mul, ← mul_pow, hid]
        _ ≤ 1 * (Z₀ / c₃ * (n : ℝ) ^ (-δ)) ^ n * (θ ^ n * (n.factorial : ℝ) ^ δ) := by
            rw [mul_assoc]; gcongr; exact hden_ge n hn1
  set M₀ : ℝ := 1 / μ + 1; set A₁ : ℝ := max a⁻¹ 1
  set C₂ : ℝ := 2 * Λ * A₁ ^ (1 / μ) * M₀ ^ (1 / μ)
  have hu₂ := h_maj (u := fun n ↦ Λ ^ n * (((Nat.floor ((n : ℝ) / μ) + 1).factorial : ℝ) /
      a ^ (Nat.floor ((n : ℝ) / μ) + 1))) (B := M₀ * A₁) (K := C₂ / c₃) (α := δ - 1 / μ)
    (by positivity) (div_pos (by positivity) hc₃p) (sub_pos.mpr hδ) fun n hn1 ↦ by
      have hng1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; have hnp : (0 : ℝ) < n := by positivity
      set k : ℕ := Nat.floor ((n : ℝ) / μ) + 1
      have hka : (k : ℝ) ≤ (n : ℝ) / μ + 1 := by
        dsimp only [k]; push_cast; gcongr; exact Nat.floor_le (by positivity)
      have hkm : (k : ℝ) ≤ M₀ * (n : ℝ) := by
        dsimp only [M₀]; rw [add_mul, one_div_mul_eq_div, one_mul]; linarith
      have hk2 : (k.factorial : ℝ) ≤ (M₀ * (n : ℝ)) ^ ((n : ℝ) / μ + 1) :=
        ((by exact_mod_cast Nat.factorial_le_pow k : (k.factorial : ℝ) ≤ (k : ℝ) ^ k).trans
          ((Real.rpow_natCast (k : ℝ) k).symm ▸ Real.rpow_le_rpow (Nat.cast_nonneg k) hkm
            (Nat.cast_nonneg k))).trans (Real.rpow_le_rpow_of_exponent_le
          (one_le_mul_of_one_le_of_one_le
            (by dsimp only [M₀]; linarith [one_div_pos.mpr hμ]) hng1) hka)
      have hk3 : (M₀ * (n : ℝ)) ^ ((n : ℝ) / μ + 1) =
          (M₀ * (n : ℝ)) * (M₀ ^ (1 / μ) * (n : ℝ) ^ (1 / μ)) ^ n := by
        rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm (M₀ * (n : ℝ)), div_eq_mul_inv,
          ← one_div, mul_comm (n : ℝ) (1 / μ), Real.rpow_mul (by positivity), Real.rpow_natCast,
          Real.mul_rpow (by positivity) (by positivity)]
      have hfac_k : (k.factorial : ℝ) ≤
          (M₀ * (2 : ℝ) ^ n) * (M₀ ^ (1 / μ) * (n : ℝ) ^ (1 / μ)) ^ n :=
        hk2.trans (hk3 ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) (by positivity)) (by positivity))
      have ha_k : a⁻¹ ^ k ≤ A₁ * (A₁ ^ (1 / μ)) ^ n :=
        ((pow_le_pow_left₀ (by positivity) (le_max_left a⁻¹ 1) k).trans
          ((Real.rpow_natCast A₁ k).symm ▸ Real.rpow_le_rpow_of_exponent_le
            (le_max_right a⁻¹ 1) hka)).trans_eq (by
              rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm (A₁ ^ _),
                show (n : ℝ) / μ = (1 / μ) * (n : ℝ) by ring, Real.rpow_mul (by positivity),
                Real.rpow_natCast])
      have hnum_le : Λ ^ n * ((k.factorial : ℝ) / a ^ k) ≤
          (M₀ * A₁) * (C₂ * (n : ℝ) ^ (1 / μ)) ^ n := by
        rw [div_eq_mul_inv, ← inv_pow]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hfac_k ha_k (by positivity) (by positivity))
          (by positivity)).trans_eq (by
            dsimp only [C₂]; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring)
      have hid2 : C₂ * (n : ℝ) ^ (1 / μ) =
          ((C₂ / c₃) * (n : ℝ) ^ (-(δ - 1 / μ))) * (c₃ * (n : ℝ) ^ δ) := by
        rw [show -(δ - 1 / μ) = 1 / μ - δ by ring, Real.rpow_sub hnp]
        have := (Real.rpow_pos_of_pos hnp δ).ne'; have := hc₃p.ne'; field_simp
      refine ⟨by positivity, hnum_le.trans ?_⟩; rw [hid2, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hden_ge n hn1) (by positivity)
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hu₁; obtain ⟨M₂, _, hM₂⟩ := hu₂
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁_pos, fun n ↦ ⟨(hM₁ n).trans ?_, (hM₂ n).trans ?_⟩⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

end FactorialEstimates

private lemma integral_Ioi_cexp_neg_mul {w : ℂ} (hw : 0 < w.re) :
    ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-(w * (τ : ℂ))) = w⁻¹ := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  let f : ℝ → ℂ := fun τ ↦ -w⁻¹ * Complex.exp (-(w * (τ : ℂ)))
  have hd : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivAt f (Complex.exp (-(w * (τ : ℂ)))) τ := fun τ _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(w * (s : ℂ))))
        (Complex.exp (-(w * (τ : ℂ))) * (-w)) τ :=
      (((hasDerivAt_id τ).ofReal_comp.const_mul w).neg).cexp.congr_deriv (by simp)
    exact (hexp.const_mul (-w⁻¹)).congr_deriv (by field_simp [hw_ne])
  have hint : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(w * (τ : ℂ)))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hw) 0).mono'
      ((by fun_prop : Continuous fun τ : ℝ ↦
        Complex.exp (-(w * (τ : ℂ)))).continuousOn.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ _ ↦ by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [neg_mul]))
  have hlim : Tendsto (fun τ : ℝ ↦ ‖w⁻¹‖ * Real.exp (-w.re * τ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hw))).const_mul ‖w⁻¹‖
  refine (integral_Ioi_of_hasDerivAt_of_tendsto' hd hint (squeeze_zero_norm (fun τ ↦ ?_)
    hlim)).trans (by simp [f])
  dsimp only [f]; rw [norm_mul, norm_neg, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp [neg_mul])) (norm_nonneg _)


/-! ### 2. S. W. Taylor's Gevrey Semigroup Criterion on Complex Banach Spaces -/

section TaylorGevreyCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **S. W. Taylor's Gevrey Semigroup Criterion** (Taylor 1989; Chen–Triggiani 1990;
Liu–Zheng 1999): let `S` be a complex-linear `C₀`-semigroup on a complex Banach space `X` with
complex generator `A = S.complexGenerator hS`. If `0 < μ < 1` and there exist `B₀ ≥ 1` and `C₀ > 0`
such that every `i b` with `|b| ≥ B₀` lies in `A.resolventSet` and satisfies
`‖R(i b, A)‖ ≤ C₀ / |b| ^ μ`, then `S` is of Gevrey class `δ` on `(0, ∞)` for every `δ > 1 / μ`. -/
theorem isGevrey_of_resolvent_imag_decay (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {μ δ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hdecay : ∃ B₀ ≥ (1 : ℝ), ∃ C₀ > (0 : ℝ), ∀ b : ℝ, B₀ ≤ |b| →
      (b : ℂ) * Complex.I ∈ (S.complexGenerator hS).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((b : ℂ) * Complex.I)‖ ≤ C₀ / |b| ^ μ)
    (hδ : 1 / μ < δ) :
    S.IsGevrey δ := by
  obtain ⟨B₀, hB₀_ge, C₀, hC₀_pos, hres_im⟩ := hdecay
  obtain ⟨hcd, hbd⟩ := S.contDiffOn_and_iteratedDeriv_bound_of_resolvent_imag_decay
    hS hμ₀ hμ₁ hB₀_ge hC₀_pos hres_im
  rw [S.isGevrey_iff_complexLinearOperator hS δ]
  refine ⟨(one_lt_one_div hμ₀ hμ₁).trans hδ, hcd, fun K hK hKsub θ hθ ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ ht ↦ absurd ht (Set.notMem_empty _)⟩
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := hK.exists_isMinOn hKne continuousOn_id
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := hK.exists_isMaxOn hKne continuousOn_id
  have ht_min_pos : 0 < t_min := hKsub ht_min_mem
  have ht_min_max : t_min ≤ t_max := ht_min_le ht_max_mem
  obtain ⟨C_comp, C_tail, Z₀, K_tail, a, hC_comp, hC_tail, hZ₀, hK_tail, ha, hbound⟩ :=
    hbd ht_min_pos ht_min_max
  obtain ⟨M_gev, hM_gev_pos, hM_gev⟩ :=
    exists_gevrey_factorial_majorants hμ₀ hδ ha hK_tail hZ₀ hθ
  refine ⟨(C_comp + C_tail + 1) * M_gev, by positivity, fun t ht n ↦ ?_⟩
  have h1 := hbound t ⟨ht_min_le ht, ht_max_ge ht⟩ n
  have hg1 := mul_le_mul_of_nonneg_left (hM_gev n).1 hC_comp
  have hg2 := mul_le_mul_of_nonneg_left (hM_gev n).2 hC_tail
  have hg3 : 0 ≤ M_gev * θ ^ n * (n.factorial : ℝ) ^ δ := by positivity
  linarith

/-- **S. W. Taylor's Gevrey Semigroup Criterion (`IsBoundedUnder` form)**: on a complex Banach
space `X`, if `σ(A) ∩ i ℝ = ∅` and `b ↦ |b| ^ μ * ‖R(i b, A)‖` is eventually bounded along
`Filter.cocompact ℝ` with `0 < μ < 1`, then `S` is of Gevrey class `δ` for every `δ > 1 / μ`. -/
theorem isGevrey_of_isBoundedUnder_resolvent_imag (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {μ δ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hspec : ∀ b : ℝ, (b : ℂ) * Complex.I ∉ (S.complexGenerator hS).spectrum)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) (Filter.cocompact ℝ)
      (fun b : ℝ ↦ |b| ^ μ * ‖LinearPMap.resolvent (S.complexGenerator hS) ((b : ℂ) * Complex.I)‖))
    (hδ : 1 / μ < δ) :
    S.IsGevrey δ := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨K_c, hKc_comp, hKc_out⟩ := Filter.hasBasis_cocompact.eventually_iff.mp hC
  obtain ⟨R, hR⟩ := hKc_comp.isBounded.subset_closedBall 0
  set B₀ : ℝ := max R 1 + 1; set C₀ : ℝ := max C 1
  refine S.isGevrey_of_resolvent_imag_decay hS hμ₀ hμ₁
    ⟨B₀, by dsimp only [B₀]; linarith [le_max_right R 1],
      C₀, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun b hb ↦ ?_⟩ hδ
  have hnot : b ∉ K_c := fun hmem_c ↦ by
    have hle := hR hmem_c; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
    dsimp only [B₀] at hb; linarith [le_max_left R 1]
  have hb_pos : 0 < |b| ^ μ :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le (by dsimp only [B₀]; positivity) hb) μ
  exact ⟨by simpa [LinearPMap.mem_spectrum_iff] using hspec b,
    (le_div_iff₀' hb_pos).mpr ((hKc_out hnot).trans (le_max_left C 1))⟩

/-- **S. W. Taylor's Gevrey Semigroup Criterion (`limsup < ⊤` form)**: on a complex Banach space
`X`, if `σ(A) ∩ i ℝ = ∅` and
`Filter.limsup (fun b ↦ ENNReal.ofReal (|b| ^ μ * ‖R(i b, A)‖)) (Filter.cocompact ℝ) < ⊤` with
`0 < μ < 1`, then `S` is of Gevrey class `δ` for every `δ > 1 / μ`. -/
theorem isGevrey_of_limsup_resolvent_imag (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {μ δ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hspec : ∀ b : ℝ, (b : ℂ) * Complex.I ∉ (S.complexGenerator hS).spectrum)
    (hlimsup : Filter.limsup (fun b : ℝ ↦ ENNReal.ofReal
      (|b| ^ μ * ‖LinearPMap.resolvent (S.complexGenerator hS) ((b : ℂ) * Complex.I)‖))
      (Filter.cocompact ℝ) < ⊤)
    (hδ : 1 / μ < δ) :
    S.IsGevrey δ := by
  obtain ⟨L, hL_lt, hL_gt⟩ := exists_between hlimsup
  refine S.isGevrey_of_isBoundedUnder_resolvent_imag hS hμ₀ hμ₁ hspec
    ⟨L.toReal, (Filter.eventually_lt_of_limsup_lt hL_lt).mono fun b hb ↦
      (ENNReal.ofReal_le_iff_le_toReal hL_gt.ne).mp hb.le⟩ hδ

end TaylorGevreyCriterion

end TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### 5. Infinite-Dimensional Diagonal $\ell^2(\mathbb{N}; \mathbb{C})$ Gevrey Witness -/

namespace lp

section SublinearDampedDiagWitness

private theorem norm_sublinearDampedExp_le (μ : ℝ) (t : ℝ≥0) (n : ℕ) :
    ‖Complex.exp (-(↑(((n : ℝ) + 1) ^ μ) : ℂ) * (t : ℂ) +
      (((n : ℝ) + 1) * (t : ℝ) : ℝ) * Complex.I)‖ ≤ 1 := by
  rw [Complex.norm_exp, show (-(↑(((n : ℝ) + 1) ^ μ) : ℂ) * (t : ℂ) +
    (((n : ℝ) + 1) * (t : ℝ) : ℝ) * Complex.I).re = -(((n : ℝ) + 1) ^ μ * (t : ℝ)) by simp]
  exact Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (by positivity) μ) t.coe_nonneg))

private noncomputable def sublinearDampedCoeff (μ : ℝ) (t : ℝ≥0) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n : ℕ ↦ Complex.exp (-(↑(((n : ℝ) + 1) ^ μ) : ℂ) * (t : ℂ) +
      (((n : ℝ) + 1) * (t : ℝ) : ℝ) * Complex.I),
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact norm_sublinearDampedExp_le μ t n⟩⟩

@[simp]
private theorem sublinearDampedCoeff_apply (μ : ℝ) (t : ℝ≥0) (n : ℕ) :
    sublinearDampedCoeff μ t n = Complex.exp (-(↑(((n : ℝ) + 1) ^ μ) : ℂ) * (t : ℂ) +
      (((n : ℝ) + 1) * (t : ℝ) : ℝ) * Complex.I) := (rfl)

/-- Infinite-dimensional contraction semigroup on `ℓ^2(ℕ, ℂ)` with diagonal eigenvalues
`λ_n = -(n + 1) ^ μ + i (n + 1)` (`0 < μ`), providing a concrete Hilbert-space witness inhabiting
S. W. Taylor's Gevrey criterion. -/
noncomputable def sublinearDampedDiagSemigroup (μ : ℝ) (_hμ : 0 < μ) :
    ContractionSemigroup ℓ^2(ℕ, ℂ) where
  toFun t := (lp.diagonalCLM (p := 2) (sublinearDampedCoeff μ t)).restrictScalars ℝ
  map_zero' := by ext x n; simp
  map_add' s t := by
    ext x n; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      lp.diagonalCLM_apply, sublinearDampedCoeff_apply, NNReal.coe_add]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  continuousAt_zero' x := by
    let T : ℝ≥0 → ℓ^2(ℕ, ℂ) →L[ℝ] ℓ^2(ℕ, ℂ) := fun t ↦
      (lp.diagonalCLM (p := 2) (sublinearDampedCoeff μ t)).restrictScalars ℝ
    have hbd : ∀ t : ℝ≥0, ‖T t‖ ≤ 1 := fun t ↦ by
      rw [ContinuousLinearMap.norm_restrictScalars, lp.norm_diagonalCLM]
      exact lp.norm_le_of_forall_le zero_le_one (norm_sublinearDampedExp_le μ t)
    have hfin : ∀ s : Finset ℕ, Tendsto (fun t : ℝ≥0 ↦ T t (∑ i ∈ s, lp.single 2 i (x i)))
        (𝓝 0) (𝓝 (∑ i ∈ s, lp.single 2 i (x i))) := fun s ↦ by
      simp_rw [map_sum]; refine tendsto_finsetSum s fun i _ ↦ ?_
      have hsingle : ∀ t : ℝ≥0, T t (lp.single 2 i (x i)) =
          lp.single 2 i (sublinearDampedCoeff μ t i * x i) := fun t ↦ by
        ext j; by_cases hj : j = i <;> simp [T, lp.single_apply, hj]
      have hsc : Tendsto (fun t : ℝ≥0 ↦ sublinearDampedCoeff μ t i * x i) (𝓝 0) (𝓝 (x i)) := by
        simpa using ((by simp only [sublinearDampedCoeff_apply]; fun_prop :
          Continuous fun t : ℝ≥0 ↦ sublinearDampedCoeff μ t i * x i).continuousAt (x := 0)).tendsto
      rw [tendsto_iff_norm_sub_tendsto_zero] at hsc ⊢
      exact hsc.congr fun t ↦ by rw [hsingle, ← lp.single_sub, lp.norm_single (by norm_num)]
    rw [ContinuousAt, show T 0 x = x by ext n; simp [T], Metric.tendsto_nhds]; intro ε hε
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (lp.hasSum_single (by norm_num) x)
      (ε / 3) (by positivity)).exists
    set y : ℓ^2(ℕ, ℂ) := ∑ i ∈ s, lp.single 2 i (x i); rw [dist_eq_norm, norm_sub_rev] at hs
    filter_upwards [Metric.tendsto_nhds.mp (hfin s) (ε / 3) (by positivity)] with t ht
    rw [dist_eq_norm] at ht ⊢
    have h1 : ‖T t (x - y)‖ ≤ ‖x - y‖ :=
      ((T t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hbd t))
    rw [show T t x - x = T t (x - y) + (T t y - y) + (y - x) by rw [map_sub]; abel]
    linarith [norm_add_le (T t (x - y) + (T t y - y)) (y - x),
      norm_add_le (T t (x - y)) (T t y - y), norm_sub_rev x y]
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars, lp.norm_diagonalCLM]
    exact lp.norm_le_of_forall_le zero_le_one (norm_sublinearDampedExp_le μ t)

/-- Coordinatewise action of `lp.sublinearDampedDiagSemigroup`. -/
@[simp]
theorem sublinearDampedDiagSemigroup_apply (μ : ℝ) (hμ : 0 < μ) (t : ℝ≥0) (x : ℓ^2(ℕ, ℂ))
    (n : ℕ) : sublinearDampedDiagSemigroup μ hμ t x n =
      Complex.exp (-(↑(((n : ℝ) + 1) ^ μ) : ℂ) * (t : ℂ) +
        (((n : ℝ) + 1) * (t : ℝ) : ℝ) * Complex.I) * x n := by
  change (lp.diagonalCLM (p := 2) (sublinearDampedCoeff μ t) x) n = _; simp

/-- `lp.sublinearDampedDiagSemigroup` is complex-linear. -/
theorem sublinearDampedDiagSemigroup_isComplexLinear (μ : ℝ) (hμ : 0 < μ) :
    (sublinearDampedDiagSemigroup μ hμ).toStronglyContinuousSemigroup.IsComplexLinear :=
  (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t z x ↦
    (lp.diagonalCLM (p := 2) (sublinearDampedCoeff μ t)).map_smul z x

/-- Imaginary-axis resolvent membership and sublinear power decay
`‖R(i b, A)‖ ≤ 4 / |b| ^ μ` for `|b| ≥ 1` on `lp.sublinearDampedDiagSemigroup` (`0 < μ < 1`). -/
theorem sublinearDampedDiagSemigroup_resolvent_imag {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    {b : ℝ} (hb : 1 ≤ |b|) :
    let S := (sublinearDampedDiagSemigroup μ hμ₀).toStronglyContinuousSemigroup
    let hS := sublinearDampedDiagSemigroup_isComplexLinear μ hμ₀
    (b : ℂ) * Complex.I ∈ (S.complexGenerator hS).continuousResolventSet ∧
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((b : ℂ) * Complex.I)‖ ≤ 4 / |b| ^ μ := by
  intro S hS; set A := S.complexGenerator hS
  set lam : ℕ → ℂ := fun n ↦ -(↑(((n : ℝ) + 1) ^ μ) : ℂ) + (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I
  have hdenom_ge : ∀ n : ℕ, |b| ^ μ / 4 ≤ ‖(b : ℂ) * Complex.I - lam n‖ := fun n ↦ by
    have hre_le : ((n : ℝ) + 1) ^ μ ≤ ‖(b : ℂ) * Complex.I - lam n‖ := by
      simpa [lam] using Complex.re_le_norm ((b : ℂ) * Complex.I - lam n)
    have him_le : |b - ((n : ℝ) + 1)| ≤ ‖(b : ℂ) * Complex.I - lam n‖ := by
      simpa [lam] using Complex.abs_im_le_norm ((b : ℂ) * Complex.I - lam n)
    rcases le_or_gt (|b| / 2) ((n : ℝ) + 1) with hge | hlt
    · have h2mu : (2 : ℝ) ^ μ ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hμ₁.le).trans (by norm_num)
      have hq : |b| ^ μ / 4 ≤ (|b| / 2) ^ μ := by
        rw [Real.div_rpow (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 2)]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg b) μ) (by positivity) h2mu
      exact (hq.trans (Real.rpow_le_rpow (by positivity) hge hμ₀.le)).trans hre_le
    · have h1 := abs_sub_abs_le_abs_sub b ((n : ℝ) + 1)
      rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at h1
      have hpow : |b| ^ μ ≤ |b| := by simpa using Real.rpow_le_rpow_of_exponent_le hb hμ₁.le
      exact (by linarith : |b| ^ μ / 4 ≤ |b| / 2).trans ((by linarith : |b| / 2 ≤ _).trans him_le)
  have hinv_le : ∀ n : ℕ, ‖((b : ℂ) * Complex.I - lam n)⁻¹‖ ≤ 4 / |b| ^ μ := fun n ↦ by
    have hb_pos : 0 < |b| ^ μ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) μ
    rw [norm_inv]; exact (inv_anti₀ (by positivity) (hdenom_ge n)).trans_eq (inv_div _ _)
  let d_inv : ℓ^∞(ℕ, ℂ) := ⟨fun n ↦ ((b : ℂ) * Complex.I - lam n)⁻¹,
    memℓp_infty ⟨4 / |b| ^ μ, by rintro _ ⟨n, rfl⟩; exact hinv_le n⟩⟩
  let R : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d_inv
  have hR_apply : ∀ (v : ℓ^2(ℕ, ℂ)) (n : ℕ), R v n = ((b : ℂ) * Complex.I - lam n)⁻¹ * v n :=
    fun v n ↦ lp.diagonalCLM_apply d_inv v n
  have hgb := (sublinearDampedDiagSemigroup μ hμ₀).hasGrowthBound
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hgb (by simp)
  have hre1 : ∀ n : ℕ, 0 < ((1 : ℂ) - lam n).re := fun n ↦ by
    simp only [sub_re, one_re, lam, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, sub_neg_eq_add]; positivity
  have hR1_coord : ∀ (y : ℓ^2(ℕ, ℂ)) (n : ℕ), A.resolvent 1 y n = ((1 : ℂ) - lam n)⁻¹ * y n := by
    intro y n
    have hint_lap : IntegrableOn (fun t : ℝ ↦
        Complex.exp (-((1 : ℂ) * (t : ℂ))) • S.realOperator t y) (Set.Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul ‖y‖).mono'
        ((((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-((1 : ℂ) * (t : ℂ)))).smul
          (S.continuous_realOperator_apply y)).continuousOn).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
          rw [norm_smul, Complex.norm_exp, show (-((1 : ℂ) * (t : ℂ))).re = -1 * t by simp]
          have hle : ‖S.realOperator t y‖ ≤ ‖y‖ := ((S.realOperator t).le_opNorm y).trans
            (mul_le_of_le_one_left (norm_nonneg y) (by simpa using hgb.bound t ht.le))
          exact (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)).trans_eq (mul_comm _ _))
    have hev : (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n) (A.resolvent 1 y) =
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(((1 : ℂ) - lam n) * (t : ℂ))) * y n := by
      rw [S.resolvent_complexGenerator_apply hS hgb (lambda := (1 : ℂ)) (by simp) y]
      refine ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).integral_comp_comm hint_lap).symm.trans
        (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
      simp only [map_smul, lp.evalCLM_apply, smul_eq_mul]
      change Complex.exp (-((1 : ℂ) * (t : ℂ))) * (S.realOperator t y n) = _
      rw [S.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        sublinearDampedDiagSemigroup_apply, Real.coe_toNNReal t ht.le, ← mul_assoc,
        ← Complex.exp_add]; congr 2; dsimp only [lam]; push_cast; ring
    change (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n) (A.resolvent 1 y) = _
    rw [hev, integral_mul_const,
      TauCeti.Semigroups.StronglyContinuousSemigroup.integral_Ioi_cexp_neg_mul (hre1 n)]
  have hne1 : ∀ n : ℕ, (1 : ℂ) - lam n ≠ 0 := fun n heq ↦ by
    have h := hre1 n; rw [heq, zero_re] at h; exact h.false
  have hneb : ∀ n : ℕ, (b : ℂ) * Complex.I - lam n ≠ 0 := fun n heq ↦ by
    have h := hdenom_ge n; rw [heq, _root_.norm_zero] at h
    have hpos : 0 < |b| ^ μ / 4 :=
      div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) μ) (by norm_num)
    linarith
  have hmem_dom : ∀ y : ℓ^2(ℕ, ℂ), R y ∈ A.domain := fun y ↦ by
    rw [show R = (A.resolvent 1).comp
      (ContinuousLinearMap.id ℂ _ + ((1 : ℂ) - (b : ℂ) * Complex.I) • R) from by
        ext v n; simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
          smul_apply, hR1_coord, smul_eq_mul, hR_apply]
        have h1 := hne1 n; have h2 := hneb n; field_simp; ring]
    exact LinearPMap.resolvent_mem_domain h1_mem _
  have hA_coord : ∀ (x : A.domain) (n : ℕ), A x n = lam n * (x : ℓ^2(ℕ, ℂ)) n := fun x n ↦ by
    have hcoord := congrArg (fun v : ℓ^2(ℕ, ℂ) ↦ v n) (LinearPMap.resolvent_smul_sub_apply h1_mem x)
    rw [hR1_coord] at hcoord
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hcoord
    have hmul := congrArg (((1 : ℂ) - lam n) * ·) hcoord
    rw [← mul_assoc, mul_inv_cancel₀ (hne1 n), one_mul] at hmul; linear_combination -hmul
  have hisRes : LinearPMap.IsResolventAt A ((b : ℂ) * Complex.I) R := ⟨hmem_dom, fun y ↦ by
    ext n; simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hA_coord ⟨R y, hmem_dom y⟩ n, hR_apply]; have h2 := hneb n; field_simp, fun x ↦ by
    ext n; simp only [hR_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hA_coord x n]; have h2 := hneb n; field_simp⟩
  refine ⟨hisRes.mem_continuousResolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hisRes, lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le (by positivity) hinv_le

/-- **Infinite-dimensional Gevrey witness on `ℓ^2(ℕ, ℂ)`**: for every `0 < μ < 1` and every
`δ > 1 / μ`, the sublinearly damped diagonal contraction semigroup
`lp.sublinearDampedDiagSemigroup μ hμ₀` is of Gevrey class `δ` on `(0, ∞)`. -/
theorem sublinearDampedDiagSemigroup_isGevrey {μ δ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hδ : 1 / μ < δ) :
    (sublinearDampedDiagSemigroup μ hμ₀).toStronglyContinuousSemigroup.IsGevrey δ :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.isGevrey_of_resolvent_imag_decay _
    (sublinearDampedDiagSemigroup_isComplexLinear μ hμ₀) hμ₀ hμ₁
    ⟨1, le_rfl, 4, by norm_num, fun _ hb ↦ sublinearDampedDiagSemigroup_resolvent_imag hμ₀ hμ₁ hb⟩
    hδ

end SublinearDampedDiagWitness

end lp

end
