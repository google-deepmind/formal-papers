module

public import PaperLib.Computability.QuantumQuery.Adaptive
public import PaperLib.Computability.QuantumQuery.ControlledGrover

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Grover Search and Multi-Element Finding

This module formalizes Boyer–Brassard–Høyer–Tapp (1998) unknown-count randomized Grover search and
exhaustion-based multi-element finding inside Heinrich's quantum query model
(`QuantumQuery.QuantumAlgorithm`), achieving query complexity $O(\sqrt{k_{\max} N})$ without
logarithmic overhead via a dyadic Chernoff epoch schedule.

## Main declarations

- `QuantumQuery.grover_trig_avg_eq`, `QuantumQuery.grover_trig_avg_ge_quarter`: exact BBHT
  trigonometric average identity and $\ge 1/4$ lower bound for uniform $j \in \{0, \dots, M - 1\}$.
- `QuantumQuery.grover_single_hit_verified`: $(4M - 2)$-query single-measurement quantum algorithm
  on `bhmtQuery` finding a verified marked element outside an excluded set $E$ with probability
  $\ge 1/4$ whenever $N \le M^2 |S \setminus E|$, and never returning a false positive.
- `QuantumQuery.iterQuery`, `QuantumQuery.doubleAlg`, `QuantumQuery.liftIterQuery`: iterated
  `extendQuery` doubling and probability-preserving lifting of quantum algorithms across adaptive
  composition stages.
- `QuantumQuery.grover_multi_find`: single-measurement `QuantumAlgorithm ι R (Finset ι)` finding
  the entire marked set $S = \{x \in \iota \mid P(\beta(f(x))) = \mathrm{true}\}$ with probability
  $\ge 7/8$ whenever $|S| \le k_{\max}$, using at most
  $2048 \lceil \sqrt{\max(k_{\max}, 1) N} \rceil$ queries.
-/

@[expose] public section

open scoped ENNReal

namespace QuantumQuery

/-! ### BBHT Trigonometric Average Lower Bound -/

section GroverTrigAvg

/-- Exact BBHT trigonometric sum identity:
$\sum_{j=0}^{M-1} \sin^2((2j + 1)\theta) = \frac{M}{2} - \frac{\sin(4 M \theta)}{4 \sin(2\theta)}$
whenever $\sin(2\theta) \ne 0$. -/
theorem grover_trig_avg_eq (M : ℕ) {θ : ℝ} (hsin : Real.sin (2 * θ) ≠ 0) :
    ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 =
      (M : ℝ) / 2 - Real.sin (4 * (M : ℝ) * θ) / (4 * Real.sin (2 * θ)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h4sin : 4 * Real.sin (2 * θ) ≠ 0 := mul_ne_zero (by norm_num) hsin
    have hsq : Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 =
        (1 - Real.cos ((4 * (m : ℝ) + 2) * θ)) / 2 := by
      have hc := Real.cos_two_mul ((2 * (m : ℝ) + 1) * θ)
      have hsc := Real.sin_sq_add_cos_sq ((2 * (m : ℝ) + 1) * θ)
      rw [show 2 * ((2 * (m : ℝ) + 1) * θ) = (4 * (m : ℝ) + 2) * θ by ring] at hc
      linarith
    have hsin_succ : Real.sin (4 * ((m + 1 : ℕ) : ℝ) * θ) =
        Real.sin (4 * (m : ℝ) * θ) + 2 * Real.cos ((4 * (m : ℝ) + 2) * θ) * Real.sin (2 * θ) := by
      have h1 := Real.sin_add ((4 * (m : ℝ) + 2) * θ) (2 * θ)
      have h2 := Real.sin_sub ((4 * (m : ℝ) + 2) * θ) (2 * θ)
      rw [show (4 * (m : ℝ) + 2) * θ + 2 * θ = 4 * ((m + 1 : ℕ) : ℝ) * θ by push_cast; ring] at h1
      rw [show (4 * (m : ℝ) + 2) * θ - 2 * θ = 4 * (m : ℝ) * θ by ring] at h2
      linarith
    rw [hsq, hsin_succ]
    push_cast
    field_simp [h4sin]
    ring

/-- BBHT unknown-count Grover probability lower bound: for any $M \ge 1$ and $\theta \in (0, \pi/2]$
satisfying $M \sin \theta \ge 1$,
$M^{-1} \sum_{j=0}^{M-1} \sin^2((2j + 1)\theta) \ge 1 / 4$. -/
theorem grover_trig_avg_ge_quarter {M : ℕ} (hM : 1 ≤ M) {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ Real.pi / 2) (hMsin : 1 ≤ (M : ℝ) * Real.sin θ) :
    (1 / 4 : ℝ) ≤
      (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hM1 : M = 1
  · subst hM1
    simp only [Nat.cast_one, inv_one, one_mul, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, mul_zero, zero_add] at hMsin ⊢
    have h1 : Real.sin θ = 1 := le_antisymm (Real.sin_le_one θ) hMsin
    nlinarith
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  by_cases hbig : Real.pi / 3 ≤ θ
  · by_cases hpi2 : θ = Real.pi / 2
    · subst hpi2
      have hterm1 : ∀ j : ℕ, Real.sin ((2 * (j : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := fun j ↦ by
        rw [show (2 * (j : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + (j : ℝ) * Real.pi by ring,
          Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp_rw [hterm1]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (ne_of_gt hM_pos)]
      norm_num
    · have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ_le hpi2
      have hsin2_pos : 0 < Real.sin (2 * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      let φ : ℝ := Real.pi / 2 - θ
      have hφ_pos : 0 < φ := by dsimp [φ]; linarith
      have hφ_le : φ ≤ Real.pi / 6 := by dsimp [φ]; linarith [Real.pi_pos]
      rw [grover_trig_avg_eq M (ne_of_gt hsin2_pos), le_inv_mul_iff₀ hM_pos]
      have hsin4 : Real.sin (4 * (M : ℝ) * θ) = -Real.sin (4 * (M : ℝ) * φ) := by
        have harg : 4 * (M : ℝ) * θ = -(4 * (M : ℝ) * φ) + ((2 * M : ℕ) : ℝ) * Real.pi := by
          dsimp [φ]; push_cast; ring
        rw [harg, Real.sin_add_nat_mul_pi, pow_mul, neg_one_sq, one_pow, one_mul, Real.sin_neg]
      by_cases h4Mφ : 4 * (M : ℝ) * φ ≤ Real.pi
      · have hsin4_nn : 0 ≤ Real.sin (4 * (M : ℝ) * φ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h4Mφ
        have hquot_nonpos : Real.sin (4 * (M : ℝ) * θ) / (4 * Real.sin (2 * θ)) ≤ 0 := by
          rw [hsin4, neg_div, neg_nonpos]; exact div_nonneg hsin4_nn (by positivity)
        linarith
      · have h4Mφ' : Real.pi < 4 * (M : ℝ) * φ := lt_of_not_ge h4Mφ
        have hsin2_eq : Real.sin (2 * θ) = Real.sin (2 * φ) := by
          rw [show 2 * θ = Real.pi - 2 * φ by dsimp [φ]; ring, Real.sin_pi_sub]
        have h2φ_pos : 0 < 2 * φ := by linarith
        have hsin2_ge : (3 / 2 : ℝ) * φ ≤ Real.sin (2 * θ) := by
          rw [hsin2_eq]
          have hc := Real.sin_gt_sub_cube h2φ_pos
          have hφ2 : φ ^ 2 ≤ (3.15 / 6) ^ 2 :=
            sq_le_sq' (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_lt_d2])
          nlinarith
        have hMsin2 : 1 ≤ (M : ℝ) * Real.sin (2 * θ) := by
          have hlt : (3 / 2 : ℝ) * (Real.pi / 4) < (M : ℝ) * Real.sin (2 * θ) :=
            calc (3 / 2 : ℝ) * (Real.pi / 4) < (3 / 2 : ℝ) * ((M : ℝ) * φ) := by linarith
              _ = (M : ℝ) * ((3 / 2 : ℝ) * φ) := by ring
              _ ≤ (M : ℝ) * Real.sin (2 * θ) := mul_le_mul_of_nonneg_left hsin2_ge (by positivity)
          linarith [Real.pi_gt_d2]
        have hquot_le : Real.sin (4 * (M : ℝ) * θ) / (4 * Real.sin (2 * θ)) ≤ (M : ℝ) / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          calc Real.sin (4 * (M : ℝ) * θ) * 4 ≤ 1 * 4 :=
                mul_le_mul_of_nonneg_right (Real.sin_le_one _) (by norm_num)
            _ ≤ (M : ℝ) * (4 * Real.sin (2 * θ)) := by linarith
        linarith
  · have hθ_lt : θ < Real.pi / 3 := lt_of_not_ge hbig
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθ_pos) (by linarith [Real.pi_pos])
        (le_of_lt hθ_lt)
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hsin2_ge : Real.sin θ ≤ Real.sin (2 * θ) := by rw [Real.sin_two_mul]; nlinarith
    have hsin2_pos : 0 < Real.sin (2 * θ) := lt_of_lt_of_le hsin_pos hsin2_ge
    rw [grover_trig_avg_eq M (ne_of_gt hsin2_pos), le_inv_mul_iff₀ hM_pos]
    have hquot_le : Real.sin (4 * (M : ℝ) * θ) / (4 * Real.sin (2 * θ)) ≤ (M : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hMsin2 : 1 ≤ (M : ℝ) * Real.sin (2 * θ) :=
        hMsin.trans (mul_le_mul_of_nonneg_left hsin2_ge (by positivity))
      calc Real.sin (4 * (M : ℝ) * θ) * 4 ≤ 1 * 4 :=
            mul_le_mul_of_nonneg_right (Real.sin_le_one _) (by norm_num)
        _ ≤ (M : ℝ) * (4 * Real.sin (2 * θ)) := by linarith
    linarith

end GroverTrigAvg

/-! ### Verified Single-Hit BBHT Grover Search -/

section SingleHitGrover

private lemma sum_le_sum_of_embedding {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) {f : α → ℝ} {g : β → ℝ} (hnn : ∀ b, 0 ≤ g b) (hle : ∀ a, f a ≤ g (e a)) :
    ∑ a : α, f a ≤ ∑ b : β, g b :=
  calc ∑ a : α, f a ≤ ∑ a : α, g (e a) := Finset.sum_le_sum fun a _ ↦ hle a
    _ = ∑ b ∈ Finset.univ.map e, g b := (Finset.sum_map Finset.univ e g).symm
    _ ≤ ∑ b : β, g b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦ hnn b

private lemma grover_marked_zero_outside {W : Type*} [Fintype W]
    (P_flag : W → Prop) [DecidablePred P_flag] (Good : Finset W)
    (a0 : EuclideanSpace ℂ W) (ha0_norm : ‖a0‖ = 1)
    (hOut_zero : ∀ w, P_flag w → w ∉ Good → a0.ofLp w = 0) (r : ℕ) {w : W}
    (hflag : P_flag w) (hnot : w ∉ Good) :
    ((((phaseFlip P_flag).trans (reflectUnitVec a0 ha0_norm)) ^ r) a0).ofLp w = 0 := by
  let Gf := (phaseFlip P_flag).trans (reflectUnitVec a0 ha0_norm)
  change ((Gf ^ r) a0).ofLp w = 0
  induction r with
  | zero => exact hOut_zero w hflag hnot
  | succ s ih =>
    have hpow : (Gf ^ (s + 1)) a0 =
        reflectUnitVec a0 ha0_norm (phaseFlip P_flag ((Gf ^ s) a0)) := by rw [pow_succ']; rfl
    rw [hpow, reflectUnitVec_apply]; simp [hOut_zero w hflag hnot, ih]

private lemma grover_marked_hit_sum {W : Type*} [Fintype W]
    (P_flag : W → Prop) [DecidablePred P_flag] (Good : Finset W) {N : ℕ} (hN : 0 < N)
    (a0 : EuclideanSpace ℂ W) (ha0_norm : ‖a0‖ = 1)
    (hGood_flag : ∀ w ∈ Good, P_flag w)
    (hGood_norm : ∀ w ∈ Good, ‖a0.ofLp w‖ ^ 2 = (N : ℝ)⁻¹)
    (hOut_zero : ∀ w, P_flag w → w ∉ Good → a0.ofLp w = 0)
    (hne : Good.Nonempty) (hle : Good.card ≤ N) (r : ℕ) :
    let θ := Real.arcsin (Real.sqrt ((Good.card : ℝ) / N))
    (∑ w ∈ Good, ‖((((phaseFlip P_flag).trans (reflectUnitVec a0 ha0_norm)) ^ r) a0).ofLp w‖ ^ 2) =
      Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2 := by
  intro θ
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Sχ := phaseFlip P_flag
  let Gf := Sχ.trans (reflectUnitVec a0 ha0_norm)
  change (∑ w ∈ Good, ‖((Gf ^ r) a0).ofLp w‖ ^ 2) = _
  let v0 : EuclideanSpace ℂ W := WithLp.toLp 2 (fun w ↦ if P_flag w then 0 else a0.ofLp w)
  let v1 : EuclideanSpace ℂ W := WithLp.toLp 2 (fun w ↦ if P_flag w then a0.ofLp w else 0)
  have ha0_split : a0 = v0 + v1 := by ext w; by_cases hp : P_flag w <;> simp [v0, v1, hp]
  have hv0_orth : inner ℂ v0 v1 = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hp : P_flag w <;> simp [v0, v1, hp]
  have hv0_Sχ : Sχ v0 = v0 := by ext w; dsimp only [Sχ]; by_cases hp : P_flag w <;> simp [v0, hp]
  have hv1_Sχ : Sχ v1 = -v1 := by ext w; dsimp only [Sχ]; by_cases hp : P_flag w <;> simp [v1, hp]
  have hv1_out : ∀ w, w ∉ Good → v1.ofLp w = 0 := fun w hnot ↦ by
    dsimp only [v1]
    by_cases hp : P_flag w
    · simp [hp, hOut_zero w hp hnot]
    · simp [hp]
  have hv1_norm_sq : ‖v1‖ ^ 2 = (Good.card : ℝ) / N := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ Good)]
    · have hterm : ∀ w ∈ Good, ‖v1.ofLp w‖ ^ 2 = (N : ℝ)⁻¹ := fun w hw ↦ by
        dsimp only [v1]; simp [hGood_flag w hw, hGood_norm w hw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    · intro w _ hnot; simp [hv1_out w hnot]
  have hv0_norm_sq : ‖v0‖ ^ 2 = 1 - (Good.card : ℝ) / N := by
    have hpyth : ‖a0‖ ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := by
      have h : (inner ℂ a0 a0 : ℂ) = (inner ℂ v0 v0 : ℂ) + (inner ℂ v1 v1 : ℂ) := by
        rw [ha0_split, inner_add_left, inner_add_right, inner_add_right, hv0_orth,
          ← inner_conj_symm v1 v0, hv0_orth, map_zero]; ring
      have hr := congrArg Complex.re h
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.add_re, Complex.ofReal_re] at hr
      exact hr
    rw [ha0_norm, one_pow, hv1_norm_sq] at hpyth; linarith
  have hcomb_sum : ∀ (c₀ c₁ : ℂ),
      (∑ w ∈ Good, ‖(c₀ • v0 + c₁ • v1).ofLp w‖ ^ 2) = ‖c₁‖ ^ 2 * ‖v1‖ ^ 2 := fun c₀ c₁ ↦ by
    have hcongr : ∀ w ∈ Good, ‖(c₀ • v0 + c₁ • v1).ofLp w‖ ^ 2 = ‖(c₁ • v1).ofLp w‖ ^ 2 :=
      fun w hw ↦ by
        have hv0_w : v0.ofLp w = 0 := by dsimp only [v0]; simp [hGood_flag w hw]
        simp [PiLp.add_apply, PiLp.smul_apply, hv0_w]
    rw [Finset.sum_congr rfl hcongr,
      Finset.sum_subset (Finset.subset_univ Good) (fun w _ hnot ↦ by
        simp [PiLp.smul_apply, hv1_out w hnot]),
      ← EuclideanSpace.norm_sq_eq, norm_smul, mul_pow]
  let a_ratio : ℝ := (Good.card : ℝ) / N
  have ha_pos : 0 < a_ratio := div_pos (Nat.cast_pos.mpr hne.card_pos) hNR_pos
  have ha_le1 : a_ratio ≤ 1 := (div_le_one hNR_pos).mpr (by exact_mod_cast hle)
  have hsinθ : Real.sin θ = Real.sqrt a_ratio :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a_ratio]) (Real.sqrt_le_one.mpr ha_le1)
  have hcosθ : Real.cos θ = Real.sqrt (1 - a_ratio) := by
    dsimp only [θ]; rw [Real.cos_arcsin, Real.sq_sqrt (le_of_lt ha_pos)]
  by_cases ha1 : a_ratio = 1
  · have ha1' : (Good.card : ℝ) / N = 1 := ha1
    have hθpi : θ = Real.pi / 2 := by dsimp only [θ]; rw [ha1', Real.sqrt_one, Real.arcsin_one]
    have hv0z : v0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [hv0_norm_sq]))
    have ha0_v1 : a0 = v1 := by rw [ha0_split, hv0z, zero_add]
    have hSχ_a0 : Sχ a0 = -a0 := by rw [ha0_v1, hv1_Sχ]
    have hGfa0 : Gf a0 = -a0 := by
      dsimp only [Gf]; rw [LinearIsometryEquiv.trans_apply, hSχ_a0, map_neg, reflectUnitVec_self]
    have hGfpow : ∀ s : ℕ, (Gf ^ s) a0 = ((-1 : ℂ) ^ s) • v1 := by
      intro s; induction s with
      | zero => simp [ha0_v1]
      | succ m ih =>
        rw [pow_succ']; change Gf ((Gf ^ m) a0) = _
        rw [ih, map_smul, ← ha0_v1, hGfa0, ha0_v1, smul_neg, pow_succ', neg_one_mul, neg_smul]
    have hsin1 : Real.sin ((2 * (r : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
      rw [show (2 * (r : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + (r : ℝ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one,
        ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hGfpow r, ← zero_add (((-1 : ℂ) ^ r) • v1), ← zero_smul ℂ v0, hcomb_sum, hv1_norm_sq,
      hθpi, hsin1, ha1']
    simp
  · have ha_lt1 : a_ratio < 1 := lt_of_le_of_ne ha_le1 ha1
    have hv0_norm : ‖v0‖ = Real.sqrt (1 - a_ratio) :=
      (Real.sqrt_sq (norm_nonneg v0)).symm.trans (by rw [hv0_norm_sq])
    have hv1_norm : ‖v1‖ = Real.sqrt a_ratio :=
      (Real.sqrt_sq (norm_nonneg v1)).symm.trans (by rw [hv1_norm_sq])
    have hc_pos : 0 < Real.sqrt (1 - a_ratio) := Real.sqrt_pos.mpr (by linarith)
    have hs_pos : 0 < Real.sqrt a_ratio := Real.sqrt_pos.mpr ha_pos
    let ψ₀ : EuclideanSpace ℂ W := (((Real.sqrt (1 - a_ratio))⁻¹ : ℝ) : ℂ) • v0
    let ψ₁ : EuclideanSpace ℂ W := (((Real.sqrt a_ratio)⁻¹ : ℝ) : ℂ) • v1
    have hψ0_norm : ‖ψ₀‖ = 1 := by
      dsimp only [ψ₀]
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        hv0_norm, inv_mul_cancel₀ (ne_of_gt hc_pos)]
    have hψ1_norm : ‖ψ₁‖ = 1 := by
      dsimp only [ψ₁]
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        hv1_norm, inv_mul_cancel₀ (ne_of_gt hs_pos)]
    have hψ01_orth : inner ℂ ψ₀ ψ₁ = 0 := by
      dsimp only [ψ₀, ψ₁]; rw [inner_smul_left, inner_smul_right, hv0_orth, mul_zero, mul_zero]
    have hψ0_Sχ : Sχ ψ₀ = ψ₀ := by dsimp only [ψ₀]; rw [map_smul, hv0_Sχ]
    have hψ1_Sχ : Sχ ψ₁ = -ψ₁ := by dsimp only [ψ₁]; rw [map_smul, hv1_Sχ, smul_neg]
    let comb : EuclideanSpace ℂ W := (Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁
    have ha0_eq_comb : a0 = comb := by
      dsimp only [comb, ψ₀, ψ₁]
      rw [hcosθ, hsinθ, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (ne_of_gt hc_pos), mul_inv_cancel₀ (ne_of_gt hs_pos),
        Complex.ofReal_one, one_smul, one_smul, ← ha0_split]
    have hcomb_norm : ‖comb‖ = 1 := ha0_eq_comb ▸ ha0_norm
    have hgrover := grover_iterate_pow ψ₀ ψ₁ θ hψ0_norm hψ1_norm hψ01_orth Sχ hψ0_Sχ hψ1_Sχ
    dsimp only at hgrover
    have hGf_match : Gf = Sχ.trans (reflectUnitVec comb hcomb_norm) := by
      dsimp only [Gf]; congr 1; ext v p
      rw [reflectUnitVec_apply, reflectUnitVec_apply, ha0_eq_comb]
    have hpow_r : (Gf ^ r) a0 =
        ((Real.cos ((2 * (r : ℝ) + 1) * θ) * (Real.sqrt (1 - a_ratio))⁻¹ : ℝ) : ℂ) • v0 +
          ((Real.sin ((2 * (r : ℝ) + 1) * θ) * (Real.sqrt a_ratio)⁻¹ : ℝ) : ℂ) • v1 := by
      calc (Gf ^ r) a0
          = ((Sχ.trans (reflectUnitVec comb hcomb_norm)) ^ r) a0 := by rw [hGf_match]
        _ = ((Sχ.trans (reflectUnitVec comb hcomb_norm)) ^ r) comb := congrArg _ ha0_eq_comb
        _ = (Real.cos ((2 * (r : ℝ) + 1) * θ) : ℂ) • ψ₀ +
              (Real.sin ((2 * (r : ℝ) + 1) * θ) : ℂ) • ψ₁ := hgrover r
        _ = _ := by
            dsimp only [ψ₀, ψ₁]
            rw [smul_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [hpow_r, hcomb_sum, hv1_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      inv_pow, Real.sq_sqrt (le_of_lt ha_pos)]
    dsimp only [a_ratio]
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt ha_pos), mul_one]

/-- Verified single-hit randomized BBHT Grover search on `bhmtQuery m_star t β` (where `M ≤ 2^t`):
given any excluded set `E : Finset ι` and boolean predicate `P` on `Fin (2^m_star)`, there is a
`(4 * M - 2)`-query `QuantumAlgorithm ι R (Option ι)` using `bhmtQuery m_star t β` such that for
every `f : ι → R`:
1. Zero false positives: `A.prob f ({none} ∪ (some '' (↑S_rem : Set ι))) = 1`,
2. BBHT hit probability: if `S_rem.Nonempty` and `Fintype.card ι ≤ M ^ 2 * S_rem.card`, then
   `1 / 4 ≤ A.prob f (some '' (↑S_rem : Set ι))`,
where `S_rem = Finset.univ.filter (fun x ↦ decide (x ∉ E) && P (β (f x)))`. -/
theorem grover_single_hit_verified {ι R : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (m_star t : ℕ) (β : R → Fin (2 ^ m_star))
    (P : Fin (2 ^ m_star) → Bool) (E : Finset ι)
    {M : ℕ} (hM : 1 ≤ M) (hMt : M ≤ 2 ^ t) :
    ∃ (A : QuantumAlgorithm ι R (Option ι)),
      A.query = bhmtQuery (ι := ι) m_star t β ∧
      A.numQueries = 4 * M - 2 ∧
      ∀ (f : ι → R),
        let S_rem : Finset ι := Finset.univ.filter (fun x ↦ decide (x ∉ E) && P (β (f x)))
        A.prob f ({none} ∪ (some '' (↑S_rem : Set ι))) = 1 ∧
        (S_rem.Nonempty → Fintype.card ι ≤ M ^ 2 * S_rem.card →
          (1 / 4 : ℝ) ≤ A.prob f (some '' (↑S_rem : Set ι))) := by
  classical
  let N := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let k := Nat.clog 2 N
  have hN_le : N ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) N
  let Q := bhmtQuery (ι := ι) m_star t β
  let W := (Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2
  let eFull : (W × Fin (2 ^ t)) ≃ Fin (2 ^ Q.m) := bhmtWorkCtrlEquiv k m_star t
  let zeroW : W := ((0, 0), 0, 0)
  let P_flag : W → Prop := fun p ↦ p.2.2 = 1
  let Ψ : EuclideanSpace ℂ (W × Fin (2 ^ t)) ≃ₗᵢ[ℂ] QubitHilbert Q.m :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eFull
  let isMarkedPair (i : Fin (2 ^ k)) (x : Fin (2 ^ m_star)) : Bool :=
    if hi : i.val < N then decide ((Fintype.equivFin ι).symm ⟨i.val, hi⟩ ∉ E) && P x else false
  let φ (i : Fin (2 ^ k)) (x : Fin (2 ^ m_star)) : ℝ :=
    if isMarkedPair i x then Real.pi / 2 else 0
  rcases bhmtWorkEvolution (ι := ι) (R := R) m_star t β φ hM hMt with ⟨prodSeq, hevol⟩
  let alg : QuantumAlgorithm ι R (Option ι) :=
    { query := Q
      numQueries := 4 * M - 2
      unitaries := fun r ↦ (Ψ.symm.trans (prodSeq r)).trans Ψ
      initState := eFull (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩)
      output := fun s ↦
        let p := eFull.symm s
        if h : p.1.2.2 = 1 ∧ p.1.1.2 = 0 ∧ p.2.val < M ∧ p.1.1.1.val < N then
          some ((Fintype.equivFin ι).symm ⟨p.1.1.1.val, h.2.2.2⟩)
        else none }
  refine ⟨alg, rfl, rfl, fun f ↦ ?_⟩
  let S_rem : Finset ι := Finset.univ.filter (fun x ↦ decide (x ∉ E) && P (β (f x)))
  rcases hevol f with ⟨a0, ha0_norm, ha0_coord0, hmid_slice0⟩
  let Gf : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W :=
    (phaseFlip P_flag).trans (reflectUnitVec a0 ha0_norm)
  have hsm_exists : ∃ sm : EuclideanSpace ℂ (W × Fin (2 ^ t)),
      alg.finalState f = Ψ sm ∧
      ∀ j : Fin (2 ^ t),
        WithLp.toLp 2 (fun w ↦ sm.ofLp (w, j)) =
          if j.val < M then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • (Gf ^ j.val) a0 else 0 := by
    let Qw := bhmtWorkQuery m_star β f
    let stateMid := evalBlockSeq (tensorRight Qw) (4 * M - 2) prodSeq
      (EuclideanSpace.single (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) 1)
    refine ⟨stateMid, ?_, hmid_slice0⟩
    rw [alg.finalState_def, alg.evalOp_def, evalOpAux_eq_evalBlockSeq]
    have hconj := bhmtQuery_unitary_conj (ι := ι) m_star t β f
    rw [evalBlockSeq_conj Ψ (tensorRight Qw) (Q.unitary f) hconj]
    simp only [LinearIsometryEquiv.trans_apply]; congr 1
    dsimp only [alg, Ψ]
    rw [LinearIsometryEquiv.piLpCongrLeft_symm, EuclideanSpace.piLpCongrLeft_single,
      Equiv.symm_apply_apply]
  rcases hsm_exists with ⟨stateMid, hfinal_eq, hmid_slice⟩
  have ha0_coord : ∀ (i : Fin (2 ^ k)) (fl : Fin 2) (x : Fin (2 ^ m_star)) (a : Fin 2),
      a0.ofLp ((i, fl), x, a) =
        if h : fl = 0 ∧ i.val < N ∧ x = 0 then
          let mkd := (Fintype.equivFin ι).symm ⟨i.val, h.2.1⟩ ∈ S_rem
          if (a = 1 ∧ mkd) ∨ (a = 0 ∧ ¬ mkd) then (((Real.sqrt N)⁻¹ : ℝ) : ℂ) else 0
        else 0 := by
    intro i fl x a; rw [ha0_coord0]
    by_cases h : fl = 0 ∧ i.val < N ∧ x = 0
    · have h' : fl = 0 ∧ i.val < Fintype.card ι ∧ x = 0 := h
      simp only [h, h']
      have hmkd_iff : isMarkedPair i (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2.1⟩))) = true ↔
          (Fintype.equivFin ι).symm ⟨i.val, h.2.1⟩ ∈ S_rem := by
        dsimp only [isMarkedPair, S_rem]; simp [h.2.1, Finset.mem_filter]
      dsimp only [φ, N]
      by_cases hm : isMarkedPair i (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2.1⟩))) = true
      · have hmem := hmkd_iff.mp hm; fin_cases a <;> simp [hm, hmem]
      · have hmem := mt hmkd_iff.mpr hm; fin_cases a <;> simp [hm, hmem]
    · have h' : ¬ (fl = 0 ∧ i.val < Fintype.card ι ∧ x = 0) := h
      simp [h, h']
  let emb : ι ↪ W :=
    ⟨fun z ↦ ((⟨(Fintype.equivFin ι z).val, lt_of_lt_of_le (Fintype.equivFin ι z).isLt hN_le⟩,
        0), 0, 1),
      fun z₁ z₂ h ↦ (Fintype.equivFin ι).injective (Fin.ext (congrArg (fun p : W ↦ p.1.1.val) h))⟩
  let Good : Finset W := S_rem.map emb
  have hGood_card : Good.card = S_rem.card := Finset.card_map emb
  have hmem_Good : ∀ (w : W), w ∈ Good ↔
      ∃ hi : w.1.1.val < N, w.2.2 = 1 ∧ w.1.2 = 0 ∧ w.2.1 = 0 ∧
        (Fintype.equivFin ι).symm ⟨w.1.1.val, hi⟩ ∈ S_rem := by
    rintro ⟨⟨i, fl⟩, x, a⟩
    simp only [Good, Finset.mem_map]
    constructor
    · rintro ⟨z, hz, heq⟩
      have hi_eq : (Fintype.equivFin ι z).val = i.val := congrArg (fun p : W ↦ p.1.1.val) heq
      have hfl : (0 : Fin 2) = fl := congrArg (fun p : W ↦ p.1.2) heq
      have hx : (0 : Fin (2 ^ m_star)) = x := congrArg (fun p : W ↦ p.2.1) heq
      have ha : (1 : Fin 2) = a := congrArg (fun p : W ↦ p.2.2) heq
      have hi : i.val < N := hi_eq ▸ (Fintype.equivFin ι z).isLt
      have hz_symm : (Fintype.equivFin ι).symm ⟨i.val, hi⟩ = z := by
        apply (Fintype.equivFin ι).injective; ext; simpa using hi_eq.symm
      exact ⟨hi, ha.symm, hfl.symm, hx.symm, hz_symm.symm ▸ hz⟩
    · rintro ⟨hi, rfl, rfl, rfl, hm⟩
      refine ⟨(Fintype.equivFin ι).symm ⟨i.val, hi⟩, hm, ?_⟩
      change (((⟨(Fintype.equivFin ι ((Fintype.equivFin ι).symm ⟨i.val, hi⟩)).val, _⟩,
        0), 0, 1) : W) = ((i, 0), 0, 1)
      simp only [Equiv.apply_symm_apply, Fin.eta]
  have hGood_flag : ∀ w ∈ Good, P_flag w := fun w hw ↦ ((hmem_Good w).mp hw).choose_spec.1
  have hGood_norm : ∀ w ∈ Good, ‖a0.ofLp w‖ ^ 2 = (N : ℝ)⁻¹ := by
    rintro ⟨⟨i, fl⟩, x, a⟩ hw
    rcases (hmem_Good _).mp hw with ⟨hi, rfl, rfl, rfl, hm⟩
    rw [ha0_coord]
    have hc : (0 : Fin 2) = 0 ∧ i.val < N ∧ (0 : Fin (2 ^ m_star)) = 0 := ⟨rfl, hi, rfl⟩
    simp [hc, hm, le_of_lt hNR_pos]
  have hOut_zero : ∀ w : W, P_flag w → w ∉ Good → a0.ofLp w = 0 := by
    rintro ⟨⟨i, fl⟩, x, a⟩ ha hnot
    dsimp only [P_flag] at ha; subst ha; rw [ha0_coord]
    by_cases hc : fl = 0 ∧ i.val < N ∧ x = 0
    · rcases hc with ⟨rfl, hi, rfl⟩
      have hc' : (0 : Fin 2) = 0 ∧ i.val < N ∧ (0 : Fin (2 ^ m_star)) = 0 := ⟨rfl, hi, rfl⟩
      have hnm : (Fintype.equivFin ι).symm ⟨i.val, hi⟩ ∉ S_rem :=
        fun hm ↦ hnot ((hmem_Good _).mpr ⟨hi, rfl, rfl, rfl, hm⟩)
      simp [hc', hnm]
    · simp [hc]
  have hout_eq : ∀ (w : W) (j : Fin (2 ^ t)),
      alg.output (eFull (w, j)) =
        if h : w.2.2 = 1 ∧ w.1.2 = 0 ∧ j.val < M ∧ w.1.1.val < N then
          some ((Fintype.equivFin ι).symm ⟨w.1.1.val, h.2.2.2⟩)
        else none := fun w j ↦ by dsimp only [alg]; rw [Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · have hcompl0 : alg.prob f ({none} ∪ (some '' (↑S_rem : Set ι)))ᶜ = 0 := by
      rw [alg.prob_def, hfinal_eq]
      apply Finset.sum_eq_zero; intro s hs
      have hnot : alg.output s ∉ ({none} : Set (Option ι)) ∪ (some '' (↑S_rem : Set ι)) :=
        (Finset.mem_filter.mp hs).2
      rcases eFull.surjective s with ⟨⟨w, j⟩, rfl⟩
      have hΨ : (Ψ stateMid).ofLp (eFull (w, j)) = stateMid.ofLp (w, j) := by
        dsimp only [Ψ]; rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          Equiv.symm_apply_apply]
      rw [hout_eq w j] at hnot
      by_cases hcond : w.2.2 = 1 ∧ w.1.2 = 0 ∧ j.val < M ∧ w.1.1.val < N
      · simp only [hcond] at hnot
        have hnot_mem : (Fintype.equivFin ι).symm ⟨w.1.1.val, hcond.2.2.2⟩ ∉ S_rem :=
          fun hm ↦ hnot (Or.inr ⟨_, hm, rfl⟩)
        have hw_not_Good : w ∉ Good := fun hwG ↦ by
          rcases (hmem_Good w).mp hwG with ⟨_, _, _, _, hm⟩; exact hnot_mem hm
        have hsl := congrArg (fun u : EuclideanSpace ℂ W ↦ u.ofLp w) (hmid_slice j)
        simp only [hcond.2.2.1, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at hsl
        rw [hΨ, hsl, grover_marked_zero_outside P_flag Good a0 ha0_norm hOut_zero j.val hcond.1
          hw_not_Good, mul_zero, norm_zero, zero_pow (by norm_num)]
      · exfalso; apply hnot; simp [hcond]
    linarith [alg.prob_compl f ({none} ∪ (some '' (↑S_rem : Set ι)))]
  · intro hne hMsq
    have hGood_ne : Good.Nonempty := hne.map
    have hGood_le : Good.card ≤ N := hGood_card ▸ S_rem.card_le_univ
    let a_ratio : ℝ := (Good.card : ℝ) / N
    have ha_pos : 0 < a_ratio := div_pos (Nat.cast_pos.mpr hGood_ne.card_pos) hNR_pos
    have ha_le1 : a_ratio ≤ 1 := (div_le_one hNR_pos).mpr (by exact_mod_cast hGood_le)
    let θ : ℝ := Real.arcsin (Real.sqrt a_ratio)
    have hθ_pos : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha_pos)
    have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hMsin : 1 ≤ (M : ℝ) * Real.sin θ := by
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a_ratio]) (Real.sqrt_le_one.mpr ha_le1)]
      have hsq : 1 ≤ ((M : ℝ) * Real.sqrt a_ratio) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt ha_pos)]
        dsimp only [a_ratio]; rw [hGood_card, mul_div_assoc', one_le_div hNR_pos]
        exact_mod_cast hMsq
      nlinarith [mul_nonneg (le_of_lt hM_posR) (Real.sqrt_nonneg a_ratio)]
    let sliceProb (j : Fin (2 ^ t)) : ℝ :=
      ∑ w : W, if alg.output (eFull (w, j)) ∈ (some '' (↑S_rem : Set ι)) then
        ‖stateMid.ofLp (w, j)‖ ^ 2 else 0
    have hprob_eq_slices :
        alg.prob f (some '' (↑S_rem : Set ι)) = ∑ j : Fin (2 ^ t), sliceProb j := by
      rw [alg.prob_def, hfinal_eq, Finset.sum_filter,
        (Equiv.sum_comp eFull (fun s ↦
          if alg.output s ∈ (some '' (↑S_rem : Set ι)) then ‖(Ψ stateMid).ofLp s‖ ^ 2 else 0)).symm,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      have hΨp : (Ψ stateMid).ofLp (eFull (w, j)) = stateMid.ofLp (w, j) := by
        dsimp only [Ψ]; rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          Equiv.symm_apply_apply]
      rw [hΨp]
    rw [hprob_eq_slices]
    let embM : Fin M ↪ Fin (2 ^ t) :=
      ⟨fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hMt⟩,
        fun r₁ r₂ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 ^ t) → ℕ) h)⟩
    have hslice_ge : ∀ r : Fin M,
        (M : ℝ)⁻¹ * Real.sin ((2 * (r.val : ℝ) + 1) * θ) ^ 2 ≤ sliceProb (embM r) := fun r ↦ by
      have hhit_r := grover_marked_hit_sum P_flag Good hN_pos a0 ha0_norm hGood_flag hGood_norm
        hOut_zero hGood_ne hGood_le r.val
      dsimp only at hhit_r
      calc (M : ℝ)⁻¹ * Real.sin ((2 * (r.val : ℝ) + 1) * θ) ^ 2
          = ∑ w ∈ Good, (M : ℝ)⁻¹ * ‖((Gf ^ r.val) a0).ofLp w‖ ^ 2 := by
              rw [← hhit_r, Finset.mul_sum]
        _ = ∑ w ∈ Good,
              if alg.output (eFull (w, embM r)) ∈ (some '' (↑S_rem : Set ι)) then
                ‖stateMid.ofLp (w, embM r)‖ ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              rcases (hmem_Good w).mp hw with ⟨hi, ha, hfl, _, hm⟩
              have hout_mem : alg.output (eFull (w, embM r)) ∈ (some '' (↑S_rem : Set ι)) := by
                rw [hout_eq w (embM r)]
                have hc : w.2.2 = 1 ∧ w.1.2 = 0 ∧ (embM r).val < M ∧ w.1.1.val < N :=
                  ⟨ha, hfl, r.isLt, hi⟩
                simp only [hc]; exact ⟨_, hm, rfl⟩
              have hsl : stateMid.ofLp (w, embM r) =
                  (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ((Gf ^ r.val) a0).ofLp w := by
                have h := congrArg (fun u : EuclideanSpace ℂ W ↦ u.ofLp w) (hmid_slice (embM r))
                change stateMid.ofLp (w, embM r) =
                  (if r.val < M then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • (Gf ^ r.val) a0 else 0).ofLp w
                  at h
                simp only [r.isLt, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at h
                exact h
              simp only [hout_mem, ↓reduceIte]
              rw [hsl, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
                Real.sq_sqrt (le_of_lt hM_posR)]
        _ ≤ sliceProb (embM r) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
                fun _ _ _ ↦ by split_ifs <;> positivity
    have hsum_ge : (M : ℝ)⁻¹ * ∑ r ∈ Finset.range M, Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2 ≤
        ∑ j : Fin (2 ^ t), sliceProb j := by
      rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2) M,
        Finset.mul_sum]
      exact sum_le_sum_of_embedding embM
        (fun j ↦ Finset.sum_nonneg fun w _ ↦ by split_ifs <;> positivity) hslice_ge
    exact (grover_trig_avg_ge_quarter hM hθ_pos hθ_le hMsin).trans hsum_ge

end SingleHitGrover

/-! ### Adaptive Multi-Element Grover Finding via Dyadic Chernoff Epochs -/

section MultiFind

/-- Iterated doubling of the qubit register of a quantum query via `extendQuery`, matching the
query operator produced by `s` nested applications of `composeAdaptive`. -/
def iterQuery {D R : Type*} (Q : QuantumQuery D R) : ℕ → QuantumQuery D R
  | 0 => Q
  | s + 1 => extendQuery (iterQuery Q s) (iterQuery Q s).m

@[simp, grind =]
theorem iterQuery_zero {D R : Type*} (Q : QuantumQuery D R) : iterQuery Q 0 = Q := rfl

@[simp, grind =]
theorem iterQuery_succ {D R : Type*} (Q : QuantumQuery D R) (s : ℕ) :
    iterQuery Q (s + 1) = extendQuery (iterQuery Q s) (iterQuery Q s).m := rfl

/-- Embed a quantum algorithm `A` into the doubled register `extendQuery A.query A.query.m` by
acting as the identity on the untouched ancilla register initialized to `0`. -/
noncomputable def doubleAlg {D R G : Type*} (A : QuantumAlgorithm D R G) :
    QuantumAlgorithm D R G :=
  let e := extendStateEquiv A.query A.query.m
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  { query := extendQuery A.query A.query.m
    numQueries := A.numQueries
    unitaries := fun r ↦ (Φ.symm.trans (tensorRight (A.unitaries r))).trans Φ
    initState := e (A.initState, 0)
    output := fun idx ↦ A.output (e.symm idx).1 }

theorem doubleAlg_def {D R G : Type*} (A : QuantumAlgorithm D R G) :
    doubleAlg A =
      let e := extendStateEquiv A.query A.query.m
      let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
      { query := extendQuery A.query A.query.m
        numQueries := A.numQueries
        unitaries := fun r ↦ (Φ.symm.trans (tensorRight (A.unitaries r))).trans Φ
        initState := e (A.initState, 0)
        output := fun idx ↦ A.output (e.symm idx).1 } := rfl

@[simp, grind =]
theorem doubleAlg_query {D R G : Type*} (A : QuantumAlgorithm D R G) :
    (doubleAlg A).query = extendQuery A.query A.query.m := rfl

@[simp, grind =]
theorem doubleAlg_numQueries {D R G : Type*} (A : QuantumAlgorithm D R G) :
    (doubleAlg A).numQueries = A.numQueries := rfl

@[simp, grind =]
theorem doubleAlg_prob {D R G : Type*} (A : QuantumAlgorithm D R G) (f : D → R) (C : Set G) :
    (doubleAlg A).prob f C = A.prob f C := by
  classical
  let Qnext := (doubleAlg A).query
  let e : (Fin (2 ^ A.query.m) × Fin (2 ^ A.query.m)) ≃ Fin (2 ^ Qnext.m) :=
    extendStateEquiv A.query A.query.m
  let Φ : EuclideanSpace ℂ (Fin (2 ^ A.query.m) × Fin (2 ^ A.query.m)) ≃ₗᵢ[ℂ]
      QubitHilbert Qnext.m :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hB : (Φ.trans (Qnext.unitary f)).trans Φ.symm = tensorRight (A.query.unitary f) :=
    extendQuery_unitary_conj A.query A.query.m f
  have hstage : ∀ (t : ℕ) (Ut : Fin (t + 1) → _) (v : QubitHilbert A.query.m),
      evalBlockSeq (tensorRight (A.query.unitary f)) t (fun r ↦ tensorRight (Ut r))
        (embedAncilla (0 : Fin (2 ^ A.query.m)) v) =
        embedAncilla 0 (evalBlockSeq (A.query.unitary f) t Ut v) := by
    intro t; induction t with
    | zero => intro Ut v; simp [evalBlockSeq_zero, tensorRight_embedAncilla]
    | succ m ih =>
      intro Ut v
      rw [evalBlockSeq_succ, evalBlockSeq_succ]
      simp only [LinearIsometryEquiv.trans_apply]
      rw [ih (fun j ↦ Ut j.castSucc) v, tensorRight_embedAncilla, tensorRight_embedAncilla]
  have hfinal : (doubleAlg A).finalState f =
      Φ (embedAncilla (0 : Fin (2 ^ A.query.m)) (A.finalState f)) := by
    rw [(doubleAlg A).finalState_def, (doubleAlg A).evalOp_def, evalOpAux_eq_evalBlockSeq]
    change evalBlockSeq (Qnext.unitary f) A.numQueries
      (fun r ↦ (Φ.symm.trans (tensorRight (A.unitaries r))).trans Φ)
      (EuclideanSpace.single (e (A.initState, 0)) 1) = _
    rw [evalBlockSeq_conj Φ (tensorRight (A.query.unitary f)) (Qnext.unitary f) hB]
    simp only [LinearIsometryEquiv.trans_apply]
    congr 1
    have hinit : Φ.symm (EuclideanSpace.single (e (A.initState, 0)) (1 : ℂ)) =
        embedAncilla 0 (EuclideanSpace.single A.initState 1) := by
      rw [embedAncilla_single]
      dsimp only [Φ]; rw [LinearIsometryEquiv.piLpCongrLeft_symm,
        EuclideanSpace.piLpCongrLeft_single, Equiv.symm_apply_apply]
    rw [hinit, hstage, ← evalOpAux_eq_evalBlockSeq, ← A.evalOp_def, ← A.finalState_def]
  rw [(doubleAlg A).prob_def, hfinal, Finset.sum_filter,
    (Equiv.sum_comp e (fun idx ↦ if (doubleAlg A).output idx ∈ C then
      ‖(Φ (embedAncilla 0 (A.finalState f))).ofLp idx‖ ^ 2 else 0)).symm,
    Fintype.sum_prod_type, A.prob_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (2 ^ A.query.m))]
  · have hΦ : (Φ (embedAncilla 0 (A.finalState f))).ofLp (e (b₁, 0)) =
        (A.finalState f).ofLp b₁ := by
      dsimp only [Φ]; rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        Equiv.symm_apply_apply]
      change @ite ℂ ((0 : Fin (2 ^ A.query.m)) = 0) (Classical.propDecidable _)
        ((A.finalState f).ofLp b₁) 0 = _
      simp
    have hout : (doubleAlg A).output (e (b₁, 0)) = A.output b₁ := by
      change A.output (e.symm (e (b₁, 0))).1 = A.output b₁; rw [Equiv.symm_apply_apply]
    rw [hΦ, hout]
  · intro b₂ _ hb₂
    have hΦ : (Φ (embedAncilla 0 (A.finalState f))).ofLp (e (b₁, b₂)) = 0 := by
      dsimp only [Φ]; rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        Equiv.symm_apply_apply]
      change @ite ℂ (b₂ = 0) (Classical.propDecidable _) ((A.finalState f).ofLp b₁) 0 = 0
      simp [hb₂]
    simp [hΦ]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Lift a quantum algorithm `A` across `s` applications of `doubleAlg` so that its query operator
becomes `iterQuery A.query s` while preserving its query count and output distribution. -/
noncomputable def liftIterQuery {D R G : Type*} :
    ℕ → QuantumAlgorithm D R G → QuantumAlgorithm D R G
  | 0, A => A
  | s + 1, A => doubleAlg (liftIterQuery s A)

@[simp, grind =]
theorem liftIterQuery_zero {D R G : Type*} (A : QuantumAlgorithm D R G) :
    liftIterQuery 0 A = A := rfl

@[simp, grind =]
theorem liftIterQuery_succ {D R G : Type*} (s : ℕ) (A : QuantumAlgorithm D R G) :
    liftIterQuery (s + 1) A = doubleAlg (liftIterQuery s A) := rfl

@[simp, grind =]
theorem liftIterQuery_query {D R G : Type*} (s : ℕ) (A : QuantumAlgorithm D R G) :
    (liftIterQuery s A).query = iterQuery A.query s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [ih]

@[simp, grind =]
theorem liftIterQuery_numQueries {D R G : Type*} (s : ℕ) (A : QuantumAlgorithm D R G) :
    (liftIterQuery s A).numQueries = A.numQueries := by
  induction s with
  | zero => rfl
  | succ s ih => simp [ih]

@[simp, grind =]
theorem liftIterQuery_prob {D R G : Type*} (s : ℕ) (A : QuantumAlgorithm D R G)
    (f : D → R) (C : Set G) :
    (liftIterQuery s A).prob f C = A.prob f C := by
  induction s with
  | zero => rfl
  | succ s ih => simp [ih]

private lemma prob_eq_sum_singleton {D R Ω : Type*} [Fintype Ω]
    (A : QuantumAlgorithm D R Ω) (f : D → R) (C : Set Ω) [DecidablePred (· ∈ C)] :
    A.prob f C = ∑ ω ∈ Finset.univ.filter (· ∈ C), A.prob f {ω} := by
  classical
  rw [A.prob_def]; simp_rw [A.prob_def]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun s ↦ A.output s ∈ C)) (t := Finset.univ.filter (· ∈ C))
    (g := A.output) (fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2])
    (fun s ↦ ‖(A.finalState f).ofLp s‖ ^ 2)).symm
  refine hfib.trans (Finset.sum_congr rfl fun ω hω ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl)
  have hmem : ω ∈ C := (Finset.mem_filter.mp hω).2
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩

private lemma prob_sum_univ_singleton {D R Ω : Type*} [Fintype Ω]
    (A : QuantumAlgorithm D R Ω) (f : D → R) :
    ∑ ω : Ω, A.prob f {ω} = 1 := by
  have h := prob_eq_sum_singleton A f Set.univ
  rw [A.prob_univ f] at h; simpa using h.symm

private lemma adaptive_markov_chain {D R Ω : Type*} [Fintype Ω]
    (Q : QuantumQuery D R) (ω₀ : Ω)
    (steps : List (ℕ × (Ω → QuantumAlgorithm D R Ω)))
    (hQ : ∀ p ∈ steps, ∀ ω, (p.2 ω).query = Q)
    (hn : ∀ p ∈ steps, ∀ ω, (p.2 ω).numQueries = p.1) :
    ∃ (A : QuantumAlgorithm D R Ω),
      A.query = iterQuery Q steps.length ∧
      A.numQueries = (steps.map Prod.fst).sum ∧
      ∀ (f : D → R) (g : Ω → ℝ),
        (∑ ω : Ω, A.prob f {ω} * g ω) =
          steps.foldr (fun p acc ω ↦ ∑ ω' : Ω, (p.2 ω).prob f {ω'} * acc ω') g ω₀ := by
  classical
  induction steps using List.reverseRecOn with
  | nil =>
    let A₀ : QuantumAlgorithm D R Ω :=
      { query := Q, numQueries := 0, unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ _,
        initState := 0, output := fun _ ↦ ω₀ }
    refine ⟨A₀, rfl, rfl, fun f g ↦ ?_⟩
    simp only [List.foldr_nil]
    have hprob : ∀ ω : Ω, A₀.prob f {ω} = if ω = ω₀ then 1 else 0 := fun ω ↦ by
      rw [A₀.prob_def]
      by_cases h : ω = ω₀
      · subst h; simp only [↓reduceIte]
        have hf1 : Finset.univ.filter (fun s ↦ A₀.output s ∈ ({ω} : Set Ω)) = Finset.univ := by
          ext s; simp [A₀]
        rw [hf1]; exact A₀.sum_norm_sq_finalState f
      · simp [A₀, h, Ne.symm h]
    simp_rw [hprob]; simp
  | append_singleton init last ih =>
    rcases ih (fun p hp ↦ hQ p (List.mem_append_left _ hp))
      (fun p hp ↦ hn p (List.mem_append_left _ hp)) with ⟨A_prev, hQ_prev, hn_prev, hE_prev⟩
    let lastLifted (ω : Ω) := liftIterQuery init.length (last.2 ω)
    have hQ_lifted : ∀ ω, (lastLifted ω).query = iterQuery Q init.length :=
      fun ω ↦ by simp [lastLifted, hQ last (by simp) ω]
    have hn_lifted : ∀ ω, (lastLifted ω).numQueries = last.1 :=
      fun ω ↦ by simp [lastLifted, hn last (by simp) ω]
    let A_next := composeAdaptive (iterQuery Q init.length) A_prev hQ_prev hn_prev
      lastLifted hQ_lifted hn_lifted
    refine ⟨A_next, by simp [A_next], by simp [A_next], fun f g ↦ ?_⟩
    let stepOp (p : ℕ × (Ω → QuantumAlgorithm D R Ω)) (acc : Ω → ℝ) (ω : Ω) : ℝ :=
      ∑ ω' : Ω, (p.2 ω).prob f {ω'} * acc ω'
    have hprob_next : ∀ ω' : Ω,
        A_next.prob f {ω'} = ∑ ω : Ω, A_prev.prob f {ω} * (last.2 ω).prob f {ω'} :=
      fun ω' ↦ by simp [A_next, composeAdaptive_prob_fintype, lastLifted]
    have hexp : (∑ ω' : Ω, A_next.prob f {ω'} * g ω') =
        ∑ ω : Ω, A_prev.prob f {ω} * stepOp last g ω := by
      simp_rw [hprob_next, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [stepOp]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change (∑ ω : Ω, A_next.prob f {ω} * g ω) = (init ++ [last]).foldr stepOp g ω₀
    rw [hexp, hE_prev f (stepOp last g), List.foldr_append, List.foldr_cons, List.foldr_nil]

private lemma foldr_replicate_apply {α β : Type*} (T : ℕ) (x : α) (F : α → β → β) (g : β) :
    (List.replicate T x).foldr F g = ((F x)^[T]) g := by
  induction T with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

/-- Exponential potential bound for `T` adaptive Grover trials at threshold `r_min ≥ 1`: if valid
transitions either preserve `S_rem_card` or decrement it by `1`, invalid states never reach valid
states, and every valid state with `r_min ≤ S_rem_card ω` decrements `S_rem_card` with probability
at least `1 / 4`, then after `T` steps from `S_rem_card ω ≤ 2 * r_min` the probability that
`valid ω' ∧ r_min ≤ S_rem_card ω'` holds is at most `exp (-T / 16 + (2 / 3) * r_min)`. -/
private lemma epoch_mgf_bound {Ω : Type*} [Fintype Ω]
    (S_rem_card : Ω → ℕ) (valid : Ω → Prop) [DecidablePred valid]
    (r_min : ℕ) (hr : 1 ≤ r_min)
    (T : ℕ) (probStep : Ω → Ω → ℝ)
    (hprob_nn : ∀ ω ω', 0 ≤ probStep ω ω')
    (hprob_sum : ∀ ω, ∑ ω' : Ω, probStep ω ω' = 1)
    (hvalid_inv : ∀ ω ω', valid ω → 0 < probStep ω ω' →
      valid ω' ∧ (S_rem_card ω' = S_rem_card ω ∨ S_rem_card ω' + 1 = S_rem_card ω))
    (hvalid_rev : ∀ ω ω', 0 < probStep ω ω' → valid ω' → valid ω)
    (hhit : ∀ ω, valid ω → r_min ≤ S_rem_card ω →
      (1 / 4 : ℝ) ≤ ∑ ω' ∈ Finset.univ.filter (fun ω' ↦ S_rem_card ω' + 1 = S_rem_card ω),
        probStep ω ω') :
    let P_step : (Ω → ℝ) → (Ω → ℝ) := fun g ω ↦ ∑ ω' : Ω, probStep ω ω' * g ω'
    ∀ ω : Ω, valid ω → S_rem_card ω ≤ 2 * r_min →
      (P_step^[T] (fun ω' ↦ if valid ω' ∧ r_min ≤ S_rem_card ω' then 1 else 0)) ω ≤
        Real.exp (-(T : ℝ) / 16 + (2 / 3 : ℝ) * r_min) := by
  intro P_step
  classical
  let pot : Ω → ℝ := fun ω ↦
    if valid ω ∧ r_min ≤ S_rem_card ω then (4 / 3 : ℝ) ^ (S_rem_card ω - r_min + 1) else 0
  have hpot_nn : ∀ ω, 0 ≤ pot ω := fun ω ↦ by dsimp only [pot]; split_ifs <;> positivity
  have hpot_step : ∀ ω, P_step pot ω ≤ (15 / 16 : ℝ) * pot ω := by
    intro ω
    by_cases hv : valid ω ∧ r_min ≤ S_rem_card ω
    · rcases hv with ⟨hval, hge⟩
      have hpot_ω : pot ω = (4 / 3 : ℝ) ^ (S_rem_card ω - r_min + 1) := by simp [pot, hval, hge]
      let Hset := Finset.univ.filter (fun ω' : Ω ↦ S_rem_card ω' + 1 = S_rem_card ω)
      have hbound_each : ∀ ω' : Ω,
          probStep ω ω' * pot ω' ≤
            probStep ω ω' * (if ω' ∈ Hset then (3 / 4 : ℝ) * pot ω else pot ω) := by
        intro ω'
        rcases eq_or_lt_of_le (hprob_nn ω ω') with hp0 | hp_pos
        · rw [← hp0]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hp_pos)
          rcases hvalid_inv ω ω' hval hp_pos with ⟨hval', hcard⟩
          by_cases hmem : ω' ∈ Hset
          · simp only [hmem, ↓reduceIte, hpot_ω]
            have hdec : S_rem_card ω' + 1 = S_rem_card ω := (Finset.mem_filter.mp hmem).2
            by_cases hge' : r_min ≤ S_rem_card ω'
            · have hpot_ω' : pot ω' = (4 / 3 : ℝ) ^ (S_rem_card ω' - r_min + 1) := by
                simp [pot, hval', hge']
              have hexp_eq : S_rem_card ω - r_min + 1 = (S_rem_card ω' - r_min + 1) + 1 := by omega
              have heq_rhs :
                  (3 / 4 : ℝ) * (4 / 3 : ℝ) ^ (S_rem_card ω - r_min + 1) =
                    (4 / 3 : ℝ) ^ (S_rem_card ω' - r_min + 1) := by rw [hexp_eq, pow_succ]; ring
              rw [hpot_ω', heq_rhs]
            · have hpot_ω' : pot ω' = 0 := by simp [pot, hge']
              rw [hpot_ω']; positivity
          · simp only [hmem, ↓reduceIte]
            have hnot_dec : S_rem_card ω' + 1 ≠ S_rem_card ω := by simpa [Hset] using hmem
            have heq_card : S_rem_card ω' = S_rem_card ω := hcard.resolve_right hnot_dec
            have hpot_ω' : pot ω' = pot ω := by simp [pot, hval', hval, heq_card]
            rw [hpot_ω']
      have hsum_le : P_step pot ω ≤
          ∑ ω' : Ω, probStep ω ω' * (if ω' ∈ Hset then (3 / 4 : ℝ) * pot ω else pot ω) :=
        Finset.sum_le_sum fun ω' _ ↦ hbound_each ω'
      have hrewrite : (∑ ω' : Ω, probStep ω ω' *
            (if ω' ∈ Hset then (3 / 4 : ℝ) * pot ω else pot ω)) =
          pot ω * (1 - (1 / 4 : ℝ) * ∑ ω' ∈ Hset, probStep ω ω') := by
        have h1 : ∀ ω' : Ω, probStep ω ω' * (if ω' ∈ Hset then (3 / 4 : ℝ) * pot ω else pot ω) =
            probStep ω ω' * pot ω -
              (if ω' ∈ Hset then probStep ω ω' * ((1 / 4 : ℝ) * pot ω) else 0) := fun ω' ↦ by
          by_cases hm : ω' ∈ Hset
          · simp only [hm, ↓reduceIte]; ring
          · simp only [hm, ↓reduceIte, sub_zero]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob_sum ω, one_mul,
          ← Finset.sum_filter]
        have hfH : Finset.univ.filter (fun ω' ↦ ω' ∈ Hset) = Hset := by ext x; simp
        rw [hfH, ← Finset.sum_mul]; ring
      have hp_ge := hhit ω hval hge
      calc P_step pot ω ≤ pot ω * (1 - (1 / 4 : ℝ) * ∑ ω' ∈ Hset, probStep ω ω') :=
            hsum_le.trans_eq hrewrite
        _ ≤ pot ω * (1 - (1 / 4 : ℝ) * (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (hpot_nn ω)
        _ = (15 / 16 : ℝ) * pot ω := by ring
    · have hpot0 : pot ω = 0 := by simp [pot, hv]
      rw [hpot0, mul_zero]; refine Finset.sum_nonpos fun ω' _ ↦ ?_
      rcases eq_or_lt_of_le (hprob_nn ω ω') with hp0 | hp_pos
      · rw [← hp0, zero_mul]
      · by_cases hval : valid ω
        · have hlt : S_rem_card ω < r_min := lt_of_not_ge (fun hge ↦ hv ⟨hval, hge⟩)
          rcases hvalid_inv ω ω' hval hp_pos with ⟨_, hcard⟩
          have hv' : ¬ (valid ω' ∧ r_min ≤ S_rem_card ω') := fun h ↦ by omega
          simp [pot, hv']
        · have hv' : ¬ (valid ω' ∧ r_min ≤ S_rem_card ω') :=
            fun h ↦ hval (hvalid_rev ω ω' hp_pos h.1)
          simp [pot, hv']
  have hP_mono : ∀ {g₁ g₂ : Ω → ℝ}, (∀ u, g₁ u ≤ g₂ u) → ∀ u, P_step g₁ u ≤ P_step g₂ u :=
    fun hle u ↦ Finset.sum_le_sum fun u' _ ↦ mul_le_mul_of_nonneg_left (hle u') (hprob_nn u u')
  have hP_scale : ∀ (c : ℝ) (g : Ω → ℝ) (u : Ω), P_step (fun u' ↦ c * g u') u = c * P_step g u :=
    fun c g u ↦ by
      dsimp only [P_step]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hiter_pot : ∀ (t : ℕ) (u : Ω), (P_step^[t] pot) u ≤ (15 / 16 : ℝ) ^ t * pot u := by
    intro t; induction t with
    | zero => intro u; simp
    | succ s ih =>
      intro u; rw [Function.iterate_succ_apply']
      calc P_step (P_step^[s] pot) u
          ≤ P_step (fun u' ↦ (15 / 16 : ℝ) ^ s * pot u') u := hP_mono ih u
        _ = (15 / 16 : ℝ) ^ s * P_step pot u := hP_scale _ _ u
        _ ≤ (15 / 16 : ℝ) ^ s * ((15 / 16 : ℝ) * pot u) :=
            mul_le_mul_of_nonneg_left (hpot_step u) (by positivity)
        _ = (15 / 16 : ℝ) ^ (s + 1) * pot u := by rw [pow_succ]; ring
  let ind : Ω → ℝ := fun ω' ↦ if valid ω' ∧ r_min ≤ S_rem_card ω' then 1 else 0
  have hind_le_pot : ∀ u, ind u ≤ pot u := fun u ↦ by
    by_cases h : valid u ∧ r_min ≤ S_rem_card u
    · have hi : ind u = 1 := by simp [ind, h.1, h.2]
      have hp : pot u = (4 / 3 : ℝ) ^ (S_rem_card u - r_min + 1) := by simp [pot, h.1, h.2]
      rw [hi, hp]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3)
    · simp [ind, pot, h]
  have hiter_mono : ∀ (t : ℕ) (u : Ω), (P_step^[t] ind) u ≤ (P_step^[t] pot) u := by
    intro t; induction t with
    | zero => exact hind_le_pot
    | succ s ih =>
      intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hP_mono ih u
  intro ω _ hcard_le
  have hpot_init : pot ω ≤ (4 / 3 : ℝ) ^ (2 * r_min) := by
    by_cases h : valid ω ∧ r_min ≤ S_rem_card ω
    · have hp : pot ω = (4 / 3 : ℝ) ^ (S_rem_card ω - r_min + 1) := by simp [pot, h.1, h.2]
      rw [hp]; exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) (by omega)
    · have hp : pot ω = 0 := by simp [pot, h]
      rw [hp]; positivity
  have h15 : (15 / 16 : ℝ) ^ T ≤ Real.exp ((T : ℝ) * (-(1 / 16 : ℝ))) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]) T).trans_eq
      (Real.exp_natCast_mul T _).symm
  have h43 : (4 / 3 : ℝ) ^ (2 * r_min) ≤ Real.exp (((2 * r_min : ℕ) : ℝ) * (1 / 3 : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 3 : ℝ)])
      (2 * r_min)).trans_eq (Real.exp_natCast_mul (2 * r_min) _).symm
  calc (P_step^[T] ind) ω ≤ (P_step^[T] pot) ω := hiter_mono T ω
    _ ≤ (15 / 16 : ℝ) ^ T * pot ω := hiter_pot T ω
    _ ≤ (15 / 16 : ℝ) ^ T * (4 / 3 : ℝ) ^ (2 * r_min) :=
        mul_le_mul_of_nonneg_left hpot_init (by positivity)
    _ ≤ Real.exp ((T : ℝ) * (-(1 / 16 : ℝ))) *
          Real.exp (((2 * r_min : ℕ) : ℝ) * (1 / 3 : ℝ)) :=
        mul_le_mul h15 h43 (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (-(T : ℝ) / 16 + (2 / 3 : ℝ) * r_min) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma sqrt_two_pow (h : ℕ) : Real.sqrt ((2 : ℝ) ^ h) = (Real.sqrt 2) ^ h := by
  induction h with
  | zero => simp
  | succ s ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma sum_sqrt_two_pow_le (L : ℕ) :
    ∑ h ∈ Finset.range (L + 1), (Real.sqrt 2) ^ h ≤ (2 + Real.sqrt 2) * (Real.sqrt 2) ^ L := by
  induction L with
  | zero => simp; linarith [Real.sqrt_nonneg 2]
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hstep : (2 + Real.sqrt 2) + Real.sqrt 2 = (2 + Real.sqrt 2) * Real.sqrt 2 := by
      nlinarith [hsq]
    calc (∑ h ∈ Finset.range (s + 1), (Real.sqrt 2) ^ h) + (Real.sqrt 2) ^ (s + 1)
        ≤ (2 + Real.sqrt 2) * (Real.sqrt 2) ^ s + (Real.sqrt 2) ^ (s + 1) := by linarith
      _ = ((2 + Real.sqrt 2) + Real.sqrt 2) * (Real.sqrt 2) ^ s := by rw [pow_succ]; ring
      _ = (2 + Real.sqrt 2) * (Real.sqrt 2) ^ (s + 1) := by rw [hstep, pow_succ]; ring

private lemma sum_lin_inv_sqrt_two_pow_le (L : ℕ) :
    ∑ h ∈ Finset.range (L + 1), (8 + (h : ℝ)) * ((Real.sqrt 2)⁻¹) ^ h ≤
      37 - (29 + 3 * (L : ℝ)) * ((Real.sqrt 2)⁻¹) ^ L := by
  induction L with
  | zero => norm_num
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hcoef_sqrt : 41 + 4 * (s : ℝ) ≤ (29 + 3 * (s : ℝ)) * Real.sqrt 2 := by
      have hsq_le : (41 + 4 * (s : ℝ)) ^ 2 ≤ ((29 + 3 * (s : ℝ)) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, hsq]; nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 29 + 3 * (s : ℝ)) (le_of_lt hs2_pos)]
    have hcoef : (41 + 4 * (s : ℝ)) * (Real.sqrt 2)⁻¹ ≤ 29 + 3 * (s : ℝ) :=
      (mul_inv_le_iff₀ hs2_pos).mpr hcoef_sqrt
    have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ ((Real.sqrt 2)⁻¹) ^ s)
    push_cast at ih ⊢; rw [pow_succ]; linarith

private lemma sum_two_thirds_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 / 3 : ℝ) ^ (8 + j) ≤ 1 / 8 := by
  have hgeom : ∀ s, ∑ j ∈ Finset.range s, (2 / 3 : ℝ) ^ (8 + j) =
      3 * (2 / 3 : ℝ) ^ 8 - 3 * (2 / 3 : ℝ) ^ (8 + s) := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ih, show 8 + (s + 1) = (8 + s) + 1 by omega, pow_succ]; ring
  rw [hgeom m]
  have hnn : (0 : ℝ) ≤ 3 * (2 / 3 : ℝ) ^ (8 + m) := by positivity
  have h38 : 3 * (2 / 3 : ℝ) ^ 8 ≤ (1 / 8 : ℝ) := by norm_num
  linarith

private lemma epoch_query_budget_bound {N K k_max : ℕ} (hK_pos : 1 ≤ K) (hK_le_N : K ≤ N)
    (hK_le_max : K ≤ max k_max 1) :
    let L_ep := Nat.log 2 K
    (∑ h ∈ Finset.range (L_ep + 1),
      (12 * 2 ^ h + 64 + 8 * h) * (4 * (Nat.sqrt (N / 2 ^ h) + 1) - 2)) ≤
      2048 * Nat.ceil (Real.sqrt ((max k_max 1 : ℝ) * N)) := by
  intro L_ep
  have hpow_le_K : 2 ^ L_ep ≤ K := Nat.pow_log_le_self 2 (by omega)
  let T_scale (h : ℕ) : ℕ := 12 * 2 ^ h + 64 + 8 * h
  let n_scale (h : ℕ) : ℕ := 4 * (Nat.sqrt (N / 2 ^ h) + 1) - 2
  have hterm_le : ∀ h ∈ Finset.range (L_ep + 1),
      (T_scale h : ℝ) * (n_scale h : ℝ) ≤
        Real.sqrt N * (72 * (Real.sqrt 2) ^ h + 48 * ((8 + (h : ℝ)) * ((Real.sqrt 2)⁻¹) ^ h)) := by
    intro h hh
    have hh_le : h ≤ L_ep := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have h2h_le_N : 2 ^ h ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) hh_le).trans (hpow_le_K.trans hK_le_N)
    have h2hR_pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
    have hsqrt_ge1 : 1 ≤ Real.sqrt ((N : ℝ) / (2 : ℝ) ^ h) :=
      Real.one_le_sqrt.mpr ((one_le_div h2hR_pos).mpr (by exact_mod_cast h2h_le_N))
    have hnsqrt_le : ((Nat.sqrt (N / 2 ^ h) : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / (2 : ℝ) ^ h) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ((Nat.sqrt (N / 2 ^ h) : ℕ) : ℝ) ^ 2
          = ((Nat.sqrt (N / 2 ^ h) * Nat.sqrt (N / 2 ^ h) : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((N / 2 ^ h : ℕ) : ℝ) := by exact_mod_cast Nat.sqrt_le (N / 2 ^ h)
        _ ≤ (N : ℝ) / (2 : ℝ) ^ h :=
            (le_div_iff₀ h2hR_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N (2 ^ h))
    have hn_le : (n_scale h : ℝ) ≤ 6 * Real.sqrt ((N : ℝ) / (2 : ℝ) ^ h) := by
      have hn_eq : n_scale h = 4 * Nat.sqrt (N / 2 ^ h) + 2 := by dsimp only [n_scale]; omega
      rw [hn_eq]; push_cast; linarith
    have hsqrt_split : Real.sqrt ((N : ℝ) / (2 : ℝ) ^ h) =
        Real.sqrt N * ((Real.sqrt 2)⁻¹) ^ h := by
      rw [Real.sqrt_div (by positivity), sqrt_two_pow, div_eq_mul_inv, inv_pow]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpow_cancel : (2 : ℝ) ^ h * ((Real.sqrt 2)⁻¹) ^ h = (Real.sqrt 2) ^ h := by
      rw [← mul_pow, (mul_inv_eq_iff_eq_mul₀ (ne_of_gt hs2_pos)).mpr
        (Real.mul_self_sqrt (by norm_num)).symm]
    have hT_eq : (T_scale h : ℝ) = 12 * (2 : ℝ) ^ h + 8 * (8 + (h : ℝ)) := by
      dsimp only [T_scale]; push_cast; ring
    calc (T_scale h : ℝ) * (n_scale h : ℝ)
        ≤ (12 * (2 : ℝ) ^ h + 8 * (8 + (h : ℝ))) *
            (6 * (Real.sqrt N * ((Real.sqrt 2)⁻¹) ^ h)) := by
          rw [← hT_eq, ← hsqrt_split]; exact mul_le_mul_of_nonneg_left hn_le (by positivity)
      _ = Real.sqrt N * (72 * ((2 : ℝ) ^ h * ((Real.sqrt 2)⁻¹) ^ h) +
            48 * ((8 + (h : ℝ)) * ((Real.sqrt 2)⁻¹) ^ h)) := by ring
      _ = Real.sqrt N *
            (72 * (Real.sqrt 2) ^ h + 48 * ((8 + (h : ℝ)) * ((Real.sqrt 2)⁻¹) ^ h)) := by
          rw [hpow_cancel]
  have hsum_R : ((∑ h ∈ Finset.range (L_ep + 1), T_scale h * n_scale h : ℕ) : ℝ) ≤
      2048 * Real.sqrt ((max k_max 1 : ℝ) * N) := by
    push_cast
    have h1 := Finset.sum_le_sum hterm_le
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hs2_le : 2 + Real.sqrt 2 ≤ 7 / 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hpow_sqrt_K : (Real.sqrt 2) ^ L_ep ≤ Real.sqrt K := by
      rw [← sqrt_two_pow]; exact Real.sqrt_le_sqrt (by exact_mod_cast hpow_le_K)
    have hK_sqrt_ge1 : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr (by exact_mod_cast hK_pos)
    have hsum1 : ∑ h ∈ Finset.range (L_ep + 1), (Real.sqrt 2) ^ h ≤ (7 / 2 : ℝ) * Real.sqrt K :=
      (sum_sqrt_two_pow_le L_ep).trans (mul_le_mul hs2_le hpow_sqrt_K (by positivity) (by norm_num))
    have hsum2 : ∑ h ∈ Finset.range (L_ep + 1), (8 + (h : ℝ)) * ((Real.sqrt 2)⁻¹) ^ h ≤
        37 * Real.sqrt K := by
      have h37 : ∑ h ∈ Finset.range (L_ep + 1), (8 + (h : ℝ)) * ((Real.sqrt 2)⁻¹) ^ h ≤ 37 := by
        have hinv_nn : 0 ≤ (29 + 3 * (L_ep : ℝ)) * ((Real.sqrt 2)⁻¹) ^ L_ep := by positivity
        linarith [sum_lin_inv_sqrt_two_pow_le L_ep]
      nlinarith [hK_sqrt_ge1]
    have hcomb : Real.sqrt N *
          (72 * ∑ h ∈ Finset.range (L_ep + 1), (Real.sqrt 2) ^ h +
            48 * ∑ h ∈ Finset.range (L_ep + 1), (8 + (h : ℝ)) * ((Real.sqrt 2)⁻¹) ^ h) ≤
        2028 * (Real.sqrt K * Real.sqrt N) := by
      calc Real.sqrt N * _ ≤ Real.sqrt N * (2028 * Real.sqrt K) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg N)
        _ = 2028 * (Real.sqrt K * Real.sqrt N) := by ring
    have hKN : Real.sqrt K * Real.sqrt N ≤ Real.sqrt ((max k_max 1 : ℝ) * N) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le_max)
        (by positivity))
    calc ∑ x ∈ Finset.range (L_ep + 1), (T_scale x : ℝ) * (n_scale x : ℝ)
        ≤ 2028 * (Real.sqrt K * Real.sqrt N) := h1.trans hcomb
      _ ≤ 2028 * Real.sqrt ((max k_max 1 : ℝ) * N) := mul_le_mul_of_nonneg_left hKN (by norm_num)
      _ ≤ 2048 * Real.sqrt ((max k_max 1 : ℝ) * N) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hnat_R : ((∑ h ∈ Finset.range (L_ep + 1), T_scale h * n_scale h : ℕ) : ℝ) ≤
      ((2048 * Nat.ceil (Real.sqrt ((max k_max 1 : ℝ) * N)) : ℕ) : ℝ) := by
    calc ((∑ h ∈ Finset.range (L_ep + 1), T_scale h * n_scale h : ℕ) : ℝ)
        ≤ 2048 * Real.sqrt ((max k_max 1 : ℝ) * N) := hsum_R
      _ ≤ 2048 * (Nat.ceil (Real.sqrt ((max k_max 1 : ℝ) * N)) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
      _ = _ := by push_cast; rfl
  exact Nat.cast_le.mp hnat_R

private def revConcat {α : Type*} (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | s + 1 => f s ++ revConcat f s

private def epochIter {Ω : Type*} [Fintype Ω] (probStep : ℕ → Ω → Ω → ℝ) :
    ℕ → (Ω → ℝ) → (Ω → ℝ)
  | 0, g => g
  | s + 1, g =>
      ((fun u ω ↦ ∑ ω' : Ω, probStep s ω ω' * u ω')^[12 * 2 ^ s + 64 + 8 * s])
        (epochIter probStep s g)

private lemma multi_epoch_markov_bound {Ω : Type*} [Fintype Ω]
    (S_rem_card : Ω → ℕ) (valid done : Ω → Prop) [DecidablePred valid] [DecidablePred done]
    (hdone : ∀ u, valid u → S_rem_card u = 0 → done u)
    (probStep : ℕ → Ω → Ω → ℝ)
    (hstep_nn : ∀ h ω ω', 0 ≤ probStep h ω ω')
    (hstep_sum : ∀ h ω, ∑ ω' : Ω, probStep h ω ω' = 1)
    (hstep_inv : ∀ h ω ω', valid ω → 0 < probStep h ω ω' →
      valid ω' ∧ (S_rem_card ω' = S_rem_card ω ∨ S_rem_card ω' + 1 = S_rem_card ω))
    (hstep_rev : ∀ h ω ω', 0 < probStep h ω ω' → valid ω' → valid ω)
    (hstep_hit : ∀ h ω, valid ω → 2 ^ h ≤ S_rem_card ω →
      (1 / 4 : ℝ) ≤ ∑ ω' ∈ Finset.univ.filter (fun ω' ↦ S_rem_card ω' + 1 = S_rem_card ω),
        probStep h ω ω')
    (m : ℕ) :
    let invInd : Ω → ℝ := fun ω ↦ if valid ω then 0 else 1
    let failInd : Ω → ℝ := fun ω ↦ if done ω then 0 else 1
    (∀ ω, valid ω → epochIter probStep m invInd ω = 0) ∧
      (∀ ω, valid ω → S_rem_card ω < 2 ^ m →
        epochIter probStep m failInd ω ≤ ∑ j ∈ Finset.range m, (2 / 3 : ℝ) ^ (8 + j)) := by
  intro invInd failInd
  let P_scale (h : ℕ) (g : Ω → ℝ) (ω : Ω) : ℝ := ∑ ω' : Ω, probStep h ω ω' * g ω'
  let T_scale (h : ℕ) : ℕ := 12 * 2 ^ h + 64 + 8 * h
  have hiter_zero_on_valid : ∀ h t {g : Ω → ℝ}, (∀ u, valid u → g u = 0) →
      ∀ u, valid u → ((P_scale h)^[t] g) u = 0 := by
    intro h t; induction t with
    | zero => intro g hg u hu; exact hg u hu
    | succ r ih =>
      intro g hg u hu; rw [Function.iterate_succ_apply']
      refine Finset.sum_eq_zero fun u' _ ↦ ?_
      rcases eq_or_lt_of_le (hstep_nn h u u') with hp0 | hp_pos
      · rw [← hp0, zero_mul]
      · rw [ih hg u' (hstep_inv h u u' hu hp_pos).1, mul_zero]
  have hchain_inv : ∀ k ω, valid ω → epochIter probStep k invInd ω = 0 := by
    intro k; induction k with
    | zero => intro ω hω; simp [epochIter, invInd, hω]
    | succ s ih => intro ω hω; exact hiter_zero_on_valid s (T_scale s) ih ω hω
  have hP_mono : ∀ h {g₁ g₂ : Ω → ℝ}, (∀ u, g₁ u ≤ g₂ u) →
      ∀ u, P_scale h g₁ u ≤ P_scale h g₂ u := by
    intro h _ _ hle u
    exact Finset.sum_le_sum fun u' _ ↦ mul_le_mul_of_nonneg_left (hle u') (hstep_nn h u u')
  have hiter_mono : ∀ h t {g₁ g₂ : Ω → ℝ}, (∀ u, g₁ u ≤ g₂ u) →
      ∀ u, ((P_scale h)^[t] g₁) u ≤ ((P_scale h)^[t] g₂) u := by
    intro h t; induction t with
    | zero => intro _ _ hle u; exact hle u
    | succ r ih =>
      intro g₁ g₂ hle u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hP_mono h (ih hle) u
  have hiter_add : ∀ h t (g₁ g₂ : Ω → ℝ) u,
      ((P_scale h)^[t] (fun x ↦ g₁ x + g₂ x)) u =
        ((P_scale h)^[t] g₁) u + ((P_scale h)^[t] g₂) u := by
    intro h t; induction t with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro g₁ g₂ u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [P_scale]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u' _ ↦ by rw [ih g₁ g₂ u', mul_add]
  have hiter_const : ∀ h t (c : ℝ) u, ((P_scale h)^[t] (fun _ ↦ c)) u = c := by
    intro h t c; induction t with
    | zero => intro _; rfl
    | succ r ih =>
      intro u; rw [Function.iterate_succ_apply']; dsimp only [P_scale]
      rw [Finset.sum_congr rfl (fun u' _ ↦ by rw [ih u']), ← Finset.sum_mul, hstep_sum h u, one_mul]
  have hexp_epoch : ∀ h ω, valid ω → S_rem_card ω ≤ 2 * 2 ^ h →
      ((P_scale h)^[T_scale h] (fun u ↦ if valid u ∧ 2 ^ h ≤ S_rem_card u then 1 else 0)) ω ≤
        (2 / 3 : ℝ) ^ (8 + h) := by
    intro h ω hω hrem
    have hmgf := epoch_mgf_bound S_rem_card valid (2 ^ h) (Nat.one_le_pow h 2 (by norm_num))
      (T_scale h) (probStep h) (hstep_nn h) (hstep_sum h) (hstep_inv h) (hstep_rev h)
      (hstep_hit h) ω hω hrem
    have hexp_le : -(T_scale h : ℝ) / 16 + (2 / 3 : ℝ) * (2 ^ h : ℕ) ≤
        ((8 + h : ℕ) : ℝ) * (-(1 / 2 : ℝ)) := by
      have h2h_nn : (0 : ℝ) ≤ (2 : ℝ) ^ h := by positivity
      dsimp only [T_scale]; push_cast; linarith
    have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact h32)
    calc ((P_scale h)^[T_scale h] _) ω
        ≤ Real.exp (-(T_scale h : ℝ) / 16 + (2 / 3 : ℝ) * (2 ^ h : ℕ)) := hmgf
      _ ≤ Real.exp (((8 + h : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp (-(1 / 2 : ℝ))) ^ (8 + h) := Real.exp_natCast_mul (8 + h) _
      _ ≤ (2 / 3 : ℝ) ^ (8 + h) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half (8 + h)
  have hchain_bound : ∀ k,
      (∀ ω, 0 ≤ epochIter probStep k failInd ω ∧ epochIter probStep k failInd ω ≤ 1) ∧
      (∀ ω, valid ω → S_rem_card ω < 2 ^ k →
        epochIter probStep k failInd ω ≤ ∑ j ∈ Finset.range k, (2 / 3 : ℝ) ^ (8 + j)) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun ω ↦ by dsimp only [epochIter, failInd]; split_ifs <;> norm_num, fun ω hω hlt ↦ ?_⟩
      have hd : done ω := hdone ω hω (by omega)
      simp [epochIter, failInd, hd]
    | succ s ih =>
      rcases ih with ⟨h01_s, hbound_s⟩
      let Fs := epochIter probStep s failInd
      change (∀ ω, 0 ≤ ((P_scale s)^[T_scale s] Fs) ω ∧ ((P_scale s)^[T_scale s] Fs) ω ≤ 1) ∧
        (∀ ω, valid ω → S_rem_card ω < 2 ^ (s + 1) →
          ((P_scale s)^[T_scale s] Fs) ω ≤ ∑ j ∈ Finset.range (s + 1), (2 / 3 : ℝ) ^ (8 + j))
      refine ⟨fun ω ↦ ⟨?_, ?_⟩, fun ω hω hlt ↦ ?_⟩
      · simpa [hiter_const] using hiter_mono s (T_scale s) (fun u ↦ (h01_s u).1) ω
      · simpa [hiter_const] using hiter_mono s (T_scale s) (fun u ↦ (h01_s u).2) ω
      · let cs : ℝ := ∑ j ∈ Finset.range s, (2 / 3 : ℝ) ^ (8 + j)
        let inds : Ω → ℝ := fun u ↦ if valid u ∧ 2 ^ s ≤ S_rem_card u then 1 else 0
        have hcs_nn : 0 ≤ cs := Finset.sum_nonneg fun _ _ ↦ by positivity
        have hle_split : ∀ u, Fs u ≤ (cs + inds u) + invInd u := fun u ↦ by
          have hu_le1 : Fs u ≤ 1 := (h01_s u).2
          by_cases hu : valid u
          · have hinv0 : invInd u = 0 := by simp [invInd, hu]
            by_cases hge : 2 ^ s ≤ S_rem_card u
            · have hi1 : inds u = 1 := by simp [inds, hu, hge]
              linarith
            · have hFs_le : Fs u ≤ cs := hbound_s u hu (lt_of_not_ge hge)
              have hi0 : inds u = 0 := by simp [inds, hge]
              linarith
          · have hi0 : inds u = 0 := by simp [inds, hu]
            have hinv1 : invInd u = 1 := by simp [invInd, hu]
            linarith
        have hrem : S_rem_card ω ≤ 2 * 2 ^ s := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
          omega
        have hinv_zero : ((P_scale s)^[T_scale s] invInd) ω = 0 :=
          hiter_zero_on_valid s (T_scale s) (fun u hu ↦ by simp [invInd, hu]) ω hω
        calc ((P_scale s)^[T_scale s] Fs) ω
            ≤ ((P_scale s)^[T_scale s] (fun u ↦ (cs + inds u) + invInd u)) ω :=
              hiter_mono s (T_scale s) hle_split ω
          _ = ((P_scale s)^[T_scale s] (fun u ↦ cs + inds u)) ω +
                ((P_scale s)^[T_scale s] invInd) ω := hiter_add s (T_scale s) _ invInd ω
          _ = cs + ((P_scale s)^[T_scale s] inds) ω := by
              rw [hinv_zero, add_zero, hiter_add s (T_scale s) (fun _ ↦ cs) inds ω,
                hiter_const s (T_scale s) cs ω]
          _ ≤ cs + (2 / 3 : ℝ) ^ (8 + s) := add_le_add_right (hexp_epoch s ω hω hrem) cs
          _ = ∑ j ∈ Finset.range (s + 1), (2 / 3 : ℝ) ^ (8 + j) :=
              (Finset.sum_range_succ _ s).symm
  exact ⟨hchain_inv m, (hchain_bound m).2⟩

/-- Single-measurement multi-element Grover finding via dyadic Chernoff epochs: given a finite
nonempty domain `ι`, `m_star`-bit encoding `β : R → Fin (2 ^ m_star)`, boolean predicate `P`, and
sparsity cap `k_max : ℕ`, constructs a single-measurement `QuantumAlgorithm ι R (Finset ι)` on an
iterated ancilla extension of `bhmtQuery` using at most
`2048 * ⌈√(max k_max 1 * Fintype.card ι)⌉₊` queries that never outputs false positives and finds
the entire marked set `S = {x | P (β (f x)) = true}` with probability at least `7 / 8` whenever
`S.card ≤ k_max`. -/
theorem grover_multi_find {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star))
    (P : Fin (2 ^ m_star) → Bool) (k_max : ℕ) :
    ∃ (L : ℕ) (A : QuantumAlgorithm ι R (Finset ι)),
      A.query =
        iterQuery (bhmtQuery (ι := ι) m_star (Nat.clog 2 (Fintype.card ι) + 1) β) L ∧
      A.numQueries ≤ 2048 * Nat.ceil (Real.sqrt ((max k_max 1 : ℝ) * Fintype.card ι)) ∧
      ∀ (f : ι → R),
        let S : Finset ι := Finset.univ.filter (fun x ↦ P (β (f x)))
        A.prob f {E : Finset ι | E ⊆ S} = 1 ∧
        (S.card ≤ k_max → (7 / 8 : ℝ) ≤ A.prob f {S}) := by
  classical
  let N := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  let K := min (max k_max 1) N
  have hK_pos : 1 ≤ K := le_min (le_max_right _ _) hN_pos
  have hK_le_N : K ≤ N := min_le_right _ _
  have hK_le_max : K ≤ max k_max 1 := min_le_left _ _
  let L_ep := Nat.log 2 K
  have hK_lt_pow : K < 2 ^ (L_ep + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  let t_ctrl := Nat.clog 2 N + 1
  let Q₀ := bhmtQuery (ι := ι) m_star t_ctrl β
  let M_param (h : ℕ) : ℕ := Nat.sqrt (N / 2 ^ h) + 1
  have hM_pos : ∀ h, 1 ≤ M_param h := fun _ ↦ Nat.succ_pos _
  have hM_le_ctrl : ∀ h, M_param h ≤ 2 ^ t_ctrl := fun h ↦ by
    have hsqrt : Nat.sqrt (N / 2 ^ h) ≤ N :=
      (Nat.sqrt_le_self _).trans (Nat.div_le_self N (2 ^ h))
    have hN_pow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
    have h1_pow : 1 ≤ 2 ^ Nat.clog 2 N := Nat.one_le_pow _ 2 (by norm_num)
    calc M_param h ≤ N + 1 := Nat.add_le_add_right hsqrt 1
      _ ≤ 2 ^ Nat.clog 2 N + 2 ^ Nat.clog 2 N := Nat.add_le_add hN_pow h1_pow
      _ = 2 ^ t_ctrl := by dsimp only [t_ctrl]; rw [pow_succ]; ring
  let n_scale (h : ℕ) : ℕ := 4 * M_param h - 2
  let T_scale (h : ℕ) : ℕ := 12 * 2 ^ h + 64 + 8 * h
  let updOut (E : Finset ι) : Option ι → Finset ι
    | none => E
    | some x => insert x E
  let rawHit (h : ℕ) (E : Finset ι) : QuantumAlgorithm ι R (Option ι) :=
    (grover_single_hit_verified m_star t_ctrl β P E (hM_pos h) (hM_le_ctrl h)).choose
  have hraw_spec : ∀ h E,
      (rawHit h E).query = Q₀ ∧
      (rawHit h E).numQueries = n_scale h ∧
      ∀ (f : ι → R),
        let S_rem : Finset ι := Finset.univ.filter (fun x ↦ decide (x ∉ E) && P (β (f x)))
        (rawHit h E).prob f ({none} ∪ (some '' (↑S_rem : Set ι))) = 1 ∧
        (S_rem.Nonempty → N ≤ M_param h ^ 2 * S_rem.card →
          (1 / 4 : ℝ) ≤ (rawHit h E).prob f (some '' (↑S_rem : Set ι))) :=
    fun h E ↦ (grover_single_hit_verified m_star t_ctrl β P E (hM_pos h) (hM_le_ctrl h)).choose_spec
  let stepScale (h : ℕ) (E : Finset ι) : QuantumAlgorithm ι R (Finset ι) :=
    (rawHit h E).mapOutput (updOut E)
  let epochList (h : ℕ) : List (ℕ × (Finset ι → QuantumAlgorithm ι R (Finset ι))) :=
    List.replicate (T_scale h) (n_scale h, stepScale h)
  have hchain_Q : ∀ m p, p ∈ revConcat epochList m → ∀ E, (p.2 E).query = Q₀ := by
    intro m; induction m with
    | zero => intro _ hp; cases hp
    | succ h ih =>
      intro p hp E
      rcases List.mem_append.mp hp with hp_head | hp_tail
      · rcases List.eq_of_mem_replicate hp_head with rfl; exact (hraw_spec h E).1
      · exact ih p hp_tail E
  have hchain_n : ∀ m p, p ∈ revConcat epochList m → ∀ E, (p.2 E).numQueries = p.1 := by
    intro m; induction m with
    | zero => intro _ hp; cases hp
    | succ h ih =>
      intro p hp E
      rcases List.mem_append.mp hp with hp_head | hp_tail
      · rcases List.eq_of_mem_replicate hp_head with rfl
        simpa [stepScale] using (hraw_spec h E).2.1
      · exact ih p hp_tail E
  rcases adaptive_markov_chain Q₀ ∅ (revConcat epochList (L_ep + 1))
    (hchain_Q (L_ep + 1)) (hchain_n (L_ep + 1)) with ⟨A, hAQ, hAn, hAexp⟩
  refine ⟨(revConcat epochList (L_ep + 1)).length, A, hAQ, ?_, fun f ↦ ?_⟩
  · have hsum_eq : ∀ m, ((revConcat epochList m).map Prod.fst).sum =
        ∑ h ∈ Finset.range m, T_scale h * n_scale h := by
      intro m; induction m with
      | zero => rfl
      | succ s ih =>
        dsimp only [revConcat]
        rw [List.map_append, List.sum_append, ih, Finset.sum_range_succ, add_comm]; simp [epochList]
    rw [hAn, hsum_eq (L_ep + 1)]
    exact epoch_query_budget_bound hK_pos hK_le_N hK_le_max
  · let S : Finset ι := Finset.univ.filter (fun x ↦ P (β (f x)))
    let probStep (h : ℕ) (E E' : Finset ι) : ℝ := (stepScale h E).prob f {E'}
    let stepOp (p : ℕ × (Finset ι → QuantumAlgorithm ι R (Finset ι)))
        (acc : Finset ι → ℝ) (E : Finset ι) : ℝ :=
      ∑ E' : Finset ι, (p.2 E).prob f {E'} * acc E'
    have hfold_eq : ∀ m (g : Finset ι → ℝ),
        (revConcat epochList m).foldr stepOp g = epochIter probStep m g := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ s ih =>
        intro g; dsimp only [revConcat, epochIter, epochList]
        rw [List.foldr_append, ih g]
        exact foldr_replicate_apply (T_scale s) (n_scale s, stepScale s) stepOp
          (epochIter probStep s g)
    have hSrem_eq : ∀ E : Finset ι,
        Finset.univ.filter (fun x : ι ↦ decide (x ∉ E) && P (β (f x))) = S \ E := fun E ↦ by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Bool.and_eq_true, decide_eq_true_eq]
      exact and_comm
    have hstep_sub : ∀ h E E', 0 < probStep h E E' → E ⊆ E' := by
      intro h E E' hp
      dsimp only [probStep, stepScale] at hp; rw [QuantumAlgorithm.prob_postcomp] at hp
      by_contra hnot
      have hempty : updOut E ⁻¹' ({E'} : Set (Finset ι)) = ∅ := by
        ext o; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro heq; subst heq
        cases o with
        | none => exact hnot Finset.Subset.rfl
        | some x => exact hnot (Finset.subset_insert x E)
      rw [hempty, (rawHit h E).prob_empty f] at hp; linarith
    have hstep_inv : ∀ h E E', E ⊆ S → 0 < probStep h E E' →
        E' ⊆ S ∧ ((S \ E').card = (S \ E).card ∨ (S \ E').card + 1 = (S \ E).card) := by
      intro h E E' hES hp
      have hfp := (hraw_spec h E).2.2 f |>.1
      rw [hSrem_eq E] at hfp
      let goodSet : Set (Finset ι) :=
        {F | F ⊆ S ∧ ((S \ F).card = (S \ E).card ∨ (S \ F).card + 1 = (S \ E).card)}
      have hpre : ({none} ∪ (some '' (↑(S \ E) : Set ι))) ⊆ updOut E ⁻¹' goodSet := by
        rintro o (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨hES, Or.inl rfl⟩
        · have hx' : x ∈ S \ E := hx
          have hsdiff : S \ insert x E = (S \ E).erase x := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          refine ⟨Finset.insert_subset (Finset.mem_sdiff.mp hx').1 hES, Or.inr ?_⟩
          rw [hsdiff, Finset.card_erase_add_one hx']
      have hprob1 : (stepScale h E).prob f goodSet = 1 :=
        le_antisymm ((stepScale h E).prob_le_one f goodSet)
          (by dsimp only [stepScale]; rw [QuantumAlgorithm.prob_postcomp, ← hfp]
              exact (rawHit h E).prob_mono f hpre)
      by_contra hbad
      have hsub_compl : ({E'} : Set (Finset ι)) ⊆ goodSetᶜ :=
        fun F hF ↦ (Set.mem_singleton_iff.mp hF) ▸ hbad
      have hle0 : probStep h E E' ≤ 0 :=
        calc (stepScale h E).prob f {E'} ≤ (stepScale h E).prob f goodSetᶜ :=
              (stepScale h E).prob_mono f hsub_compl
          _ = 1 - (stepScale h E).prob f goodSet := (stepScale h E).prob_compl f goodSet
          _ = 0 := by rw [hprob1, sub_self]
      linarith
    have hstep_hit : ∀ h E, E ⊆ S → 2 ^ h ≤ (S \ E).card →
        (1 / 4 : ℝ) ≤ ∑ E' ∈ Finset.univ.filter (fun E' ↦ (S \ E').card + 1 = (S \ E).card),
          probStep h E E' := by
      intro h E _ hcard
      have h2h_pos : 0 < 2 ^ h := by positivity
      have hne : (S \ E).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le h2h_pos hcard)
      have hMsq : N ≤ M_param h ^ 2 * (S \ E).card := by
        have hmod := Nat.mod_lt N h2h_pos
        have hdiv := Nat.div_add_mod N (2 ^ h)
        have hN_le_div : N ≤ (N / 2 ^ h + 1) * 2 ^ h := by
          have : N < 2 ^ h * (N / 2 ^ h + 1) := by rw [mul_add, mul_one]; omega
          rw [mul_comm]; omega
        have hsq : N / 2 ^ h + 1 ≤ M_param h ^ 2 := by
          dsimp only [M_param]; rw [sq]; exact Nat.lt_succ_sqrt (N / 2 ^ h)
        calc N ≤ (N / 2 ^ h + 1) * 2 ^ h := hN_le_div
          _ ≤ M_param h ^ 2 * 2 ^ h := Nat.mul_le_mul_right _ hsq
          _ ≤ M_param h ^ 2 * (S \ E).card := Nat.mul_le_mul_left _ hcard
      have hhit_raw := (hraw_spec h E).2.2 f |>.2
      rw [hSrem_eq E] at hhit_raw
      let decSet : Set (Finset ι) := {E' | (S \ E').card + 1 = (S \ E).card}
      have hpre_dec : (some '' (↑(S \ E) : Set ι)) ⊆ updOut E ⁻¹' decSet := by
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ S \ E := hx
        have hsdiff : S \ insert x E = (S \ E).erase x := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        change (S \ insert x E).card + 1 = (S \ E).card
        rw [hsdiff, Finset.card_erase_add_one hx']
      calc (1 / 4 : ℝ) ≤ (rawHit h E).prob f (some '' (↑(S \ E) : Set ι)) := hhit_raw hne hMsq
        _ ≤ (rawHit h E).prob f (updOut E ⁻¹' decSet) := (rawHit h E).prob_mono f hpre_dec
        _ = (stepScale h E).prob f decSet := (QuantumAlgorithm.prob_postcomp _ _ _ _).symm
        _ = _ := prob_eq_sum_singleton (stepScale h E) f decSet
    have hdone : ∀ E : Finset ι, E ⊆ S → (S \ E).card = 0 → E = S := fun E hES h0 ↦
      Finset.Subset.antisymm hES (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
    rcases multi_epoch_markov_bound (fun E ↦ (S \ E).card) (· ⊆ S) (· = S) hdone probStep
      (fun h E E' ↦ (stepScale h E).prob_nonneg f {E'})
      (fun h E ↦ prob_sum_univ_singleton (stepScale h E) f)
      hstep_inv (fun h E E' hp hE'S ↦ (hstep_sub h E E' hp).trans hE'S) hstep_hit (L_ep + 1) with
      ⟨hinv_zero, hfail_le⟩
    have hno_fp : A.prob f {E : Finset ι | E ⊆ S} = 1 := by
      have hcompl0 : A.prob f {E : Finset ι | E ⊆ S}ᶜ = 0 := by
        rw [prob_eq_sum_singleton A f {E : Finset ι | E ⊆ S}ᶜ, Finset.sum_filter]
        have heq_inv : (∑ E : Finset ι, if E ∈ ({F : Finset ι | F ⊆ S})ᶜ then A.prob f {E} else 0) =
            ∑ E : Finset ι, A.prob f {E} * (if E ⊆ S then 0 else 1) :=
          Finset.sum_congr rfl fun E _ ↦ by by_cases hES : E ⊆ S <;> simp [hES]
        rw [heq_inv, hAexp f _, hfold_eq]
        exact hinv_zero ∅ (Finset.empty_subset S)
      linarith [A.prob_compl f {E : Finset ι | E ⊆ S}]
    refine ⟨hno_fp, fun hS_card ↦ ?_⟩
    have hS_lt : (S \ ∅).card < 2 ^ (L_ep + 1) := by
      rw [Finset.sdiff_empty]
      exact (le_min (hS_card.trans (le_max_left _ _)) S.card_le_univ).trans_lt hK_lt_pow
    have hfail_prob : A.prob f ({S} : Set (Finset ι))ᶜ ≤ 1 / 8 := by
      rw [prob_eq_sum_singleton A f ({S} : Set (Finset ι))ᶜ, Finset.sum_filter]
      have heq_fail : (∑ E : Finset ι, if E ∈ ({S} : Set (Finset ι))ᶜ then A.prob f {E} else 0) =
          ∑ E : Finset ι, A.prob f {E} * (if E = S then 0 else 1) :=
        Finset.sum_congr rfl fun E _ ↦ by by_cases hES : E = S <;> simp [hES]
      rw [heq_fail, hAexp f _, hfold_eq]
      exact (hfail_le ∅ (Finset.empty_subset S) hS_lt).trans (sum_two_thirds_pow_le (L_ep + 1))
    linarith [A.prob_compl f {S}]

end MultiFind

end QuantumQuery

end
