module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import PaperLib.Analysis.BooleanFunction.ReverseHypercontractivity

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Reverse Hypercontractivity for the Boolean Hypercube Noise Semigroup

Specialization of `BooleanFunction.mos_reverse_hypercontractivity` to the uniform two-point
product Bernoulli($1/2$) space $(\iota \to \mathrm{Bool}, 2^{-|\iota|})$ and the
Beckner–Ornstein–Uhlenbeck noise operator `BooleanFunction.noiseOp`:

- **Product-to-hypercube bridge**: equivalence of `prodMarkovExpect` with `cubeExpect`
  (`prodMarkovExpect_bool_eq_cubeExpect`) and of `prodMarkovOp` at $t = \log(1/\vartheta)$ with
  `noiseOp θ` (`prodMarkovOp_bool_eq_noiseOp`).
- **Negative-moment reverse hypercontractivity & threshold optimality**: for $0 < \vartheta < 1$,
  $s = \vartheta^{-1/2} - 1$, and strictly positive $f : (\iota \to \mathrm{Bool}) \to (0, \infty)$
  with $\mathbb{E}[f] = 1$, $\mathbb{E}[(T_\vartheta f)^{-s}] \le \mathbb{E}[f^2]$
  (`reverse_hypercontractivity_noiseOp`), together with an explicit witness showing that
  $\mathbb{E}[(T_\vartheta f)^{-s'}]$ can exceed $\mathbb{E}[f^2]$ for
  $s' > \log 4 / \log(1 / (1 - \vartheta))$ (`exists_cubeExpect_noiseOp_neg_rpow_gt`).

## Main declarations

- `BooleanFunction.prodMarkovExpect_bool_eq_cubeExpect`,
  `BooleanFunction.prodMarkovOp_bool_eq_noiseOp`,
  `BooleanFunction.reverse_hypercontractivity_noiseOp`,
  `BooleanFunction.exists_cubeExpect_noiseOp_neg_rpow_gt`.

## References

* Qiang Wu, *Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster
  Expansion*, arXiv:2610.37630 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Finset
open scoped BigOperators BooleanFunction

section HypercubeReverseHC

private lemma cubeExpect_pos {ι : Type*} [Fintype ι] {g : (ι → Bool) → ℝ}
    (hg : ∀ x, 0 < g x) : 0 < cubeExpect g := by
  rw [cubeExpect_def]
  have hne : (Finset.univ : Finset (ι → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  exact div_pos (Finset.sum_pos (fun x _ ↦ hg x) hne) (by positivity)

private lemma sum_eq_card_mul_cubeExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) :
    ∑ x : ι → Bool, g x = (2 : ℝ) ^ Fintype.card ι * cubeExpect g := by
  rw [cubeExpect_def]
  have hsum : ∑ x : ι → Bool, g x =
      ∑ x ∈ (@Finset.univ (ι → Bool) instFintypeBoolCube), g x :=
    @Fintype.sum_equiv (ι → Bool) (ι → Bool) ℝ Pi.instFintype (@instFintypeBoolCube ι _)
      _ (Equiv.refl (ι → Bool)) g g fun _ ↦ rfl
  rw [hsum, mul_div_cancel₀ _ (by positivity)]

/-- Under the uniform product Bernoulli($1/2$) measure on $\iota \to \mathrm{Bool}$,
`prodMarkovExpect` coincides with `BooleanFunction.cubeExpect`. -/
theorem prodMarkovExpect_bool_eq_cubeExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    prodMarkovExpect (fun (_ : ι) (_ : Bool) ↦ (1 / 2 : ℝ)) f = cubeExpect f := by
  rw [prodMarkovExpect_def, cubeExpect_def]
  simp only [Finset.prod_const, Finset.card_univ, one_div, inv_pow]
  rw [← Finset.mul_sum, div_eq_inv_mul]
  congr 1
  exact @Fintype.sum_equiv (ι → Bool) (ι → Bool) ℝ Pi.instFintype (@instFintypeBoolCube ι _)
    _ (Equiv.refl (ι → Bool)) f f fun _ ↦ rfl

/-- For $0 < \vartheta$, the uniform product Markov operator $T_{\log(1/\vartheta)}$ on
$\iota \to \mathrm{Bool}$ coincides with `BooleanFunction.noiseOp` at correlation $\vartheta$. -/
theorem prodMarkovOp_bool_eq_noiseOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {θ : ℝ} (hθ : 0 < θ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    prodMarkovOp (fun (_ : ι) (_ : Bool) ↦ (1 / 2 : ℝ)) (Real.log (1 / θ)) f x =
      noiseOp θ f x := by
  rw [prodMarkovOp_def, noiseOp_eq_sum_noiseKernel]
  refine @Fintype.sum_equiv (ι → Bool) (ι → Bool) ℝ Pi.instFintype (@instFintypeBoolCube ι _)
    _ (Equiv.refl (ι → Bool)) _ _ fun y ↦ ?_
  congr 1
  rw [prodMarkovKernel_def, noiseKernel_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show -Real.log (1 / θ) = Real.log θ by rw [one_div, Real.log_inv, neg_neg], Real.exp_log hθ]
  cases hxi : x i <;> cases hyi : y i <;>
    simp [hyi, CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true] <;>
    ring

/-- **Negative-moment reverse hypercontractivity for the Boolean noise semigroup**:
for every $0 < \vartheta < 1$, $s = \vartheta^{-1/2} - 1$, and strictly positive function
$f : (\iota \to \mathrm{Bool}) \to (0, \infty)$ with $\mathbb{E}[f] = 1$,
$\mathbb{E}[(T_\vartheta f)^{-s}] \le \mathbb{E}[f^2]$. -/
theorem reverse_hypercontractivity_noiseOp {ι : Type*} [Fintype ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 < f x) (hf_mean : cubeExpect f = 1) :
    cubeExpect (fun x ↦ (noiseOp θ f x) ^ (-(θ ^ (-(1 / 2 : ℝ)) - 1))) ≤
      cubeExpect (fun x ↦ f x ^ 2) := by
  classical
  let μ : ι → Bool → ℝ := fun _ _ ↦ 1 / 2
  have hμ : ∀ i b, 0 ≤ μ i b := fun _ _ ↦ by norm_num
  have hμ_sum : ∀ i, ∑ b : Bool, μ i b = 1 := fun _ ↦ by norm_num
  set s : ℝ := θ ^ (-(1 / 2 : ℝ)) - 1
  set q : ℝ := -s
  set p : ℝ := 1 - θ ^ (1 / 2 : ℝ)
  have hθ_half_pos : 0 < θ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hθ0 _
  have hθ_half_lt : θ ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hθ0.le hθ1 (by norm_num)
  have hθ_nhalf_gt : 1 < θ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hθ0.le]
    exact (one_lt_inv₀ hθ_half_pos).mpr hθ_half_lt
  have hs_pos : 0 < s := sub_pos.mpr hθ_nhalf_gt
  have hq_neg : q < 0 := neg_neg_of_pos hs_pos
  have hp_pos : 0 < p := sub_pos.mpr hθ_half_lt
  have hp1 : p < 1 := sub_lt_self 1 hθ_half_pos
  have hqp : q ≤ p := (hq_neg.trans hp_pos).le
  have ht_eq : Real.log ((1 - q) / (1 - p)) = Real.log (1 / θ) := by
    have h1mq : 1 - q = θ ^ (-(1 / 2 : ℝ)) := by dsimp [q, s]; ring
    have h1mp : 1 - p = θ ^ (1 / 2 : ℝ) := by dsimp [p]; ring
    rw [h1mq, h1mp, ← Real.rpow_sub hθ0, show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hmos := mos_reverse_hypercontractivity hμ hμ_sum hqp hp1 ht_eq.le hf
  rw [prodMarkovPowerNorm_of_ne_zero μ hp_pos.ne',
    prodMarkovPowerNorm_of_ne_zero μ hq_neg.ne] at hmos
  have hop_fun : prodMarkovOp μ (Real.log (1 / θ)) f = noiseOp θ f :=
    funext fun x ↦ prodMarkovOp_bool_eq_noiseOp hθ0 f x
  rw [hop_fun, prodMarkovExpect_bool_eq_cubeExpect, prodMarkovExpect_bool_eq_cubeExpect] at hmos
  have hEfp_pos : 0 < cubeExpect (fun x ↦ f x ^ p) :=
    cubeExpect_pos fun x ↦ Real.rpow_pos_of_pos (hf x) p
  have hmos_pow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hEfp_pos (1 / p))
    hmos hq_neg.le
  have hnois_pos : ∀ x, 0 < noiseOp θ f x := fun x ↦ by
    rw [← prodMarkovOp_bool_eq_noiseOp hθ0 f x]
    exact prodMarkovOp_pos hμ hμ_sum (Real.log_nonneg ((one_le_div hθ0).mpr hθ1.le)) hf x
  have hEfq_pos : 0 < cubeExpect (fun x ↦ noiseOp θ f x ^ q) :=
    cubeExpect_pos fun x ↦ Real.rpow_pos_of_pos (hnois_pos x) q
  rw [← Real.rpow_mul hEfq_pos.le, one_div_mul_cancel hq_neg.ne, Real.rpow_one,
    ← Real.rpow_mul hEfp_pos.le, one_div_mul_eq_div] at hmos_pow
  set r₁ : ℝ := 2 - p
  set r₂ : ℝ := (2 - p) / (1 - p)
  have h2mp_pos : 0 < 2 - p := by linarith
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; linarith
  have hpq_conj : Real.HolderConjugate r₁ r₂ := by
    refine Real.holderConjugate_iff.mpr ⟨hr₁_gt, ?_⟩
    dsimp [r₁, r₂]; field_simp [h2mp_pos.ne', h1mp_pos.ne']; ring
  have hhold_sum := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun x : ι → Bool ↦ f x ^ (p / r₁))
    (g := fun x : ι → Bool ↦ f x ^ (2 * ((1 - p) / r₁))) hpq_conj
    (fun x _ ↦ Real.rpow_nonneg (hf x).le _) (fun x _ ↦ Real.rpow_nonneg (hf x).le _)
  have hsum_f : ∑ x : ι → Bool, f x ^ (p / r₁) * f x ^ (2 * ((1 - p) / r₁)) =
      ∑ x : ι → Bool, f x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_add (hf x)]
    have hexp : p / r₁ + 2 * ((1 - p) / r₁) = 1 := by
      dsimp [r₁]; field_simp [h2mp_pos.ne']; ring
    rw [hexp, Real.rpow_one]
  have hsum_fp : (∑ x : ι → Bool, (f x ^ (p / r₁)) ^ r₁) ^ (1 / r₁) =
      (∑ x : ι → Bool, f x ^ p) ^ (1 / r₁) := by
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (hf x).le, div_mul_cancel₀ _ h2mp_pos.ne']
  have hsum_f2 : (∑ x : ι → Bool, (f x ^ (2 * ((1 - p) / r₁))) ^ r₂) ^ (1 / r₂) =
      (∑ x : ι → Bool, f x ^ 2) ^ (1 / r₂) := by
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (hf x).le]
    have hexp : 2 * ((1 - p) / r₁) * r₂ = 2 := by
      dsimp [r₁, r₂]; field_simp [h2mp_pos.ne', h1mp_pos.ne']
    rw [hexp, Real.rpow_two]
  rw [hsum_f, hsum_fp, hsum_f2] at hhold_sum
  have hinv_sum : 1 / r₁ + 1 / r₂ = 1 := by
    dsimp [r₁, r₂]; field_simp [h2mp_pos.ne', h1mp_pos.ne']; ring
  have hEf2_pos : 0 < cubeExpect (fun x ↦ f x ^ 2) :=
    cubeExpect_pos fun x ↦ sq_pos_of_pos (hf x)
  have hhold_exp : 1 ≤ cubeExpect (fun x ↦ f x ^ p) ^ (1 / r₁) *
      cubeExpect (fun x ↦ f x ^ 2) ^ (1 / r₂) := by
    have hsum1 : ∑ x : ι → Bool, f x = (2 : ℝ) ^ Fintype.card ι := by
      rw [sum_eq_card_mul_cubeExpect f, hf_mean, mul_one]
    have hsum2 : (∑ x : ι → Bool, f x ^ p) ^ (1 / r₁) =
        ((2 : ℝ) ^ Fintype.card ι) ^ (1 / r₁) * cubeExpect (fun x ↦ f x ^ p) ^ (1 / r₁) := by
      rw [sum_eq_card_mul_cubeExpect (fun x ↦ f x ^ p),
        Real.mul_rpow (by positivity) hEfp_pos.le]
    have hsum3 : (∑ x : ι → Bool, f x ^ 2) ^ (1 / r₂) =
        ((2 : ℝ) ^ Fintype.card ι) ^ (1 / r₂) * cubeExpect (fun x ↦ f x ^ 2) ^ (1 / r₂) := by
      rw [sum_eq_card_mul_cubeExpect (fun x ↦ f x ^ 2),
        Real.mul_rpow (by positivity) hEf2_pos.le]
    rw [hsum1, hsum2, hsum3] at hhold_sum
    have hcard_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    have hcard_split : (2 : ℝ) ^ Fintype.card ι =
        ((2 : ℝ) ^ Fintype.card ι) ^ (1 / r₁) * ((2 : ℝ) ^ Fintype.card ι) ^ (1 / r₂) := by
      rw [← Real.rpow_add hcard_pos, hinv_sum, Real.rpow_one]
    have hrhs_eq : (((2 : ℝ) ^ Fintype.card ι) ^ (1 / r₁) *
          cubeExpect (fun x ↦ f x ^ p) ^ (1 / r₁)) *
        (((2 : ℝ) ^ Fintype.card ι) ^ (1 / r₂) *
          cubeExpect (fun x ↦ f x ^ 2) ^ (1 / r₂)) =
        (2 : ℝ) ^ Fintype.card ι * (cubeExpect (fun x ↦ f x ^ p) ^ (1 / r₁) *
          cubeExpect (fun x ↦ f x ^ 2) ^ (1 / r₂)) := by
      nth_rw 3 [hcard_split]; ring
    rw [hrhs_eq] at hhold_sum
    nth_rw 1 [← mul_one ((2 : ℝ) ^ Fintype.card ι)] at hhold_sum
    exact le_of_mul_le_mul_left hhold_sum hcard_pos
  have hpow2 : 1 ≤ cubeExpect (fun x ↦ f x ^ p) *
      cubeExpect (fun x ↦ f x ^ 2) ^ (1 - p) := by
    have h := Real.rpow_le_rpow zero_le_one hhold_exp h2mp_pos.le
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hEfp_pos.le _)
      (Real.rpow_nonneg hEf2_pos.le _), ← Real.rpow_mul hEfp_pos.le,
      ← Real.rpow_mul hEf2_pos.le, one_div_mul_cancel h2mp_pos.ne', Real.rpow_one,
      show (1 / r₂) * r₁ = 1 - p by dsimp [r₁, r₂]; field_simp [h2mp_pos.ne', h1mp_pos.ne']] at h
    exact h
  have hEf2_le_Efp : cubeExpect (fun x ↦ f x ^ 2) ^ (-(1 - p)) ≤
      cubeExpect (fun x ↦ f x ^ p) := by
    rw [Real.rpow_neg hEf2_pos.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hEf2_pos _)]
    linarith
  have hneg_sp : -s / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hq_neg.le hp_pos.le
  have hfinal := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hEf2_pos _) hEf2_le_Efp hneg_sp
  rw [← Real.rpow_mul hEf2_pos.le] at hfinal
  have hexp_eq : -(1 - p) * (-s / p) = 1 := by
    have hsp : s = p / (1 - p) := by
      dsimp [s, p]
      rw [show 1 - (1 - θ ^ (1 / 2 : ℝ)) = θ ^ (1 / 2 : ℝ) by ring]
      field_simp [hθ_half_pos.ne']
      rw [sub_mul, ← Real.rpow_add hθ0, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        Real.rpow_zero, one_mul]
    rw [hsp]; field_simp [hp_pos.ne', h1mp_pos.ne']
  rw [hexp_eq, Real.rpow_one] at hfinal
  exact hmos_pow.trans hfinal

/-- **Optimality of negative-moment thresholds**: for every nonempty hypercube
$\iota \to \mathrm{Bool}$, correlation $0 < \vartheta < 1$, and exponent $s' > 0$ with
$\log 4 / \log(1 / (1 - \vartheta)) < s'$, there exists a strictly positive function
$f : (\iota \to \mathrm{Bool}) \to (0, \infty)$ with $\mathbb{E}[f] = 1$ such that
$\mathbb{E}[(T_\vartheta f)^{-s'}] > \mathbb{E}[f^2]$. -/
theorem exists_cubeExpect_noiseOp_neg_rpow_gt {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ s' : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hs' : Real.log 4 / Real.log (1 / (1 - θ)) < s') :
    ∃ f : (ι → Bool) → ℝ,
      (∀ x, 0 < f x) ∧
      cubeExpect f = 1 ∧
      cubeExpect (fun x ↦ f x ^ 2) < cubeExpect (fun x ↦ (noiseOp θ f x) ^ (-s')) := by
  classical
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1mθ_lt : 1 - θ < 1 := sub_lt_self 1 hθ0
  have hlog_den_pos : 0 < Real.log (1 / (1 - θ)) :=
    Real.log_pos ((one_lt_div h1mθ_pos).mpr h1mθ_lt)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hs'_pos : 0 < s' := lt_trans (div_pos hlog4_pos hlog_den_pos) hs'
  have hlog_ineq : Real.log (1 - θ) < Real.log ((4 : ℝ) ^ (-1 / s')) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.log_exp]
    have hmul : Real.log 4 < s' * Real.log (1 / (1 - θ)) := (div_lt_iff₀ hlog_den_pos).mp hs'
    rw [one_div, Real.log_inv] at hmul
    have hdiv : Real.log 4 / s' < -Real.log (1 - θ) := (div_lt_iff₀' hs'_pos).mpr hmul
    linarith [show (-1 / s') * Real.log 4 = -(Real.log 4 / s') by ring]
  have h4_gt : 1 - θ < (4 : ℝ) ^ (-1 / s') :=
    (Real.log_lt_log_iff h1mθ_pos (Real.rpow_pos_of_pos (by norm_num) _)).mp hlog_ineq
  have h4_lt : (4 : ℝ) ^ (-1 / s') < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hs'_pos)
  set a : ℝ := (1 - (4 : ℝ) ^ (-1 / s')) / θ
  have ha_pos : 0 < a := div_pos (sub_pos.mpr h4_lt) hθ0
  have ha_lt : a < 1 := (div_lt_one hθ0).mpr (by linarith)
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hEw : cubeExpect (walshChar ({i₀} : Finset ι)) = 0 := by
    simp only [cubeExpect_walshChar, Finset.singleton_nonempty, ↓reduceIte]
  refine ⟨fun x ↦ 1 + a * walshChar {i₀} x, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    rcases walshChar_eq_one_or_neg_one ({i₀} : Finset ι) x with h1 | h1 <;>
      rw [h1] <;> linarith
  · rw [cubeExpect_add, cubeExpect_const, cubeExpect_smul, hEw, mul_zero, add_zero]
  · have hsq_eq : (fun x : ι → Bool ↦ (1 + a * walshChar {i₀} x) ^ 2) =
        fun x ↦ (1 + a ^ 2) + (2 * a) * walshChar {i₀} x := by
      ext x
      have hsig_sq : walshChar ({i₀} : Finset ι) x ^ 2 = 1 := walshChar_sq {i₀} x
      calc (1 + a * walshChar {i₀} x) ^ 2
          = 1 + 2 * a * walshChar {i₀} x + a ^ 2 * walshChar {i₀} x ^ 2 := by ring
        _ = (1 + a ^ 2) + (2 * a) * walshChar {i₀} x := by rw [hsig_sq]; ring
    have hEf2 : cubeExpect (fun x : ι → Bool ↦ (1 + a * walshChar {i₀} x) ^ 2) = 1 + a ^ 2 := by
      rw [hsq_eq, cubeExpect_add, cubeExpect_const, cubeExpect_smul, hEw, mul_zero, add_zero]
    have hnois_eq : noiseOp θ (fun x : ι → Bool ↦ 1 + a * walshChar {i₀} x) =
        fun x ↦ 1 + θ * a * walshChar {i₀} x := by
      rw [noiseOp_add, noiseOp_const, noiseOp_smul, noiseOp_walshChar,
        Finset.card_singleton, pow_one]
      ext x; ring
    have hEnois :
        cubeExpect (fun x ↦ (noiseOp θ (fun y ↦ 1 + a * walshChar {i₀} y) x) ^ (-s')) =
        ((1 + θ * a) ^ (-s') + (1 - θ * a) ^ (-s')) / 2 := by
      rw [hnois_eq, cubeExpect_eq_avg_sliceBool i₀]
      have hfalse :
          cubeExpect (fun y ↦ (1 + θ * a * walshChar {i₀} (sliceBool i₀ false y)) ^ (-s')) =
          (1 + θ * a) ^ (-s') := by
        have hconst :
            (fun y ↦ (1 + θ * a * walshChar {i₀} (sliceBool i₀ false y)) ^ (-s')) =
            fun _ ↦ (1 + θ * a) ^ (-s') := by
          ext y
          simp [walshChar_singleton, sliceBool_same, CommunicationComplexity.boolSign_false]
        rw [hconst, cubeExpect_const]
      have htrue :
          cubeExpect (fun y ↦ (1 + θ * a * walshChar {i₀} (sliceBool i₀ true y)) ^ (-s')) =
          (1 - θ * a) ^ (-s') := by
        have hconst :
            (fun y ↦ (1 + θ * a * walshChar {i₀} (sliceBool i₀ true y)) ^ (-s')) =
            fun _ ↦ (1 - θ * a) ^ (-s') := by
          ext y
          simp [walshChar_singleton, sliceBool_same,
            CommunicationComplexity.boolSign_true, sub_eq_add_neg]
        rw [hconst, cubeExpect_const]
      rw [hfalse, htrue]
    have h1mθa : 1 - θ * a = (4 : ℝ) ^ (-1 / s') := by
      dsimp [a]; field_simp [hθ0.ne']; ring
    have hpow4 : (1 - θ * a) ^ (-s') = 4 := by
      rw [h1mθa, ← Real.rpow_mul (by norm_num)]
      have hexp : (-1 / s') * (-s') = 1 := by field_simp [hs'_pos.ne']
      rw [hexp, Real.rpow_one]
    have hpos1 : 0 < (1 + θ * a) ^ (-s') := Real.rpow_pos_of_pos (by positivity) _
    have hEf2_lt : 1 + a ^ 2 < 2 := by nlinarith
    linarith

end HypercubeReverseHC

end BooleanFunction
