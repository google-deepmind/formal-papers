module

public import PaperLib.Probability.Decision.OnlineRegret.Hedge

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Asymptotic Minimax External Regret Lower Bound on Binary Experts

This module establishes the non-asymptotic $\Omega(\sqrt{T})$ minimax lower bound for external
regret on two experts against causal online forecasters via Rademacher sign sequences and
fourth-moment Khintchine/Paley--Zygmund inequalities.

## Main declarations

- `ProbabilityTheory.rademacherSign`, `ProbabilityTheory.adversarialBinaryLoss`: Rademacher signs
  and $\{0, 1\}$-valued adversarial binary-expert loss sequences.
- `ProbabilityTheory.sqrt_div_two_mul_sqrt_three_le_avg_externalRegret`,
  `ProbabilityTheory.avg_externalRegret_le_sup'_externalRegret`,
  `ProbabilityTheory.minimax_binary_externalRegret_lower_bound`: uniform-average and worst-case
  $\frac{\sqrt{T}}{2\sqrt{3}}$ minimax external regret lower bounds on two experts.

## Source correspondence

- Section Theorem:
  `ProbabilityTheory.rademacherSign`, `ProbabilityTheory.adversarialBinaryLoss`,
  `ProbabilityTheory.sqrt_div_two_mul_sqrt_three_le_avg_externalRegret`,
  `ProbabilityTheory.avg_externalRegret_le_sup'_externalRegret`,
  `ProbabilityTheory.minimax_binary_externalRegret_lower_bound`.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Non-Asymptotic Minimax External Regret Lower Bound on Binary Experts -/

section MinimaxBinaryLowerBound

/-- Rademacher sign $\pm 1 \in \mathbb{R}$ associated to a Boolean bit (`true` $\mapsto 1$,
`false` $\mapsto -1$). -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional equality for `ProbabilityTheory.rademacherSign`. -/
lemma rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := by rfl

/-- Evaluation of `ProbabilityTheory.rademacherSign` on `true`. -/
@[simp, grind =]
lemma rademacherSign_true : rademacherSign true = 1 := by rfl

/-- Evaluation of `ProbabilityTheory.rademacherSign` on `false`. -/
@[simp, grind =]
lemma rademacherSign_false : rademacherSign false = -1 := by rfl

/-- Negating the Boolean input negates `ProbabilityTheory.rademacherSign`. -/
@[simp, grind =]
lemma rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by cases b <;> simp

/-- Every Rademacher sign squares to $1$. -/
@[simp, grind =]
lemma rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by cases b <;> norm_num

/-- Every Rademacher sign has absolute value $1$. -/
lemma abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by cases b <;> norm_num

/-- Adversarial $\{0, 1\}$-valued binary-expert loss sequence driven by a sign tuple
$\sigma : \mathrm{Fin}\,T \to \mathrm{Bool}$, assigning loss $(1 + s_t) / 2$ to expert $0$ and
$(1 - s_t) / 2$ to expert $1$ for $t < T$ (and $0$ for $t \ge T$). -/
noncomputable def adversarialBinaryLoss {T : ℕ} (σ : Fin T → Bool) (t : ℕ) (e : Fin 2) : ℝ :=
  if h : t < T then
    if e = 0 then (1 + rademacherSign (σ ⟨t, h⟩)) / 2 else (1 - rademacherSign (σ ⟨t, h⟩)) / 2
  else 0

/-- Definitional equality for `ProbabilityTheory.adversarialBinaryLoss`. -/
lemma adversarialBinaryLoss_def {T : ℕ} (σ : Fin T → Bool) (t : ℕ) (e : Fin 2) :
    adversarialBinaryLoss σ t e = if h : t < T then
      if e = 0 then (1 + rademacherSign (σ ⟨t, h⟩)) / 2 else (1 - rademacherSign (σ ⟨t, h⟩)) / 2
    else 0 := by rfl

/-- Loss of expert $0$ at an active round $t < T$ under `adversarialBinaryLoss`. -/
lemma adversarialBinaryLoss_zero_of_lt {T : ℕ} (σ : Fin T → Bool) {t : ℕ} (ht : t < T) :
    adversarialBinaryLoss σ t 0 = (1 + rademacherSign (σ ⟨t, ht⟩)) / 2 := by
  simp [adversarialBinaryLoss_def, ht]

/-- Loss of expert $1$ at an active round $t < T$ under `adversarialBinaryLoss`. -/
lemma adversarialBinaryLoss_one_of_lt {T : ℕ} (σ : Fin T → Bool) {t : ℕ} (ht : t < T) :
    adversarialBinaryLoss σ t 1 = (1 - rademacherSign (σ ⟨t, ht⟩)) / 2 := by
  simp [adversarialBinaryLoss_def, ht]

/-- `ProbabilityTheory.adversarialBinaryLoss` vanishes for rounds $t \ge T$. -/
@[simp, grind =]
lemma adversarialBinaryLoss_of_ge {T : ℕ} (σ : Fin T → Bool) {t : ℕ} (ht : T ≤ t) (e : Fin 2) :
    adversarialBinaryLoss σ t e = 0 := by simp [adversarialBinaryLoss_def, not_lt.mpr ht]

/-- Every loss produced by `ProbabilityTheory.adversarialBinaryLoss` lies in $[0, 1]$. -/
lemma adversarialBinaryLoss_mem_Icc {T : ℕ} (σ : Fin T → Bool) (t : ℕ) (e : Fin 2) :
    adversarialBinaryLoss σ t e ∈ Set.Icc 0 1 := by
  rw [adversarialBinaryLoss_def]; split_ifs with ht he
  · cases σ ⟨t, ht⟩ <;> norm_num
  · cases σ ⟨t, ht⟩ <;> norm_num
  · norm_num

private def flipSignCoord {T : ℕ} (t : Fin T) : Equiv.Perm (Fin T → Bool) where
  toFun σ := Function.update σ t (!σ t)
  invFun σ := Function.update σ t (!σ t)
  left_inv σ := by
    ext s; rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]
  right_inv σ := by
    ext s; rcases eq_or_ne s t with rfl | hne <;> simp [Function.update_of_ne, *]

private lemma sum_eq_zero_of_flipSignCoord_neg {T : ℕ} (t : Fin T)
    {g : (Fin T → Bool) → ℝ} (hg : ∀ σ, g (flipSignCoord t σ) = -g σ) :
    ∑ σ : Fin T → Bool, g σ = 0 := by
  have hperm := Equiv.sum_comp (flipSignCoord t) g
  simp_rw [hg, Finset.sum_neg_distrib] at hperm; linarith

private def rademacherWalkSum {T : ℕ} (σ : Fin T → Bool) : ℝ := ∑ t : Fin T, rademacherSign (σ t)

private lemma sum_rademacherWalkSum_moments : ∀ T : ℕ,
    (∑ σ : Fin T → Bool, rademacherWalkSum σ ^ 2 = (2 : ℝ) ^ T * T) ∧
      (∑ σ : Fin T → Bool, rademacherWalkSum σ ^ 4 = (2 : ℝ) ^ T * (3 * (T : ℝ) ^ 2 - 2 * T))
  | 0 => by simp [rademacherWalkSum]
  | T + 1 => by
    obtain ⟨ih2, ih4⟩ := sum_rademacherWalkSum_moments T
    let e : Bool × (Fin T → Bool) ≃ (Fin (T + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun σ ↦ (σ 0, fun i ↦ σ i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun σ ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    have hwalk : ∀ p : Bool × (Fin T → Bool),
        rademacherWalkSum (e p) = rademacherSign p.1 + rademacherWalkSum p.2 := fun ⟨_, _⟩ ↦ by
      simp [e, rademacherWalkSum, Fin.sum_univ_succ]
    have hcard_two : (∑ _ : Fin T → Bool, (2 : ℝ)) = (2 : ℝ) ^ T * 2 := by
      simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    refine ⟨?_, ?_⟩ <;> rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    · have hinner2 : ∀ τ : Fin T → Bool,
          (∑ b : Bool, rademacherWalkSum (e (b, τ)) ^ 2) = 2 * rademacherWalkSum τ ^ 2 + 2 := by
        intro τ; rw [Fintype.sum_bool, hwalk (true, τ), hwalk (false, τ)]; simp; ring
      simp_rw [hinner2]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih2, hcard_two]; push_cast; ring
    · have hinner4 : ∀ τ : Fin T → Bool, (∑ b : Bool, rademacherWalkSum (e (b, τ)) ^ 4) =
          2 * rademacherWalkSum τ ^ 4 + 12 * rademacherWalkSum τ ^ 2 + 2 := by
        intro τ; rw [Fintype.sum_bool, hwalk (true, τ), hwalk (false, τ)]; simp; ring
      simp_rw [hinner4]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ih4, ih2, hcard_two]; push_cast; ring

private lemma sum_externalRegret_adversarialBinaryLoss {T : ℕ}
    {p : (Fin T → Bool) → ℕ → PMF (Fin 2)}
    (hp_causal : ∀ (t : Fin T) (σ σ' : Fin T → Bool),
      (∀ s : Fin T, s < t → σ s = σ' s) → p σ t = p σ' t) :
    ∑ σ : Fin T → Bool, externalRegret (adversarialBinaryLoss σ) (p σ) T =
      (2 : ℝ)⁻¹ * ∑ σ : Fin T → Bool, |rademacherWalkSum σ| := by
  have hcard : ∀ c : ℝ, (∑ _ : Fin T → Bool, c) = (2 : ℝ) ^ T * c := fun c ↦ by
    simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  have hlearner : (∑ σ : Fin T → Bool, cumLearnerLoss (adversarialBinaryLoss σ) (p σ) T) =
      (2 : ℝ) ^ T * (T : ℝ) / 2 := by
    simp only [cumLearnerLoss_def, ← Fin.sum_univ_eq_sum_range]; rw [Finset.sum_comm]
    have hround : ∀ t : Fin T, (∑ σ : Fin T → Bool, ∑ e : Fin 2,
        (p σ t e).toReal * adversarialBinaryLoss σ t e) = (2 : ℝ) ^ T / 2 := fun t ↦ by
      have hpt : ∀ σ : Fin T → Bool, (∑ e : Fin 2, (p σ t e).toReal * adversarialBinaryLoss σ t e) =
          (2 : ℝ)⁻¹ + ((p σ t 0).toReal - (2 : ℝ)⁻¹) * rademacherSign (σ t) := fun σ ↦ by
        have hsum1 := (p σ t).sum_toReal_eq_one; rw [Fin.sum_univ_two] at hsum1
        have h1_eq : (p σ t 1).toReal = 1 - (p σ t 0).toReal := by linarith
        rw [Fin.sum_univ_two, adversarialBinaryLoss_zero_of_lt σ t.isLt,
          adversarialBinaryLoss_one_of_lt σ t.isLt, Fin.eta, h1_eq]; ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have hzero :
          (∑ σ : Fin T → Bool, ((p σ t 0).toReal - (2 : ℝ)⁻¹) * rademacherSign (σ t)) = 0 := by
        refine sum_eq_zero_of_flipSignCoord_neg t fun σ ↦ ?_
        have hpeq : p (flipSignCoord t σ) t = p σ t :=
          hp_causal t _ _ fun s hs ↦ by simp [flipSignCoord, Function.update_of_ne hs.ne]
        have hflip_t : flipSignCoord t σ t = !σ t := by simp [flipSignCoord]
        rw [hpeq, hflip_t, rademacherSign_not]; ring
      rw [hzero, add_zero, hcard]; ring
    simp_rw [hround, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hmin : ∀ σ : Fin T → Bool,
      Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss (adversarialBinaryLoss σ) T) =
        ((T : ℝ) - |rademacherWalkSum σ|) / 2 := fun σ ↦ by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hinf : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss (adversarialBinaryLoss σ) T) =
        min (cumExpertLoss (adversarialBinaryLoss σ) T 0)
          (cumExpertLoss (adversarialBinaryLoss σ) T 1) := by simp [huniv]
    have h0 : cumExpertLoss (adversarialBinaryLoss σ) T 0 =
        ((T : ℝ) + rademacherWalkSum σ) / 2 := by
      rw [cumExpertLoss_def, ← Fin.sum_univ_eq_sum_range]
      have hcongr : (∑ t : Fin T, adversarialBinaryLoss σ t 0) =
          ∑ t : Fin T, (1 + rademacherSign (σ t)) / 2 :=
        Finset.sum_congr rfl fun t _ ↦ by rw [adversarialBinaryLoss_zero_of_lt σ t.isLt, Fin.eta]
      rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, rademacherWalkSum]
    have h1 : cumExpertLoss (adversarialBinaryLoss σ) T 1 =
        ((T : ℝ) - rademacherWalkSum σ) / 2 := by
      rw [cumExpertLoss_def, ← Fin.sum_univ_eq_sum_range]
      have hcongr : (∑ t : Fin T, adversarialBinaryLoss σ t 1) =
          ∑ t : Fin T, (1 - rademacherSign (σ t)) / 2 :=
        Finset.sum_congr rfl fun t _ ↦ by rw [adversarialBinaryLoss_one_of_lt σ t.isLt, Fin.eta]
      rw [hcongr, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, rademacherWalkSum]
    rw [hinf, h0, h1]
    rcases le_total 0 (rademacherWalkSum σ) with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg, min_eq_right (by linarith)]
    · rw [abs_of_nonpos hnonpos, min_eq_left (by linarith)]; ring
  simp_rw [externalRegret_def, hmin]; rw [Finset.sum_sub_distrib, hlearner]
  simp_rw [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, hcard]; ring

/-- **Uniform-average minimax lower bound on binary experts**: for $T \ge 1$ and any causal online
forecaster $p$, the uniform average external regret over
$\sigma \in \mathrm{Fin}\,T \to \mathrm{Bool}$ is at least $\frac{\sqrt{T}}{2\sqrt{3}}$. -/
theorem sqrt_div_two_mul_sqrt_three_le_avg_externalRegret {T : ℕ} (hT : 1 ≤ T)
    {p : (Fin T → Bool) → ℕ → PMF (Fin 2)}
    (hp_causal : ∀ (t : Fin T) (σ σ' : Fin T → Bool),
      (∀ s : Fin T, s < t → σ s = σ' s) → p σ t = p σ' t) :
    Real.sqrt T / (2 * Real.sqrt 3) ≤
      (2 : ℝ)⁻¹ ^ T * ∑ σ : Fin T → Bool, externalRegret (adversarialBinaryLoss σ) (p σ) T := by
  obtain ⟨hm2, hm4⟩ := sum_rademacherWalkSum_moments T
  set S1 := ∑ σ : Fin T → Bool, |rademacherWalkSum σ|
  set S2 := ∑ σ : Fin T → Bool, rademacherWalkSum σ ^ 2
  set S3 := ∑ σ : Fin T → Bool, |rademacherWalkSum σ| ^ 3
  set S4 := ∑ σ : Fin T → Bool, rademacherWalkSum σ ^ 4
  have hS1_nonneg : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Bool))
      (fun σ ↦ Real.sqrt |rademacherWalkSum σ|)
      (fun σ ↦ |rademacherWalkSum σ| * Real.sqrt |rademacherWalkSum σ|)
    have hlhs : (∑ σ : Fin T → Bool, Real.sqrt |rademacherWalkSum σ| *
        (|rademacherWalkSum σ| * Real.sqrt |rademacherWalkSum σ|)) = S2 :=
      Finset.sum_congr rfl fun σ _ ↦ by
        calc
          Real.sqrt |rademacherWalkSum σ| *
              (|rademacherWalkSum σ| * Real.sqrt |rademacherWalkSum σ|) =
              |rademacherWalkSum σ| *
                (Real.sqrt |rademacherWalkSum σ| * Real.sqrt |rademacherWalkSum σ|) := by ring
          _ = |rademacherWalkSum σ| ^ 2 := by
            rw [Real.mul_self_sqrt (abs_nonneg (rademacherWalkSum σ))]; ring
          _ = rademacherWalkSum σ ^ 2 := sq_abs _
    have hrhs1 : (∑ σ : Fin T → Bool, (Real.sqrt |rademacherWalkSum σ|) ^ 2) = S1 :=
      Finset.sum_congr rfl fun σ _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hrhs2 : (∑ σ : Fin T → Bool,
        (|rademacherWalkSum σ| * Real.sqrt |rademacherWalkSum σ|) ^ 2) = S3 :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    rwa [hlhs, hrhs1, hrhs2] at h
  have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Bool))
      (fun σ ↦ |rademacherWalkSum σ|) (fun σ ↦ rademacherWalkSum σ ^ 2)
    have hlhs : (∑ σ : Fin T → Bool, |rademacherWalkSum σ| * rademacherWalkSum σ ^ 2) = S3 :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [← sq_abs]; ring
    have hrhs1 : (∑ σ : Fin T → Bool, |rademacherWalkSum σ| ^ 2) = S2 :=
      Finset.sum_congr rfl fun σ _ ↦ sq_abs _
    have hrhs2 : (∑ σ : Fin T → Bool, (rademacherWalkSum σ ^ 2) ^ 2) = S4 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [hlhs, hrhs1, hrhs2] at h
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hS2_pos : 0 < S2 := by rw [hm2]; positivity
  have hpow4 : S2 ^ 4 ≤ S1 ^ 2 * (S2 * S4) := by
    calc
      S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
      _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (sq_nonneg S2) hcs1 2
      _ = S1 ^ 2 * S3 ^ 2 := by ring
      _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg S1)
  have hpow3 : S2 ^ 3 ≤ S1 ^ 2 * S4 := by
    nlinarith [show S2 ^ 4 = S2 * S2 ^ 3 by ring,
      show S1 ^ 2 * (S2 * S4) = S2 * (S1 ^ 2 * S4) by ring]
  have hS4_le : S4 ≤ (2 : ℝ) ^ T * (3 * (T : ℝ) ^ 2) := by rw [hm4]; nlinarith
  have hcube : ((2 : ℝ) ^ T * T) ^ 3 ≤ S1 ^ 2 * ((2 : ℝ) ^ T * (3 * (T : ℝ) ^ 2)) := by
    calc
      ((2 : ℝ) ^ T * T) ^ 3 = S2 ^ 3 := by rw [hm2]
      _ ≤ S1 ^ 2 * S4 := hpow3
      _ ≤ S1 ^ 2 * ((2 : ℝ) ^ T * (3 * (T : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hS4_le (sq_nonneg S1)
  have hcancel : (2 : ℝ) ^ (2 * T) * T ≤ 3 * S1 ^ 2 := by
    have hpos_fac : 0 < (2 : ℝ) ^ T * (T : ℝ) ^ 2 := by positivity
    have hrew1 : ((2 : ℝ) ^ T * T) ^ 3 =
        ((2 : ℝ) ^ T * (T : ℝ) ^ 2) * ((2 : ℝ) ^ (2 * T) * T) := by rw [pow_mul', sq]; ring
    have hrew2 : S1 ^ 2 * ((2 : ℝ) ^ T * (3 * (T : ℝ) ^ 2)) =
        ((2 : ℝ) ^ T * (T : ℝ) ^ 2) * (3 * S1 ^ 2) := by ring
    nlinarith
  have havg_sq : (T : ℝ) / 3 ≤ ((2 : ℝ)⁻¹ ^ T * S1) ^ 2 := by
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * T) := by positivity
    have h1 : ((2 : ℝ)⁻¹ ^ T * S1) ^ 2 = ((2 : ℝ) ^ (2 * T))⁻¹ * S1 ^ 2 := by
      rw [mul_pow, inv_pow, ← inv_pow, ← pow_mul, inv_pow, mul_comm T 2]
    rw [h1, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    calc
      (T : ℝ) = ((2 : ℝ) ^ (2 * T))⁻¹ * ((2 : ℝ) ^ (2 * T) * T) := by field_simp [h2pow_pos.ne']
      _ ≤ ((2 : ℝ) ^ (2 * T))⁻¹ * (3 * S1 ^ 2) :=
        mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr h2pow_pos.le)
      _ = ((2 : ℝ) ^ (2 * T))⁻¹ * S1 ^ 2 * 3 := by ring
  have hsqrt : Real.sqrt T / Real.sqrt 3 ≤ (2 : ℝ)⁻¹ ^ T * S1 := by
    have hs := Real.sqrt_le_sqrt havg_sq
    rwa [Real.sqrt_div hT_pos.le, Real.sqrt_sq (mul_nonneg (by positivity) hS1_nonneg)] at hs
  rw [sum_externalRegret_adversarialBinaryLoss hp_causal]
  calc
    Real.sqrt T / (2 * Real.sqrt 3) = (2 : ℝ)⁻¹ * (Real.sqrt T / Real.sqrt 3) := by ring
    _ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ T * S1) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ = (2 : ℝ)⁻¹ ^ T * ((2 : ℝ)⁻¹ * S1) := by ring

/-- Uniform average external regret over $\sigma \in \mathrm{Fin}\,T \to \mathrm{Bool}$ is at most
worst-case external regret over $\sigma \in \mathrm{Fin}\,T \to \mathrm{Bool}$. -/
theorem avg_externalRegret_le_sup'_externalRegret {T : ℕ}
    (p : (Fin T → Bool) → ℕ → PMF (Fin 2)) :
    (2 : ℝ)⁻¹ ^ T * ∑ σ : Fin T → Bool, externalRegret (adversarialBinaryLoss σ) (p σ) T ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Fin T → Bool ↦ externalRegret (adversarialBinaryLoss σ) (p σ) T) := by
  set M := Finset.univ.sup' Finset.univ_nonempty
    (fun σ : Fin T → Bool ↦ externalRegret (adversarialBinaryLoss σ) (p σ) T)
  have hsum : (∑ σ : Fin T → Bool, externalRegret (adversarialBinaryLoss σ) (p σ) T) ≤
      (2 : ℝ) ^ T * M := by
    calc
      (∑ σ : Fin T → Bool, externalRegret (adversarialBinaryLoss σ) (p σ) T) ≤
          ∑ _ : Fin T → Bool, M := Finset.sum_le_sum fun σ _ ↦ Finset.le_sup'
          (fun τ : Fin T → Bool ↦ externalRegret (adversarialBinaryLoss τ) (p τ) T)
          (Finset.mem_univ σ)
      _ = (2 : ℝ) ^ T * M := by simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  calc
    (2 : ℝ)⁻¹ ^ T * ∑ σ : Fin T → Bool, externalRegret (adversarialBinaryLoss σ) (p σ) T ≤
        (2 : ℝ)⁻¹ ^ T * ((2 : ℝ) ^ T * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M := by rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Non-asymptotic minimax external regret lower bound on binary experts**: for $T \ge 1$ and any
causal online forecaster $p$, both the uniform average and maximum external regret over
$\sigma \in \mathrm{Fin}\,T \to \mathrm{Bool}$ are at least $\frac{\sqrt{T}}{2\sqrt{3}}$. -/
theorem minimax_binary_externalRegret_lower_bound {T : ℕ} (hT : 1 ≤ T)
    {p : (Fin T → Bool) → ℕ → PMF (Fin 2)}
    (hp_causal : ∀ (t : Fin T) (σ σ' : Fin T → Bool),
      (∀ s : Fin T, s < t → σ s = σ' s) → p σ t = p σ' t) :
    Real.sqrt T / (2 * Real.sqrt 3) ≤
        (2 : ℝ)⁻¹ ^ T * ∑ σ : Fin T → Bool, externalRegret (adversarialBinaryLoss σ) (p σ) T ∧
      (2 : ℝ)⁻¹ ^ T * ∑ σ : Fin T → Bool, externalRegret (adversarialBinaryLoss σ) (p σ) T ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Fin T → Bool ↦ externalRegret (adversarialBinaryLoss σ) (p σ) T) :=
  ⟨sqrt_div_two_mul_sqrt_three_le_avg_externalRegret hT hp_causal,
    avg_externalRegret_le_sup'_externalRegret p⟩

end MinimaxBinaryLowerBound

end ProbabilityTheory
