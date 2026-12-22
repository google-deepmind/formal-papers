module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Digits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dick's Higher-Order Weight and Generating Series Convergence

This module defines Dick's higher-order weight `QMC.dickWeight` for base-`b` digit expansions,
proves its characterization as the sum of the `min α v` largest 1-indexed nonzero digit positions,
establishes the peeling and digit-shift inequalities, and proves convergence and an explicit
closed-form upper bound for `∑' k, b ^ (-lam * dickWeight b α k)` for all `lam > 1 / α`.

## Main declarations

- `QMC.dickWeight`, `QMC.dickWeight_eq_sum_top_nonzeroDigitPositions`: Dick's weight `μ_{b, α}(k)`
  and its combinatorial characterization.
- `QMC.dickWeight_peel_le`, `QMC.dickWeight_mul_pow_ge`: peeling and shift inequalities.
- `QMC.dickWeightSum`, `QMC.dickWeightSum_pos`: closed-form generating series bound.
- `QMC.summable_dickWeight_rpow`, `QMC.tsum_dickWeight_rpow_le`: convergence and upper bound for
  `lam > 1 / α` (in particular all `lam ∈ Set.Ioc (1 / α) 1`).
- `QMC.dickWeight_witness_nontrivial`: nontrivial numerical witness in base `2`.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace QMC

/-- Dick's higher-order weight `μ_{b, α}(k)`: sum of the `min(α, v)` largest 1-indexed nonzero
base-`b` digit positions of `k` (`0` for `k = 0` or `α = 0`). -/
def dickWeight (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | α + 1, k =>
    if b ≤ 1 then 0
    else (Nat.log b k + 1) + dickWeight b α (k % b ^ Nat.log b k)

lemma dickWeight_def (b α k : ℕ) :
    dickWeight b α k = match α, k with
      | 0, _ => 0
      | _, 0 => 0
      | α' + 1, k' =>
        if b ≤ 1 then 0 else (Nat.log b k' + 1) + dickWeight b α' (k' % b ^ Nat.log b k') := by
  cases α <;> cases k <;> rfl

@[simp, grind =]
lemma dickWeight_zero_left (b k : ℕ) : dickWeight b 0 k = 0 := rfl

@[simp, grind =]
lemma dickWeight_zero_right (b α : ℕ) : dickWeight b α 0 = 0 := by
  cases α <;> rfl

lemma dickWeight_succ_of_pos {b α k : ℕ} (hb : 1 < b) (hk : k ≠ 0) :
    dickWeight b (α + 1) k = (Nat.log b k + 1) + dickWeight b α (k % b ^ Nat.log b k) := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k => simp [dickWeight, show ¬ b ≤ 1 by omega]

lemma dickWeight_one {b k : ℕ} (hb : 1 < b) (hk : k ≠ 0) :
    dickWeight b 1 k = Nat.log b k + 1 := by
  rw [dickWeight_succ_of_pos hb hk, dickWeight_zero_left, add_zero]

lemma dickWeight_le_mul_log_succ {b : ℕ} (hb : 1 < b) :
    ∀ (α k : ℕ), dickWeight b α k ≤ α * (Nat.log b k + 1)
  | 0, _ => by simp
  | α + 1, 0 => by simp
  | α + 1, k + 1 => by
    rw [dickWeight_succ_of_pos hb (Nat.succ_ne_zero k)]
    have hih := dickWeight_le_mul_log_succ hb α ((k + 1) % b ^ Nat.log b (k + 1))
    have hlog : Nat.log b ((k + 1) % b ^ Nat.log b (k + 1)) ≤ Nat.log b (k + 1) :=
      Nat.log_mono_right (Nat.mod_le _ _)
    calc Nat.log b (k + 1) + 1 + dickWeight b α ((k + 1) % b ^ Nat.log b (k + 1))
        ≤ Nat.log b (k + 1) + 1 + α * (Nat.log b ((k + 1) % b ^ Nat.log b (k + 1)) + 1) := by
          omega
      _ ≤ Nat.log b (k + 1) + 1 + α * (Nat.log b (k + 1) + 1) := by gcongr
      _ = (α + 1) * (Nat.log b (k + 1) + 1) := by ring

/-- Key peeling inequality for Dick weight: for `k ≥ 1` with `d = Nat.log b k`, `k' = k % b ^ d`,
and `1 ≤ m ≤ α`, we have `dickWeight b α k ≤ m * (d + 1) + dickWeight b (α - m) k'`. -/
lemma dickWeight_peel_le {b : ℕ} (hb : 1 < b) :
    ∀ {α m k : ℕ}, 1 ≤ m → m ≤ α → k ≠ 0 →
      dickWeight b α k ≤ m * (Nat.log b k + 1) + dickWeight b (α - m) (k % b ^ Nat.log b k)
  | 0, m, _, hm1, hmα, _ => by omega
  | α + 1, 1, k, _, _, hk => by
    rw [dickWeight_succ_of_pos hb hk, one_mul, Nat.add_sub_cancel]
  | α + 1, m + 2, k, _, hmα, hk => by
    rw [dickWeight_succ_of_pos hb hk]
    set d := Nat.log b k
    set k' := k % b ^ d
    have hmono : ∀ (γ x : ℕ), dickWeight b γ (x % b ^ Nat.log b x) ≤ dickWeight b γ x := by
      intro γ
      induction γ with
      | zero => intro _; simp
      | succ γ ihγ =>
        intro x
        by_cases hx0 : x = 0
        · simp [hx0]
        · by_cases hrx0 : x % b ^ Nat.log b x = 0
          · simp [hrx0]
          · rw [dickWeight_succ_of_pos hb hx0, dickWeight_succ_of_pos hb hrx0]
            have hlogle : Nat.log b (x % b ^ Nat.log b x) ≤ Nat.log b x :=
              Nat.log_mono_right (Nat.mod_le _ _)
            have := ihγ (x % b ^ Nat.log b x)
            omega
    have hdiff : ∀ (β r n : ℕ), r ≤ β → n < b ^ d →
        dickWeight b β n ≤ r * d + dickWeight b (β - r) n := by
      intro β
      induction β with
      | zero => intro r n hr _; simp [show r = 0 by omega]
      | succ β ih =>
        intro r n hr hn
        cases r with
        | zero => simp
        | succ r =>
          by_cases hn0 : n = 0
          · simp [hn0]
          · rw [dickWeight_succ_of_pos hb hn0]
            have hlogn : Nat.log b n + 1 ≤ d := Nat.log_lt_of_lt_pow hn0 hn
            have hrem : n % b ^ Nat.log b n < b ^ d := (Nat.mod_le _ _).trans_lt hn
            have h2 := ih r (n % b ^ Nat.log b n) (by omega) hrem
            have h3 := hmono (β - r) n
            have hsub : β + 1 - (r + 1) = β - r := by omega
            rw [hsub]
            nlinarith
    have h2 := hdiff α (m + 1) k' (by omega) (Nat.mod_lt _ (by positivity))
    have hsub : α + 1 - (m + 2) = α - (m + 1) := by omega
    rw [hsub]
    nlinarith

/-- Shifting a positive integer `ℓ` left by `M` base-`b` digits increases its Dick weight by
at least `M` (for `α ≥ 1`). -/
lemma dickWeight_mul_pow_ge {b : ℕ} (hb : 1 < b) :
    ∀ {α M ℓ : ℕ}, 1 ≤ α → ℓ ≠ 0 →
      dickWeight b α ℓ + M ≤ dickWeight b α (ℓ * b ^ M)
  | 0, _, _, hα, _ => by omega
  | α + 1, M, ℓ, _, hℓ => by
    have hprod_ne : ℓ * b ^ M ≠ 0 := mul_ne_zero hℓ (by positivity)
    rw [dickWeight_succ_of_pos hb hℓ, dickWeight_succ_of_pos hb hprod_ne]
    have hlog : Nat.log b (ℓ * b ^ M) = Nat.log b ℓ + M := by
      have h1 : b ^ (Nat.log b ℓ + M) ≤ ℓ * b ^ M := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self b hℓ)
      have h2 : ℓ * b ^ M < b ^ (Nat.log b ℓ + M + 1) := by
        rw [show Nat.log b ℓ + M + 1 = (Nat.log b ℓ + 1) + M by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self hb ℓ) (by positivity)
      exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2
    have hrem : (ℓ * b ^ M) % b ^ Nat.log b (ℓ * b ^ M) = (ℓ % b ^ Nat.log b ℓ) * b ^ M := by
      rw [hlog, pow_add, Nat.mul_mod_mul_right]
    rw [hrem, hlog]
    by_cases hα0 : α = 0
    · subst hα0; simp; omega
    · by_cases hr0 : ℓ % b ^ Nat.log b ℓ = 0
      · simp [hr0]; omega
      · have hih := dickWeight_mul_pow_ge hb (α := α) (M := M) (by omega) hr0
        omega

/-- Exact characterization of `dickWeight b α k` as the sum of the `min α |S|` largest
1-indexed nonzero digit positions of `k` in base `b`. -/
theorem dickWeight_eq_sum_top_nonzeroDigitPositions {b : ℕ} (hb : 1 < b) :
    ∀ (α k : ℕ),
      dickWeight b α k =
        (((nonzeroDigitPositions b k).sort (· ≥ ·)).take α).sum +
          min α (nonzeroDigitPositions b k).card
  | 0, k => by simp
  | α + 1, 0 => by simp
  | α + 1, k + 1 => by
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [dickWeight_succ_of_pos hb hk]
    set d := Nat.log b (k + 1)
    set k' := (k + 1) % b ^ d
    have hk'_lt : k' < b ^ d := Nat.mod_lt _ (by positivity)
    have hS : nonzeroDigitPositions b (k + 1) = insert d (nonzeroDigitPositions b k') := by
      ext j
      rw [mem_nonzeroDigitPositions hb, Finset.mem_insert, mem_nonzeroDigitPositions hb]
      have hdiv : k + 1 = ((k + 1) / b ^ d) * b ^ d + k' := by
        rw [mul_comm]; exact (Nat.div_add_mod (k + 1) (b ^ d)).symm
      have hdig := digit_mul_pow_add (b := b) (q := (k + 1) / b ^ d) (r := k') (m := d) (j := j)
        hk'_lt
      rw [← hdiv] at hdig
      rw [hdig]
      by_cases hj : j < d
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hj h)]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun heq ↦ by omega) id⟩
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hj)]
        have h0 : digit b k' j = 0 :=
          digit_eq_zero_of_lt (hk'_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
        by_cases hjd : j = d
        · subst hjd
          have hne : digit b ((k + 1) / b ^ d) 0 ≠ 0 := by
            have := digit_log_ne_zero hb hk
            simpa [digit_def, d] using this
          simp [hne]
        · have hqlt : (k + 1) / b ^ d < b := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            simpa [pow_succ'] using Nat.lt_pow_succ_log_self hb (k + 1)
          have hq0 : digit b ((k + 1) / b ^ d) (j - d) = 0 :=
            digit_eq_zero_of_lt (hqlt.trans_le (Nat.le_self_pow (by omega) b))
          simp [hq0, hjd, h0]
    have hd_not_mem : d ∉ nonzeroDigitPositions b k' := by
      rw [mem_nonzeroDigitPositions hb]
      simp [digit_eq_zero_of_lt hk'_lt]
    have hd_gt : ∀ j ∈ nonzeroDigitPositions b k', d ≥ j := by
      intro j hj
      rw [mem_nonzeroDigitPositions hb] at hj
      by_contra hlt
      push Not at hlt
      exact hj (digit_eq_zero_of_lt (hk'_lt.trans_le (Nat.pow_le_pow_right (by omega) hlt.le)))
    have hsort : (nonzeroDigitPositions b (k + 1)).sort (· ≥ ·) =
        d :: (nonzeroDigitPositions b k').sort (· ≥ ·) := by
      rw [hS]
      exact Finset.sort_insert (r := (· ≥ ·)) (fun j hj ↦ hd_gt j hj) hd_not_mem
    rw [hsort, List.take_succ_cons, List.sum_cons, hS, Finset.card_insert_of_notMem hd_not_mem]
    have hih := dickWeight_eq_sum_top_nonzeroDigitPositions hb α k'
    rw [hih]
    omega

/-- Explicit positive constant for the 1D Dick-weight generating sum
`∑_{k ≥ 1} b ^ (-lam * dickWeight b α k)`. -/
noncomputable def dickWeightSum (b α : ℕ) (lam : ℝ) : ℝ :=
  (∑ v ∈ Finset.Ico 1 α,
    ∏ j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1)) +
  (((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * α) - b)) *
    ∏ j ∈ Finset.Icc 1 (α - 1), ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1)

lemma dickWeightSum_def (b α : ℕ) (lam : ℝ) :
    dickWeightSum b α lam =
      (∑ v ∈ Finset.Ico 1 α,
        ∏ j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1)) +
      (((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * α) - b)) *
        ∏ j ∈ Finset.Icc 1 (α - 1), ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := rfl

lemma dickWeightSum_pos {b α : ℕ} {lam : ℝ} (hb : 1 < b) (hα : 1 ≤ α)
    (hlam : 1 / (α : ℝ) < lam) : 0 < dickWeightSum b α lam := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbm1 : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  have hterm : ∀ j : ℕ, 1 ≤ j → (0 : ℝ) < ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
    intro j hj
    have hpow : (1 : ℝ) < (b : ℝ) ^ (lam * j) :=
      Real.one_lt_rpow hb1 (mul_pos hlampos (by exact_mod_cast (by omega : 0 < j)))
    exact div_pos hbm1 (by linarith)
  have h1 : 0 ≤ ∑ v ∈ Finset.Ico 1 α,
      ∏ j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) :=
    Finset.sum_nonneg fun v _ ↦ Finset.prod_nonneg fun j hj ↦
      (hterm j (Finset.mem_Icc.1 hj).1).le
  have hαlam : 1 < lam * (α : ℝ) := by rwa [div_lt_iff₀ hαpos] at hlam
  have hden : 0 < (b : ℝ) ^ (lam * α) - b := by
    have : (b : ℝ) ^ (1 : ℝ) < (b : ℝ) ^ (lam * (α : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hb1 hαlam
    simpa using sub_pos.2 this
  have h2 : 0 < (((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * α) - b)) *
      ∏ j ∈ Finset.Icc 1 (α - 1), ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) :=
    mul_pos (div_pos hbm1 hden) (Finset.prod_pos fun j hj ↦ hterm j (Finset.mem_Icc.1 hj).1)
  rw [dickWeightSum]
  linarith

private lemma sum_Icc_rpow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, r ^ d ≤ r / (1 - r) := by
  have hshift : ∑ d ∈ Finset.Icc 1 M, r ^ d = r * ∑ t ∈ Finset.range M, r ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
    · intro d₁ hd₁ d₂ hd₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
      dsimp at h; omega
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_range] at ht
      exact ⟨t + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by simp⟩
    · intro d hd
      rw [Finset.mem_Icc] at hd
      rw [← pow_succ', Nat.sub_add_cancel hd.1]
  rw [hshift, geom_sum_eq (ne_of_lt hr1)]
  have h1 : 0 < 1 - r := sub_pos.2 hr1
  have h2 : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring
  rw [h2]
  have h3 : (1 - r ^ M) / (1 - r) ≤ 1 / (1 - r) := by
    gcongr; linarith [pow_nonneg hr0 M]
  calc r * ((1 - r ^ M) / (1 - r)) ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left h3 hr0
    _ = r / (1 - r) := by ring

private lemma sum_powersetCard_succ_split {M v : ℕ} (f : Finset ℕ → ℝ) :
    ∑ S ∈ (Finset.Icc 1 M).powersetCard (v + 1), f S =
      ∑ m ∈ Finset.Icc 1 M,
        ∑ T ∈ (Finset.Icc 1 (M - m)).powersetCard v, f (insert m (T.image (· + m))) := by
  have hsig :
      ∑ m ∈ Finset.Icc 1 M,
        ∑ T ∈ (Finset.Icc 1 (M - m)).powersetCard v, f (insert m (T.image (· + m))) =
      ∑ p ∈ (Finset.Icc 1 M).sigma (fun m ↦ (Finset.Icc 1 (M - m)).powersetCard v),
        f (insert p.1 (p.2.image (· + p.1))) :=
    (Finset.sum_sigma (Finset.Icc 1 M) (fun m ↦ (Finset.Icc 1 (M - m)).powersetCard v)
      (fun p ↦ f (insert p.1 (p.2.image (· + p.1))))).symm
  rw [hsig]
  refine Finset.sum_nbij'
    (fun S ↦ ⟨WithTop.untopD 0 S.min,
      (S.erase (WithTop.untopD 0 S.min)).image (· - WithTop.untopD 0 S.min)⟩)
    (fun p ↦ insert p.1 (p.2.image (· + p.1))) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm_min⟩ := Finset.min_of_nonempty hne
    have hget : WithTop.untopD 0 S.min = m := by rw [hm_min]; rfl
    have hmS : m ∈ S := Finset.mem_of_min hm_min
    have hm_le : ∀ x ∈ S, m ≤ x := fun x hx ↦ Finset.min_le_of_eq hx hm_min
    rw [Finset.mem_sigma, hget, Finset.mem_powersetCard]
    dsimp only
    refine ⟨hS.1 hmS, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_erase.1 hx with ⟨hne_m, hxS⟩
      have hxIcc := Finset.mem_Icc.1 (hS.1 hxS)
      have hmx := hm_le x hxS
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · rw [Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem hmS, hS.2]; omega
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := hm_le x₁ (Finset.mem_erase.1 hx₁).2
        have h2 := hm_le x₂ (Finset.mem_erase.1 hx₂).2
        dsimp at h; omega
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
    rcases hp with ⟨hp1, hp2_sub, hp2_card⟩
    have hm_not : p.1 ∉ p.2.image (· + p.1) := by
      intro hmem
      rcases Finset.mem_image.1 hmem with ⟨t, ht, hEq⟩
      have := (Finset.mem_Icc.1 (hp2_sub ht)).1
      omega
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact hp1
      · rcases Finset.mem_image.1 hx' with ⟨t, ht, rfl⟩
        have htIcc := Finset.mem_Icc.1 (hp2_sub ht)
        have hmIcc := Finset.mem_Icc.1 hp1
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · rw [Finset.card_insert_of_notMem hm_not,
        Finset.card_image_of_injective _ (add_left_injective p.1), hp2_card]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨m, hm_min⟩ := Finset.min_of_nonempty (Finset.card_pos.1 (by omega : 0 < S.card))
    have hmS : m ∈ S := Finset.mem_of_min hm_min
    have hm_le : ∀ x ∈ S, m ≤ x := fun x hx ↦ Finset.min_le_of_eq hx hm_min
    simp only [hm_min, WithTop.untopD_coe]
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    exact ⟨by rintro (rfl | ⟨y, ⟨z, ⟨_, hzS⟩, rfl⟩, rfl⟩)
              · exact hmS
              · rw [Nat.sub_add_cancel (hm_le z hzS)]; exact hzS,
      fun hxS ↦ if hxm : x = m then Or.inl hxm
        else Or.inr ⟨x - m, ⟨x, ⟨hxm, hxS⟩, rfl⟩, Nat.sub_add_cancel (hm_le x hxS)⟩⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
    rcases hp with ⟨hp1, hp2_sub, _⟩
    set S := insert p.1 (p.2.image (· + p.1))
    have hmin : S.min = WithTop.some p.1 :=
      le_antisymm (Finset.min_le (Finset.mem_insert_self _ _))
        (Finset.le_min fun x hx ↦ by
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact le_rfl
          · rcases Finset.mem_image.1 hx' with ⟨t, _, rfl⟩
            exact WithTop.coe_le_coe.2 (Nat.le_add_left p.1 t))
    have hm_not : p.1 ∉ p.2.image (· + p.1) := by
      intro hmem
      rcases Finset.mem_image.1 hmem with ⟨t, ht, hEq⟩
      have := (Finset.mem_Icc.1 (hp2_sub ht)).1; omega
    have huntop : WithTop.untopD 0 S.min = p.1 := by rw [hmin]; rfl
    refine Sigma.ext huntop (heq_of_eq ?_)
    change (S.erase (WithTop.untopD 0 S.min)).image (· - WithTop.untopD 0 S.min) = p.2
    rw [huntop, show S.erase p.1 = p.2.image (· + p.1) from Finset.erase_insert hm_not]
    ext t
    simp only [Finset.mem_image]
    exact ⟨by rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
      fun ht ↦ ⟨t + p.1, ⟨t, ht, rfl⟩, by omega⟩⟩
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨m, hm_min⟩ := Finset.min_of_nonempty (Finset.card_pos.1 (by omega : 0 < S.card))
    have hmS : m ∈ S := Finset.mem_of_min hm_min
    have hm_le : ∀ x ∈ S, m ≤ x := fun x hx ↦ Finset.min_le_of_eq hx hm_min
    congr 1; simp only [hm_min, WithTop.untopD_coe]
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    exact ⟨fun hxS ↦ if hxm : x = m then Or.inl hxm
        else Or.inr ⟨x - m, ⟨x, ⟨hxm, hxS⟩, rfl⟩, Nat.sub_add_cancel (hm_le x hxS)⟩,
      by rintro (rfl | ⟨y, ⟨z, ⟨_, hzS⟩, rfl⟩, rfl⟩)
         · exact hmS
         · rw [Nat.sub_add_cancel (hm_le z hzS)]; exact hzS⟩

private lemma sum_insert_image_add {m : ℕ} {T : Finset ℕ} (hT : ∀ t ∈ T, 1 ≤ t) :
    (insert m (T.image (· + m))).sum id = (T.card + 1) * m + T.sum id := by
  have hm_not : m ∉ T.image (· + m) := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨t, ht, hEq⟩
    have := hT t ht; omega
  rw [Finset.sum_insert hm_not, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
  simp only [id_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  ring

private lemma sum_powersetCard_rpow_le {b : ℕ} {lam : ℝ} (hb : 1 < b) (hlam : 0 < lam) :
    ∀ (v M : ℕ),
      ∑ S ∈ (Finset.Icc 1 M).powersetCard v, (b : ℝ) ^ (-(lam * (S.sum id : ℕ))) ≤
        ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1)
  | 0, M => by simp
  | v + 1, M => by
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    rw [sum_powersetCard_succ_split]
    have hstep : ∀ m ∈ Finset.Icc 1 M,
        ∑ T ∈ (Finset.Icc 1 (M - m)).powersetCard v,
          (b : ℝ) ^ (-(lam * ((insert m (T.image (· + m))).sum id : ℕ))) =
        ((b : ℝ) ^ (-(lam * (v + 1 : ℕ)))) ^ m *
          ∑ T ∈ (Finset.Icc 1 (M - m)).powersetCard v, (b : ℝ) ^ (-(lam * (T.sum id : ℕ))) := by
      intro m _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.mem_powersetCard] at hT
      rw [sum_insert_image_add (fun t ht ↦ (Finset.mem_Icc.1 (hT.1 ht)).1), hT.2,
        ← Real.rpow_natCast ((b : ℝ) ^ (-(lam * (v + 1 : ℕ)))),
        ← Real.rpow_mul hbpos.le, ← Real.rpow_add hbpos]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hstep]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
      refine Finset.prod_nonneg fun j hj ↦ ?_
      have h1 : (1 : ℝ) < (b : ℝ) ^ (lam * j) :=
        Real.one_lt_rpow hb1 (mul_pos hlam (by exact_mod_cast (by
          have := (Finset.mem_Icc.1 hj).1; omega : 0 < j)))
      exact div_nonneg zero_le_one (by linarith)
    calc ∑ m ∈ Finset.Icc 1 M,
          ((b : ℝ) ^ (-(lam * (v + 1 : ℕ)))) ^ m *
            ∑ T ∈ (Finset.Icc 1 (M - m)).powersetCard v, (b : ℝ) ^ (-(lam * (T.sum id : ℕ)))
        ≤ ∑ m ∈ Finset.Icc 1 M,
            ((b : ℝ) ^ (-(lam * (v + 1 : ℕ)))) ^ m *
              ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1) :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (sum_powersetCard_rpow_le hb hlam v (M - m))
              (pow_nonneg (Real.rpow_nonneg hbpos.le _) _)
      _ = (∑ m ∈ Finset.Icc 1 M, ((b : ℝ) ^ (-(lam * (v + 1 : ℕ)))) ^ m) *
            ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by rw [← Finset.sum_mul]
      _ ≤ (((b : ℝ) ^ (-(lam * (v + 1 : ℕ)))) / (1 - (b : ℝ) ^ (-(lam * (v + 1 : ℕ))))) *
            ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1) :=
          mul_le_mul_of_nonneg_right
            (sum_Icc_rpow_le (Real.rpow_nonneg hbpos.le _)
              (Real.rpow_lt_one_of_one_lt_of_neg hb1
                (neg_lt_zero.2 (mul_pos hlam (by positivity)))) M) hprod_nn
      _ = ∏ j ∈ Finset.Icc 1 (v + 1), (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
          have hfrac : ((b : ℝ) ^ (-(lam * (v + 1 : ℕ)))) /
              (1 - (b : ℝ) ^ (-(lam * (v + 1 : ℕ)))) =
              1 / ((b : ℝ) ^ (lam * (v + 1 : ℕ)) - 1) := by
            have hpos : (0 : ℝ) < (b : ℝ) ^ (lam * (v + 1 : ℕ)) := Real.rpow_pos_of_pos hbpos _
            have hgt1 : (1 : ℝ) < (b : ℝ) ^ (lam * (v + 1 : ℕ)) :=
              Real.one_lt_rpow hb1 (mul_pos hlam (by positivity))
            rw [Real.rpow_neg hbpos.le]
            field_simp
          rw [hfrac, show Finset.Icc 1 (v + 1) = insert (v + 1) (Finset.Icc 1 v) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp)]

private lemma sum_dickWeight_small_card_le {b α M : ℕ} {lam : ℝ}
    (hb : 1 < b) (hlam : 0 < lam) :
    ∑ k ∈ ((Finset.range (b ^ M)).erase 0).filter (fun k ↦ (nonzeroDigitPositions b k).card < α),
      (b : ℝ) ^ (-(lam * (dickWeight b α k : ℕ))) ≤
        ∑ v ∈ Finset.Ico 1 α,
          ∏ j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
  have hbpos_nat : 0 < b := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  set smallSet :=
    ((Finset.range (b ^ M)).erase 0).filter (fun k ↦ (nonzeroDigitPositions b k).card < α)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k ↦ (nonzeroDigitPositions b k).card)
    (t := Finset.Ico 1 α) fun k hk ↦ by
      simp only [smallSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
      exact Finset.mem_Ico.2 ⟨Finset.card_pos.2 ⟨Nat.log b k,
        (mem_nonzeroDigitPositions hb).2 (digit_log_ne_zero hb hk.1.1)⟩, hk.2⟩]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  rw [Finset.mem_Ico] at hv
  set A_v := smallSet.filter (fun k ↦ (nonzeroDigitPositions b k).card = v)
  let toIcc : ℕ → Finset ℕ := fun k ↦ (nonzeroDigitPositions b k).image (· + 1)
  have hmap : ∀ k ∈ A_v, toIcc k ∈ (Finset.Icc 1 M).powersetCard v := by
    intro k hk
    simp only [A_v, smallSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
    rw [Finset.mem_powersetCard]
    refine ⟨fun a ha ↦ ?_, by rw [Finset.card_image_of_injective _ (add_left_injective 1), hk.2]⟩
    rcases Finset.mem_image.1 ha with ⟨j, hj, rfl⟩
    have hjlt : j < M :=
      lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
        (digitLen_le_of_lt_pow hk.1.1.2)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfiber_bd : ∀ S ∈ (Finset.Icc 1 M).powersetCard v,
      ∑ k ∈ A_v.filter (fun k ↦ toIcc k = S), (b : ℝ) ^ (-(lam * (dickWeight b α k : ℕ))) ≤
        ((b - 1 : ℕ) : ℝ) ^ v * (b : ℝ) ^ (-(lam * (S.sum id : ℕ))) := by
    intro S hS
    have hconst : ∀ k ∈ A_v.filter (fun k ↦ toIcc k = S),
        (b : ℝ) ^ (-(lam * (dickWeight b α k : ℕ))) = (b : ℝ) ^ (-(lam * (S.sum id : ℕ))) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      congr 2; congr 1
      have hcard : (nonzeroDigitPositions b k).card = v := (Finset.mem_filter.1 hk.1).2
      have hdw := dickWeight_eq_sum_top_nonzeroDigitPositions hb α k
      have htake : ((nonzeroDigitPositions b k).sort (· ≥ ·)).take α =
          (nonzeroDigitPositions b k).sort (· ≥ ·) :=
        List.take_of_length_le (by rw [Finset.length_sort, hcard]; omega)
      have hSsum : S.sum id = (nonzeroDigitPositions b k).sum id + v := by
        rw [← hk.2]
        dsimp only [toIcc]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
        simp only [id_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard]
      have hsort_sum : ((nonzeroDigitPositions b k).sort (· ≥ ·)).sum =
          (nonzeroDigitPositions b k).sum id := by
        rw [← List.map_id ((nonzeroDigitPositions b k).sort (· ≥ ·)),
          ← List.sum_toFinset id (Finset.sort_nodup (nonzeroDigitPositions b k) (· ≥ ·))]
        simp
      rw [hdw, htake, hsort_sum, hcard, min_eq_right (by omega : v ≤ α), hSsum]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbpos.le _)
    let φ : ℕ → (S → Fin (b - 1)) := fun k a ↦
      ⟨if digit b k (a.val - 1) - 1 < b - 1 then digit b k (a.val - 1) - 1 else 0, by
        split_ifs with h <;> [exact h; omega]⟩
    have hinj : Set.InjOn φ (A_v.filter (fun k ↦ toIcc k = S)) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      refine nat_eq_of_digit_eq hb fun j ↦ ?_
      by_cases hj : j + 1 ∈ S
      · have hne_fn : ∀ k, toIcc k = S → digit b k j ≠ 0 := by
          intro k hk
          rcases Finset.mem_image.1 (hk.symm ▸ hj) with ⟨j', hj', hjj⟩
          have : j' = j := by omega
          exact this ▸ (mem_nonzeroDigitPositions hb).1 hj'
        have h1 := hne_fn k₁ hk₁.2; have h2 := hne_fn k₂ hk₂.2
        have hlt1 : digit b k₁ j - 1 < b - 1 := by have := digit_lt hbpos_nat k₁ j; omega
        have hlt2 : digit b k₂ j - 1 < b - 1 := by have := digit_lt hbpos_nat k₂ j; omega
        have hvEq := congr_arg (fun f ↦ (f ⟨j + 1, hj⟩).val) hEq
        simp only [φ, Nat.add_sub_cancel, hlt1, hlt2, ↓reduceIte] at hvEq
        omega
      · have hz : ∀ k, toIcc k = S → digit b k j = 0 := fun k hk ↦ by
          by_contra hne
          exact hj (hk ▸ Finset.mem_image_of_mem _ ((mem_nonzeroDigitPositions hb).2 hne))
        rw [hz k₁ hk₁.2, hz k₂ hk₂.2]
    have hcard_le : (A_v.filter (fun k ↦ toIcc k = S)).card ≤ (b - 1) ^ v := by
      calc (A_v.filter (fun k ↦ toIcc k = S)).card
          ≤ Fintype.card (S → Fin (b - 1)) :=
            Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj
        _ = (b - 1) ^ v := by simp [(Finset.mem_powersetCard.1 hS).2]
    exact_mod_cast hcard_le
  calc ∑ S ∈ (Finset.Icc 1 M).powersetCard v,
        ∑ k ∈ A_v.filter (fun k ↦ toIcc k = S), (b : ℝ) ^ (-(lam * (dickWeight b α k : ℕ)))
      ≤ ((b - 1 : ℕ) : ℝ) ^ v *
          ∑ S ∈ (Finset.Icc 1 M).powersetCard v, (b : ℝ) ^ (-(lam * (S.sum id : ℕ))) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hfiber_bd
    _ ≤ ((b - 1 : ℕ) : ℝ) ^ v * ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1) :=
        mul_le_mul_of_nonneg_left (sum_powersetCard_rpow_le hb hlam v M) (by positivity)
    _ = ∏ j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
        have hcardIcc : (Finset.Icc 1 v).card = v := by simp
        rw [show ((b - 1 : ℕ) : ℝ) ^ v = ∏ _j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) by
          rw [Finset.prod_const, hcardIcc], ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by ring

private lemma sum_dickWeight_large_card_le {b α M : ℕ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) :
    ∑ k ∈ ((Finset.range (b ^ M)).erase 0).filter (fun k ↦ α ≤ (nonzeroDigitPositions b k).card),
      (b : ℝ) ^ (-(lam * (dickWeight b α k : ℕ))) ≤
        (((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * α) - b)) *
          ∏ j ∈ Finset.Icc 1 (α - 1), ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
  have hbpos_nat : 0 < b := by omega
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  set largeSet :=
    ((Finset.range (b ^ M)).erase 0).filter (fun k ↦ α ≤ (nonzeroDigitPositions b k).card)
  let topAlpha : ℕ → Finset ℕ := fun k ↦
    ((((nonzeroDigitPositions b k).sort (· ≥ ·)).take α).map (· + 1)).toFinset
  have hmap : ∀ k ∈ largeSet, topAlpha k ∈ (Finset.Icc 1 M).powersetCard α := by
    intro k hk
    simp only [largeSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
    have hnd : ((((nonzeroDigitPositions b k).sort (· ≥ ·)).take α).map (· + 1)).Nodup :=
      List.Nodup.map (add_left_injective 1)
        (Finset.sort_nodup (nonzeroDigitPositions b k) (· ≥ ·)).take
    rw [Finset.mem_powersetCard]
    refine ⟨fun a ha ↦ ?_, by rw [List.toFinset_card_of_nodup hnd, List.length_map,
      List.length_take, Finset.length_sort, min_eq_left hk.2]⟩
    simp only [topAlpha, List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨j, hj, rfl⟩
    have hjmem := (Finset.mem_sort (· ≥ ·)).1 (List.mem_of_mem_take hj)
    have hjlt : j < M :=
      lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_filter.1 hjmem).1)
        (digitLen_le_of_lt_pow hk.1.2)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfiber_bd : ∀ S ∈ (Finset.Icc 1 M).powersetCard α,
      ∑ k ∈ largeSet.filter (fun k ↦ topAlpha k = S),
          (b : ℝ) ^ (-(lam * (dickWeight b α k : ℕ))) ≤
        ((b - 1 : ℕ) : ℝ) ^ α * (b : ℝ) ^ (WithTop.untopD 0 S.min - 1) *
          (b : ℝ) ^ (-(lam * (S.sum id : ℕ))) := by
    intro S hS
    have hScard : S.card = α := (Finset.mem_powersetCard.1 hS).2
    obtain ⟨m, hm_min⟩ := Finset.min_of_nonempty (Finset.card_pos.1 (by omega : 0 < S.card))
    have hmS : m ∈ S := Finset.mem_of_min hm_min
    have hconst : ∀ k ∈ largeSet.filter (fun k ↦ topAlpha k = S),
        (b : ℝ) ^ (-(lam * (dickWeight b α k : ℕ))) = (b : ℝ) ^ (-(lam * (S.sum id : ℕ))) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      congr 2; congr 1
      have hlarge : α ≤ (nonzeroDigitPositions b k).card := (Finset.mem_filter.1 hk.1).2
      have hnd : ((((nonzeroDigitPositions b k).sort (· ≥ ·)).take α).map (· + 1)).Nodup :=
        List.Nodup.map (add_left_injective 1)
          (Finset.sort_nodup (nonzeroDigitPositions b k) (· ≥ ·)).take
      have hSsum : S.sum id = (((nonzeroDigitPositions b k).sort (· ≥ ·)).take α).sum + α := by
        rw [← hk.2]
        dsimp only [topAlpha]
        rw [List.sum_toFinset _ hnd]
        have hms : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := fun l ↦ by
          induction l with | nil => simp | cons x xs ih => simp [ih]; omega
        rw [List.map_id, hms, List.length_take, Finset.length_sort, min_eq_left hlarge]
      rw [dickWeight_eq_sum_top_nonzeroDigitPositions hb α k, min_eq_left hlarge, hSsum]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hm_min, WithTop.untopD_coe]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbpos.le _)
    let φ : ℕ → (S → Fin (b - 1)) × Fin (b ^ (m - 1)) := fun k ↦
      (fun a ↦ ⟨if digit b k (a.val - 1) - 1 < b - 1 then digit b k (a.val - 1) - 1 else 0, by
          split_ifs with h <;> [exact h; omega]⟩,
       ⟨k % b ^ (m - 1), Nat.mod_lt _ (by positivity)⟩)
    have hinj : Set.InjOn φ (largeSet.filter (fun k ↦ topAlpha k = S)) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      have hpair := Prod.ext_iff.1 hEq
      refine nat_eq_of_digit_eq hb fun j ↦ ?_
      by_cases hjm : j < m - 1
      · have hmod_dig : ∀ k, digit b k j = digit b (k % b ^ (m - 1)) j := fun k ↦ by
          have := digit_mul_pow_add (b := b) (q := k / b ^ (m - 1)) (r := k % b ^ (m - 1))
            (m := m - 1) (j := j) (Nat.mod_lt _ (by positivity))
          rw [show k / b ^ (m - 1) * b ^ (m - 1) + k % b ^ (m - 1) = k by
            rw [mul_comm]; exact Nat.div_add_mod k (b ^ (m - 1))] at this
          rw [this, ite_eq_left_iff.2 (fun h ↦ absurd hjm h)]
        have hremEq : k₁ % b ^ (m - 1) = k₂ % b ^ (m - 1) := congr_arg Fin.val hpair.2
        rw [hmod_dig k₁, hmod_dig k₂, hremEq]
      · push Not at hjm
        by_cases hjS : j + 1 ∈ S
        · have hne_fn : ∀ k, topAlpha k = S → digit b k j ≠ 0 := fun k htop ↦ by
            have hmem : j + 1 ∈ topAlpha k := htop.symm ▸ hjS
            simp only [topAlpha, List.mem_toFinset, List.mem_map] at hmem
            rcases hmem with ⟨j', hj', hjj⟩
            have : j' = j := by omega
            exact this ▸ (mem_nonzeroDigitPositions hb).1
              ((Finset.mem_sort (· ≥ ·)).1 (List.mem_of_mem_take hj'))
          have h1 := hne_fn k₁ hk₁.2; have h2 := hne_fn k₂ hk₂.2
          have hlt1 : digit b k₁ j - 1 < b - 1 := by have := digit_lt hbpos_nat k₁ j; omega
          have hlt2 : digit b k₂ j - 1 < b - 1 := by have := digit_lt hbpos_nat k₂ j; omega
          have hvEq := congr_arg (fun f ↦ (f ⟨j + 1, hjS⟩).val) hpair.1
          simp only [φ, Nat.add_sub_cancel, hlt1, hlt2, ↓reduceIte] at hvEq
          omega
        · have hzero_fn : ∀ k, topAlpha k = S → digit b k j = 0 := fun k htop ↦ by
            by_contra hne
            set L := (nonzeroDigitPositions b k).sort (· ≥ ·)
            have hjL : j ∈ L := (Finset.mem_sort (· ≥ ·)).2 ((mem_nonzeroDigitPositions hb).2 hne)
            have hj_nt : j ∉ L.take α := fun hm ↦
              hjS (htop ▸ List.mem_toFinset.2 (List.mem_map_of_mem hm))
            have hm_in : m - 1 ∈ L.take α := by
              have hmem : m ∈ topAlpha k := htop.symm ▸ hmS
              simp only [topAlpha, List.mem_toFinset, List.mem_map] at hmem
              rcases hmem with ⟨j', hj', hjj⟩
              have : j' = m - 1 := by omega
              rwa [← this]
            have hj_dr : j ∈ L.drop α :=
              (List.mem_append.1 (by rwa [List.take_append_drop])).resolve_left hj_nt
            have hLpw : (L.take α ++ L.drop α).Pairwise (· ≥ ·) := by
              rw [List.take_append_drop]
              exact Finset.pairwise_sort (nonzeroDigitPositions b k) (· ≥ ·)
            have hpw := (List.pairwise_append.1 hLpw).2.2
            have hge : m - 1 ≥ j := hpw (m - 1) hm_in j hj_dr
            exact hj_nt ((show j = m - 1 by omega) ▸ hm_in)
          rw [hzero_fn k₁ hk₁.2, hzero_fn k₂ hk₂.2]
    have hcard_le : (largeSet.filter (fun k ↦ topAlpha k = S)).card ≤
        (b - 1) ^ α * b ^ (m - 1) := by
      calc (largeSet.filter (fun k ↦ topAlpha k = S)).card
          ≤ Fintype.card ((S → Fin (b - 1)) × Fin (b ^ (m - 1))) :=
            Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj
        _ = (b - 1) ^ α * b ^ (m - 1) := by simp [hScard]
    exact_mod_cast hcard_le
  obtain ⟨v, rfl⟩ : ∃ v, α = v + 1 := ⟨α - 1, by omega⟩
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have h1 : (1 : ℝ) < (b : ℝ) ^ (lam * j) :=
      Real.one_lt_rpow hb1 (mul_pos hlampos (by exact_mod_cast (by
        have := (Finset.mem_Icc.1 hj).1; omega : 0 < j)))
    exact div_nonneg zero_le_one (by linarith)
  calc ∑ S ∈ (Finset.Icc 1 M).powersetCard (v + 1),
        ∑ k ∈ largeSet.filter (fun k ↦ topAlpha k = S),
          (b : ℝ) ^ (-(lam * (dickWeight b (v + 1) k : ℕ)))
      ≤ ((b - 1 : ℕ) : ℝ) ^ (v + 1) *
          ∑ S ∈ (Finset.Icc 1 M).powersetCard (v + 1),
            (b : ℝ) ^ (WithTop.untopD 0 S.min - 1) * (b : ℝ) ^ (-(lam * (S.sum id : ℕ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S hS ↦ (hfiber_bd S hS).trans_eq (by ring)
    _ = ((b - 1 : ℕ) : ℝ) ^ (v + 1) *
          ∑ m ∈ Finset.Icc 1 M,
            ((b : ℝ)⁻¹ * ((b : ℝ) ^ (1 - lam * (v + 1 : ℕ))) ^ m) *
              ∑ T ∈ (Finset.Icc 1 (M - m)).powersetCard v,
                (b : ℝ) ^ (-(lam * (T.sum id : ℕ))) := by
        congr 1; rw [sum_powersetCard_succ_split]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [Finset.mem_powersetCard] at hT
        have hmin : (insert m (T.image (· + m))).min = WithTop.some m :=
          le_antisymm (Finset.min_le (Finset.mem_insert_self _ _))
            (Finset.le_min fun x hx ↦ by
              rcases Finset.mem_insert.1 hx with rfl | hx'
              · exact le_rfl
              · rcases Finset.mem_image.1 hx' with ⟨t, _, rfl⟩
                exact WithTop.coe_le_coe.2 (Nat.le_add_left m t))
        have huntop : WithTop.untopD 0 (insert m (T.image (· + m))).min = m := by rw [hmin]; rfl
        rw [huntop,
          sum_insert_image_add (fun t ht ↦ (Finset.mem_Icc.1 (hT.1 ht)).1), hT.2,
          ← Real.rpow_natCast (b : ℝ) (m - 1),
          ← Real.rpow_natCast ((b : ℝ) ^ (1 - lam * (v + 1 : ℕ))) m,
          ← Real.rpow_mul hbpos.le, show (b : ℝ)⁻¹ = (b : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
          ← Real.rpow_add hbpos, ← Real.rpow_add hbpos, ← Real.rpow_add hbpos]
        congr 1
        rw [Nat.cast_sub (Finset.mem_Icc.1 hm).1, Nat.cast_one]; push_cast; ring
    _ ≤ ((b - 1 : ℕ) : ℝ) ^ (v + 1) *
          ((b : ℝ)⁻¹ * (((b : ℝ) ^ (1 - lam * (v + 1 : ℕ))) /
            (1 - (b : ℝ) ^ (1 - lam * (v + 1 : ℕ)))) *
            ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : ∑ m ∈ Finset.Icc 1 M,
            ((b : ℝ)⁻¹ * ((b : ℝ) ^ (1 - lam * (v + 1 : ℕ))) ^ m) *
              ∑ T ∈ (Finset.Icc 1 (M - m)).powersetCard v, (b : ℝ) ^ (-(lam * (T.sum id : ℕ))) ≤
            (b : ℝ)⁻¹ * (∑ m ∈ Finset.Icc 1 M, ((b : ℝ) ^ (1 - lam * (v + 1 : ℕ))) ^ m) *
              ∏ j ∈ Finset.Icc 1 v, (1 : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (sum_powersetCard_rpow_le hb hlampos v (M - m))
            (mul_nonneg (inv_nonneg.2 hbpos.le) (pow_nonneg (Real.rpow_nonneg hbpos.le _) _))
        refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
          (inv_nonneg.2 hbpos.le)) hprod_nn)
        have hneg : 1 - lam * ((v + 1 : ℕ) : ℝ) < 0 := by
          have : 1 < lam * ((v + 1 : ℕ) : ℝ) := by rwa [div_lt_iff₀ hαpos] at hlam
          linarith
        exact sum_Icc_rpow_le (Real.rpow_nonneg hbpos.le _)
          (Real.rpow_lt_one_of_one_lt_of_neg hb1 hneg) M
    _ = (((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * (v + 1 : ℕ)) - b)) *
          ∏ j ∈ Finset.Icc 1 (v + 1 - 1), ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) := by
        have hfrac : (b : ℝ)⁻¹ * (((b : ℝ) ^ (1 - lam * (v + 1 : ℕ))) /
            (1 - (b : ℝ) ^ (1 - lam * (v + 1 : ℕ)))) =
            1 / ((b : ℝ) ^ (lam * (v + 1 : ℕ)) - b) := by
          have hpow_gt : (b : ℝ) < (b : ℝ) ^ (lam * (v + 1 : ℕ)) := by
            have : (1 : ℝ) < lam * ((v + 1 : ℕ) : ℝ) := by rwa [div_lt_iff₀ hαpos] at hlam
            simpa using Real.rpow_lt_rpow_of_exponent_lt hb1 this
          have hpow_ne : (b : ℝ) ^ (lam * (v + 1 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hbpos _).ne'
          have hsub_ne : (b : ℝ) ^ (lam * (v + 1 : ℕ)) - b ≠ 0 := (sub_pos.2 hpow_gt).ne'
          rw [Real.rpow_sub hbpos, Real.rpow_one]
          field_simp
        have hcardIcc : (Finset.Icc 1 v).card = v := by simp
        rw [hfrac, Nat.add_sub_cancel, pow_succ', mul_assoc, ← mul_assoc (((b - 1 : ℕ) : ℝ) ^ v),
          mul_comm (((b - 1 : ℕ) : ℝ) ^ v) (1 / _), mul_assoc (1 / _),
          show ((b - 1 : ℕ) : ℝ) ^ v = ∏ _j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) by
            rw [Finset.prod_const, hcardIcc], ← Finset.prod_mul_distrib]
        have hprod : ∏ j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) * (1 / ((b : ℝ) ^ (lam * j) - 1)) =
            ∏ j ∈ Finset.Icc 1 v, ((b - 1 : ℕ) : ℝ) / ((b : ℝ) ^ (lam * j) - 1) :=
          Finset.prod_congr rfl fun j _ ↦ by ring
        rw [hprod]; ring

private lemma sum_dickWeight_rpow_range_le {b α : ℕ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) (M : ℕ) :
    ∑ k ∈ Finset.range (b ^ M),
      (if k = 0 then (0 : ℝ) else ((b : ℝ) ^ (-(dickWeight b α k : ℤ))) ^ lam) ≤
        dickWeightSum b α lam := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  set posSet := (Finset.range (b ^ M)).erase 0
  have hsum_posSet :
      ∑ k ∈ Finset.range (b ^ M),
        (if k = 0 then (0 : ℝ) else ((b : ℝ) ^ (-(dickWeight b α k : ℤ))) ^ lam) =
      ∑ k ∈ posSet, (b : ℝ) ^ (-(lam * (dickWeight b α k : ℕ))) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 (by positivity : 0 < b ^ M))]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h (Finset.mem_erase.1 hk).1),
      ← Real.rpow_intCast, ← Real.rpow_mul hbpos.le]
    congr 1; push_cast; ring
  rw [hsum_posSet,
    ← Finset.sum_filter_add_sum_filter_not posSet (fun k ↦ (nonzeroDigitPositions b k).card < α),
    dickWeightSum]
  refine add_le_add (sum_dickWeight_small_card_le hb hlampos) ?_
  convert sum_dickWeight_large_card_le hb hα hlam (M := M) using 2
  ext k; simp [posSet]

/-- Convergence of the 1D Dick-weight series `∑' k, (if k = 0 then 0 else (b ^ (-μ(k))) ^ lam)`
for all `1 < b`, `1 ≤ α`, and `1 / α < lam` (in particular all `lam ∈ Set.Ioc (1 / α) 1`). -/
theorem summable_dickWeight_rpow {b α : ℕ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) :
    Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else ((b : ℝ) ^ (-(dickWeight b α k : ℤ))) ^ lam) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  refine summable_of_sum_le (c := dickWeightSum b α lam)
    (fun k ↦ by split_ifs <;> positivity) fun s ↦ ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, s ⊆ Finset.range (b ^ M) := by
    by_cases hs : s.Nonempty
    · refine ⟨s.max' hs + 1, fun k hk ↦ Finset.mem_range.2 ?_⟩
      calc k ≤ s.max' hs := Finset.le_max' s k hk
        _ < s.max' hs + 1 := Nat.lt_succ_self _
        _ ≤ b ^ (s.max' hs + 1) := (Nat.lt_pow_self hb).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      exact ⟨0, by simp [hs]⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun k _ _ ↦ by split_ifs <;> positivity).trans
    (sum_dickWeight_rpow_range_le hb hα hlam M)

/-- Explicit upper bound `∑' k ≥ 1, (b ^ (-dickWeight b α k)) ^ lam ≤ dickWeightSum b α lam`. -/
theorem tsum_dickWeight_rpow_le {b α : ℕ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) :
    ∑' k : ℕ, (if k = 0 then (0 : ℝ) else ((b : ℝ) ^ (-(dickWeight b α k : ℤ))) ^ lam) ≤
      dickWeightSum b α lam := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  refine (summable_dickWeight_rpow hb hα hlam).tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, s ⊆ Finset.range (b ^ M) := by
    by_cases hs : s.Nonempty
    · refine ⟨s.max' hs + 1, fun k hk ↦ Finset.mem_range.2 ?_⟩
      calc k ≤ s.max' hs := Finset.le_max' s k hk
        _ < s.max' hs + 1 := Nat.lt_succ_self _
        _ ≤ b ^ (s.max' hs + 1) := (Nat.lt_pow_self hb).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      exact ⟨0, by simp [hs]⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun k _ _ ↦ by split_ifs <;> positivity).trans
    (sum_dickWeight_rpow_range_le hb hα hlam M)

/-- Nontrivial witness for base-`2` digits and Dick weight: for `k = 5 = 2^0 + 2^2` (1-indexed
nonzero positions `{1, 3}`), `dickWeight 2 1 5 = 3` and `dickWeight 2 2 5 = 4`. -/
theorem dickWeight_witness_nontrivial :
    dickWeight 2 1 5 = 3 ∧ dickWeight 2 2 5 = 4 ∧ digit 2 5 0 = 1 ∧ digit 2 5 2 = 1 := by
  have hlog5 : Nat.log 2 5 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hlog1 : Nat.log 2 1 = 0 := by simp
  refine ⟨?_, ?_, by decide, by decide⟩
  · rw [dickWeight_one (by norm_num) (by norm_num), hlog5]
  · rw [dickWeight_succ_of_pos (by norm_num) (by norm_num), hlog5,
      show 5 % 2 ^ 2 = 1 by decide, dickWeight_one (by norm_num) (by norm_num), hlog1]

end QMC
