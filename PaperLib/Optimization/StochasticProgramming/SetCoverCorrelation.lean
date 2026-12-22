module

public import PaperLib.Optimization.StochasticProgramming.PriceOfCorrelation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Price of Correlation in Two-Stage Stochastic Set Cover

Two-stage min-max stochastic set cover objective and its $\Omega(\sqrt{d} \log(\log d) / \log d)$
Price of Correlation lower bound on $d = k^2$ elements partitioned into $k$ disjoint blocks of
size $k$ under uniform block-correlated demand versus its independent product-Bernoulli marginal
surrogate (Agrawal, Ding, Saberi, and Ye, *Operations Research* 60(1):150–162, 2012, Example 2).

## Main declarations

- `Optimization.twoStageSetCoverLoss`, `Optimization.twoStageSetCoverLoss_def`,
  `Optimization.twoStageSetCoverLoss_apply`: first-stage set-selection cost plus second-stage
  recourse proportional to the maximum uncovered realized block load.
- `Optimization.exists_twoStageSetCover_gap`: explicit $d = k^2$ disjoint-block set cover instance
  whose independent-marginal surrogate covers at most $\frac{3}{4} k$ blocks and incurs Price of
  Correlation at least $\frac{1}{16} \sqrt{d} \log(\log d) / \log d$ for every $k \ge 16$.

## References

* Chris Cameron, Jason Hartford, Taylor Lundy, Kevin Leyton-Brown, *The Perils of Learning
  Before Optimizing*, arXiv:2106.10349 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace Optimization

section PrivateHelpers

private lemma pmf_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    (∑ x : α, (μ x).toReal) = 1 := by
  simp_rw [← PMF.toProbDist_apply]; exact μ.isProbDist_toProbDist.sum_eq_one

private lemma sum_pmf_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    (∑ x : α, (μ x).toReal * c) = c := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]

private lemma prodMarginal_eq_const {n : ℕ} (μ : PMF (Fin n → Bool)) (q : ℝ)
    (hq : ∀ i, boolMarginal μ i = q) (y : Fin n → Bool) :
    (prodMarginalPMF μ y).toReal = ∏ i : Fin n, if y i then q else 1 - q := by
  rw [prodMarginalPMF_apply]; exact Finset.prod_congr rfl fun i _ ↦ by rw [hq i]

private noncomputable def uniformImageDist {k : ℕ} {α : Type*} (f : Fin k → α) (y : α) : ℝ :=
  have := Classical.propDecidable (∃ i, y = f i)
  if ∃ i, y = f i then (1 : ℝ) / k else 0

private lemma uniformImageDist_isProb {k : ℕ} {α : Type*} [Fintype α] (hk : 0 < k)
    (f : Fin k → α) (hf : Function.Injective f) :
    ProbabilityTheory.IsProbDist (uniformImageDist f) := by
  classical
  refine ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun y ↦ by dsimp [uniformImageDist]; split_ifs <;> positivity, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
    Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
  · rw [show (∑ i : Fin k, uniformImageDist f (f i)) = ∑ _i : Fin k, (1 : ℝ) / k from
        Finset.sum_congr rfl fun i _ ↦ by simp [uniformImageDist],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]
  · intro y _ hy; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
    have hnot : ¬ ∃ i, y = f i := fun ⟨i, hi⟩ ↦ hy i hi.symm; simp [uniformImageDist, hnot]

private noncomputable def uniformImagePMF {k : ℕ} {α : Type*} [Fintype α] (hk : 0 < k)
    (f : Fin k → α) (hf : Function.Injective f) : PMF α :=
  (uniformImageDist_isProb hk f hf).toPMF

private lemma uniformImagePMF_sum {k : ℕ} {α : Type*} [Fintype α] (hk : 0 < k)
    (f : Fin k → α) (hf : Function.Injective f) (g : α → ℝ) :
    (∑ y : α, (uniformImagePMF hk f hf y).toReal * g y) =
      (1 / (k : ℝ)) * ∑ i : Fin k, g (f i) := by
  classical
  simp_rw [uniformImagePMF, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
    Finset.sum_image (fun a _ b _ hab ↦ hf hab), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [uniformImageDist]
  · intro y _ hy; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
    have hnot : ¬ ∃ i, y = f i := fun ⟨i, hi⟩ ↦ hy i hi.symm; simp [uniformImageDist, hnot]

private lemma boolMarginal_uniformImage {k n : ℕ} (hk : 0 < k) (f : Fin k → Fin n → Bool)
    (hf : Function.Injective f) (j : Fin n) (i₀ : Fin k)
    (huniq : ∀ i : Fin k, f i j = decide (i = i₀)) :
    boolMarginal (uniformImagePMF hk f hf) j = 1 / (k : ℝ) := by
  rw [boolMarginal_apply, show (∑ y : Fin n → Bool, if y j then
      (uniformImagePMF hk f hf y).toReal else 0) = ∑ y : Fin n → Bool,
      (uniformImagePMF hk f hf y).toReal * (if y j then (1 : ℝ) else 0) from
    Finset.sum_congr rfl fun y _ ↦ by cases y j <;> simp, uniformImagePMF_sum]
  have hsum : (∑ i : Fin k, if f i j then (1 : ℝ) else 0) = 1 := by simp_rw [huniq]; simp
  rw [hsum, mul_one]

private lemma sum_ite_one_zero {α : Type*} [Fintype α] (p : α → Bool) :
    (∑ a : α, if p a then (1 : ℝ) else 0) = ((Finset.univ.filter (fun a ↦ p a)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by cases p a <;> simp

private lemma card_filter_not_eq {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin n ↦ !p i)).card =
      n - (Finset.univ.filter (fun i : Fin n ↦ p i)).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ p i))
      (Finset.univ.filter (fun i : Fin n ↦ !p i)) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases hpi : p i <;> rw [hpi] at h1 h2 <;> contradiction
  have hunion : Finset.univ.filter (fun i : Fin n ↦ p i) ∪
      Finset.univ.filter (fun i : Fin n ↦ !p i) = Finset.univ := by ext i; cases p i <;> simp
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum; omega

end PrivateHelpers

/-! ### Two-Stage Min-Max Stochastic Set Cover and Price of Correlation -/

section TwoStageSetCover

/-- Two-stage min-max stochastic set cover loss: first-stage cover cost
$\sum_{i=1}^k c_1 \mathbf{1}_{z_i}$ plus second-stage recourse $c_2$ times the maximum realized
demand cardinality $\max_{i : z_i = \mathrm{false}} |\{j \in S_i : y_j = \mathrm{true}\}|$ across
uncovered sets. -/
noncomputable def twoStageSetCoverLoss {k n : ℕ} [NeZero k] (S : Fin k → Finset (Fin n))
    (c1 c2 : ℝ) (y : Fin n → Bool) (z : Fin k → Bool) : ℝ :=
  (∑ i : Fin k, if z i then c1 else 0) + c2 * ((Finset.univ.image (fun i : Fin k ↦
    if z i then 0 else ((S i).filter (fun j ↦ y j)).card)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty) : ℝ)

/-- Unapplied definitional formula for `Optimization.twoStageSetCoverLoss`. -/
theorem twoStageSetCoverLoss_def {k n : ℕ} [NeZero k] (S : Fin k → Finset (Fin n)) (c1 c2 : ℝ) :
    twoStageSetCoverLoss S c1 c2 = fun (y : Fin n → Bool) (z : Fin k → Bool) ↦
      (∑ i : Fin k, if z i then c1 else 0) + c2 * ((Finset.univ.image (fun i : Fin k ↦
        if z i then 0 else ((S i).filter (fun j ↦ y j)).card)).max'
        (Finset.image_nonempty.mpr Finset.univ_nonempty) : ℝ) := by rfl

/-- Pointwise evaluation formula for `Optimization.twoStageSetCoverLoss`. -/
@[simp, grind =]
theorem twoStageSetCoverLoss_apply {k n : ℕ} [NeZero k] (S : Fin k → Finset (Fin n))
    (c1 c2 : ℝ) (y : Fin n → Bool) (z : Fin k → Bool) :
    twoStageSetCoverLoss S c1 c2 y z =
      (∑ i : Fin k, if z i then c1 else 0) + c2 * ((Finset.univ.image (fun i : Fin k ↦
        if z i then 0 else ((S i).filter (fun j ↦ y j)).card)).max'
        (Finset.image_nonempty.mpr Finset.univ_nonempty) : ℝ) := by rfl

private lemma max'_image_le_iff {k : ℕ} [NeZero k] (f : Fin k → ℕ) (m : ℕ) :
    (Finset.univ.image f).max' (Finset.image_nonempty.mpr Finset.univ_nonempty) ≤ m ↔
      ∀ i : Fin k, f i ≤ m := by rw [Finset.max'_le_iff]; simp

private lemma le_max'_image {k : ℕ} [NeZero k] (f : Fin k → ℕ) (i : Fin k) :
    f i ≤ (Finset.univ.image f).max' (Finset.image_nonempty.mpr Finset.univ_nonempty) :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))

private lemma sum_prod_bernoulli_subset {d : ℕ} (p : ℝ) (T : Finset (Fin d)) :
    (∑ y : Fin d → Bool, if T ⊆ Finset.univ.filter (fun j ↦ y j)
      then ∏ j : Fin d, (if y j then p else 1 - p) else 0) = p ^ T.card := by
  let g : Fin d → Bool → ℝ := fun j b ↦
    if j ∈ T then (if b then p else 0) else (if b then p else 1 - p)
  have hprod : ∀ y : Fin d → Bool,
      (if T ⊆ Finset.univ.filter (fun j ↦ y j)
       then ∏ j : Fin d, (if y j then p else 1 - p) else 0) = ∏ j : Fin d, g j (y j) := fun y ↦ by
    by_cases hT : T ⊆ Finset.univ.filter (fun j ↦ y j)
    · rw [show (if T ⊆ Finset.univ.filter (fun j ↦ y j)
          then ∏ j : Fin d, (if y j then p else 1 - p) else 0) =
          ∏ j : Fin d, (if y j then p else 1 - p) by simp [hT]]
      refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [g]
      by_cases hjT : j ∈ T
      · have hyj : y j = true := by simpa using hT hjT
        simp [hjT, hyj]
      · simp [hjT]
    · rw [show (if T ⊆ Finset.univ.filter (fun j ↦ y j) then
          ∏ j : Fin d, (if y j then p else 1 - p) else 0) = 0 by simp [hT]]
      obtain ⟨j₀, hj₀T, hj₀F⟩ := Finset.not_subset.mp hT
      have hyj₀ : y j₀ = false := by simpa using hj₀F
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hj₀T, hyj₀])).symm
  simp_rw [hprod]; rw [← Fintype.prod_sum g]
  have hfactor : ∀ j : Fin d, (∑ b : Bool, g j b) = if j ∈ T then p else 1 := fun j ↦ by
    rw [Fintype.sum_bool]; by_cases hjT : j ∈ T <;> simp [g, hjT]
  simp_rw [hfactor, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma sum_prod_bernoulli_card_ge {d : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (Fin d)) (s : ℕ) :
    (∑ y : Fin d → Bool, if s ≤ (A.filter (fun j ↦ y j)).card
      then ∏ j : Fin d, (if y j then p else 1 - p) else 0) ≤ (A.card.choose s : ℝ) * p ^ s := by
  have hw_nn : ∀ y : Fin d → Bool, 0 ≤ ∏ j : Fin d, (if y j then p else 1 - p) := fun y ↦
    Finset.prod_nonneg fun j _ ↦ by split_ifs <;> linarith
  have hpoint : ∀ y : Fin d → Bool,
      (if s ≤ (A.filter (fun j ↦ y j)).card then ∏ j : Fin d, (if y j then p else 1 - p) else 0) ≤
        ∑ T ∈ A.powersetCard s, if T ⊆ Finset.univ.filter (fun j ↦ y j)
          then ∏ j : Fin d, (if y j then p else 1 - p) else 0 := fun y ↦ by
    by_cases hs : s ≤ (A.filter (fun j ↦ y j)).card
    · obtain ⟨T, hTA, hTc⟩ := Finset.exists_subset_card_eq hs
      have hTmem : T ∈ A.powersetCard s :=
        Finset.mem_powersetCard.mpr ⟨hTA.trans (Finset.filter_subset _ _), hTc⟩
      have hTunif : T ⊆ Finset.univ.filter (fun j ↦ y j) :=
        hTA.trans (Finset.filter_subset_filter _ (Finset.subset_univ _))
      simpa [hs, hTunif] using Finset.single_le_sum (f := fun T : Finset (Fin d) ↦
          if T ⊆ Finset.univ.filter (fun j ↦ y j) then ∏ j : Fin d, (if y j then p else 1 - p)
          else 0) (fun T _ ↦ by split_ifs; exacts [hw_nn y, le_rfl]) hTmem
    · simp only [hs, ite_false]
      exact Finset.sum_nonneg fun T _ ↦ by split_ifs; exacts [hw_nn y, le_rfl]
  calc (∑ y : Fin d → Bool, if s ≤ (A.filter (fun j ↦ y j)).card
        then ∏ j : Fin d, (if y j then p else 1 - p) else 0) ≤
      ∑ y : Fin d → Bool, ∑ T ∈ A.powersetCard s, if T ⊆ Finset.univ.filter (fun j ↦ y j)
        then ∏ j : Fin d, (if y j then p else 1 - p) else 0 :=
      Finset.sum_le_sum fun y _ ↦ hpoint y
    _ = ∑ T ∈ A.powersetCard s, ∑ y : Fin d → Bool, if T ⊆ Finset.univ.filter (fun j ↦ y j)
        then ∏ j : Fin d, (if y j then p else 1 - p) else 0 := Finset.sum_comm
    _ = ∑ T ∈ A.powersetCard s, p ^ T.card :=
      Finset.sum_congr rfl fun T _ ↦ sum_prod_bernoulli_subset p T
    _ = ∑ _T ∈ A.powersetCard s, p ^ s :=
      Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
    _ = (A.card.choose s : ℝ) * p ^ s := by
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma choose_mul_inv_pow_le_exp_div_pow (k s : ℕ) (hk : 0 < k) (hs : 0 < s) :
    (k.choose s : ℝ) * (1 / (k : ℝ)) ^ s ≤ (Real.exp 1 / (s : ℝ)) ^ s := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1 : (k.choose s : ℝ) ≤ (k : ℝ) ^ s / (Nat.factorial s : ℝ) := Nat.choose_le_pow_div s k
  have h2 : (k.choose s : ℝ) * (1 / (k : ℝ)) ^ s ≤ 1 / (Nat.factorial s : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 / (k : ℝ)) ^ s)
    exact hmul.trans_eq (by rw [one_div_pow]; field_simp [ne_of_gt hk_pos])
  have h3 : (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤ (Real.exp 1) ^ s :=
    (Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s).trans_eq
      (by rw [← Real.exp_natCast_mul, mul_one])
  have hdiv := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ (s : ℝ) ^ s)
  have hleft : ((s : ℝ) ^ s / (Nat.factorial s : ℝ)) / (s : ℝ) ^ s =
      1 / (Nat.factorial s : ℝ) := by field_simp [ne_of_gt hs_pos]
  exact h2.trans (hleft ▸ (div_pow (Real.exp 1) (s : ℝ) s) ▸ hdiv)

private lemma nat_eq_sum_Icc_ite_le {m k : ℕ} (hm : m ≤ k) :
    (m : ℝ) = ∑ s ∈ Finset.Icc 1 k, if s ≤ m then (1 : ℝ) else 0 := by
  induction k generalizing m with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hcongr : (∑ s ∈ Finset.Icc 1 n, if s ≤ n + 1 then (1 : ℝ) else 0) =
          ∑ s ∈ Finset.Icc 1 n, if s ≤ n then (1 : ℝ) else 0 := Finset.sum_congr rfl fun s hs ↦ by
        have hsn := (Finset.mem_Icc.mp hs).2; simp only [hsn, ite_true, Nat.le_succ_of_le hsn]
      rw [show (if n + 1 ≤ n + 1 then (1 : ℝ) else 0) = 1 by simp, hcongr, ← ih le_rfl]
      push_cast; ring
    · simp only [Nat.not_le_of_gt hlt, ite_false, zero_add, ih (Nat.lt_succ_iff.mp hlt)]

private lemma exp_div_shift_le {t : ℕ} (ht : 8 ≤ t) (m : ℕ) :
    (Real.exp 1 / ((t + m : ℕ) : ℝ)) ^ (t + m) ≤
      (1 / 2 : ℝ) ^ m * (Real.exp 1 / (t : ℝ)) ^ t := by
  induction m with
  | zero => simp
  | succ n ih =>
    have htn_pos : (0 : ℝ) < ((t + n : ℕ) : ℝ) := by positivity
    have htn1_pos : (0 : ℝ) < ((t + (n + 1) : ℕ) : ℝ) := by positivity
    have hratio_le : Real.exp 1 / ((t + (n + 1) : ℕ) : ℝ) ≤ 1 / 2 := by
      have hden : (9 : ℝ) ≤ ((t + (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 9 ≤ t + (n + 1))
      rw [div_le_div_iff₀ htn1_pos (by norm_num)]; linarith [Real.exp_one_lt_d9]
    have hpow_le : (((t + n : ℕ) : ℝ) / ((t + (n + 1) : ℕ) : ℝ)) ^ (t + n) ≤ 1 :=
      pow_le_one₀ (by positivity)
        ((div_le_one htn1_pos).mpr (by exact_mod_cast (by omega : t + n ≤ t + (n + 1))))
    have hstep_id : (Real.exp 1 / ((t + (n + 1) : ℕ) : ℝ)) ^ (t + (n + 1)) =
        ((Real.exp 1 / ((t + (n + 1) : ℕ) : ℝ)) *
          (((t + n : ℕ) : ℝ) / ((t + (n + 1) : ℕ) : ℝ)) ^ (t + n)) *
          (Real.exp 1 / ((t + n : ℕ) : ℝ)) ^ (t + n) := by
      rw [show t + (n + 1) = (t + n) + 1 by omega, pow_succ']
      simp_rw [div_pow]; field_simp [ne_of_gt htn_pos, ne_of_gt htn1_pos]
    have h12 : (Real.exp 1 / ((t + (n + 1) : ℕ) : ℝ)) *
        (((t + n : ℕ) : ℝ) / ((t + (n + 1) : ℕ) : ℝ)) ^ (t + n) ≤ 1 / 2 := by
      simpa using mul_le_mul hratio_le hpow_le (by positivity) (by norm_num)
    exact (hstep_id ▸ mul_le_mul h12 ih (by positivity) (by norm_num)).trans_eq (by ring)

private lemma setCover_tail_two_le_one (k : ℕ) (hk : 16 ≤ k) :
    let L := Real.log k; let LL := Real.log L; let x := 3 * L / LL; let t := Nat.floor x
    0 < LL ∧ 1 < L / LL ∧ 8 ≤ t ∧ 2 * (k : ℝ) * (Real.exp 1 / (t : ℝ)) ^ t ≤ 1 := by
  intro L LL x t
  have hk_real_pos : (0 : ℝ) < k := by positivity
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have hexp_lt_L : Real.exp 1 < L := by
    linarith [Real.log_le_log (by norm_num) hk16, Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hL_pos : 0 < L := lt_trans (Real.exp_pos 1) hexp_lt_L
  have hLL_gt1 : 1 < LL := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hexp_lt_L
  have hLL_pos : 0 < LL := lt_trans zero_lt_one hLL_gt1
  have hx_gt8 : 8 < x := by
    have hexp_ge : Real.exp 1 * LL ≤ L := by
      have h1 : LL ≤ Real.exp (LL - 1) := by linarith [Real.add_one_le_exp (LL - 1)]
      calc Real.exp 1 * LL ≤ Real.exp 1 * Real.exp (LL - 1) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos 1))
        _ = L := by rw [← Real.exp_add, add_sub_cancel, Real.exp_log hL_pos]
    have he_gt := Real.exp_one_gt_d9
    exact (lt_div_iff₀ hLL_pos).mpr (by nlinarith)
  have h1_lt : 1 < L / LL := by rw [show L / LL = x / 3 by dsimp only [x]; ring]; linarith
  have ht_ge8 : 8 ≤ t := Nat.le_floor (by norm_num; linarith)
  refine ⟨hLL_pos, h1_lt, ht_ge8, ?_⟩
  have hx_sub1_lt_t : x - 1 < (t : ℝ) := Nat.sub_one_lt_floor x
  set c : ℝ := 21 / 8; have hc_pos : 0 < c := by norm_num
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hcL_le_t : c * L / LL ≤ (t : ℝ) := by
    have h78 : c * L / LL = (7 / 8 : ℝ) * x := by dsimp only [x, c]; ring
    linarith
  have hlog_LL := Real.log_le_sub_one_of_pos (by positivity : 0 < LL / c)
  rw [Real.log_div (ne_of_gt hLL_pos) (ne_of_gt hc_pos)] at hlog_LL
  have hlog_t : (1 - 1 / c) * LL ≤ Real.log (t : ℝ) - 1 := by
    have h1 := Real.log_le_log (by positivity) hcL_le_t
    rw [Real.log_div (by positivity) (ne_of_gt hLL_pos),
      Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hL_pos)] at h1
    linarith [show LL / c = (1 / c) * LL by ring]
  have hmul_log : (13 / 8 : ℝ) * L ≤ (t : ℝ) * (Real.log (t : ℝ) - 1) := by
    have hprod := mul_le_mul hcL_le_t hlog_t
      (mul_nonneg (by norm_num [c]) (le_of_lt hLL_pos)) (le_of_lt ht_pos)
    exact (show (c * L / LL) * ((1 - 1 / c) * LL) = (13 / 8 : ℝ) * L by
      field_simp [ne_of_gt hLL_pos]; norm_num [c]) ▸ hprod
  have hlog2k : Real.log (2 * (k : ℝ)) ≤ (t : ℝ) * (Real.log (t : ℝ) - 1) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hk_real_pos)]
    linarith [hlog16 ▸ Real.log_le_log (by norm_num) hk16, Real.log_two_gt_d9]
  have hexp_le := Real.exp_le_exp.mpr hlog2k
  rw [Real.exp_log (by positivity), Real.exp_natCast_mul, Real.exp_sub, Real.exp_log ht_pos]
    at hexp_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le (by positivity : 0 ≤ (Real.exp 1 / (t : ℝ)) ^ t)
  exact hmul.trans_eq (by
    rw [← mul_pow, show ((t : ℝ) / Real.exp 1) * (Real.exp 1 / (t : ℝ)) = 1 by
      field_simp [ne_of_gt ht_pos, ne_of_gt (Real.exp_pos 1)], one_pow])

private lemma setCover_block_partition (k : ℕ) (hk : 0 < k) :
    let d : ℕ := k * k
    let S : Fin k → Finset (Fin d) :=
      fun i ↦ Finset.univ.filter (fun j : Fin d ↦ j.val / k = i.val)
    (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧ ∀ i : Fin k, (S i).card = k := by
  intro d S
  refine ⟨fun i₁ i₂ hine ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_, fun i ↦ ?_⟩
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hine (Fin.ext (hj₁.symm.trans hj₂))
  · have himg : (S i).image (fun j : Fin d ↦ j.val % k) = Finset.range k := by
      ext r; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      refine ⟨fun ⟨j, _, hr⟩ ↦ hr ▸ Nat.mod_lt j.val hk, fun hr ↦ ?_⟩
      have hlt_d : k * i.val + r < d :=
        (Nat.add_lt_add_left hr _).trans_le
          ((by ring : k * i.val + k = k * (i.val + 1)).trans_le (Nat.mul_le_mul_left k i.isLt))
      exact ⟨⟨k * i.val + r, hlt_d⟩, by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero],
        by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    have hinj : Set.InjOn (fun j : Fin d ↦ j.val % k) (S i : Set (Fin d)) := by
      intro j₁ hj₁ j₂ hj₂ hmod
      have hj₁' : j₁.val / k = i.val := (Finset.mem_filter.mp hj₁).2
      have hj₂' : j₂.val / k = i.val := (Finset.mem_filter.mp hj₂).2
      have h1 := Nat.div_add_mod j₁.val k; have h2 := Nat.div_add_mod j₂.val k
      rw [hj₁'] at h1; rw [hj₂'] at h2; dsimp only at hmod; exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

private lemma setCover_maxLoad_exp (k : ℕ) [NeZero k] (hk : 16 ≤ k)
    (S : Fin k → Finset (Fin (k * k))) (hS_card : ∀ i : Fin k, (S i).card = k)
    (μ : PMF (Fin (k * k) → Bool))
    (hmarg : ∀ j : Fin (k * k), boolMarginal μ j = 1 / (k : ℝ)) :
    let c2 : ℝ := (k : ℝ) * Real.log (Real.log k) / (4 * Real.log k)
    pmfExpect (prodMarginalPMF μ) (fun y ↦
      ((Finset.univ.image (fun i : Fin k ↦ ((S i).filter (fun j ↦ y j)).card)).max'
        (Finset.image_nonempty.mpr Finset.univ_nonempty) : ℝ)) ≤
      (3 / 4 : ℝ) * (k : ℝ) / c2 := by
  intro c2
  have hk_pos : 0 < k := by omega
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  obtain ⟨hLL_pos, _, ht_ge8, htail_two⟩ := setCover_tail_two_le_one k hk
  have hL_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hprod_mass := prodMarginal_eq_const μ (1 / (k : ℝ)) hmarg
  let maxLoad : (Fin (k * k) → Bool) → ℕ := fun y ↦
    (Finset.univ.image (fun i : Fin k ↦ ((S i).filter (fun j ↦ y j)).card)).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hmaxLoad_le : ∀ y : Fin (k * k) → Bool, maxLoad y ≤ k := fun y ↦
    (max'_image_le_iff _ _).mpr fun i ↦ (Finset.card_filter_le _ _).trans_eq (hS_card i)
  rw [pmfExpect_eq_sum]
  have hsum_eq : (∑ y : Fin (k * k) → Bool, (prodMarginalPMF μ y).toReal * (maxLoad y : ℝ)) =
      ∑ s ∈ Finset.Icc 1 k, ∑ y : Fin (k * k) → Bool,
        if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0 := by
    rw [show (∑ y : Fin (k * k) → Bool, (prodMarginalPMF μ y).toReal * (maxLoad y : ℝ)) =
        ∑ y : Fin (k * k) → Bool, ∑ s ∈ Finset.Icc 1 k,
          if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0 from
        Finset.sum_congr rfl fun y _ ↦ by
          rw [nat_eq_sum_Icc_ite_le (hmaxLoad_le y), Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp]
    exact Finset.sum_comm
  have htail : ∀ s ∈ Finset.Icc 1 k,
      (∑ y : Fin (k * k) → Bool, if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0) ≤
        (k : ℝ) * (Real.exp 1 / (s : ℝ)) ^ s := fun s hs ↦ by
    have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
    have hpoint : ∀ y : Fin (k * k) → Bool,
        (if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0) ≤
          ∑ i : Fin k, if s ≤ ((S i).filter (fun j ↦ y j)).card
            then (prodMarginalPMF μ y).toReal else 0 := fun y ↦ by
      by_cases hsm : s ≤ maxLoad y
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem
          (Finset.univ.image (fun i : Fin k ↦ ((S i).filter (fun j ↦ y j)).card))
          (Finset.image_nonempty.mpr Finset.univ_nonempty))
        have his : s ≤ ((S i).filter (fun j ↦ y j)).card := hi ▸ hsm
        simpa [hsm, his] using Finset.single_le_sum (f := fun i : Fin k ↦
            if s ≤ ((S i).filter (fun j ↦ y j)).card then (prodMarginalPMF μ y).toReal else 0)
          (fun _ _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]) (Finset.mem_univ i)
      · simp only [hsm, ite_false]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
    calc (∑ y : Fin (k * k) → Bool, if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0) ≤
        ∑ y : Fin (k * k) → Bool, ∑ i : Fin k, if s ≤ ((S i).filter (fun j ↦ y j)).card
          then (prodMarginalPMF μ y).toReal else 0 := Finset.sum_le_sum fun y _ ↦ hpoint y
      _ = ∑ i : Fin k, ∑ y : Fin (k * k) → Bool, if s ≤ ((S i).filter (fun j ↦ y j)).card
          then (prodMarginalPMF μ y).toReal else 0 := Finset.sum_comm
      _ ≤ ∑ i : Fin k, ((S i).card.choose s : ℝ) * (1 / (k : ℝ)) ^ s :=
        Finset.sum_le_sum fun i _ ↦ by
          simp_rw [hprod_mass]
          exact sum_prod_bernoulli_card_ge (1 / (k : ℝ)) (by positivity)
            (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)) (S i) s
      _ ≤ ∑ _i : Fin k, (Real.exp 1 / (s : ℝ)) ^ s :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [hS_card i]; exact choose_mul_inv_pow_le_exp_div_pow k s hk_pos hs_pos
      _ = (k : ℝ) * (Real.exp 1 / (s : ℝ)) ^ s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let x : ℝ := 3 * Real.log k / Real.log (Real.log k)
  have hx_target : x = (3 / 4 : ℝ) * (k : ℝ) / c2 := by
    dsimp only [x, c2]; field_simp [ne_of_gt hk_real_pos, ne_of_gt hL_pos, ne_of_gt hLL_pos]
  let t : ℕ := Nat.floor x
  have ht_le_x : (t : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hx_sub1_lt_t : x - 1 < (t : ℝ) := Nat.sub_one_lt_floor x
  rw [hsum_eq, ← hx_target]
  have hterm1 : ∀ s : ℕ, (∑ y : Fin (k * k) → Bool,
      if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0) ≤ 1 := fun s ↦ by
    rw [← pmf_sum_toReal (prodMarginalPMF μ)]
    exact Finset.sum_le_sum fun y _ ↦ by split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg]
  by_cases htk : t ≤ k
  · have ht1 : 1 ≤ t := le_trans (by norm_num : 1 ≤ 8) ht_ge8
    have hdisj : Disjoint (Finset.Icc 1 (t - 1)) (Finset.Icc t k) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [show Finset.Icc 1 k = Finset.Icc 1 (t - 1) ∪ Finset.Icc t k from by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega, Finset.sum_union hdisj]
    have hlow : (∑ s ∈ Finset.Icc 1 (t - 1), ∑ y : Fin (k * k) → Bool,
        if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0) ≤ (t : ℝ) - 1 :=
      (Finset.sum_le_sum fun s _ ↦ hterm1 s).trans_eq (by simp [Nat.cast_sub ht1])
    have hhigh : (∑ s ∈ Finset.Icc t k, ∑ y : Fin (k * k) → Bool,
        if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0) ≤ 1 := by
      have h1 := Finset.sum_le_sum fun s (hs : s ∈ Finset.Icc t k) ↦ htail s
        (Finset.mem_Icc.mpr ⟨le_trans ht1 (Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2⟩)
      have hbij : (∑ s ∈ Finset.Icc t k, (k : ℝ) * (Real.exp 1 / (s : ℝ)) ^ s) =
          ∑ m ∈ Finset.range (k + 1 - t),
            (k : ℝ) * (Real.exp 1 / ((t + m : ℕ) : ℝ)) ^ (t + m) := by
        rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_comm t m]
      have hgeom : (∑ m ∈ Finset.range (k + 1 - t),
          (k : ℝ) * (Real.exp 1 / ((t + m : ℕ) : ℝ)) ^ (t + m)) ≤
            (∑ m ∈ Finset.range (k + 1 - t), (1 / 2 : ℝ) ^ m) *
              ((k : ℝ) * (Real.exp 1 / (t : ℝ)) ^ t) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
        linarith [mul_le_mul_of_nonneg_left (exp_div_shift_le ht_ge8 m) (le_of_lt hk_real_pos)]
      have hsum_geom : (∑ m ∈ Finset.range (k + 1 - t), (1 / 2 : ℝ) ^ m) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
          show ((1 / 2 : ℝ) ^ (k + 1 - t) - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (k + 1 - t) from by ring]
        linarith [show 0 ≤ (1 / 2 : ℝ) ^ (k + 1 - t) by positivity]
      have hmul2 := mul_le_mul_of_nonneg_right hsum_geom
        (by positivity : 0 ≤ (k : ℝ) * (Real.exp 1 / (t : ℝ)) ^ t)
      linarith
    linarith
  · have hsum_le_k : (∑ s ∈ Finset.Icc 1 k, ∑ y : Fin (k * k) → Bool,
        if s ≤ maxLoad y then (prodMarginalPMF μ y).toReal else 0) ≤ (k : ℝ) := by
      simpa using Finset.sum_le_sum fun s (_ : s ∈ Finset.Icc 1 k) ↦ hterm1 s
    have ht1 : 1 ≤ t := le_trans (by norm_num : 1 ≤ 8) ht_ge8
    have hle : (k : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (lt_of_not_ge htk)
    rw [Nat.cast_sub ht1, Nat.cast_one] at hle; linarith

/-- For every $k \ge 16$ ($d = k^2$), partitioning `Fin d` into $k$ disjoint blocks `S i` of size
$k$ with uniform block-indicator law `μ`, first-stage unit cost `c1 = 1`, and second-stage penalty
`c2 = k * log (log k) / (4 * log k)` yields coordinate marginals `1 / k`, expected maximum block
load at most `(3 / 4) * k / c2` under `prodMarginalPMF μ`, at most `(3 / 4) * k` covered blocks in
every independent-marginal surrogate optimum, and Price of Correlation at least
`(1 / 16) * (sqrt d * log (log d) / log d)`. -/
theorem exists_twoStageSetCover_gap (k : ℕ) (hk : 16 ≤ k) :
    let d : ℕ := k * k; let c1 : ℝ := 1
    let c2 : ℝ := (k : ℝ) * Real.log (Real.log k) / (4 * Real.log k)
    ∃ (S : Fin k → Finset (Fin d)) (μ : PMF (Fin d → Bool)),
      (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧ (∀ i : Fin k, (S i).card = k) ∧ c1 < c2 ∧
      (∀ j : Fin d, boolMarginal μ j = 1 / (k : ℝ)) ∧
      pmfExpect (prodMarginalPMF μ) (fun y ↦
        ((Finset.univ.image (fun i : Fin k ↦ ((S i).filter (fun j ↦ y j)).card)).max'
          (Finset.image_nonempty.mpr
            ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩, Finset.mem_univ _⟩) : ℝ)) ≤
        (3 / 4 : ℝ) * (k : ℝ) / c2 ∧
      (∀ zTwoStage : Fin k → Bool,
        IsStochasticOpt (prodMarginalPMF μ) (@twoStageSetCoverLoss k d ⟨by omega⟩ S c1 c2)
          Set.univ zTwoStage →
        ((Finset.univ.filter (fun i : Fin k ↦ zTwoStage i)).card : ℝ) ≤ (3 / 4 : ℝ) * (k : ℝ)) ∧
      (∀ zStar zTwoStage : Fin k → Bool,
        IsStochasticOpt μ (@twoStageSetCoverLoss k d ⟨by omega⟩ S c1 c2) Set.univ zStar →
        IsStochasticOpt (prodMarginalPMF μ) (@twoStageSetCoverLoss k d ⟨by omega⟩ S c1 c2)
          Set.univ zTwoStage →
        (1 / 16 : ℝ) * (Real.sqrt d * Real.log (Real.log d) / Real.log d) ≤
          priceOfCorrelation μ (@twoStageSetCoverLoss k d ⟨by omega⟩ S c1 c2)
            zTwoStage zStar) := by
  intro d c1 c2
  have hk_ne : NeZero k := ⟨by omega⟩
  have hk_pos : 0 < k := by omega
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
  let S : Fin k → Finset (Fin d) :=
    fun i ↦ Finset.univ.filter (fun j : Fin d ↦ j.val / k = i.val)
  obtain ⟨hS_disj, hS_card⟩ := setCover_block_partition k hk_pos
  change (Pairwise fun i j ↦ Disjoint (S i) (S j)) at hS_disj
  change (∀ i : Fin k, (S i).card = k) at hS_card
  obtain ⟨hLL_pos, _, _, _⟩ := setCover_tail_two_le_one k hk
  have hL_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have hL_ge : 4 * Real.log 2 ≤ Real.log k := hlog16 ▸ Real.log_le_log (by norm_num) hk16
  have hc1_lt_c2 : c1 < c2 := by
    dsimp only [c1, c2]; rw [lt_div_iff₀ (by positivity)]
    have h4L_lt_k : 4 * Real.log k < (k : ℝ) := by
      have h16_lt_exp3 : (16 : ℝ) < Real.exp 3 := by
        have he := Real.exp_one_gt_d9
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
        nlinarith [sq_nonneg (Real.exp 1)]
      have hlog16_lt3 : Real.log 16 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h16_lt_exp3
      have hk16_pos : (0 : ℝ) < (k : ℝ) / 16 := by positivity
      have hsplit : Real.log k = Real.log 16 + Real.log ((k : ℝ) / 16) := by
        rw [← Real.log_mul (by norm_num) (ne_of_gt hk16_pos)]; ring_nf
      linarith [Real.log_le_sub_one_of_pos hk16_pos]
    have hexp_lt_L : Real.exp 1 < Real.log k := by
      linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
    have hLL_gt1 : 1 < Real.log (Real.log k) :=
      (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hexp_lt_L
    nlinarith
  have hc2_pos : 0 < c2 := lt_trans zero_lt_one hc1_lt_c2
  let yBlock : Fin k → Fin d → Bool := fun i j ↦ decide (j ∈ S i)
  have hyBlock_inj : Function.Injective yBlock := fun i₁ i₂ h ↦ by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hS_card i₁]; exact hk_pos)
    have hj2 : j ∈ S i₂ := of_decide_eq_true ((congrFun h j).symm.trans (decide_eq_true hj))
    by_contra hine; exact Finset.disjoint_left.mp (hS_disj hine) hj hj2
  let μ := uniformImagePMF hk_pos yBlock hyBlock_inj
  have hmarg : ∀ j : Fin d, boolMarginal μ j = 1 / (k : ℝ) := fun j ↦ by
    let i₀ : Fin k := ⟨j.val / k, Nat.div_lt_of_lt_mul j.isLt⟩
    have hj_mem : j ∈ S i₀ := by simp [S, i₀]
    refine boolMarginal_uniformImage hk_pos yBlock hyBlock_inj j i₀ fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp [yBlock, hj_mem]
    · simp [yBlock, hi, Finset.disjoint_left.mp (hS_disj (Ne.symm hi)) hj_mem]
  have hmaxLoad_exp := setCover_maxLoad_exp k hk S hS_card μ hmarg
  let maxLoad : (Fin d → Bool) → ℕ := fun y ↦
    (Finset.univ.image (fun i : Fin k ↦ ((S i).filter (fun j ↦ y j)).card)).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hcov_le : ∀ zTwoStage : Fin k → Bool,
      IsStochasticOpt (prodMarginalPMF μ) (@twoStageSetCoverLoss k d ⟨by omega⟩ S c1 c2)
        Set.univ zTwoStage →
      ((Finset.univ.filter (fun i : Fin k ↦ zTwoStage i)).card : ℝ) ≤ (3 / 4 : ℝ) * (k : ℝ) := by
    intro zTwoStage hzTwo
    let zEmpty : Fin k → Bool := fun _ ↦ false
    have hsurr_empty :
        stochasticLoss (prodMarginalPMF μ) (@twoStageSetCoverLoss k d hk_ne S c1 c2) zEmpty =
          c2 * pmfExpect (prodMarginalPMF μ) (fun y ↦ (maxLoad y : ℝ)) := by
      rw [stochasticLoss_eq_sum, pmfExpect_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [twoStageSetCoverLoss_apply, Finset.sum_eq_zero fun i _ ↦ by simp [zEmpty]]
      simp only [maxLoad, zEmpty, Bool.false_eq_true, ite_false, zero_add]; ring
    have hsurr_two : ((Finset.univ.filter (fun i : Fin k ↦ zTwoStage i)).card : ℝ) ≤
        stochasticLoss (prodMarginalPMF μ) (@twoStageSetCoverLoss k d hk_ne S c1 c2)
          zTwoStage := by
      rw [stochasticLoss_eq_sum]
      refine (sum_pmf_const (prodMarginalPMF μ) _).symm.trans_le
        (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      rw [twoStageSetCoverLoss_apply]
      have hfirst : (∑ i : Fin k, if zTwoStage i then c1 else 0) =
          ((Finset.univ.filter (fun i : Fin k ↦ zTwoStage i)).card : ℝ) := by
        dsimp only [c1]; exact sum_ite_one_zero zTwoStage
      have hsec : 0 ≤ c2 * ((Finset.univ.image (fun i : Fin k ↦
          if zTwoStage i then 0 else ((S i).filter (fun j ↦ y j)).card)).max'
          (Finset.image_nonempty.mpr Finset.univ_nonempty) : ℝ) := by positivity
      linarith
    have h1 := (isStochasticOpt_iff.mp hzTwo).2 zEmpty (Set.mem_univ zEmpty)
    rw [hsurr_empty] at h1
    have h2 := mul_le_mul_of_nonneg_left hmaxLoad_exp (le_of_lt hc2_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt hc2_pos)] at h2; linarith
  refine ⟨S, μ, hS_disj, hS_card, hc1_lt_c2, hmarg, hmaxLoad_exp, hcov_le, ?_⟩
  intro zStar zTwoStage hzStar hzTwo
  have htrue_eval : ∀ z : Fin k → Bool,
      stochasticLoss μ (@twoStageSetCoverLoss k d hk_ne S c1 c2) z =
        ((Finset.univ.filter (fun i : Fin k ↦ z i)).card : ℝ) +
          ((k - (Finset.univ.filter (fun i : Fin k ↦ z i)).card : ℕ) : ℝ) * c2 := fun z ↦ by
    rw [stochasticLoss_eq_sum, uniformImagePMF_sum]
    have hterm : ∀ i₀ : Fin k, @twoStageSetCoverLoss k d hk_ne S c1 c2 (yBlock i₀) z =
        ((Finset.univ.filter (fun i : Fin k ↦ z i)).card : ℝ) +
          if z i₀ then 0 else (k : ℝ) * c2 := fun i₀ ↦ by
      rw [twoStageSetCoverLoss_apply]
      have hfirst : (∑ i : Fin k, if z i then c1 else 0) =
          ((Finset.univ.filter (fun i : Fin k ↦ z i)).card : ℝ) := by
        dsimp only [c1]; exact sum_ite_one_zero z
      have hmax_val : ((Finset.univ.image (fun i : Fin k ↦
          if z i then 0 else ((S i).filter (fun j ↦ yBlock i₀ j)).card)).max'
          (Finset.image_nonempty.mpr Finset.univ_nonempty)) = if z i₀ then 0 else k := by
        apply le_antisymm
        · rw [max'_image_le_iff]; intro i
          by_cases hi : i = i₀
          · subst hi; rw [Finset.filter_eq_self.mpr fun j hj ↦ decide_eq_true hj, hS_card i]
          · have he : (S i).filter (fun j ↦ yBlock i₀ j) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun j hj ↦ by
                simp only [yBlock, decide_eq_true_eq]
                exact Finset.disjoint_left.mp (hS_disj hi) hj
            simp [he]
        · have hm := le_max'_image (fun i : Fin k ↦
            if z i then 0 else ((S i).filter (fun j ↦ yBlock i₀ j)).card) i₀
          rw [Finset.filter_eq_self.mpr fun j hj ↦ decide_eq_true hj, hS_card i₀] at hm; exact hm
      rw [hfirst, hmax_val]; cases z i₀ <;> simp [mul_comm]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, ← mul_assoc, one_div_mul_cancel (ne_of_gt hk_real_pos), one_mul]
    congr 1
    have hcompl : (∑ i₀ : Fin k, if z i₀ then (0 : ℝ) else (k : ℝ) * c2) =
        ((Finset.univ.filter (fun i : Fin k ↦ !z i)).card : ℝ) * ((k : ℝ) * c2) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by cases z i <;> simp
    rw [hcompl, card_filter_not_eq]; field_simp [ne_of_gt hk_real_pos]
  let zAll : Fin k → Bool := fun _ ↦ true
  have htrue_zAll :
      stochasticLoss μ (@twoStageSetCoverLoss k d hk_ne S c1 c2) zAll = (k : ℝ) := by
    rw [htrue_eval zAll, show (Finset.univ.filter (fun i : Fin k ↦ zAll i)).card = k from by
      simp [zAll], Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  have hstar_le := ((isStochasticOpt_iff.mp hzStar).2 zAll (Set.mem_univ zAll)).trans_eq htrue_zAll
  have hstar_pos : 0 < stochasticLoss μ (@twoStageSetCoverLoss k d hk_ne S c1 c2) zStar := by
    rw [htrue_eval zStar]
    have hm_le : (Finset.univ.filter (fun i : Fin k ↦ zStar i)).card ≤ k :=
      (Finset.card_filter_le Finset.univ (fun i : Fin k ↦ zStar i)).trans_eq (Fintype.card_fin k)
    have hm_cast : ((Finset.univ.filter (fun i : Fin k ↦ zStar i)).card : ℝ) +
        ((k - (Finset.univ.filter (fun i : Fin k ↦ zStar i)).card : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hm_le
    nlinarith [show (0 : ℝ) ≤ ((k - (Finset.univ.filter (fun i : Fin k ↦ zStar i)).card : ℕ) : ℝ)
      from Nat.cast_nonneg _]
  have htwo_cov := hcov_le zTwoStage hzTwo
  have htwo_ge : (1 / 4 : ℝ) * (k : ℝ) * c2 ≤
      stochasticLoss μ (@twoStageSetCoverLoss k d hk_ne S c1 c2) zTwoStage := by
    rw [htrue_eval zTwoStage, Nat.cast_sub ((Finset.card_filter_le Finset.univ
      (fun i : Fin k ↦ zTwoStage i)).trans_eq (Fintype.card_fin k))]
    nlinarith [show (0 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin k ↦ zTwoStage i)).card : ℝ)
      from Nat.cast_nonneg _]
  have hratio_ge : (1 / 4 : ℝ) * c2 ≤
      priceOfCorrelation μ (@twoStageSetCoverLoss k d hk_ne S c1 c2) zTwoStage zStar := by
    rw [priceOfCorrelation_apply, le_div_iff₀ hstar_pos]; nlinarith
  have hd_real : (d : ℝ) = (k : ℝ) * (k : ℝ) := by dsimp only [d]; push_cast; ring
  have hsqrt_d : Real.sqrt d = (k : ℝ) := hd_real ▸ Real.sqrt_mul_self (Nat.cast_nonneg k)
  have hlog_d : Real.log d = 2 * Real.log k := by
    rw [hd_real, Real.log_mul (ne_of_gt hk_real_pos) (ne_of_gt hk_real_pos)]; ring
  have hL_ge2 : 2 ≤ Real.log k := by linarith [Real.log_two_gt_d9]
  have hlog_d_pos : 0 < Real.log d := by linarith
  have hlog_log_d : Real.log (Real.log d) ≤ 2 * Real.log (Real.log k) :=
    (Real.log_le_log hlog_d_pos (by nlinarith : Real.log d ≤ Real.log k * Real.log k)).trans_eq
      (by rw [Real.log_mul (ne_of_gt hL_pos) (ne_of_gt hL_pos)]; ring)
  have hlhs_le :
      (1 / 16 : ℝ) * (Real.sqrt d * Real.log (Real.log d) / Real.log d) ≤ (1 / 4 : ℝ) * c2 := by
    have hnum : Real.sqrt d * Real.log (Real.log d) ≤ (k : ℝ) * (2 * Real.log (Real.log k)) := by
      rw [hsqrt_d]; exact mul_le_mul_of_nonneg_left hlog_log_d (le_of_lt hk_real_pos)
    have hdiv : Real.sqrt d * Real.log (Real.log d) / Real.log d ≤
        (k : ℝ) * (2 * Real.log (Real.log k)) / (2 * Real.log k) :=
      (div_le_div_of_nonneg_right hnum (le_of_lt hlog_d_pos)).trans_eq (by rw [hlog_d])
    have hrhs : (1 / 16 : ℝ) * ((k : ℝ) * (2 * Real.log (Real.log k)) / (2 * Real.log k)) =
        (1 / 4 : ℝ) * c2 := by dsimp only [c2]; field_simp [ne_of_gt hL_pos]; ring
    linarith
  exact hlhs_le.trans hratio_ge

end TwoStageSetCover

end Optimization
