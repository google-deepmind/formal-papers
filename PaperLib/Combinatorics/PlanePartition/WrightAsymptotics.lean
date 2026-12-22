module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.Combinatorics.PlanePartition.MacMahonIntegral
import PaperLib.Combinatorics.PlanePartition.MacMahonLog
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Wright's Asymptotic Formula and Saddle-Point Bound for Plane Partitions

This module defines Wright's (1931) asymptotic expression $W(n)$ for the number $pp(n)$ of plane
partitions of volume $n \in \mathbb{N}$, establishes positivity and Dirichlet series identities
for $\zeta(3)$, proves an unconditional elementary saddle-point upper bound
$$pp(n) \le \exp\!\left(3\,\zeta(3)^{1/3}\left(\frac{n}{2}\right)^{2/3}\right)$$
for all $n \in \mathbb{N}$ (showing in particular that no positive power $(n/2)^\alpha$ with
$\alpha > 0$ can appear in the prefactor of $pp(n)$), and proves Wright's full asymptotic
formula $pp(n) \sim W(n)$ unconditionally under standard Lean axioms together with its
`Asymptotics.IsEquivalent` corollary.

## Main declarations

- `PlanePartition.wrightAsymptotic`, `PlanePartition.wrightAsymptotic_def`,
  `PlanePartition.wrightAsymptotic_pos`: Wright's asymptotic function $W(n)$ and its positivity for
  $n \ge 1$.
- `PlanePartition.re_riemannZeta_three_eq_tsum`, `PlanePartition.im_riemannZeta_three`,
  `PlanePartition.one_lt_re_riemannZeta_three`, `PlanePartition.re_riemannZeta_three_pos`:
  Dirichlet series identity and positivity of $\zeta(3)$.
- `PlanePartition.natCard_volume_le_exp`: unconditional elementary saddle-point exponential upper
  bound for $pp(n)$ for all $n \in \mathbb{N}$.
- `PlanePartition.tendsto_natCard_volume_div_exp_mul_rpow_zero`,
  `PlanePartition.not_tendsto_natCard_volume_div_exp_mul_rpow_one`: unconditional failure of any
  positive polynomial prefactor $(n/2)^\alpha$ ($\alpha > 0$) in the asymptotic growth of $pp(n)$.
- `PlanePartition.wright_planePartition_asymptotic`,
  `PlanePartition.isEquivalent_natCard_volume_wrightAsymptotic`: Wright's asymptotic theorem
  $pp(n) / W(n) \to 1$ and its `Asymptotics.IsEquivalent` formulation.

## References

* Peter Lindqvist, *Two formulas for plane paritions*, arXiv:2105.08385 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace PlanePartition

open scoped PowerSeries Asymptotics

/-- Wright's (1931) leading asymptotic expression for the number $pp(n)$ of plane partitions
of volume $n$:
$$W(n) = \frac{\zeta(3)^{7/36}}{\sqrt{12\pi}} \left(\frac{n}{2}\right)^{-25/36}
  \exp\!\left(3\,\zeta(3)^{1/3}\left(\frac{n}{2}\right)^{2/3} + \zeta'(-1)\right).$$ -/
noncomputable def wrightAsymptotic (n : ℕ) : ℝ :=
  ((riemannZeta 3).re ^ (7 / 36 : ℝ) / Real.sqrt (12 * Real.pi)) *
    (((n : ℝ) / 2) ^ (-(25 / 36 : ℝ))) *
    Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) +
      (deriv riemannZeta (-1)).re)

/-- Explicit formula for `PlanePartition.wrightAsymptotic`. -/
theorem wrightAsymptotic_def (n : ℕ) :
    wrightAsymptotic n =
      ((riemannZeta 3).re ^ (7 / 36 : ℝ) / Real.sqrt (12 * Real.pi)) *
        (((n : ℝ) / 2) ^ (-(25 / 36 : ℝ))) *
        Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) +
          (deriv riemannZeta (-1)).re) := by
  rfl

/-! ### Dirichlet series identity and positivity for $\zeta(3)$ -/

private lemma summable_inv_cube : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) :=
  Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)

private lemma riemannZeta_three_eq_ofReal :
    riemannZeta 3 = ((∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
  have hz := zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)
  norm_num at hz
  have hs := (summable_inv_cube.hasSum.map Complex.ofRealCLM Complex.continuous_ofReal).tsum_eq
  rw [hz, ← Complex.ofRealCLM_apply, ← hs]
  refine tsum_congr fun n ↦ ?_
  simp [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- The real part of $\zeta(3)$ equals $\sum_{m = 0}^{\infty} (m + 1)^{-3}$. -/
theorem re_riemannZeta_three_eq_tsum :
    (riemannZeta 3).re = ∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹ := by
  rw [riemannZeta_three_eq_ofReal, Complex.ofReal_re, summable_inv_cube.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    inv_zero, Nat.cast_add, Nat.cast_one, zero_add]

/-- The imaginary part of $\zeta(3)$ vanishes. -/
theorem im_riemannZeta_three : (riemannZeta 3).im = 0 := by
  rw [riemannZeta_three_eq_ofReal, Complex.ofReal_im]

/-- Strict lower bound $\zeta(3) > 1$. -/
theorem one_lt_re_riemannZeta_three : 1 < (riemannZeta 3).re := by
  rw [re_riemannZeta_three_eq_tsum]
  have hs : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 3)⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr summable_inv_cube
  have hle := hs.sum_le_tsum (Finset.range 2) fun m _ ↦ by positivity
  have hsum : ∑ m ∈ Finset.range 2, ((m + 1 : ℝ) ^ 3)⁻¹ = 1 + 1 / 8 := by
    simp [Finset.sum_range_succ]
    norm_num
  linarith

/-- Positivity of $\zeta(3)$. -/
theorem re_riemannZeta_three_pos : 0 < (riemannZeta 3).re :=
  zero_lt_one.trans one_lt_re_riemannZeta_three

/-- Wright's asymptotic expression $W(n)$ is strictly positive for all $n \ge 1$. -/
theorem wrightAsymptotic_pos {n : ℕ} (hn : 1 ≤ n) : 0 < wrightAsymptotic n := by
  rw [wrightAsymptotic_def]
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  have hn' : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  positivity

/-! ### Elementary saddle-point upper bound for $pp(n)$ -/

private lemma coeff_mul_nonneg {f g : ℝ⟦X⟧}
    (hf : ∀ d, 0 ≤ PowerSeries.coeff d f) (hg : ∀ d, 0 ≤ PowerSeries.coeff d g) (d : ℕ) :
    0 ≤ PowerSeries.coeff d (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun kl _ ↦ mul_nonneg (hf kl.1) (hg kl.2)

private lemma sum_coeff_mul_pow_le {f g : ℝ⟦X⟧}
    (hf : ∀ d, 0 ≤ PowerSeries.coeff d f) (hg : ∀ d, 0 ≤ PowerSeries.coeff d g)
    {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d (f * g) * x ^ d ≤
      (∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d f * x ^ d) *
        (∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d g * x ^ d) := by
  let F : ℕ × ℕ → ℝ := fun kl ↦ (PowerSeries.coeff kl.1 f * x ^ kl.1) *
    (PowerSeries.coeff kl.2 g * x ^ kl.2)
  have hF : ∀ kl, 0 ≤ F kl := fun kl ↦
    mul_nonneg (mul_nonneg (hf kl.1) (pow_nonneg hx _)) (mul_nonneg (hg kl.2) (pow_nonneg hx _))
  have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) Finset.antidiagonal := by
    intro d₁ _ d₂ _ hne
    exact Finset.disjoint_left.mpr fun kl h1 h2 ↦
      hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
  have hlhs : ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d (f * g) * x ^ d =
      ∑ kl ∈ (Finset.range (N + 1)).biUnion Finset.antidiagonal, F kl := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← (Finset.mem_antidiagonal.mp hkl), pow_add]
    dsimp only [F]
    ring
  have hsub : (Finset.range (N + 1)).biUnion Finset.antidiagonal ⊆
      Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
    intro kl hkl
    obtain ⟨d, hd, hmem⟩ := Finset.mem_biUnion.mp hkl
    have hdN := Finset.mem_range.mp hd
    have hadd := Finset.mem_antidiagonal.mp hmem
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [hlhs]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun kl _ _ ↦ hF kl).trans ?_
  rw [Finset.sum_product]
  simp_rw [F, ← Finset.mul_sum, ← Finset.sum_mul]
  exact le_rfl

private lemma coeff_pow_nonneg {f : ℝ⟦X⟧} (hf : ∀ d, 0 ≤ PowerSeries.coeff d f) (r d : ℕ) :
    0 ≤ PowerSeries.coeff d (f ^ r) := by
  induction r generalizing d with
  | zero => simp only [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ r ih => rw [pow_succ]; exact coeff_mul_nonneg ih hf d

private lemma sum_coeff_pow_le {f : ℝ⟦X⟧} (hf : ∀ d, 0 ≤ PowerSeries.coeff d f)
    {x : ℝ} (hx : 0 ≤ x) (N r : ℕ) :
    ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d (f ^ r) * x ^ d ≤
      (∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d f * x ^ d) ^ r := by
  induction r with
  | zero =>
    simp [PowerSeries.coeff_one]
  | succ r ih =>
    rw [pow_succ, pow_succ]
    refine (sum_coeff_mul_pow_le (coeff_pow_nonneg hf r) hf hx N).trans ?_
    exact mul_le_mul_of_nonneg_right ih
      (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hf d) (pow_nonneg hx d))

private lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (F : ι → ℝ⟦X⟧)
    (hF : ∀ i ∈ s, ∀ d, 0 ≤ PowerSeries.coeff d (F i)) (d : ℕ) :
    0 ≤ PowerSeries.coeff d (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction generalizing d with
  | empty => simp only [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_nonneg (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) d

private lemma sum_coeff_prod_le {ι : Type*} (s : Finset ι) (F : ι → ℝ⟦X⟧)
    (hF : ∀ i ∈ s, ∀ d, 0 ≤ PowerSeries.coeff d (F i)) {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d (∏ i ∈ s, F i) * x ^ d ≤
      ∏ i ∈ s, (∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d (F i) * x ^ d) := by
  classical
  induction s using Finset.induction with
  | empty => simp [PowerSeries.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nonneg := hF a (Finset.mem_insert_self a s)
    have hs_nonneg := coeff_prod_nonneg s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    refine (sum_coeff_mul_pow_le ha_nonneg hs_nonneg hx N).trans ?_
    exact mul_le_mul_of_nonneg_left (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      (Finset.sum_nonneg fun d _ ↦ mul_nonneg (ha_nonneg d) (pow_nonneg hx d))

private lemma geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ j ∈ Finset.range M, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * ∑ j ∈ Finset.range M, r ^ j = 1 - r ^ M := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [← one_div, le_div_iff₀' h1r, hmul]
  linarith [pow_nonneg hr0 M]

private lemma sum_expand_invOneSubPow_le (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∀ d, 0 ≤ PowerSeries.coeff d (PowerSeries.expand (m + 1) (Nat.succ_ne_zero m)
      ((PowerSeries.invOneSubPow ℝ (m + 1) : ℝ⟦X⟧ˣ) : ℝ⟦X⟧))) ∧
    ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d (PowerSeries.expand (m + 1) (Nat.succ_ne_zero m)
      ((PowerSeries.invOneSubPow ℝ (m + 1) : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)) * x ^ d ≤
        ((1 - x ^ (m + 1))⁻¹) ^ (m + 1) := by
  set G : ℝ⟦X⟧ := PowerSeries.expand (m + 1) (Nat.succ_ne_zero m) (PowerSeries.mk 1)
  have hinv1 : ((PowerSeries.invOneSubPow ℝ 1 : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) = PowerSeries.mk 1 := by
    rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_one]
    rfl
  have hpow : PowerSeries.expand (m + 1) (Nat.succ_ne_zero m)
      ((PowerSeries.invOneSubPow ℝ (m + 1) : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) = G ^ (m + 1) := by
    have h1 : PowerSeries.invOneSubPow ℝ (m + 1) = (PowerSeries.invOneSubPow ℝ 1) ^ (m + 1) := by
      rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow, PowerSeries.invOneSubPow_eq_inv_one_sub_pow,
        pow_one]
    rw [h1, Units.val_pow_eq_pow_val, hinv1, map_pow]
  have hG_coeff : ∀ d, PowerSeries.coeff d G = if (m + 1) ∣ d then 1 else 0 := fun d ↦ by
    simp [G, PowerSeries.coeff_expand]
  have hG_nonneg : ∀ d, 0 ≤ PowerSeries.coeff d G := fun d ↦ by
    rw [hG_coeff d]; split_ifs <;> norm_num
  rw [hpow]
  refine ⟨coeff_pow_nonneg hG_nonneg (m + 1), ?_⟩
  refine (sum_coeff_pow_le hG_nonneg hx0 N (m + 1)).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hG_nonneg d) (pow_nonneg hx0 d))
    ?_ (m + 1)
  have hsumG : ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d G * x ^ d ≤
      ∑ j ∈ Finset.range (N + 1), (x ^ (m + 1)) ^ j := by
    have hfilt : ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d G * x ^ d =
        ∑ d ∈ (Finset.range (N + 1)).filter ((m + 1) ∣ ·), x ^ d := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hG_coeff d]
      split_ifs <;> simp
    rw [hfilt]
    set s := (Finset.range (N + 1)).filter ((m + 1) ∣ ·)
    have hinj : Set.InjOn (fun d ↦ d / (m + 1)) (s : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
    have himg : ∑ d ∈ s, x ^ d =
        ∑ j ∈ s.image (fun d ↦ d / (m + 1)), (x ^ (m + 1)) ^ j := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [← pow_mul, Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
    have hsub : s.image (fun d ↦ d / (m + 1)) ⊆ Finset.range (N + 1) := by
      intro j hj
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr
        (lt_of_le_of_lt (Nat.div_le_self d _) (Finset.mem_range.mp (Finset.mem_filter.mp hd).1))
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun j _ _ ↦ pow_nonneg (pow_nonneg hx0 (m + 1)) j
  exact hsumG.trans (geom_sum_range_le (pow_nonneg hx0 _) (pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero m))
    (N + 1))

private lemma sum_nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, (m + 1 : ℝ) * r ^ (m + 1) ≤ r / (1 - r) ^ 2 := by
  have hid : (1 - r) ^ 2 * ∑ m ∈ Finset.range n, (m + 1 : ℝ) * r ^ (m + 1) =
      r - (n + 1 : ℝ) * r ^ (n + 1) + n * r ^ (n + 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h1r : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  rw [le_div_iff₀' h1r, hid]
  have hrem : (n + 1 : ℝ) * r ^ (n + 1) - n * r ^ (n + 2) =
      r ^ (n + 1) * ((n : ℝ) * (1 - r) + 1) := by ring
  have hpos : 0 ≤ r ^ (n + 1) * ((n : ℝ) * (1 - r) + 1) :=
    mul_nonneg (pow_nonneg hr0 _)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hr1.le)) zero_le_one)
  linarith

private lemma two_mul_le_exp_sub_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    2 * y ≤ Real.exp y - Real.exp (-y) := by
  set S : ℝ := 1 + y + y ^ 2 / 2
  have hS : 0 < S := by positivity
  have h3 : S ≤ Real.exp y := by
    have hs := Real.sum_le_exp_of_nonneg hy 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty] at hs
    norm_num at hs
    dsimp only [S]
    linarith
  have h4 : S + y ^ 3 / 6 ≤ Real.exp y := by
    have hs := Real.sum_le_exp_of_nonneg hy 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hs
    norm_num at hs
    dsimp only [S]
    linarith
  have hneg : Real.exp (-y) ≤ S⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hS h3
  have hpoly : 1 ≤ (S + y ^ 3 / 6 - 2 * y) * S := by
    have hid : (S + y ^ 3 / 6 - 2 * y) * S - 1 =
        y ^ 3 / 6 + 5 / 12 * y ^ 4 + 1 / 12 * y ^ 5 := by
      dsimp only [S]
      ring
    have hnonneg : 0 ≤ y ^ 3 / 6 + 5 / 12 * y ^ 4 + 1 / 12 * y ^ 5 := by positivity
    linarith
  have hinv : S⁻¹ ≤ S + y ^ 3 / 6 - 2 * y := (inv_le_iff_one_le_mul₀ hS).mpr hpoly
  linarith

private lemma exp_neg_div_one_sub_sq_le {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 ≤ 1 / u ^ 2 := by
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have h1e : 0 < 1 - Real.exp (-u) := sub_pos.mpr hexp_lt
  rw [div_le_div_iff₀ (sq_pos_of_pos h1e) (sq_pos_of_pos hu), one_mul]
  have hy := two_mul_le_exp_sub_exp_neg (by positivity : 0 ≤ u / 2)
  rw [← neg_div] at hy
  have hmul : u ≤ Real.exp (u / 2) - Real.exp (-u / 2) := by linarith
  have hprod : u * Real.exp (-u / 2) ≤ (Real.exp (u / 2) - Real.exp (-u / 2)) * Real.exp (-u / 2) :=
    mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have hrhs : (Real.exp (u / 2) - Real.exp (-u / 2)) * Real.exp (-u / 2) = 1 - Real.exp (-u) := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    have e1 : u / 2 + -u / 2 = 0 := by ring
    have e2 : -u / 2 + -u / 2 = -u := by ring
    rw [e1, e2, Real.exp_zero]
  have hsq : (u * Real.exp (-u / 2)) ^ 2 ≤ (1 - Real.exp (-u)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu.le (Real.exp_pos _).le) (hrhs ▸ hprod) 2
  have hlhs : (u * Real.exp (-u / 2)) ^ 2 = Real.exp (-u) * u ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    have e3 : ((2 : ℕ) : ℝ) * (-u / 2) = -u := by ring
    rw [e3, mul_comm]
  exact hlhs ▸ hsq

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hs0 (ha0.trans hag)

private lemma natCard_volume_le_exp_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card {π : PlanePartition // π.volume = n} : ℝ) ≤
      Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ)) := by
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set Z : ℝ := (riemannZeta 3).re
  set t : ℝ := (2 * Z / (n : ℝ)) ^ (1 / 3 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  set x : ℝ := Real.exp (-t)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx0' : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  let F : ℕ → ℝ⟦X⟧ := fun m ↦ PowerSeries.expand (m + 1) (Nat.succ_ne_zero m)
    ((PowerSeries.invOneSubPow ℝ (m + 1) : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)
  have hF : ∀ m ∈ Finset.range n, ∀ d, 0 ≤ PowerSeries.coeff d (F m) :=
    fun m _ ↦ (sum_expand_invOneSubPow_le m hx0 hx1 n).1
  have hcoeff : (Nat.card {π : PlanePartition // π.volume = n} : ℝ) =
      PowerSeries.coeff n (∏ m ∈ Finset.range n, F m) := by
    rw [← coeff_generatingSeries ℝ n, coeff_generatingSeries_eq_coeff_prod ℝ le_rfl]
  have hxn : PowerSeries.coeff n (∏ m ∈ Finset.range n, F m) * x ^ n ≤
      ∏ m ∈ Finset.range n, ((1 - x ^ (m + 1))⁻¹) ^ (m + 1) := by
    have hsingle : PowerSeries.coeff n (∏ m ∈ Finset.range n, F m) * x ^ n ≤
        ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d (∏ m ∈ Finset.range n, F m) * x ^ d :=
      Finset.single_le_sum (fun d _ ↦ mul_nonneg (coeff_prod_nonneg (Finset.range n) F hF d)
        (pow_nonneg hx0 d)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hprod_le : ∏ m ∈ Finset.range n,
          (∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d (F m) * x ^ d) ≤
        ∏ m ∈ Finset.range n, ((1 - x ^ (m + 1))⁻¹) ^ (m + 1) :=
      prod_le_prod_of_nonneg (Finset.range n) _ _
        (fun m _ ↦ Finset.sum_nonneg fun d _ ↦
          mul_nonneg ((sum_expand_invOneSubPow_le m hx0 hx1 n).1 d) (pow_nonneg hx0 d))
        (fun m _ ↦ (sum_expand_invOneSubPow_le m hx0 hx1 n).2)
    exact hsingle.trans ((sum_coeff_prod_le (Finset.range n) F hF hx0 n).trans hprod_le)
  set P : ℝ := ∏ m ∈ Finset.range n, ((1 - x ^ (m + 1))⁻¹) ^ (m + 1)
  have hP_pos : 0 < P := Finset.prod_pos fun m _ ↦
    pow_pos (inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero m)))) _
  have hxn_eq : x ^ n = Real.exp (-(n : ℝ) * t) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hcard_le : (Nat.card {π : PlanePartition // π.volume = n} : ℝ) ≤
      Real.exp ((n : ℝ) * t + Real.log P) := by
    rw [Real.exp_add, Real.exp_log hP_pos, hcoeff]
    have hdiv : PowerSeries.coeff n (∏ m ∈ Finset.range n, F m) ≤ P / x ^ n :=
      (le_div_iff₀ (pow_pos hx0' n)).mpr hxn
    rw [hxn_eq, div_eq_mul_inv, ← Real.exp_neg, show -(-(n : ℝ) * t) = (n : ℝ) * t by ring,
      mul_comm] at hdiv
    exact hdiv
  have hlogP : Real.log P ≤ Z / t ^ 2 := by
    have hlog_eq : Real.log P =
        ∑ m ∈ Finset.range n, (m + 1 : ℝ) * (-Real.log (1 - x ^ (m + 1))) := by
      rw [Real.log_prod fun m _ ↦
        (pow_pos (inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero m)))) _).ne']
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Real.log_pow, Real.log_inv, Nat.cast_add, Nat.cast_one]
    have hterm_hasSum : ∀ m ∈ Finset.range n,
        HasSum (fun j : ℕ ↦ (m + 1 : ℝ) * ((x ^ (m + 1)) ^ (j + 1) / (j + 1 : ℝ)))
          ((m + 1 : ℝ) * (-Real.log (1 - x ^ (m + 1)))) := fun m _ ↦ by
      have habs : |x ^ (m + 1)| < 1 := by
        rw [abs_of_nonneg (pow_nonneg hx0 _)]
        exact pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero m)
      simpa using (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (m + 1 : ℝ)
    have hsum_hasSum : HasSum
        (fun j : ℕ ↦ ∑ m ∈ Finset.range n, (m + 1 : ℝ) * ((x ^ (m + 1)) ^ (j + 1) / (j + 1 : ℝ)))
        (Real.log P) := by
      rw [hlog_eq]
      exact hasSum_sum hterm_hasSum
    have hrhs_hasSum : HasSum (fun j : ℕ ↦ ((j + 1 : ℝ) ^ 3)⁻¹ / t ^ 2) (Z / t ^ 2) := by
      have hs : Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ 3)⁻¹) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr summable_inv_cube
      have hhas := hs.hasSum
      rw [← re_riemannZeta_three_eq_tsum] at hhas
      exact hhas.div_const (t ^ 2)
    refine hasSum_le (fun j ↦ ?_) hsum_hasSum hrhs_hasSum
    set u : ℝ := (j + 1 : ℝ) * t
    have hu : 0 < u := by positivity
    set r : ℝ := Real.exp (-u)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    have hpow_eq : ∀ m : ℕ, (x ^ (m + 1)) ^ (j + 1) = r ^ (m + 1) := fun m ↦ by
      simp only [x, r, u, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hrewrite : (∑ m ∈ Finset.range n, (m + 1 : ℝ) * ((x ^ (m + 1)) ^ (j + 1) / (j + 1 : ℝ))) =
        (j + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range n, (m + 1 : ℝ) * r ^ (m + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hpow_eq m]
      ring
    rw [hrewrite]
    have hb1 := sum_nat_mul_pow_le hr0 hr1 n
    have hb2 := exp_neg_div_one_sub_sq_le hu
    have hb3 : (j + 1 : ℝ)⁻¹ * (1 / u ^ 2) = ((j + 1 : ℝ) ^ 3)⁻¹ / t ^ 2 := by
      dsimp only [u]
      rw [one_div, mul_pow, mul_inv, ← mul_assoc, ← mul_inv, div_eq_mul_inv]
      congr 1
      ring
    calc (j + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range n, (m + 1 : ℝ) * r ^ (m + 1)
        ≤ (j + 1 : ℝ)⁻¹ * (r / (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ ≤ (j + 1 : ℝ)⁻¹ * (1 / u ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = ((j + 1 : ℝ) ^ 3)⁻¹ / t ^ 2 := hb3
  have hexp_eq : (n : ℝ) * t + Z / t ^ 2 = 3 * Z ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by
    have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have h2Z : 2 * Z / (n : ℝ) = Z * ((n : ℝ) / 2)⁻¹ := by ring
    have ht_eq : t = Z ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ)) := by
      dsimp only [t]
      rw [h2Z, Real.mul_rpow hζ.le (inv_nonneg.mpr hn2.le), Real.inv_rpow hn2.le,
        ← Real.rpow_neg hn2.le]
    have ht1 : (n : ℝ) * t = 2 * (Z ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ)) := by
      conv_lhs =>
        rw [show (n : ℝ) = 2 * ((n : ℝ) / 2) ^ (1 : ℝ) by rw [Real.rpow_one]; ring, ht_eq]
      have hadd : ((n : ℝ) / 2) ^ (1 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ)) =
          ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hn2]
        norm_num
      calc 2 * ((n : ℝ) / 2) ^ (1 : ℝ) * (Z ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ)))
          = 2 * (Z ^ (1 / 3 : ℝ) * (((n : ℝ) / 2) ^ (1 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ)))) := by
            ring
        _ = 2 * (Z ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ)) := by rw [hadd]
    have ht2 : Z / t ^ 2 = Z ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by
      have htsq : t ^ 2 = Z ^ (2 / 3 : ℝ) * ((n : ℝ) / 2) ^ (-(2 / 3 : ℝ)) := by
        rw [ht_eq, mul_pow, ← Real.rpow_natCast (Z ^ (1 / 3 : ℝ)) 2,
          ← Real.rpow_natCast (((n : ℝ) / 2) ^ (-(1 / 3 : ℝ))) 2,
          ← Real.rpow_mul hζ.le, ← Real.rpow_mul hn2.le]
        norm_num
      rw [htsq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hζ.le, ← Real.rpow_neg hn2.le, neg_neg]
      conv_lhs => lhs; rw [← Real.rpow_one Z]
      rw [← mul_assoc (Z ^ (1 : ℝ)), ← Real.rpow_add hζ]
      norm_num
    linarith
  exact hcard_le.trans (Real.exp_le_exp.mpr (by linarith))

/-- Unconditional elementary saddle-point exponential upper bound for $pp(n)$:
$$pp(n) \le \exp\!\left(3\,\zeta(3)^{1/3}\left(\frac{n}{2}\right)^{2/3}\right)$$
for every $n \in \mathbb{N}$. -/
theorem natCard_volume_le_exp (n : ℕ) :
    (Nat.card {π : PlanePartition // π.volume = n} : ℝ) ≤
      Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ)) := by
  rcases n with _ | n
  · simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  · exact natCard_volume_le_exp_of_pos (Nat.succ_pos n)

/-! ### Unconditional sharpness: failure of any positive power prefactor -/

/-- Unconditional upper-asymptotic sharpness: for any $C > 0$, $\alpha > 0$, and $B \in \mathbb{R}$,
$pp(n) \big/ \bigl(C (n/2)^\alpha \exp(3\,\zeta(3)^{1/3}(n/2)^{2/3} + B)\bigr) \to 0$ as
$n \to \infty$. -/
theorem tendsto_natCard_volume_div_exp_mul_rpow_zero {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (B : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.card {π : PlanePartition // π.volume = n} : ℝ) /
        (C * (((n : ℝ) / 2) ^ α) *
          Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) *
            ((n : ℝ) / 2) ^ (2 / 3 : ℝ) + B)))
      Filter.atTop (nhds 0) := by
  set f : ℕ → ℝ := fun n ↦ (Nat.card {π : PlanePartition // π.volume = n} : ℝ) /
    (C * (((n : ℝ) / 2) ^ α) *
      Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) + B))
  set g : ℕ → ℝ := fun n ↦ (C * Real.exp B)⁻¹ * ((n : ℝ) / 2) ^ (-α)
  have hg : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hhalf : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
    have hrpow : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) / 2) ^ (-α)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hα).comp hhalf
    simpa [g] using hrpow.const_mul (C * Real.exp B)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only [f]
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [f, g]
    set E : ℝ := Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ))
    have hE : 0 < E := Real.exp_pos _
    have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hle := natCard_volume_le_exp n
    calc (Nat.card {π : PlanePartition // π.volume = n} : ℝ) /
          (C * (((n : ℝ) / 2) ^ α) *
            Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) *
              ((n : ℝ) / 2) ^ (2 / 3 : ℝ) + B))
        ≤ E / (C * (((n : ℝ) / 2) ^ α) * (E * Real.exp B)) := by
          rw [Real.exp_add]
          exact div_le_div_of_nonneg_right hle (by positivity)
      _ = (C * Real.exp B)⁻¹ * ((n : ℝ) / 2) ^ (-α) := by
          rw [Real.rpow_neg hn2.le]
          field_simp [hC.ne', (Real.exp_pos B).ne', hE.ne',
            (Real.rpow_pos_of_pos hn2 α).ne']

/-- No positive power prefactor $(n/2)^\alpha$ ($\alpha > 0$) can yield the asymptotic ratio $1$
for $pp(n)$. -/
theorem not_tendsto_natCard_volume_div_exp_mul_rpow_one {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (B : ℝ) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ (Nat.card {π : PlanePartition // π.volume = n} : ℝ) /
        (C * (((n : ℝ) / 2) ^ α) *
          Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) *
            ((n : ℝ) / 2) ^ (2 / 3 : ℝ) + B)))
      Filter.atTop (nhds 1) := by
  intro h1
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique (tendsto_natCard_volume_div_exp_mul_rpow_zero hC hα B) h1
  norm_num at h01

/-! ### Wright's asymptotic theorem for plane partitions -/

private lemma norm_cexp_sub_one_le (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  let F : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * w)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt F (w * Complex.exp ((s : ℂ) * w)) (Set.Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w) w s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
    have h2 : HasDerivAt F (Complex.exp ((s : ℂ) * w) * w) s := h1.cexp
    simpa [mul_comm] using h2.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖w * Complex.exp ((s : ℂ) * w)‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    intro s hs
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
    calc ((s : ℂ) * w).re ≤ ‖(s : ℂ) * w‖ := Complex.re_le_norm _
      _ = |s| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = s * ‖w‖ := by rw [abs_of_nonneg hs.1]
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [F] using hmv

private lemma continuous_cexp_macMahonLogC_shift (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (fun θ : ℝ ↦
      Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I) +
        (macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) - macMahonLogC (t : ℂ)))) := by
  let F : ℕ → ℝ → ℂ := fun d θ ↦
    ((Nat.card {π : PlanePartition // π.volume = d} : ℝ) : ℂ) *
      Complex.exp (((n : ℤ) - (d : ℤ) : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I))
  have hpoint : ∀ θ : ℝ,
      Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I) +
        macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I)) = ∑' d : ℕ, F d θ := by
    intro θ
    set z : ℂ := (t : ℂ) + (θ : ℂ) * Complex.I
    have hzre : 0 < z.re := by simp [z, ht]
    have hq : ‖Complex.exp (-z)‖ < 1 := by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (by simp [z]; linarith)
    rw [Complex.exp_add, cexp_macMahonLogC_eq_tprod hzre,
      ← Combinatorics.tsum_complex_natCard_planePartition_eq_tprod hq, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    simp only [F, z, Complex.ofReal_natCast]
    rw [← Complex.exp_natCast_mul]
    calc
      Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I)) *
          ((Nat.card {π : PlanePartition // π.volume = d} : ℂ) *
            Complex.exp ((d : ℂ) * -((t : ℂ) + (θ : ℂ) * Complex.I)))
        = (Nat.card {π : PlanePartition // π.volume = d} : ℂ) *
            (Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I)) *
              Complex.exp ((d : ℂ) * -((t : ℂ) + (θ : ℂ) * Complex.I))) := by ring
      _ = (Nat.card {π : PlanePartition // π.volume = d} : ℂ) *
            Complex.exp (((n : ℤ) - (d : ℤ) : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hq : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hbound : Summable (fun d : ℕ ↦
      (Nat.card {π : PlanePartition // π.volume = d} : ℝ) *
        Real.exp ((n : ℝ) * t) * (Real.exp (-t)) ^ d) := by
    have h0 := (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_id hq).mul_left (Real.exp ((n : ℝ) * t))
    refine h0.congr fun d ↦ ?_
    rw [Combinatorics.weightedPartitionCount_id, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_of_nonneg (Real.exp_pos _).le]
    ring
  have hcont_tsum : Continuous (fun θ : ℝ ↦ ∑' d : ℕ, F d θ) := by
    refine continuous_tsum (fun d ↦ by simp only [F]; fun_prop) hbound fun d θ ↦ ?_
    simp only [F, norm_mul, Complex.norm_of_nonneg (Nat.cast_nonneg _), Complex.norm_exp]
    rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    have hre : ((((n : ℤ) - (d : ℤ) : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I))).re =
        (n : ℝ) * t + (d : ℝ) * (-t) := by
      simp [Complex.mul_re]; ring
    rw [hre]
  have hcont_prod : Continuous (fun θ : ℝ ↦
      Complex.exp (-((n : ℂ) * (t : ℂ) + macMahonLogC (t : ℂ))) * (∑' d : ℕ, F d θ)) :=
    continuous_const.mul hcont_tsum
  refine hcont_prod.congr fun θ ↦ ?_
  rw [← hpoint θ, ← Complex.exp_add]
  congr 1
  ring

private lemma gaussian_interval_le_one {L : ℝ} (hL : 0 ≤ L) :
    (1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L)..L, Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint : MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hgauss : ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1
    ring
  have heq : (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) =
      (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
    funext u; congr 1; ring
  rw [heq, intervalIntegral.integral_of_le (by linarith)]
  have hle : ∫ u in Set.Ioc (-L) L, Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤
      ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
    MeasureTheory.setIntegral_le_integral hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [hgauss] at hle
  calc (1 / Real.sqrt (2 * Real.pi)) * ∫ u in Set.Ioc (-L) L, Real.exp (-(1 / 2 : ℝ) * u ^ 2)
      ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [hpi.ne']

private lemma tendsto_gaussian_interval :
    Filter.Tendsto
      (fun L : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L)..L, Real.exp (-(u ^ 2 / 2)))
      Filter.atTop (nhds 1) := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint : MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hgauss : ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1
    ring
  have hlim : Filter.Tendsto (fun L : ℝ ↦ ∫ u in (-L)..L, Real.exp (-(1 / 2 : ℝ) * u ^ 2))
      Filter.atTop (nhds (Real.sqrt (2 * Real.pi))) := by
    rw [← hgauss]
    exact MeasureTheory.intervalIntegral_tendsto_integral hint
      Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hmul := hlim.const_mul (1 / Real.sqrt (2 * Real.pi))
  rw [show (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi) = 1 by field_simp [hpi.ne']]
    at hmul
  refine hmul.congr fun L ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 1
  ring

private noncomputable def saddleT (n : ℕ) : ℝ :=
  (2 * (riemannZeta 3).re / (n : ℝ)) ^ (1 / 3 : ℝ)

private lemma saddleT_pos {n : ℕ} (hn : 1 ≤ n) : 0 < saddleT n := by
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma saddleT_cube {n : ℕ} (hn : 1 ≤ n) :
    saddleT n ^ 3 = 2 * (riemannZeta 3).re / (n : ℝ) := by
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [saddleT]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma tendsto_saddleT_nhdsWithin :
    Filter.Tendsto saddleT Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hdiv : Filter.Tendsto (fun n : ℕ ↦ 2 * (riemannZeta 3).re / (n : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt
    have hcomp := hrpow.tendsto.comp hdiv
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hcomp
    exact hcomp
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact saddleT_pos hn

private lemma saddleT_rpow_prefactor {n : ℕ} (hn : 1 ≤ n) :
    saddleT n ^ (1 / 12 : ℝ) * saddleT n ^ 2 / Real.sqrt (12 * Real.pi * (riemannZeta 3).re) =
      ((riemannZeta 3).re ^ (7 / 36 : ℝ) / Real.sqrt (12 * Real.pi)) *
        (((n : ℝ) / 2) ^ (-(25 / 36 : ℝ))) := by
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have ht : 0 < saddleT n := saddleT_pos hn
  have htsq : saddleT n ^ 2 = saddleT n ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
  have hmul_t : saddleT n ^ (1 / 12 : ℝ) * saddleT n ^ 2 = saddleT n ^ (25 / 12 : ℝ) := by
    rw [htsq, ← Real.rpow_add ht]; norm_num
  have ht_eq : saddleT n = (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ)) := by
    dsimp only [saddleT]
    rw [show 2 * (riemannZeta 3).re / (n : ℝ) = (riemannZeta 3).re * ((n : ℝ) / 2)⁻¹ by
        field_simp [hn0.ne'],
      Real.mul_rpow hζ.le (inv_nonneg.mpr hn2.le), Real.inv_rpow hn2.le, ← Real.rpow_neg hn2.le]
  have ht25 : saddleT n ^ (25 / 12 : ℝ) =
      (riemannZeta 3).re ^ (25 / 36 : ℝ) * ((n : ℝ) / 2) ^ (-(25 / 36 : ℝ)) := by
    rw [ht_eq, Real.mul_rpow (Real.rpow_nonneg hζ.le _) (Real.rpow_nonneg hn2.le _),
      ← Real.rpow_mul hζ.le, ← Real.rpow_mul hn2.le]
    norm_num
  have hsqrt : Real.sqrt (12 * Real.pi * (riemannZeta 3).re) =
      Real.sqrt (12 * Real.pi) * (riemannZeta 3).re ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (riemannZeta 3).re]
  have hζ_div : (riemannZeta 3).re ^ (25 / 36 : ℝ) / (riemannZeta 3).re ^ (1 / 2 : ℝ) =
      (riemannZeta 3).re ^ (7 / 36 : ℝ) := by
    rw [← Real.rpow_sub hζ]; norm_num
  rw [hmul_t, ht25, hsqrt]
  calc (riemannZeta 3).re ^ (25 / 36 : ℝ) * ((n : ℝ) / 2) ^ (-(25 / 36 : ℝ)) /
        (Real.sqrt (12 * Real.pi) * (riemannZeta 3).re ^ (1 / 2 : ℝ))
      = ((riemannZeta 3).re ^ (25 / 36 : ℝ) / (riemannZeta 3).re ^ (1 / 2 : ℝ) /
          Real.sqrt (12 * Real.pi)) * ((n : ℝ) / 2) ^ (-(25 / 36 : ℝ)) := by ring
    _ = ((riemannZeta 3).re ^ (7 / 36 : ℝ) / Real.sqrt (12 * Real.pi)) *
          ((n : ℝ) / 2) ^ (-(25 / 36 : ℝ)) := by rw [hζ_div]

private lemma nat_mul_saddleT_add_div_sq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * saddleT n + (riemannZeta 3).re / saddleT n ^ 2 =
      3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have ht : 0 < saddleT n := saddleT_pos hn
  have hcube := saddleT_cube hn
  have h1 : (riemannZeta 3).re / saddleT n ^ 2 = (n : ℝ) * saddleT n / 2 := by
    have hmul : (n : ℝ) * saddleT n ^ 3 = 2 * (riemannZeta 3).re := by
      rw [hcube]; field_simp [hn0.ne']
    rw [div_eq_div_iff (pow_pos ht 2).ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith [show (n : ℝ) * saddleT n * saddleT n ^ 2 = (n : ℝ) * saddleT n ^ 3 by ring]
  have h2 : (n : ℝ) * saddleT n =
    2 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by
    have ht_eq : saddleT n = (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ)) := by
      dsimp only [saddleT]
      rw [show 2 * (riemannZeta 3).re / (n : ℝ) = (riemannZeta 3).re * ((n : ℝ) / 2)⁻¹ by
          field_simp [hn0.ne'],
        Real.mul_rpow hζ.le (inv_nonneg.mpr hn2.le), Real.inv_rpow hn2.le, ← Real.rpow_neg hn2.le]
    conv_lhs =>
      rw [show (n : ℝ) = 2 * ((n : ℝ) / 2) ^ (1 : ℝ) by rw [Real.rpow_one]; ring, ht_eq]
    have hadd : ((n : ℝ) / 2) ^ (1 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ)) =
        ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hn2]; norm_num
    calc 2 * ((n : ℝ) / 2) ^ (1 : ℝ) *
          ((riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ)))
        = 2 * (riemannZeta 3).re ^ (1 / 3 : ℝ) *
            (((n : ℝ) / 2) ^ (1 : ℝ) * ((n : ℝ) / 2) ^ (-(1 / 3 : ℝ))) := by ring
      _ = 2 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by rw [hadd]
  linarith

private lemma tendsto_saddleT_pow_four_mul_macMahonD2 :
    Filter.Tendsto (fun n : ℕ ↦ saddleT n ^ 4 * macMahonD2 (saddleT n))
      Filter.atTop (nhds (6 * (riemannZeta 3).re)) := by
  obtain ⟨C, hC, hD2⟩ := exists_abs_macMahonD2_sub_le
  have ht0 : Filter.Tendsto saddleT Filter.atTop (nhds 0) :=
    tendsto_nhdsWithin_iff.mp tendsto_saddleT_nhdsWithin |>.1
  have hsq : Filter.Tendsto (fun n : ℕ ↦ C * saddleT n ^ 2) Filter.atTop (nhds 0) := by
    simpa using (ht0.pow 2).const_mul C
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hsq ε hε
  have hev : ∀ᶠ n : ℕ in Filter.atTop, saddleT n ≤ 1 :=
    ht0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₂, hN₂⟩ := hev
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hN1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hN2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have ht_pos : 0 < saddleT n := saddleT_pos hn1
  have hmem : saddleT n ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht_pos, hN₂ n hN2⟩
  have hbd := hD2 (saddleT n) hmem
  have hdist : dist (saddleT n ^ 4 * macMahonD2 (saddleT n)) (6 * (riemannZeta 3).re) ≤
      C * saddleT n ^ 2 := by
    rw [Real.dist_eq]
    have heq : saddleT n ^ 4 * macMahonD2 (saddleT n) - 6 * (riemannZeta 3).re =
        saddleT n ^ 4 * (macMahonD2 (saddleT n) - 6 * (riemannZeta 3).re / saddleT n ^ 4) := by
      field_simp [ht_pos.ne']
    rw [heq, abs_mul, abs_of_pos (pow_pos ht_pos 4)]
    calc saddleT n ^ 4 * |macMahonD2 (saddleT n) - 6 * (riemannZeta 3).re / saddleT n ^ 4|
        ≤ saddleT n ^ 4 * (C / saddleT n ^ 2) :=
          mul_le_mul_of_nonneg_left hbd (pow_nonneg ht_pos.le 4)
      _ = C * saddleT n ^ 2 := by field_simp [ht_pos.ne']
  have hlt := hN₁ n hN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact hdist.trans_lt hlt

private lemma tendsto_saddleProxy_div_wrightAsymptotic :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.exp ((n : ℝ) * saddleT n + macMahonLogReal (saddleT n)) /
          Real.sqrt (2 * Real.pi * macMahonD2 (saddleT n))) / wrightAsymptotic n)
      Filter.atTop (nhds 1) := by
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  have hlog_sub : Filter.Tendsto
      (fun n : ℕ ↦ macMahonLogReal (saddleT n) -
        ((riemannZeta 3).re / saddleT n ^ 2 + (1 / 12 : ℝ) * Real.log (saddleT n) +
          (deriv riemannZeta (-1 : ℂ)).re))
      Filter.atTop (nhds 0) :=
    tendsto_macMahonLogReal_sub.comp tendsto_saddleT_nhdsWithin
  have hexp_lim : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (macMahonLogReal (saddleT n) -
        ((riemannZeta 3).re / saddleT n ^ 2 + (1 / 12 : ℝ) * Real.log (saddleT n) +
          (deriv riemannZeta (-1 : ℂ)).re)))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.continuousAt.tendsto).comp hlog_sub
  have hD2_lim : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (12 * Real.pi * (riemannZeta 3).re) /
        Real.sqrt (2 * Real.pi * (saddleT n ^ 4 * macMahonD2 (saddleT n))))
      Filter.atTop (nhds 1) := by
    have hmul : Filter.Tendsto
        (fun n : ℕ ↦ 2 * Real.pi * (saddleT n ^ 4 * macMahonD2 (saddleT n)))
        Filter.atTop (nhds (12 * Real.pi * (riemannZeta 3).re)) := by
      have := tendsto_saddleT_pow_four_mul_macMahonD2.const_mul (2 * Real.pi)
      rwa [show 2 * Real.pi * (6 * (riemannZeta 3).re) = 12 * Real.pi * (riemannZeta 3).re by ring]
        at this
    have hsqrt : Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt (2 * Real.pi * (saddleT n ^ 4 * macMahonD2 (saddleT n))))
        Filter.atTop (nhds (Real.sqrt (12 * Real.pi * (riemannZeta 3).re))) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hmul
    have hpos : Real.sqrt (12 * Real.pi * (riemannZeta 3).re) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    simpa [Pi.div_def, div_self hpos] using
      (tendsto_const_nhds (x := Real.sqrt (12 * Real.pi * (riemannZeta 3).re))).div hsqrt hpos
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦
        Real.exp (macMahonLogReal (saddleT n) -
          ((riemannZeta 3).re / saddleT n ^ 2 + (1 / 12 : ℝ) * Real.log (saddleT n) +
            (deriv riemannZeta (-1 : ℂ)).re)) *
        (Real.sqrt (12 * Real.pi * (riemannZeta 3).re) /
          Real.sqrt (2 * Real.pi * (saddleT n ^ 4 * macMahonD2 (saddleT n)))))
      Filter.atTop (nhds 1) := by
    simpa using hexp_lim.mul hD2_lim
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have ht : 0 < saddleT n := saddleT_pos hn
  have hD2_pos : 0 < macMahonD2 (saddleT n) := macMahonD2_pos ht
  have hW_pos : 0 < wrightAsymptotic n := wrightAsymptotic_pos hn
  have hrpow : Real.exp ((1 / 12 : ℝ) * Real.log (saddleT n)) = saddleT n ^ (1 / 12 : ℝ) := by
    rw [Real.rpow_def_of_pos ht, mul_comm]
  have hsqrt_t4 : Real.sqrt (2 * Real.pi * (saddleT n ^ 4 * macMahonD2 (saddleT n))) =
      saddleT n ^ 2 * Real.sqrt (2 * Real.pi * macMahonD2 (saddleT n)) := by
    rw [show 2 * Real.pi * (saddleT n ^ 4 * macMahonD2 (saddleT n)) =
        (saddleT n ^ 2) ^ 2 * (2 * Real.pi * macMahonD2 (saddleT n)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  have hexp_split :
      Real.exp ((n : ℝ) * saddleT n + macMahonLogReal (saddleT n)) =
        Real.exp (macMahonLogReal (saddleT n) -
          ((riemannZeta 3).re / saddleT n ^ 2 + (1 / 12 : ℝ) * Real.log (saddleT n) +
            (deriv riemannZeta (-1 : ℂ)).re)) *
        saddleT n ^ (1 / 12 : ℝ) *
        Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) +
          (deriv riemannZeta (-1 : ℂ)).re) := by
    rw [← hrpow, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith [nat_mul_saddleT_add_div_sq hn]
  rw [wrightAsymptotic_def, hexp_split, hsqrt_t4, ← saddleT_rpow_prefactor hn]
  have h1 : Real.sqrt (2 * Real.pi * macMahonD2 (saddleT n)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Real.sqrt (12 * Real.pi * (riemannZeta 3).re) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) +
      (deriv riemannZeta (-1 : ℂ)).re) ≠ 0 := (Real.exp_pos _).ne'
  have h4 : saddleT n ^ (1 / 12 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have h5 : saddleT n ^ 2 ≠ 0 := (pow_pos ht 2).ne'
  field_simp [h1, h2, h3, h4, h5]

private lemma tendsto_natCard_div_saddleProxy :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card {π : PlanePartition // π.volume = n} : ℝ) /
          (Real.exp ((n : ℝ) * saddleT n + macMahonLogReal (saddleT n)) /
            Real.sqrt (2 * Real.pi * macMahonD2 (saddleT n))))
      Filter.atTop (nhds 1) := by
  have hζ : 0 < (riemannZeta 3).re := re_riemannZeta_three_pos
  obtain ⟨C₁, hC₁, hD1⟩ := exists_abs_macMahonD1_add_le
  have ht0 : Filter.Tendsto saddleT Filter.atTop (nhds 0) :=
    tendsto_nhdsWithin_iff.mp tendsto_saddleT_nhdsWithin |>.1
  -- Key sequences: δ n = (saddleT n)^(7/4), s n = sqrt (macMahonD2 (saddleT n))
  let δ : ℕ → ℝ := fun n ↦ saddleT n ^ (7 / 4 : ℝ)
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (macMahonD2 (saddleT n))
  let L : ℕ → ℝ := fun n ↦ s n * δ n
  let εSeq : ℕ → ℝ := fun n ↦
    (100000 * (riemannZeta 3).re / 6) * saddleT n ^ (1 / 4 : ℝ) + C₁ * saddleT n ^ (3 / 4 : ℝ)
  -- Show L n → ∞
  have hL_atTop : Filter.Tendsto L Filter.atTop Filter.atTop := by
    have hD2_lim := tendsto_saddleT_pow_four_mul_macMahonD2
    have hsqrt_lim : Filter.Tendsto (fun n : ℕ ↦ saddleT n ^ 2 * s n)
        Filter.atTop (nhds (Real.sqrt (6 * (riemannZeta 3).re))) := by
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto).comp hD2_lim
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_apply, s]
      rw [show saddleT n ^ 4 * macMahonD2 (saddleT n) =
          (saddleT n ^ 2) ^ 2 * macMahonD2 (saddleT n) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    have ht_inv : Filter.Tendsto (fun n : ℕ ↦ (saddleT n ^ (1 / 4 : ℝ))⁻¹)
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ saddleT n ^ (1 / 4 : ℝ))
          Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) 0 :=
            (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
            hc.tendsto.comp ht0
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          exact Real.rpow_pos_of_pos (saddleT_pos hn) _
      exact tendsto_inv_nhdsGT_zero.comp h1
    have hprod := Filter.Tendsto.pos_mul_atTop (Real.sqrt_pos.mpr (by positivity)) hsqrt_lim ht_inv
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have ht := saddleT_pos hn
    dsimp only [L, δ]
    have hr : saddleT n ^ 2 * (saddleT n ^ (1 / 4 : ℝ))⁻¹ = saddleT n ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (saddleT n) 2, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
      norm_num
    calc saddleT n ^ 2 * s n * (saddleT n ^ (1 / 4 : ℝ))⁻¹
        = s n * (saddleT n ^ 2 * (saddleT n ^ (1 / 4 : ℝ))⁻¹) := by ring
      _ = s n * saddleT n ^ (7 / 4 : ℝ) := by rw [hr]
  -- Show εSeq n → 0
  have hε_zero : Filter.Tendsto εSeq Filter.atTop (nhds 0) := by
    have h14 : Filter.Tendsto (fun n : ℕ ↦ saddleT n ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) 0 :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        hc.tendsto.comp ht0
    have h34 : Filter.Tendsto (fun n : ℕ ↦ saddleT n ^ (3 / 4 : ℝ)) Filter.atTop (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (3 / 4 : ℝ)) 0 :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).continuousAt
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)] using
        hc.tendsto.comp ht0
    simpa [εSeq] using (h14.const_mul (100000 * (riemannZeta 3).re / 6)).add (h34.const_mul C₁)
  -- Show Gaussian main term → 1
  have hgauss_lim : Filter.Tendsto
      (fun n : ℕ ↦ (1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L n)..(L n), Real.exp (-(u ^ 2 / 2)))
      Filter.atTop (nhds 1) :=
    tendsto_gaussian_interval.comp hL_atTop
  -- Show minor-arc bound → 0
  have hminor_zero : Filter.Tendsto
      (fun n : ℕ ↦
        (s n / Real.sqrt (2 * Real.pi)) * (2 * Real.pi) *
          Real.exp (-(1 / (10 * Real.pi ^ 2)) * saddleT n ^ (-(1 / 2 : ℝ))))
      Filter.atTop (nhds 0) := by
    set c : ℝ := 1 / (10 * Real.pi ^ 2)
    have hc : 0 < c := by positivity
    have hx_atTop : Filter.Tendsto (fun n : ℕ ↦ saddleT n ^ (-(1 / 2 : ℝ)))
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ saddleT n ^ (1 / 2 : ℝ))
          Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc' : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 :=
            (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
            hc'.tendsto.comp ht0
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          exact Real.rpow_pos_of_pos (saddleT_pos hn) _
      refine (tendsto_inv_nhdsGT_zero.comp h1).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_apply]
      rw [Real.rpow_neg (saddleT_pos hn).le]
    have hpoly_exp : Filter.Tendsto
        (fun n : ℕ ↦ (saddleT n ^ (-(1 / 2 : ℝ))) ^ 4 *
          Real.exp (-c * saddleT n ^ (-(1 / 2 : ℝ))))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun y : ℝ ↦ y ^ 4 * Real.exp (-y)) Filter.atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
      have hcx : Filter.Tendsto (fun n : ℕ ↦ c * saddleT n ^ (-(1 / 2 : ℝ)))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hc hx_atTop
      have h1 := (h0.comp hcx).const_mul (c ^ 4)⁻¹
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_pos hc 4).ne', neg_mul]
    have hs_lim : Filter.Tendsto (fun n : ℕ ↦ saddleT n ^ 2 * s n)
        Filter.atTop (nhds (Real.sqrt (6 * (riemannZeta 3).re))) := by
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto).comp
        tendsto_saddleT_pow_four_mul_macMahonD2
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_apply, s]
      rw [show saddleT n ^ 4 * macMahonD2 (saddleT n) =
          (saddleT n ^ 2) ^ 2 * macMahonD2 (saddleT n) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    have hprod := (hs_lim.mul hpoly_exp).const_mul (2 * Real.pi / Real.sqrt (2 * Real.pi))
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have ht := saddleT_pos hn
    have hpow4 : (saddleT n ^ (-(1 / 2 : ℝ))) ^ 4 = (saddleT n ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
        show -(1 / 2 : ℝ) * (4 : ℕ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_two]
    rw [hpow4]
    have ht2 : saddleT n ^ 2 ≠ 0 := (pow_pos ht 2).ne'
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [c]
    field_simp [ht2, hpi_ne]
  -- Combine major-arc error + minor-arc error → 0 and squeeze!
  have herr_zero : Filter.Tendsto
      (fun n : ℕ ↦
        εSeq n * Real.exp (εSeq n) +
        (s n / Real.sqrt (2 * Real.pi)) * (2 * Real.pi) *
          Real.exp (-(1 / (10 * Real.pi ^ 2)) * saddleT n ^ (-(1 / 2 : ℝ))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ εSeq n * Real.exp (εSeq n)) Filter.atTop (nhds 0) := by
      simpa using hε_zero.mul ((Real.continuous_exp.continuousAt.tendsto).comp hε_zero)
    simpa using h1.add hminor_zero
  -- Prove eventually |pp(n)/A_n - G_n| ≤ err_n!
  have hev_diff : ∀ᶠ n : ℕ in Filter.atTop,
      |(Nat.card {π : PlanePartition // π.volume = n} : ℝ) /
          (Real.exp ((n : ℝ) * saddleT n + macMahonLogReal (saddleT n)) /
            Real.sqrt (2 * Real.pi * macMahonD2 (saddleT n))) -
        (1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L n)..(L n), Real.exp (-(u ^ 2 / 2))| ≤
      εSeq n * Real.exp (εSeq n) +
        (s n / Real.sqrt (2 * Real.pi)) * (2 * Real.pi) *
          Real.exp (-(1 / (10 * Real.pi ^ 2)) * saddleT n ^ (-(1 / 2 : ℝ))) := by
    have hev_t : ∀ᶠ n : ℕ in Filter.atTop, saddleT n ≤ 1 / 4 :=
      ht0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [Filter.eventually_ge_atTop 1, hev_t] with n hn ht14
    set t : ℝ := saddleT n
    have ht : 0 < t := saddleT_pos hn
    have ht1 : t ≤ 1 := ht14.trans (by norm_num)
    have hδ_pos : 0 < δ n := Real.rpow_pos_of_pos ht _
    have hδ_le_one : δ n ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
    have hδ_le_pi : δ n ≤ Real.pi := hδ_le_one.trans (by linarith [Real.two_le_pi])
    have hD2_pos : 0 < macMahonD2 t := macMahonD2_pos ht
    have hs_pos : 0 < s n := Real.sqrt_pos.mpr hD2_pos
    have hL_nonneg : 0 ≤ L n := mul_nonneg hs_pos.le hδ_pos.le
    set A : ℝ :=
      Real.exp ((n : ℝ) * t + macMahonLogReal t) / Real.sqrt (2 * Real.pi * macMahonD2 t)
    have hA_pos : 0 < A := by positivity
    -- Rewrite (pp(n)/A : ℂ) using natCard_volume_eq_integral
    let Φ : ℝ → ℂ := fun θ ↦
      Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I) +
        (macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) - macMahonLogC (t : ℂ)))
    have hΦ_cont : Continuous Φ := continuous_cexp_macMahonLogC_shift n ht
    have hratio_C : (((Nat.card {π : PlanePartition // π.volume = n} : ℝ) / A : ℝ) : ℂ) =
        ((s n / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (-Real.pi)..Real.pi, Φ θ := by
      have hcard := natCard_volume_eq_integral n ht
      have hlogC : macMahonLogC (t : ℂ) = (macMahonLogReal t : ℂ) := by
        rw [macMahonLogC_ofReal ht, macMahonLogReal_def]
      have hpull : ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I) +
            macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I)) =
          Complex.exp (((n : ℝ) * t + macMahonLogReal t : ℝ) : ℂ) *
            ∫ θ in (-Real.pi)..Real.pi, Φ θ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp only [Φ]
        rw [← Complex.exp_add, hlogC]
        congr 1
        push_cast
        ring
      rw [hpull] at hcard
      rw [Complex.ofReal_div, hcard]
      have hsqrt_eq : Real.sqrt (2 * Real.pi * macMahonD2 t) =
          Real.sqrt (2 * Real.pi) * s n := by
        dsimp only [s]; rw [Real.sqrt_mul (by positivity)]
      have h2pi_eq : (2 * Real.pi : ℝ) = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) :=
        (Real.mul_self_sqrt (by positivity)).symm
      dsimp only [A]
      rw [hsqrt_eq, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul]
      have hpi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs_ne : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hexp_ne : Complex.exp (((n : ℝ) * t + macMahonLogReal t : ℝ) : ℂ) ≠ 0 :=
        Complex.exp_ne_zero _
      have h2pi_c : (2 * (Real.pi : ℂ)) = (Real.sqrt (2 * Real.pi) : ℂ) *
          (Real.sqrt (2 * Real.pi) : ℂ) := by
        exact_mod_cast h2pi_eq
      rw [h2pi_c, Complex.ofReal_div]
      field_simp [hpi_ne, hs_ne, hexp_ne]
    -- Split ∫_{-π}^{π} Φ = ∫_{-π}^{-δ} Φ + ∫_{-δ}^{δ} Φ + ∫_{δ}^{π} Φ
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, Φ θ =
        (∫ θ in (-Real.pi)..(-δ n), Φ θ) +
        (∫ θ in (-δ n)..(δ n), Φ θ) +
        (∫ θ in (δ n)..Real.pi, Φ θ) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hΦ_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-δ n))
        (hΦ_cont.intervalIntegrable (μ := MeasureTheory.volume) (-δ n) (δ n))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hΦ_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (δ n))
        (hΦ_cont.intervalIntegrable (μ := MeasureTheory.volume) (δ n) Real.pi)
      rw [← h2, ← h1]
    -- Rewrite the pure Gaussian integral on [-δ, δ]
    let G : ℝ → ℂ := fun θ ↦ (Real.exp (-(s n ^ 2 * θ ^ 2 / 2)) : ℂ)
    have hG_cont : Continuous G := by
      dsimp only [G]; fun_prop
    have hG_int : ((s n / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (-δ n)..(δ n), G θ =
        (((1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L n)..(L n),
          Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) := by
      have hreal : ∫ θ in (-δ n)..(δ n), G θ =
          ((∫ θ in (-δ n)..(δ n), Real.exp (-(s n ^ 2 * θ ^ 2 / 2)) : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      rw [hreal, ← Complex.ofReal_mul]
      congr 1
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (a := -δ n) (b := δ n) hs_pos.ne'
      have hrew : ∫ θ in (-δ n)..(δ n), Real.exp (-(s n ^ 2 * θ ^ 2 / 2)) =
          (s n)⁻¹ * ∫ u in (-L n)..(L n), Real.exp (-(u ^ 2 / 2)) := by
        have hlhs : ∫ θ in (-δ n)..(δ n), Real.exp (-(s n ^ 2 * θ ^ 2 / 2)) =
            ∫ θ in (-δ n)..(δ n), Real.exp (-((s n * θ) ^ 2 / 2)) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_; congr 1; ring
        rw [hlhs, hcomp, smul_eq_mul, show s n * -δ n = -L n by dsimp [L]; ring]
      rw [hrew]
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs_pos.ne', hpi_ne]
    -- Bound |pp(n)/A - G_n| = ‖(pp(n)/A : ℂ) - (G_n : ℂ)‖
    have habs_eq : |(Nat.card {π : PlanePartition // π.volume = n} : ℝ) / A -
          (1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L n)..(L n), Real.exp (-(u ^ 2 / 2))| =
        ‖(((Nat.card {π : PlanePartition // π.volume = n} : ℝ) / A : ℝ) : ℂ) -
          (((1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L n)..(L n),
            Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [habs_eq, hratio_C, hsplit, ← hG_int]
    have hdiff_eq :
        ((s n / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            ((∫ θ in (-Real.pi)..(-δ n), Φ θ) + (∫ θ in (-δ n)..(δ n), Φ θ) +
              (∫ θ in (δ n)..Real.pi, Φ θ)) -
          ((s n / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (-δ n)..(δ n), G θ =
        ((s n / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((∫ θ in (-δ n)..(δ n), (Φ θ - G θ)) +
            (∫ θ in (-Real.pi)..(-δ n), Φ θ) + (∫ θ in (δ n)..Real.pi, Φ θ)) := by
      rw [intervalIntegral.integral_sub (hΦ_cont.intervalIntegrable _ _)
        (hG_cont.intervalIntegrable _ _)]
      ring
    rw [hdiff_eq, norm_mul, Complex.norm_of_nonneg (by positivity)]
    -- Major-arc error bound: ‖Φ θ - G θ‖ ≤ (εSeq n * exp (εSeq n)) * exp (-s^2 θ^2 / 2)
    have hmaj : ‖∫ θ in (-δ n)..(δ n), (Φ θ - G θ)‖ ≤
        (εSeq n * Real.exp (εSeq n)) *
          ∫ θ in (-δ n)..(δ n), Real.exp (-(s n ^ 2 * θ ^ 2 / 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((by fun_prop : Continuous (fun θ : ℝ ↦
          εSeq n * Real.exp (εSeq n) * Real.exp (-(s n ^ 2 * θ ^ 2 / 2)))).intervalIntegrable _ _)
      refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      have hθ_abs : |θ| ≤ δ n := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      set E : ℂ :=
        (macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) -
          (macMahonLogC (t : ℂ) + Complex.I * (θ : ℂ) * (macMahonD1 t : ℂ) -
            ((θ : ℂ) ^ 2 / 2) * (macMahonD2 t : ℂ))) +
        Complex.I * (θ : ℂ) * (((n : ℝ) + macMahonD1 t : ℝ) : ℂ)
      have hΦ_eq : Φ θ = G θ * Complex.exp E := by
        dsimp only [Φ, G, E]
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        have hsn_sq : (s n : ℝ) ^ 2 = macMahonD2 t := Real.sq_sqrt hD2_pos.le
        rw [hsn_sq]
        push_cast
        ring
      have hE_le : ‖E‖ ≤ εSeq n := by
        have h1 := norm_macMahonLogC_taylor_sub_le ht θ
        have hD3 := macMahonD3_le ht
        have hpart1 : ‖macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) -
            (macMahonLogC (t : ℂ) + Complex.I * (θ : ℂ) * (macMahonD1 t : ℂ) -
              ((θ : ℂ) ^ 2 / 2) * (macMahonD2 t : ℂ))‖ ≤
            (100000 * (riemannZeta 3).re / 6) * t ^ (1 / 4 : ℝ) := by
          have hpow3 : |θ| ^ 3 ≤ t ^ (21 / 4 : ℝ) := by
            calc |θ| ^ 3 ≤ (t ^ (7 / 4 : ℝ)) ^ 3 :=
                  pow_le_pow_left₀ (abs_nonneg _) hθ_abs 3
              _ = t ^ (21 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
          have hdiv5 : t ^ (21 / 4 : ℝ) / t ^ 5 = t ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast t 5, ← Real.rpow_sub ht]; norm_num
          calc _ ≤ |θ| ^ 3 / 6 * macMahonD3 t := h1
            _ ≤ |θ| ^ 3 / 6 * (100000 * (riemannZeta 3).re / t ^ 5) :=
                mul_le_mul_of_nonneg_left hD3 (by positivity)
            _ ≤ t ^ (21 / 4 : ℝ) / 6 * (100000 * (riemannZeta 3).re / t ^ 5) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow3 (by norm_num))
                  (by positivity)
            _ = (100000 * (riemannZeta 3).re / 6) * (t ^ (21 / 4 : ℝ) / t ^ 5) := by ring
            _ = (100000 * (riemannZeta 3).re / 6) * t ^ (1 / 4 : ℝ) := by rw [hdiv5]
        have hpart2 : ‖Complex.I * (θ : ℂ) * (((n : ℝ) + macMahonD1 t : ℝ) : ℂ)‖ ≤
            C₁ * t ^ (3 / 4 : ℝ) := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          have hn_eq : (n : ℝ) = 2 * (riemannZeta 3).re / t ^ 3 := by
            have hcube := saddleT_cube hn
            have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            rw [eq_div_iff (pow_pos ht 3).ne', mul_comm, hcube]
            field_simp [hn0.ne']
          have hD1_bd : |(n : ℝ) + macMahonD1 t| ≤ C₁ / t := by
            rw [hn_eq, add_comm]
            exact hD1 t ⟨ht, ht1⟩
          have hdiv1 : t ^ (7 / 4 : ℝ) / t = t ^ (3 / 4 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one t]
            rw [← Real.rpow_sub ht]; norm_num
          calc |θ| * |(n : ℝ) + macMahonD1 t|
              ≤ t ^ (7 / 4 : ℝ) * (C₁ / t) :=
                mul_le_mul hθ_abs hD1_bd (abs_nonneg _) (Real.rpow_nonneg ht.le _)
            _ = C₁ * (t ^ (7 / 4 : ℝ) / t) := by ring
            _ = C₁ * t ^ (3 / 4 : ℝ) := by rw [hdiv1]
        exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
      rw [hΦ_eq, show G θ * Complex.exp E - G θ = G θ * (Complex.exp E - 1) by ring, norm_mul]
      have hG_norm : ‖G θ‖ = Real.exp (-(s n ^ 2 * θ ^ 2 / 2)) := by
        dsimp only [G]; rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
      rw [hG_norm, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (norm_cexp_sub_one_le E).trans
        (mul_le_mul hE_le (Real.exp_le_exp.mpr hE_le) (Real.exp_pos _).le (by positivity))
    -- Minor-arc bounds on [-π, -δ] and [δ, π]
    set M : ℝ := Real.exp (-(1 / (10 * Real.pi ^ 2)) * t ^ (-(1 / 2 : ℝ)))
    have hΦ_minor : ∀ θ : ℝ, δ n ≤ |θ| → |θ| ≤ Real.pi → ‖Φ θ‖ ≤ M := by
      intro θ hθ1 hθ2
      dsimp only [Φ]
      rw [Complex.exp_add, norm_mul]
      have hunit : ‖Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [hunit, one_mul]
      exact norm_cexp_macMahonLogC_minor_arc_le ht ht14 hθ1 hθ2
    have hmin_left : ‖∫ θ in (-Real.pi)..(-δ n), Φ θ‖ ≤ M * (Real.pi - δ n) := by
      have hle : -Real.pi ≤ -δ n := by linarith
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (f := Φ) (a := -Real.pi) (b := -δ n) fun θ hθ ↦ by
        rw [Set.uIoc_of_le hle] at hθ
        exact hΦ_minor θ (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
          (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1])
      rw [sub_neg_eq_add, show -δ n + Real.pi = Real.pi - δ n by ring,
        abs_of_nonneg (by linarith)] at h
      exact h
    have hmin_right : ‖∫ θ in (δ n)..Real.pi, Φ θ‖ ≤ M * (Real.pi - δ n) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (f := Φ) (a := δ n) (b := Real.pi) fun θ hθ ↦ by
        rw [Set.uIoc_of_le hδ_le_pi] at hθ
        exact hΦ_minor θ (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1])
          (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2])
      rw [abs_of_nonneg (by linarith : 0 ≤ Real.pi - δ n)] at h
      exact h
    -- Combine major and minor arc bounds
    have hmaj_scaled : (s n / Real.sqrt (2 * Real.pi)) *
        ‖∫ θ in (-δ n)..(δ n), (Φ θ - G θ)‖ ≤ εSeq n * Real.exp (εSeq n) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (a := -δ n) (b := δ n) hs_pos.ne'
      have hrew : ∫ θ in (-δ n)..(δ n), Real.exp (-(s n ^ 2 * θ ^ 2 / 2)) =
          (s n)⁻¹ * ∫ u in (-L n)..(L n), Real.exp (-(u ^ 2 / 2)) := by
        have hlhs : ∫ θ in (-δ n)..(δ n), Real.exp (-(s n ^ 2 * θ ^ 2 / 2)) =
            ∫ θ in (-δ n)..(δ n), Real.exp (-((s n * θ) ^ 2 / 2)) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_; congr 1; ring
        rw [hlhs, hcomp, smul_eq_mul, show s n * -δ n = -L n by dsimp [L]; ring]
      have hgauss_le := gaussian_interval_le_one hL_nonneg
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc (s n / Real.sqrt (2 * Real.pi)) * ‖∫ θ in (-δ n)..(δ n), (Φ θ - G θ)‖
          ≤ (s n / Real.sqrt (2 * Real.pi)) *
              ((εSeq n * Real.exp (εSeq n)) *
                ∫ θ in (-δ n)..(δ n), Real.exp (-(s n ^ 2 * θ ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left hmaj (by positivity)
        _ = (εSeq n * Real.exp (εSeq n)) *
              ((1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L n)..(L n), Real.exp (-(u ^ 2 / 2))) := by
            rw [hrew]; field_simp [hs_pos.ne', hpi_ne]
        _ ≤ (εSeq n * Real.exp (εSeq n)) * 1 :=
            mul_le_mul_of_nonneg_left hgauss_le (by positivity)
        _ = εSeq n * Real.exp (εSeq n) := mul_one _
    have htri : ‖(∫ θ in (-δ n)..(δ n), (Φ θ - G θ)) +
          (∫ θ in (-Real.pi)..(-δ n), Φ θ) + (∫ θ in (δ n)..Real.pi, Φ θ)‖ ≤
        ‖∫ θ in (-δ n)..(δ n), (Φ θ - G θ)‖ +
          M * (2 * Real.pi) := by
      have h1 : ‖(∫ θ in (-δ n)..(δ n), (Φ θ - G θ)) +
            (∫ θ in (-Real.pi)..(-δ n), Φ θ) + (∫ θ in (δ n)..Real.pi, Φ θ)‖ ≤
          ‖∫ θ in (-δ n)..(δ n), (Φ θ - G θ)‖ +
            ‖∫ θ in (-Real.pi)..(-δ n), Φ θ‖ + ‖∫ θ in (δ n)..Real.pi, Φ θ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hM_nonneg : 0 ≤ M := (Real.exp_pos _).le
      linarith [hmin_left, hmin_right, show M * (Real.pi - δ n) + M * (Real.pi - δ n) ≤
        M * (2 * Real.pi) by nlinarith]
    calc (s n / Real.sqrt (2 * Real.pi)) *
          ‖(∫ θ in (-δ n)..(δ n), (Φ θ - G θ)) +
            (∫ θ in (-Real.pi)..(-δ n), Φ θ) + (∫ θ in (δ n)..Real.pi, Φ θ)‖
        ≤ (s n / Real.sqrt (2 * Real.pi)) *
            (‖∫ θ in (-δ n)..(δ n), (Φ θ - G θ)‖ + M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (s n / Real.sqrt (2 * Real.pi)) * ‖∫ θ in (-δ n)..(δ n), (Φ θ - G θ)‖ +
            (s n / Real.sqrt (2 * Real.pi)) * (2 * Real.pi) * M := by ring
      _ ≤ εSeq n * Real.exp (εSeq n) +
            (s n / Real.sqrt (2 * Real.pi)) * (2 * Real.pi) * M := by linarith
  -- Squeeze from hev_diff + hgauss_lim + herr_zero
  have hsub_zero : Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card {π : PlanePartition // π.volume = n} : ℝ) /
          (Real.exp ((n : ℝ) * saddleT n + macMahonLogReal (saddleT n)) /
            Real.sqrt (2 * Real.pi * macMahonD2 (saddleT n))) -
        (1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-L n)..(L n), Real.exp (-(u ^ 2 / 2)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ herr_zero
    filter_upwards [hev_diff] with n hn
    simpa only [Real.norm_eq_abs] using hn
  have hfinal := hsub_zero.add hgauss_lim
  rw [zero_add] at hfinal
  exact hfinal.congr fun n ↦ by ring

/-- **Wright's asymptotic formula for plane partitions (1931)**: as $n \to \infty$,
$$pp(n) \sim \frac{\zeta(3)^{7/36}}{\sqrt{12\pi}} \left(\frac{n}{2}\right)^{-25/36}
  \exp\!\left(3\,\zeta(3)^{1/3}\left(\frac{n}{2}\right)^{2/3} + \zeta'(-1)\right).$$

Reference: E. M. Wright, *Asymptotic partition formulae I. Plane partitions*,
The Quarterly Journal of Mathematics (Oxford Series) **2** (1931), 177–189. -/
theorem wright_planePartition_asymptotic :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card {π : PlanePartition // π.volume = n} : ℝ) / wrightAsymptotic n)
      Filter.atTop (nhds 1) := by
  have hprod := tendsto_natCard_div_saddleProxy.mul tendsto_saddleProxy_div_wrightAsymptotic
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have ht : 0 < saddleT n := saddleT_pos hn
  have hD2 : 0 < macMahonD2 (saddleT n) := macMahonD2_pos ht
  have hA_ne : Real.exp ((n : ℝ) * saddleT n + macMahonLogReal (saddleT n)) /
      Real.sqrt (2 * Real.pi * macMahonD2 (saddleT n)) ≠ 0 := by positivity
  exact div_mul_div_cancel₀ hA_ne

/-- Equivalence formulation $pp(n) \sim W(n)$ (`Asymptotics.IsEquivalent`) of Wright's asymptotic
formula for plane partitions. -/
theorem isEquivalent_natCard_volume_wrightAsymptotic :
    (fun n : ℕ ↦ (Nat.card {π : PlanePartition // π.volume = n} : ℝ)) ~[Filter.atTop]
      wrightAsymptotic := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr wright_planePartition_asymptotic
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (wrightAsymptotic_pos hn).ne'

end PlanePartition
