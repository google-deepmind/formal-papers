module

public import PaperLib.Statistics.TimeSeries.MMixing
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import PaperLib.Statistics.TimeSeries.MMixingMoments

/-!
# Radix Block Induction and $O(\sqrt{M})$ Partial-Sum $L^q$ Bounds for $M_p$-Mixing

This module establishes shift-invariance of integer-interval partial sums and proves the uniform
$O(\sqrt{M})$ partial-sum $L^q(\mu)$ moment bound ($q = \min(p, 3)$) for centered two-sided
strictly stationary $M_p$-mixing processes ($p > 2$) with polynomial approximation rate
$\varrho_m = O(m^{-A})$ ($A > 1$) via Rosenthal's inequality and an $R$-ary radix block induction,
together with its arbitrary-origin interval corollary and a nontrivial causal AR(1) witness.

## Main declarations

- `ProbabilityTheory.IsIntStationary.identDistrib_sum_Icc_add`,
  `ProbabilityTheory.IsIntStationary.eLpNorm_sum_Icc_add_eq`,
  `ProbabilityTheory.IsIntStationary.identDistrib_sum_Icc_range`: distributional and $L^p$-norm
  translation invariance of partial sums over integer intervals `Finset.Icc (a + 1) (a + L)` and
  `Finset.range n`.
- `ProbabilityTheory.IsIntStationary.exists_eLpNorm_sum_Icc_le_mul_sqrt_of_isMMixingWith`: uniform
  $O(\sqrt{M})$ bound $\|\sum_{t = 1}^{M} X_t\|_{L^q(\mu)} \le C \sqrt{M}$ ($q = \min(p, 3)$,
  $M \ge 1$) for centered strictly stationary $M_p$-mixing processes ($p > 2$, $A > 1$).
- `ProbabilityTheory.IsIntStationary.exists_eLpNorm_sum_Icc_add_le_mul_sqrt`: uniform shift
  corollary $\|\sum_{t = a + 1}^{a + L} X_t\|_{L^q(\mu)} \le C \sqrt{L}$ across all origins
  $a \in \mathbb{Z}$ and lengths $L \ge 1$.
- `ProbabilityTheory.exists_nontrivial_mMixing_block_bound_witness`: concrete causal AR(1) witness
  on a `[Nontrivial]` probability space with strictly positive variance satisfying the uniform
  shifted $L^3(\mu)$ partial-sum bound.

## References

* Nadezhda Gribkova, Mengqi Wang, Ričardas Zitikis, *Fundamentals of non-parametric statistical
  inference for integrated quantiles*, arXiv:2501.17722 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Real Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Integer Interval Partitions and Shift-Invariance of Partial Sums -/

section IntervalShiftInvariance

private lemma sum_Icc_blocks_add_rem {M : Type*} [AddCommMonoid M] (f : ℤ → M)
    (d Q rem : ℕ) (hQ : 0 < Q) :
    ∑ t ∈ Finset.Icc (1 : ℤ) (((d * Q + rem : ℕ) : ℤ)), f t =
      (∑ j ∈ Finset.range d,
        ∑ t ∈ Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) (((j : ℤ) + 1) * (Q : ℤ)), f t) +
        ∑ t ∈ Finset.Icc ((d : ℤ) * (Q : ℤ) + 1) ((d : ℤ) * (Q : ℤ) + (rem : ℤ)), f t := by
  have hdisj_d : ∀ i ∈ Finset.range d, ∀ j ∈ Finset.range d, i ≠ j →
      Disjoint (Finset.Icc ((i : ℤ) * (Q : ℤ) + 1) (((i : ℤ) + 1) * (Q : ℤ)))
        (Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) (((j : ℤ) + 1) * (Q : ℤ))) := fun i _ j _ hij ↦ by
    rw [Finset.disjoint_left]; intro t hti htj; simp only [Finset.mem_Icc] at hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i : ℤ) + 1) ≤ (j : ℤ) := by exact_mod_cast hlt
      nlinarith
    · have : ((j : ℤ) + 1) ≤ (i : ℤ) := by exact_mod_cast hgt
      nlinarith
  have hU_eq : (Finset.range d).biUnion (fun j ↦
      Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) (((j : ℤ) + 1) * (Q : ℤ))) =
      Finset.Icc (1 : ℤ) ((d : ℤ) * (Q : ℤ)) := by
    ext t; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
    refine ⟨fun ⟨j, hj, _, _⟩ ↦
      ⟨by nlinarith [Nat.cast_nonneg (α := ℤ) j, Nat.cast_nonneg (α := ℤ) Q],
       by have : ((j : ℤ) + 1) ≤ (d : ℤ) := by exact_mod_cast hj
          nlinarith [Nat.cast_nonneg (α := ℤ) Q]⟩, fun ⟨ht1, htdQ⟩ ↦ ?_⟩
    have hQz : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
    let k := ((t - 1) / (Q : ℤ)).toNat
    have hk_coe : (k : ℤ) = (t - 1) / (Q : ℤ) :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hQz.le)
    have hk_lt : k < d := by
      have : (t - 1) / (Q : ℤ) < (d : ℤ) := by rw [Int.ediv_lt_iff_lt_mul hQz]; omega
      omega
    exact ⟨k, hk_lt, by rw [hk_coe]; linarith [Int.ediv_mul_le (t - 1) hQz.ne'],
      by rw [hk_coe, add_mul, one_mul]; linarith [Int.lt_ediv_add_one_mul_self (t - 1) hQz]⟩
  rw [← Finset.sum_biUnion hdisj_d, hU_eq]
  have hdisj_rem : Disjoint (Finset.Icc (1 : ℤ) ((d : ℤ) * (Q : ℤ)))
      (Finset.Icc ((d : ℤ) * (Q : ℤ) + 1) ((d : ℤ) * (Q : ℤ) + (rem : ℤ))) := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc (1 : ℤ) ((d : ℤ) * (Q : ℤ)) ∪
      Finset.Icc ((d : ℤ) * (Q : ℤ) + 1) ((d : ℤ) * (Q : ℤ) + (rem : ℤ)) =
      Finset.Icc (1 : ℤ) (((d * Q + rem : ℕ) : ℤ)) := by
    ext t; simp only [Finset.mem_union, Finset.mem_Icc]
    have := mul_nonneg (Nat.cast_nonneg (α := ℤ) d) (Nat.cast_nonneg (α := ℤ) Q)
    have := Nat.cast_nonneg (α := ℤ) rem; push_cast; omega
  rw [← Finset.sum_union hdisj_rem, hunion]

/-- For a two-sided strictly stationary real-valued process, the partial sum over
`Finset.Icc (a + 1) (a + L)` has the same distribution as the partial sum over `Finset.Icc 1 L`. -/
theorem IsIntStationary.identDistrib_sum_Icc_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℤ → Ω → ℝ} (hX : IsIntStationary X μ) (a : ℤ) (L : ℕ) :
    IdentDistrib (fun ω ↦ ∑ t ∈ Finset.Icc (a + 1) (a + (L : ℤ)), X t ω)
      (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (L : ℤ), X t ω) μ μ := by
  let G : (ℤ → ℝ) → ℝ := fun x ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (L : ℤ), x t
  have hG_meas : Measurable G := Finset.measurable_sum _ fun t _ ↦ measurable_pi_apply t
  have hL : (fun ω ↦ ∑ t ∈ Finset.Icc (a + 1) (a + (L : ℤ)), X t ω) =
      G ∘ fun ω (t : ℤ) ↦ X (t + a) ω := by
    ext ω; dsimp only [Function.comp_apply, G]
    exact Finset.sum_bij (fun t _ ↦ t - a)
      (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
      (fun _ _ _ _ h ↦ by linarith)
      (fun u hu ↦ ⟨u + a, by simp only [Finset.mem_Icc] at hu ⊢; omega, by ring⟩)
      (fun _ _ ↦ by congr 1; ring)
  have hR : (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (L : ℤ), X t ω) =
      G ∘ fun ω (t : ℤ) ↦ X t ω := rfl
  refine ⟨by rw [hL]; exact hG_meas.comp_aemeasurable (hX.shift a).aemeasurable_path,
    hG_meas.comp_aemeasurable hX.aemeasurable_path, ?_⟩
  rw [hL, hR, ← AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable
      (hX.shift a).aemeasurable_path,
    ← AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable hX.aemeasurable_path,
    hX.map_shift_eq a]

/-- Translation invariance of the `eLpNorm` of block sums over `Finset.Icc (a + 1) (a + L)` for a
strictly stationary process. -/
theorem IsIntStationary.eLpNorm_sum_Icc_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℤ → Ω → ℝ} (hX : IsIntStationary X μ) (p : ℝ≥0∞) (a : ℤ) (L : ℕ) :
    eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (a + 1) (a + (L : ℤ)), X t ω) p μ =
      eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (L : ℤ), X t ω) p μ :=
  (hX.identDistrib_sum_Icc_add a L).eLpNorm_eq p

/-- For a two-sided strictly stationary real-valued process, the partial sum over `Finset.Icc 1 n`
has the same distribution as the partial sum over `Finset.range n`. -/
theorem IsIntStationary.identDistrib_sum_Icc_range {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℤ → Ω → ℝ} (hX : IsIntStationary X μ) (n : ℕ) :
    IdentDistrib (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), X t ω)
      (fun ω ↦ ∑ k ∈ Finset.range n, X (k : ℤ) ω) μ μ := by
  let G : (ℤ → ℝ) → ℝ := fun x ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), x t
  have hG_meas : Measurable G := Finset.measurable_sum _ fun t _ ↦ measurable_pi_apply t
  have hL : (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), X t ω) =
      G ∘ fun ω (t : ℤ) ↦ X t ω := rfl
  have hR : (fun ω ↦ ∑ k ∈ Finset.range n, X (k : ℤ) ω) =
      G ∘ fun ω (t : ℤ) ↦ X (t + (-1)) ω := by
    ext ω; dsimp only [Function.comp_apply, G]
    exact Finset.sum_bij (fun k _ ↦ (k : ℤ) + 1)
      (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega) (fun t ht ↦ ⟨(t - 1).toNat,
        by simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega,
        by simp only [Finset.mem_Icc] at ht; omega⟩) (fun _ _ ↦ by congr 1; ring)
  refine ⟨hG_meas.comp_aemeasurable hX.aemeasurable_path,
    by rw [hR]; exact hG_meas.comp_aemeasurable (hX.shift (-1)).aemeasurable_path, ?_⟩
  rw [hL, hR, ← AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable hX.aemeasurable_path,
    ← AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable
      (hX.shift (-1)).aemeasurable_path,
    hX.map_shift_eq (-1)]

end IntervalShiftInvariance

/-! ### 2. $R$-ary Radix Block Induction and $O(\sqrt{M})$ Partial-Sum $L^q$ Bound -/

section RadixBlockBound

private lemma sqrt_nat_pow_eq (R s : ℕ) : √(((R ^ s : ℕ) : ℝ)) = (√(R : ℝ)) ^ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg R), ih, pow_succ']

private lemma rpow_half_mul_varrho_le {A C₀ : ℝ} {ϱ : ℕ → ℝ} (hA : 1 < A) (hC₀_nn : 0 ≤ C₀)
    (hC₀ : ∀ m : ℕ, 1 ≤ m → ϱ m ≤ C₀ * (m : ℝ) ^ (-A)) {N : ℕ} (hN : 16 ≤ N) :
    let θ := (1 + A) / (4 * A); let l := Nat.floor ((N : ℝ) ^ θ)
    1 ≤ l ∧ l < N ∧ (l : ℝ) ≤ √(N : ℝ) ∧ (N : ℝ) ^ (1 / 2 : ℝ) * ϱ l ≤ C₀ * (2 : ℝ) ^ A := by
  intro θ l; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt_half : θ < 1 / 2 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hθA_gt_half : 1 / 2 < θ * A := by
    dsimp only [θ]
    have : (1 + A) / (4 * A) * A = (1 + A) / 4 := by field_simp [show A ≠ 0 by linarith]
    linarith
  have hl_ge1 : 1 ≤ l := Nat.le_floor (by
    exact_mod_cast Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hθ_pos.le)
  have hl_le_rpow : (l : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hpow_le_half : (N : ℝ) ^ θ ≤ √(N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hθ_lt_half.le
  have hsqrt_le_quarter : √(N : ℝ) ≤ (N : ℝ) / 4 := by
    have h16 : (4 : ℝ) = √(16 : ℝ) := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have h4 : (4 : ℝ) ≤ √(N : ℝ) := h16 ▸ Real.sqrt_le_sqrt (by exact_mod_cast hN)
    nlinarith [Real.sq_sqrt hN_pos.le]
  have hl_lt_N : l < N := by exact_mod_cast (by linarith : (l : ℝ) < (N : ℝ))
  have hrpow_le_2l : (N : ℝ) ^ θ ≤ 2 * (l : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ θ)
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge1
    linarith
  have h2 : (l : ℝ) ^ (-A) ≤ (2 : ℝ) ^ A * (N : ℝ) ^ (-(θ * A)) := by
    have h2a : (l : ℝ) ^ (-A) ≤ ((N : ℝ) ^ θ / 2) ^ (-A) := by
      rw [Real.rpow_neg (Nat.cast_nonneg l), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) A)
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
    refine h2a.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      ← Real.rpow_mul hN_pos.le, mul_neg, mul_comm]
  have h4 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(θ * A)) ≤ 1 := by
    have hexp : 1 / 2 - θ * A ≤ 0 := by linarith
    calc (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(θ * A))
        = (N : ℝ) ^ ((1 / 2 : ℝ) - θ * A) := by rw [← Real.rpow_add hN_pos, ← sub_eq_add_neg]
      _ ≤ (N : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp
      _ = 1 := Real.rpow_zero (N : ℝ)
  refine ⟨hl_ge1, hl_lt_N, hl_le_rpow.trans hpow_le_half, ?_⟩
  calc (N : ℝ) ^ (1 / 2 : ℝ) * ϱ l
      ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (C₀ * (l : ℝ) ^ (-A)) :=
        mul_le_mul_of_nonneg_left (hC₀ l hl_ge1) (Real.rpow_nonneg hN_pos.le _)
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (C₀ * ((2 : ℝ) ^ A * (N : ℝ) ^ (-(θ * A)))) := by gcongr
    _ = C₀ * (2 : ℝ) ^ A * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(θ * A))) := by ring
    _ ≤ C₀ * (2 : ℝ) ^ A * 1 := by gcongr
    _ = C₀ * (2 : ℝ) ^ A := mul_one _

private lemma mMixing_block_sum_split {Ω : Type*} (X : ℤ → Ω → ℝ) (R N l : ℕ)
    (hl_lt_N : l < N) :
    let I_fin (j : Fin R) :=
      Finset.Icc ((j.val : ℤ) * (N : ℤ) + 1) (((j.val : ℤ) + 1) * (N : ℤ) - (l : ℤ))
    let G_fin (j : Fin R) :=
      Finset.Icc (((j.val : ℤ) + 1) * (N : ℤ) - (l : ℤ) + 1) (((j.val : ℤ) + 1) * (N : ℤ))
    ∀ ω : Ω, ∑ t ∈ Finset.Icc (1 : ℤ) (((R * N : ℕ) : ℤ)), X t ω =
      (∑ j : Fin R, ∑ t ∈ I_fin j, X t ω) + ∑ j : Fin R, ∑ t ∈ G_fin j, X t ω := by
  intro I_fin G_fin ω
  rw [show R * N = R * N + 0 by omega, sum_Icc_blocks_add_rem (fun t ↦ X t ω) R N 0 (by omega),
    Finset.Icc_eq_empty (by omega : ¬ (R : ℤ) * (N : ℤ) + 1 ≤ (R : ℤ) * (N : ℤ) + ((0 : ℕ) : ℤ)),
    Finset.sum_empty, add_zero, ← Finset.sum_attach (Finset.range R)]
  have hbij : ∑ x ∈ (Finset.range R).attach,
      ∑ t ∈ Finset.Icc ((x.val : ℤ) * (N : ℤ) + 1) (((x.val : ℤ) + 1) * (N : ℤ)), X t ω =
      ∑ j : Fin R,
        ∑ t ∈ Finset.Icc ((j.val : ℤ) * (N : ℤ) + 1) (((j.val : ℤ) + 1) * (N : ℤ)), X t ω :=
    Finset.sum_bij (fun x _ ↦ ⟨x.val, Finset.mem_range.mp x.property⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, Finset.mem_range.mpr j.isLt⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdisj : Disjoint (I_fin j) (G_fin j) := by
    rw [Finset.disjoint_left]; intro t htI htG
    simp only [I_fin, G_fin, Finset.mem_Icc] at htI htG; omega
  have hunion : I_fin j ∪ G_fin j =
      Finset.Icc ((j.val : ℤ) * (N : ℤ) + 1) (((j.val : ℤ) + 1) * (N : ℤ)) := by
    ext t; simp only [Finset.mem_union, I_fin, G_fin, Finset.mem_Icc]
    have : (l : ℤ) ≤ (N : ℤ) := by exact_mod_cast hl_lt_N.le
    have : (0 : ℤ) ≤ (l : ℤ) := Nat.cast_nonneg l
    have : (j.val : ℤ) * (N : ℤ) + 1 ≤ ((j.val : ℤ) + 1) * (N : ℤ) - (l : ℤ) + 1 := by nlinarith
    omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma mMixing_block_sum_unscaled_le.{u} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ}
    {q A C₀ C_Ros : ℝ} {R N l : ℕ}
    (hX : IsIntStationary X μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hfam : IsMMixingFamily q X μ Ψ ϱ) (hq_gt2 : 2 < q) (hA : 1 < A)
    (hC₀ : ∀ m : ℕ, 1 ≤ m → ϱ m ≤ C₀ * (m : ℝ) ^ (-A))
    (hCRos_pos : 0 < C_Ros)
    (hRos : ∀ (Y : Fin R → Ω → ℝ), iIndepFun Y μ →
      (∀ i ∈ (Finset.univ : Finset (Fin R)), ∫ ω, Y i ω ∂μ = 0) →
      (∀ i ∈ (Finset.univ : Finset (Fin R)), MemLp (Y i) (ENNReal.ofReal q) μ) →
      ∫ ω, |∑ i : Fin R, Y i ω| ^ q ∂μ ≤
        C_Ros * ((∑ i : Fin R, ∫ ω, Y i ω ^ 2 ∂μ) ^ (q / 2) + ∑ i : Fin R, ∫ ω, |Y i ω| ^ q ∂μ))
    (hR_pos : 0 < R) (hl_ge1 : 1 ≤ l) (hl_lt_N : l < N) :
    let Scov := ∑' h : ℤ, |autocovariance X μ h|
    let Mq := (eLpNorm (X 0) (ENNReal.ofReal q) μ).toReal
    let b₂ := √Scov * √(N : ℝ) + 2 * (N : ℝ) * ϱ l
    let bq := (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
      (ENNReal.ofReal q) μ).toReal + (l : ℝ) * Mq + 2 * (N : ℝ) * ϱ l
    (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (((R * N : ℕ) : ℤ)), X t ω)
        (ENNReal.ofReal q) μ).toReal ≤
      C_Ros ^ (1 / q) * ((R : ℝ) ^ (1 / 2 : ℝ) * b₂ + (R : ℝ) ^ (1 / q) * bq) +
        2 * (R : ℝ) * (N : ℝ) * ϱ l + (R : ℝ) * (l : ℝ) * Mq := by
  intro Scov Mq b₂ bq
  have hq_pos : 0 < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2_le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq_gt2.le
  have hScov_nn : 0 ≤ Scov := tsum_nonneg fun _ ↦ abs_nonneg _
  have hR_real_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  have hL2_sum := hX.integral_sum_sq_le_of_isMMixingWith hmean ⟨Ψ, hfam⟩ hq_gt2.le hA
    (Asymptotics.IsBigO.of_bound C₀ <| (eventually_ge_atTop 1).mono fun m hm ↦ by
      rw [Real.norm_of_nonneg (hfam.rate_nonneg hm),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]; exact hC₀ m hm)
  have hcast_sub : ((N - l : ℕ) : ℤ) = (N : ℤ) - (l : ℤ) := Nat.cast_sub hl_lt_N.le
  let I (j : Fin R) := Set.Icc ((j.val : ℤ) * (N : ℤ) + 1) (((j.val : ℤ) + 1) * (N : ℤ) - (l : ℤ))
  let I_fin (j : Fin R) :=
    Finset.Icc ((j.val : ℤ) * (N : ℤ) + 1) (((j.val : ℤ) + 1) * (N : ℤ) - (l : ℤ))
  let G_fin (j : Fin R) :=
    Finset.Icc (((j.val : ℤ) + 1) * (N : ℤ) - (l : ℤ) + 1) (((j.val : ℤ) + 1) * (N : ℤ))
  have hI_conn : ∀ j : Fin R, (I j).Finite ∧ (I j).OrdConnected := fun _ ↦
    ⟨Set.finite_Icc _ _, Set.ordConnected_Icc⟩
  have hI_card : ∀ j : Fin R, (I_fin j).card = N - l := fun j ↦ by
    dsimp only [I_fin]; rw [Int.card_Icc]
    rw [show (((j.val : ℤ) + 1) * (N : ℤ) - (l : ℤ)) + 1 - ((j.val : ℤ) * (N : ℤ) + 1) =
      ((N - l : ℕ) : ℤ) by rw [hcast_sub]; ring, Int.toNat_natCast]
  have hG_card : ∀ j : Fin R, (G_fin j).card = l := fun j ↦ by
    dsimp only [G_fin]; rw [Int.card_Icc]
    rw [show ((j.val : ℤ) + 1) * (N : ℤ) + 1 - (((j.val : ℤ) + 1) * (N : ℤ) - (l : ℤ) + 1) =
      (l : ℤ) by ring, Int.toNat_natCast]
  have hsep : Pairwise (fun i j : Fin R ↦ ((max l l : ℕ) : ℕ∞) < intSetDist (I i) (I j)) := by
    intro i j hij; rw [coe_lt_intSetDist_iff, max_self]; intro a ha b hb
    simp only [I, Set.mem_Icc] at ha hb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : ((i.val : ℤ) + 1) ≤ (j.val : ℤ) := by exact_mod_cast hlt
      have : (l : ℤ) < b - a := by nlinarith [ha.2, hb.1]
      rw [← Int.natAbs_neg, neg_sub]; omega
    · have : ((j.val : ℤ) + 1) ≤ (i.val : ℤ) := by exact_mod_cast hgt
      have : (l : ℤ) < a - b := by nlinarith [ha.1, hb.2]
      omega
  have hsum_split := mMixing_block_sum_split X R N l hl_lt_N
  let cΨ (t : ℤ) (ω : Ω) := Ψ l t ω - ∫ ω', Ψ l t ω' ∂μ
  let eΨ (t : ℤ) (ω : Ω) := X t ω - cΨ t ω
  let U : Fin R → Ω → ℝ := fun j ω ↦ ∑ t ∈ I_fin j, cΨ t ω
  let Err : Fin R → Ω → ℝ := fun j ω ↦ ∑ t ∈ I_fin j, eΨ t ω
  have hcΨ_Lp : ∀ t : ℤ, MemLp (cΨ t) (ENNReal.ofReal q) μ := fun t ↦
    (hfam.memLp_approx hl_ge1 t).sub (memLp_const _)
  have heΨ_Lp : ∀ t : ℤ, MemLp (eΨ t) (ENNReal.ofReal q) μ := fun t ↦
    (hfam.memLp_process t).sub (hcΨ_Lp t)
  have hU_memLp : ∀ j : Fin R, MemLp (U j) (ENNReal.ofReal q) μ := fun j ↦
    memLp_finsetSum (I_fin j) fun t _ ↦ hcΨ_Lp t
  have hErr_memLp : ∀ j : Fin R, MemLp (Err j) (ENNReal.ofReal q) μ := fun j ↦
    memLp_finsetSum (I_fin j) fun t _ ↦ heΨ_Lp t
  have hU_mean : ∀ j : Fin R, ∫ ω, U j ω ∂μ = 0 := fun j ↦ by
    dsimp only [U]; rw [integral_finsetSum (I_fin j) fun t _ ↦ (hcΨ_Lp t).integrable hq1]
    exact Finset.sum_eq_zero fun t _ ↦ by
      dsimp only [cΨ]; rw [integral_sub ((hfam.memLp_approx hl_ge1 t).integrable hq1)
        (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hU_indep : iIndepFun U μ := by
    have hind := hfam.iIndepFun_sum_blocks_sub_integral I (fun _ ↦ l) hI_conn (fun _ ↦ hl_ge1) hsep
    rwa [show (fun j ω ↦ ∑ t ∈ (hI_conn j).1.toFinset, cΨ t ω) = U by
      ext j ω; simp only [U, I_fin]; congr 1; ext t; simp [I]] at hind
  have hErr_bound : ∀ j : Fin R,
      (eLpNorm (Err j) (ENNReal.ofReal q) μ).toReal ≤ 2 * (N : ℝ) * ϱ l := fun j ↦ by
    have h2 := (eLpNorm_toReal_finsetSum_le hq1 (I_fin j) (F := eΨ) fun t _ ↦ heΨ_Lp t).trans
      (Finset.sum_le_sum fun t _ ↦
        hfam.eLpNorm_toReal_sub_centered_approx_le hl_ge1 t ((hX.integral_eq t).trans hmean))
    rw [Finset.sum_const, hI_card j, nsmul_eq_mul] at h2
    have hsub_le : ((N - l : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N l)
    exact h2.trans ((mul_le_mul_of_nonneg_right hsub_le
      (mul_nonneg zero_le_two (hfam.rate_nonneg hl_ge1))).trans_eq (by ring))
  have hX_norm : ∀ t : ℤ, (eLpNorm (X t) (ENNReal.ofReal q) μ).toReal = Mq := fun t ↦
    congrArg ENNReal.toReal ((hX.identDistrib_coord t).eLpNorm_eq (ENNReal.ofReal q))
  have hIX_bound : ∀ j : Fin R,
      (eLpNorm (fun ω ↦ ∑ t ∈ I_fin j, X t ω) (ENNReal.ofReal q) μ).toReal ≤
        (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω) (ENNReal.ofReal q) μ).toReal +
          (l : ℝ) * Mq := fun j ↦ by
    rw [show I_fin j = Finset.Icc (((j.val : ℤ) * (N : ℤ)) + 1)
          (((j.val : ℤ) * (N : ℤ)) + ((N - l : ℕ) : ℤ)) by
        dsimp only [I_fin]; congr 1; rw [hcast_sub]; ring,
      congrArg ENNReal.toReal
        (hX.eLpNorm_sum_Icc_add_eq (ENNReal.ofReal q) ((j.val : ℤ) * (N : ℤ)) (N - l))]
    let S_main := Finset.Icc (1 : ℤ) (N : ℤ)
    let S_tail := Finset.Icc (((N - l : ℕ) : ℤ) + 1) (N : ℤ)
    have hdiff_I : (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) ((N - l : ℕ) : ℤ), X t ω) =
        fun ω ↦ (∑ t ∈ S_main, X t ω) - ∑ t ∈ S_tail, X t ω := by
      ext ω
      have hdisj : Disjoint (Finset.Icc (1 : ℤ) ((N - l : ℕ) : ℤ)) S_tail := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [S_tail, Finset.mem_Icc] at h1 h2; omega
      rw [← show Finset.Icc (1 : ℤ) ((N - l : ℕ) : ℤ) ∪ S_tail = S_main by
          ext t; simp only [S_main, S_tail, Finset.mem_union, Finset.mem_Icc]; omega,
        Finset.sum_union hdisj, add_sub_cancel_right]
    rw [hdiff_I]
    have htri := eLpNorm_toReal_sub_le hq1
      (memLp_finsetSum S_main fun t _ ↦ hfam.memLp_process t)
      (memLp_finsetSum S_tail fun t _ ↦ hfam.memLp_process t)
    have htail_le : (eLpNorm (fun ω ↦ ∑ t ∈ S_tail, X t ω) (ENNReal.ofReal q) μ).toReal ≤
        (l : ℝ) * Mq := by
      have h1 := eLpNorm_toReal_finsetSum_le hq1 S_tail fun t _ ↦ hfam.memLp_process t
      simp_rw [hX_norm, Finset.sum_const, S_tail, Int.card_Icc, nsmul_eq_mul] at h1
      refine h1.trans_eq ?_; congr 1
      rw [hcast_sub, show ((N : ℤ) + 1 - ((N : ℤ) - (l : ℤ) + 1)) = (l : ℤ) by ring,
        Int.toNat_natCast]
    linarith
  have hU_L2 : ∀ j : Fin R, ∫ ω, U j ω ^ 2 ∂μ ≤ b₂ ^ 2 := fun j ↦ by
    have hIX_Lp2 :=
      (memLp_finsetSum (I_fin j) fun t _ ↦ hfam.memLp_process t).mono_exponent h2_le_q
    have hL2_j : ∫ ω, (∑ t ∈ I_fin j, X t ω) ^ 2 ∂μ ≤ Scov * (N : ℝ) :=
      (hL2_sum (I_fin j)).trans (by
        rw [hI_card j]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le N l)) hScov_nn)
    have hIX2 : (eLpNorm (fun ω ↦ ∑ t ∈ I_fin j, X t ω) 2 μ).toReal ≤ √Scov * √(N : ℝ) := by
      rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hIX_Lp2]
      exact (Real.sqrt_le_sqrt hL2_j).trans_eq (Real.sqrt_mul hScov_nn (N : ℝ))
    have hErr2 := (ENNReal.toReal_mono (hErr_memLp j).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le h2_le_q)).trans (hErr_bound j)
    have hU2_le : (eLpNorm (U j) 2 μ).toReal ≤ b₂ := by
      rw [show U j = fun ω ↦ (∑ t ∈ I_fin j, X t ω) - Err j ω by
        ext ω; dsimp only [U, Err, eΨ]; simp [Finset.sum_sub_distrib]]
      dsimp only [b₂]
      linarith [eLpNorm_toReal_sub_le one_le_two hIX_Lp2 ((hErr_memLp j).mono_exponent h2_le_q)]
    rw [integral_sq_eq_eLpNorm_two_toReal_sq ((hU_memLp j).mono_exponent h2_le_q)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hU2_le 2
  have hU_Lq : ∀ j : Fin R, (eLpNorm (U j) (ENNReal.ofReal q) μ).toReal ≤ bq := fun j ↦ by
    rw [show U j = fun ω ↦ (∑ t ∈ I_fin j, X t ω) - Err j ω by
      ext ω; dsimp only [U, Err, eΨ]; simp [Finset.sum_sub_distrib]]
    have := eLpNorm_toReal_sub_le hq1
      (memLp_finsetSum (I_fin j) fun t _ ↦ hfam.memLp_process t) (hErr_memLp j)
    dsimp only [bq]; linarith [hIX_bound j, hErr_bound j]
  have hb₂_nn : 0 ≤ b₂ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (hfam.rate_nonneg hl_ge1))
  have hbq_nn : 0 ≤ bq := add_nonneg (add_nonneg ENNReal.toReal_nonneg (by positivity))
    (mul_nonneg (by positivity) (hfam.rate_nonneg hl_ge1))
  have hU_sum_bound : (eLpNorm (fun ω ↦ ∑ j : Fin R, U j ω) (ENNReal.ofReal q) μ).toReal ≤
      C_Ros ^ (1 / q) * ((R : ℝ) ^ (1 / 2 : ℝ) * b₂ + (R : ℝ) ^ (1 / q) * bq) := by
    have hsum_U_L2 :
        (∑ j : Fin R, ∫ ω, U j ω ^ 2 ∂μ) ^ (q / 2) ≤ ((R : ℝ) ^ (1 / 2 : ℝ) * b₂) ^ q := by
      have h1 : ∑ j : Fin R, ∫ ω, U j ω ^ 2 ∂μ ≤ (R : ℝ) * b₂ ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin R))) fun j _ ↦ hU_L2 j
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        h1 (div_nonneg hq_pos.le zero_le_two)).trans_eq ?_
      rw [Real.mul_rpow hR_real_pos.le (sq_nonneg b₂),
        Real.mul_rpow (Real.rpow_nonneg hR_real_pos.le _) hb₂_nn,
        ← Real.rpow_mul hR_real_pos.le, ← Real.rpow_natCast b₂ 2, ← Real.rpow_mul hb₂_nn]
      congr 1 <;> congr 1 <;> ring
    have hsum_U_Lq : ∑ j : Fin R, ∫ ω, |U j ω| ^ q ∂μ ≤ ((R : ℝ) ^ (1 / q) * bq) ^ q := by
      have h1 : ∑ j : Fin R, ∫ ω, |U j ω| ^ q ∂μ ≤ ∑ _j : Fin R, bq ^ q :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [integral_rpow_eq_eLpNorm_toReal_rpow hq_pos (hU_memLp j)]
          exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hU_Lq j) hq_pos.le
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hR_real_pos.le _) hbq_nn, ← Real.rpow_mul hR_real_pos.le,
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hadd_le := Real.add_rpow_le_rpow_add
      (mul_nonneg (Real.rpow_nonneg hR_real_pos.le (1 / 2 : ℝ)) hb₂_nn)
      (mul_nonneg (Real.rpow_nonneg hR_real_pos.le (1 / q)) hbq_nn) (by linarith : 1 ≤ q)
    have hcomb : ((eLpNorm (fun ω ↦ ∑ j : Fin R, U j ω) (ENNReal.ofReal q) μ).toReal) ^ q ≤
        (C_Ros ^ (1 / q) * ((R : ℝ) ^ (1 / 2 : ℝ) * b₂ + (R : ℝ) ^ (1 / q) * bq)) ^ q := by
      rw [← integral_rpow_eq_eLpNorm_toReal_rpow hq_pos
        (memLp_finsetSum Finset.univ fun j _ ↦ hU_memLp j)]
      refine ((hRos U hU_indep (fun j _ ↦ hU_mean j) (fun j _ ↦ hU_memLp j)).trans
        (mul_le_mul_of_nonneg_left ((add_le_add hsum_U_L2 hsum_U_Lq).trans hadd_le)
          hCRos_pos.le)).trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hCRos_pos.le _) (by positivity),
        ← Real.rpow_mul hCRos_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hback := Real.rpow_le_rpow
      (Real.rpow_nonneg ENNReal.toReal_nonneg q) hcomb (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hback
  have hErr_sum_bound : (eLpNorm (fun ω ↦ ∑ j : Fin R, Err j ω) (ENNReal.ofReal q) μ).toReal ≤
      2 * (R : ℝ) * (N : ℝ) * ϱ l := by
    have h2 := (eLpNorm_toReal_finsetSum_le hq1 Finset.univ fun j _ ↦ hErr_memLp j).trans
      (Finset.sum_le_sum fun j _ ↦ hErr_bound j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2; linarith
  have hGap_sum_bound :
      (eLpNorm (fun ω ↦ ∑ j : Fin R, ∑ t ∈ G_fin j, X t ω) (ENNReal.ofReal q) μ).toReal ≤
        (R : ℝ) * (l : ℝ) * Mq := by
    have h3 := (eLpNorm_toReal_finsetSum_le hq1 Finset.univ
      (F := fun j ω ↦ ∑ t ∈ G_fin j, X t ω) fun j _ ↦
        memLp_finsetSum (G_fin j) fun t _ ↦ hfam.memLp_process t).trans
      (Finset.sum_le_sum fun j _ ↦ by
        have h := eLpNorm_toReal_finsetSum_le hq1 (G_fin j) fun t _ ↦ hfam.memLp_process t
        simp_rw [hX_norm, Finset.sum_const, hG_card j, nsmul_eq_mul] at h; exact h)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3; linarith
  have htotal_eq : (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (((R * N : ℕ) : ℤ)), X t ω) =
      fun ω ↦ ((∑ j : Fin R, U j ω) + ∑ j : Fin R, Err j ω) +
        ∑ j : Fin R, ∑ t ∈ G_fin j, X t ω := by
    ext ω; rw [hsum_split ω]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [U, Err, cΨ, eΨ]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htotal_eq]
  have hLpU := memLp_finsetSum Finset.univ fun j _ ↦ hU_memLp j
  have hLpE := memLp_finsetSum Finset.univ fun j _ ↦ hErr_memLp j
  have hLpUE : MemLp (fun ω ↦ (∑ j : Fin R, U j ω) + ∑ j : Fin R, Err j ω)
      (ENNReal.ofReal q) μ := hLpU.add hLpE
  have hLpG := memLp_finsetSum Finset.univ fun j _ ↦
    memLp_finsetSum (G_fin j) fun t _ ↦ hfam.memLp_process t
  have htri1 := eLpNorm_toReal_add_le (f := fun ω ↦ (∑ j : Fin R, U j ω) + ∑ j : Fin R, Err j ω)
    (g := fun ω ↦ ∑ j : Fin R, ∑ t ∈ G_fin j, X t ω) hq1 hLpUE hLpG
  have htri2 := eLpNorm_toReal_add_le (f := fun ω ↦ ∑ j : Fin R, U j ω)
    (g := fun ω ↦ ∑ j : Fin R, Err j ω) hq1 hLpU hLpE
  linarith

private lemma mMixing_block_power_step.{u} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ}
    {q A C₀ C_Ros : ℝ} {R : ℕ}
    (hX : IsIntStationary X μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hfam : IsMMixingFamily q X μ Ψ ϱ) (hq_gt2 : 2 < q) (hA : 1 < A)
    (hC₀_nn : 0 ≤ C₀) (hC₀ : ∀ m : ℕ, 1 ≤ m → ϱ m ≤ C₀ * (m : ℝ) ^ (-A))
    (hCRos_pos : 0 < C_Ros)
    (hRos : ∀ (Y : Fin R → Ω → ℝ), iIndepFun Y μ →
      (∀ i ∈ (Finset.univ : Finset (Fin R)), ∫ ω, Y i ω ∂μ = 0) →
      (∀ i ∈ (Finset.univ : Finset (Fin R)), MemLp (Y i) (ENNReal.ofReal q) μ) →
      ∫ ω, |∑ i : Fin R, Y i ω| ^ q ∂μ ≤
        C_Ros * ((∑ i : Fin R, ∫ ω, Y i ω ^ 2 ∂μ) ^ (q / 2) + ∑ i : Fin R, ∫ ω, |Y i ω| ^ q ∂μ))
    (hR_ge16 : 16 ≤ R) (hR_small : C_Ros ^ (1 / q) * (R : ℝ) ^ (1 / q - 1 / 2) ≤ 1 / 2)
    {s : ℕ} (hs1 : 1 ≤ s) :
    (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) ((R ^ (s + 1) : ℕ) : ℤ), X t ω)
        (ENNReal.ofReal q) μ).toReal / (√(R : ℝ)) ^ (s + 1) ≤
      (1 / 2 : ℝ) *
        ((eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) ((R ^ s : ℕ) : ℤ), X t ω)
          (ENNReal.ofReal q) μ).toReal / (√(R : ℝ)) ^ s) +
      (√(R : ℝ) * (eLpNorm (X 0) (ENNReal.ofReal q) μ).toReal +
        2 * √(R : ℝ) * C₀ * (2 : ℝ) ^ A +
        C_Ros ^ (1 / q) * (√(∑' h : ℤ, |autocovariance X μ h|) + 2 * C₀ * (2 : ℝ) ^ A) +
        (1 / 2 : ℝ) * ((eLpNorm (X 0) (ENNReal.ofReal q) μ).toReal + 2 * C₀ * (2 : ℝ) ^ A)) := by
  set Scov := ∑' h : ℤ, |autocovariance X μ h|
  set Mq := (eLpNorm (X 0) (ENNReal.ofReal q) μ).toReal
  have hMq_nn : 0 ≤ Mq := ENNReal.toReal_nonneg
  have hR_pos : 0 < R := by omega
  have hR_real_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  let N := R ^ s
  have hN_ge16 : 16 ≤ N := le_trans hR_ge16 (Nat.le_self_pow (by omega : s ≠ 0) R)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let l := Nat.floor ((N : ℝ) ^ ((1 + A) / (4 * A)))
  obtain ⟨hl_ge1, hl_lt_N, hl_le_sqrt, hϱ_l_bound⟩ :=
    rpow_half_mul_varrho_le hA hC₀_nn hC₀ hN_ge16
  let b₂ := √Scov * √(N : ℝ) + 2 * (N : ℝ) * ϱ l
  let bq := (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
    (ENNReal.ofReal q) μ).toReal + (l : ℝ) * Mq + 2 * (N : ℝ) * ϱ l
  have hbq_nn : 0 ≤ bq := add_nonneg (add_nonneg ENNReal.toReal_nonneg (by positivity))
    (mul_nonneg (by positivity) (hfam.rate_nonneg hl_ge1))
  have htotal_N :
      (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) ((R ^ (s + 1) : ℕ) : ℤ), X t ω)
        (ENNReal.ofReal q) μ).toReal ≤
        C_Ros ^ (1 / q) * ((R : ℝ) ^ (1 / 2 : ℝ) * b₂ + (R : ℝ) ^ (1 / q) * bq) +
          2 * (R : ℝ) * (N : ℝ) * ϱ l + (R : ℝ) * (l : ℝ) * Mq := by
    rw [show R ^ (s + 1) = R * N from pow_succ' R s]
    exact mMixing_block_sum_unscaled_le hX hmean hfam hq_gt2 hA hC₀ hCRos_pos hRos
      hR_pos hl_ge1 hl_lt_N
  have hsqrt_N_eq : √(N : ℝ) = (√(R : ℝ)) ^ s := sqrt_nat_pow_eq R s
  have hden_pos : 0 < (√(R : ℝ)) ^ (s + 1) := pow_pos (Real.sqrt_pos.mpr hR_real_pos) (s + 1)
  have hN_eq_sq : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * √(N : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hN_real_pos.le]
  have hRN_half : (R : ℝ) ^ (1 / 2 : ℝ) = √(R : ℝ) := (Real.sqrt_eq_rpow (R : ℝ)).symm
  have hl_div_sqrtN : (l : ℝ) / √(N : ℝ) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hN_real_pos)).mpr hl_le_sqrt
  set a_s := (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
    (ENNReal.ofReal q) μ).toReal / (√(R : ℝ)) ^ s
  have hsqrtR_ne : √(R : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hR_real_pos).ne'
  have hsqrtN_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_real_pos).ne'
  have h2N_div : 2 * (N : ℝ) * ϱ l / √(N : ℝ) = 2 * ((N : ℝ) ^ (1 / 2 : ℝ) * ϱ l) := by
    rw [div_eq_iff hsqrtN_ne]; nth_rw 1 [hN_eq_sq]; ring
  have hbq_div : bq / √(N : ℝ) ≤ a_s + Mq + 2 * C₀ * (2 : ℝ) ^ A := by
    dsimp only [bq]; rw [add_div, add_div, h2N_div,
      show (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
        (ENNReal.ofReal q) μ).toReal / √(N : ℝ) = a_s by rw [hsqrt_N_eq]]
    have h1 : (l : ℝ) * Mq / √(N : ℝ) ≤ Mq := by
      rw [mul_div_right_comm]; exact mul_le_of_le_one_left hMq_nn hl_div_sqrtN
    linarith [hϱ_l_bound]
  have hb₂_div : b₂ / √(N : ℝ) ≤ √Scov + 2 * C₀ * (2 : ℝ) ^ A := by
    dsimp only [b₂]; rw [add_div, mul_div_cancel_right₀ _ hsqrtN_ne, h2N_div]
    linarith [hϱ_l_bound]
  refine (div_le_div_of_nonneg_right htotal_N hden_pos.le).trans ?_
  rw [show (√(R : ℝ)) ^ (s + 1) = √(R : ℝ) * √(N : ℝ) by rw [pow_succ', hsqrt_N_eq],
    add_div, add_div]
  have hT1 : C_Ros ^ (1 / q) * ((R : ℝ) ^ (1 / 2 : ℝ) * b₂ + (R : ℝ) ^ (1 / q) * bq) /
      (√(R : ℝ) * √(N : ℝ)) ≤
      C_Ros ^ (1 / q) * (√Scov + 2 * C₀ * (2 : ℝ) ^ A) +
        (1 / 2 : ℝ) * a_s + (1 / 2 : ℝ) * (Mq + 2 * C₀ * (2 : ℝ) ^ A) := by
    rw [show C_Ros ^ (1 / q) * ((R : ℝ) ^ (1 / 2 : ℝ) * b₂ + (R : ℝ) ^ (1 / q) * bq) /
        (√(R : ℝ) * √(N : ℝ)) = C_Ros ^ (1 / q) * (b₂ / √(N : ℝ)) +
        (C_Ros ^ (1 / q) * (R : ℝ) ^ (1 / q - 1 / 2)) * (bq / √(N : ℝ)) by
      have hrsub : (R : ℝ) ^ (1 / q) = (R : ℝ) ^ (1 / q - 1 / 2) * √(R : ℝ) := by
        rw [← hRN_half, ← Real.rpow_add hR_real_pos, sub_add_cancel]
      rw [hRN_half, hrsub, div_eq_iff (mul_ne_zero hsqrtR_ne hsqrtN_ne)]
      have hdivN : ∀ x : ℝ, x / √(N : ℝ) * √(N : ℝ) = x := fun x ↦ div_mul_cancel₀ x hsqrtN_ne
      calc C_Ros ^ (1 / q) * (√(R : ℝ) * b₂ + (R : ℝ) ^ (1 / q - 1 / 2) * √(R : ℝ) * bq)
          = C_Ros ^ (1 / q) * (b₂ / √(N : ℝ) * √(N : ℝ)) * √(R : ℝ) +
              (C_Ros ^ (1 / q) * (R : ℝ) ^ (1 / q - 1 / 2)) *
                (bq / √(N : ℝ) * √(N : ℝ)) * √(R : ℝ) := by rw [hdivN b₂, hdivN bq]; ring
        _ = _ := by ring]
    linarith [mul_le_mul_of_nonneg_left hb₂_div (Real.rpow_nonneg hCRos_pos.le (1 / q)),
      mul_le_mul hR_small hbq_div (div_nonneg hbq_nn (Real.sqrt_nonneg _)) (by norm_num)]
  have hR_eq_sq : (R : ℝ) = √(R : ℝ) * √(R : ℝ) := (Real.mul_self_sqrt hR_real_pos.le).symm
  have hT2 : 2 * (R : ℝ) * (N : ℝ) * ϱ l / (√(R : ℝ) * √(N : ℝ)) ≤
      2 * √(R : ℝ) * C₀ * (2 : ℝ) ^ A := by
    rw [show 2 * (R : ℝ) * (N : ℝ) * ϱ l / (√(R : ℝ) * √(N : ℝ)) =
        2 * √(R : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * ϱ l) by
      rw [div_eq_iff (mul_ne_zero hsqrtR_ne hsqrtN_ne)]; nth_rw 1 [hR_eq_sq, hN_eq_sq]; ring]
    exact (mul_le_mul_of_nonneg_left hϱ_l_bound (by positivity)).trans_eq (by ring)
  have hT3 : (R : ℝ) * (l : ℝ) * Mq / (√(R : ℝ) * √(N : ℝ)) ≤ √(R : ℝ) * Mq := by
    rw [show (R : ℝ) * (l : ℝ) * Mq / (√(R : ℝ) * √(N : ℝ)) =
        √(R : ℝ) * Mq * ((l : ℝ) / √(N : ℝ)) by
      rw [div_eq_iff (mul_ne_zero hsqrtR_ne hsqrtN_ne)]
      calc (R : ℝ) * (l : ℝ) * Mq =
            (√(R : ℝ) * √(R : ℝ)) * ((l : ℝ) / √(N : ℝ) * √(N : ℝ)) * Mq := by
            rw [← hR_eq_sq, div_mul_cancel₀ _ hsqrtN_ne]
        _ = _ := by ring]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) hMq_nn) hl_div_sqrtN
  linarith

/-- **$O(\sqrt{M})$ partial-sum $L^q$ bound under $M_p$-mixing**: let $X$ be a centered strictly
stationary real-valued process that is $M_p$-mixing for some $p > 2$ with rate
$\varrho_m = O(m^{-A})$ ($A > 1$), and set $q := \min(p, 3) \in (2, 3]$. Then there exists
$C \ge 0$ such that
$\|\sum_{t = 1}^{M} X_t\|_{L^q(\mu)} \le C \sqrt{M}$ for every integer $M \ge 1$. -/
theorem IsIntStationary.exists_eLpNorm_sum_Icc_le_mul_sqrt_of_isMMixingWith.{u}
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {p A : ℝ} {ϱ : ℕ → ℝ}
    (hX : IsIntStationary X μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmix : IsMMixingWith p X μ ϱ) (hp : 2 < p) (hA : 1 < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    let q : ℝ := min p 3
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (M : ℤ), X t ω)
        (ENNReal.ofReal q) μ).toReal ≤ C * √(M : ℝ) := by
  intro q; have hq_gt2 : 2 < q := lt_min hp (by norm_num); have hq_pos : 0 < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨Ψ, hfam_p⟩ := hmix
  have hfam : IsMMixingFamily q X μ Ψ ϱ := hfam_p.mono_exponent (by linarith) (min_le_left p 3)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_rate_rpow_bound (fun m hm ↦ hfam.rate_nonneg hm) hO
  obtain ⟨C_Ros, hCRos_pos, hRos⟩ := exists_rosenthal_integral_rpow_sum_le.{u, 0} hq_gt2.le
  have htend_R : Tendsto (fun R : ℕ ↦ C_Ros ^ (1 / q) * (R : ℝ) ^ (1 / q - 1 / 2)) atTop (𝓝 0) := by
    have hexp : 0 < 1 / 2 - 1 / q := by
      rw [sub_pos, one_div_lt_one_div hq_pos zero_lt_two]; exact hq_gt2
    have ht1 := ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul
      (C_Ros ^ (1 / q))
    rw [mul_zero] at ht1; exact ht1.congr fun R ↦ by dsimp only [Function.comp_apply]; rw [neg_sub]
  obtain ⟨R₀, hR₀⟩ :=
    eventually_atTop.mp (htend_R.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let R := max R₀ 16; have hR_ge16 : 16 ≤ R := le_max_right R₀ 16; have hR_pos : 0 < R := by omega
  have hR_real_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  have hR_small : C_Ros ^ (1 / q) * (R : ℝ) ^ (1 / q - 1 / 2) ≤ 1 / 2 :=
    (hR₀ R (le_max_left R₀ 16)).le
  set Scov := ∑' h : ℤ, |autocovariance X μ h|
  set Mq := (eLpNorm (X 0) (ENNReal.ofReal q) μ).toReal
  let D := √(R : ℝ) * Mq + 2 * √(R : ℝ) * C₀ * (2 : ℝ) ^ A +
    C_Ros ^ (1 / q) * (√Scov + 2 * C₀ * (2 : ℝ) ^ A) + (1 / 2 : ℝ) * (Mq + 2 * C₀ * (2 : ℝ) ^ A)
  let a_seq (s : ℕ) := (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) ((R ^ s : ℕ) : ℤ), X t ω)
    (ENNReal.ofReal q) μ).toReal / (√(R : ℝ)) ^ s
  let K_pow := max (a_seq 0) (max (a_seq 1) (2 * D))
  have hK_pow_nn : 0 ≤ K_pow := le_max_of_le_left (by positivity)
  have ha_le : ∀ s : ℕ, a_seq s ≤ K_pow := fun s ↦ by
    cases s with
    | zero => exact le_max_left _ _
    | succ s =>
      have hge1 : ∀ k : ℕ, 1 ≤ k → a_seq k ≤ max (a_seq 1) (2 * D) := fun k hk ↦ by
        induction k, hk using Nat.le_induction with
        | base => exact le_max_left _ _
        | succ k hk ih =>
          have hstep : a_seq (k + 1) ≤ (1 / 2 : ℝ) * a_seq k + D :=
            mMixing_block_power_step hX hmean hfam hq_gt2 hA hC₀_nn hC₀ hCRos_pos
              (fun Y h1 h2 h3 ↦ hRos μ Y Finset.univ h1 h2 h3) hR_ge16 hR_small hk
          linarith [le_max_right (a_seq 1) (2 * D)]
      exact (hge1 (s + 1) (by omega)).trans (le_max_right _ _)
  have hpow_bound : ∀ s : ℕ,
      (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) ((R ^ s : ℕ) : ℤ), X t ω)
        (ENNReal.ofReal q) μ).toReal ≤ K_pow * (√(R : ℝ)) ^ s := fun s ↦
    (div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hR_real_pos) s)).mp (ha_le s)
  have hX_norm : ∀ t : ℤ, (eLpNorm (X t) (ENNReal.ofReal q) μ).toReal = Mq := fun t ↦
    congrArg ENNReal.toReal ((hX.identDistrib_coord t).eLpNorm_eq (ENNReal.ofReal q))
  have hR_digit : ∀ s M : ℕ, M < R ^ (s + 1) →
      (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (M : ℤ), X t ω) (ENNReal.ofReal q) μ).toReal ≤
        K_pow * (R : ℝ) * ∑ k ∈ Finset.range (s + 1), (√(R : ℝ)) ^ k := by
    intro s; induction s with
    | zero =>
      intro M hM; rw [pow_one] at hM
      have h1 := eLpNorm_toReal_finsetSum_le hq1 (Finset.Icc (1 : ℤ) (M : ℤ))
        fun t _ ↦ hfam.memLp_process t
      simp_rw [hX_norm, Finset.sum_const, Int.card_Icc,
        show ((M : ℤ) + 1 - 1).toNat = M by omega, nsmul_eq_mul] at h1
      have hM0 : Mq ≤ K_pow := by
        have h0 := hpow_bound 0
        simp only [pow_zero, Nat.cast_one, mul_one,
          show Finset.Icc (1 : ℤ) (1 : ℤ) = {1} by ext x; simp] at h0
        simpa [hX_norm] using h0
      have hMR : (M : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hM.le
      exact h1.trans ((mul_le_mul hMR hM0 ENNReal.toReal_nonneg hR_real_pos.le).trans_eq
        (by simp [mul_comm]))
    | succ s ih =>
      intro M hM; let Q := R ^ (s + 1); have hQ_pos : 0 < Q := pow_pos hR_pos (s + 1)
      let d := M / Q; let rem := M % Q
      have hd_lt : d < R := by
        dsimp only [d, Q]; rw [Nat.div_lt_iff_lt_mul hQ_pos, ← pow_succ']; exact hM
      have hM_eq : M = d * Q + rem := by
        dsimp only [d, rem]; rw [mul_comm]; exact (Nat.div_add_mod M Q).symm
      have hfn_eq : (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (M : ℤ), X t ω) =
          fun ω ↦ (∑ j ∈ Finset.range d,
            ∑ t ∈ Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) (((j : ℤ) + 1) * (Q : ℤ)), X t ω) +
            ∑ t ∈ Finset.Icc ((d : ℤ) * (Q : ℤ) + 1) ((d : ℤ) * (Q : ℤ) + (rem : ℤ)), X t ω := by
        ext ω; nth_rw 1 [hM_eq]; exact sum_Icc_blocks_add_rem (fun t ↦ X t ω) d Q rem hQ_pos
      have h1 := eLpNorm_toReal_add_le hq1
        (memLp_finsetSum (Finset.range d) fun j _ ↦
          memLp_finsetSum (Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) (((j : ℤ) + 1) * (Q : ℤ)))
            fun t _ ↦ hfam.memLp_process t)
        (memLp_finsetSum (Finset.Icc ((d : ℤ) * (Q : ℤ) + 1) ((d : ℤ) * (Q : ℤ) + (rem : ℤ)))
          fun t _ ↦ hfam.memLp_process t)
      have h2 := eLpNorm_toReal_finsetSum_le hq1 (Finset.range d)
        (F := fun j ω ↦
          ∑ t ∈ Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) (((j : ℤ) + 1) * (Q : ℤ)), X t ω)
        fun _ _ ↦ memLp_finsetSum _ fun t _ ↦ hfam.memLp_process t
      have hterm_Q : ∀ j ∈ Finset.range d, (eLpNorm (fun ω ↦
            ∑ t ∈ Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) (((j : ℤ) + 1) * (Q : ℤ)), X t ω)
          (ENNReal.ofReal q) μ).toReal ≤ K_pow * (√(R : ℝ)) ^ (s + 1) := fun j _ ↦ by
        rw [show Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) (((j : ℤ) + 1) * (Q : ℤ)) =
            Finset.Icc ((j : ℤ) * (Q : ℤ) + 1) ((j : ℤ) * (Q : ℤ) + (Q : ℤ)) by congr 1; ring,
          congrArg ENNReal.toReal
            (hX.eLpNorm_sum_Icc_add_eq (ENNReal.ofReal q) ((j : ℤ) * (Q : ℤ)) Q)]
        exact hpow_bound (s + 1)
      have hrem_bound : (eLpNorm (fun ω ↦
            ∑ t ∈ Finset.Icc ((d : ℤ) * (Q : ℤ) + 1) ((d : ℤ) * (Q : ℤ) + (rem : ℤ)), X t ω)
          (ENNReal.ofReal q) μ).toReal ≤
          K_pow * (R : ℝ) * ∑ k ∈ Finset.range (s + 1), (√(R : ℝ)) ^ k := by
        rw [congrArg ENNReal.toReal
          (hX.eLpNorm_sum_Icc_add_eq (ENNReal.ofReal q) ((d : ℤ) * (Q : ℤ)) rem)]
        exact ih rem (Nat.mod_lt M hQ_pos)
      have hsum_d := (h2.trans (Finset.sum_le_sum hterm_Q)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [← hfn_eq] at h1
      have hstep_d := mul_le_mul_of_nonneg_right (by exact_mod_cast hd_lt.le : (d : ℝ) ≤ (R : ℝ))
        (by positivity : 0 ≤ K_pow * (√(R : ℝ)) ^ (s + 1))
      calc (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (M : ℤ), X t ω)
              (ENNReal.ofReal q) μ).toReal
          ≤ (d : ℝ) * (K_pow * (√(R : ℝ)) ^ (s + 1)) +
              K_pow * (R : ℝ) * ∑ k ∈ Finset.range (s + 1), (√(R : ℝ)) ^ k := by linarith
        _ ≤ (R : ℝ) * (K_pow * (√(R : ℝ)) ^ (s + 1)) +
              K_pow * (R : ℝ) * ∑ k ∈ Finset.range (s + 1), (√(R : ℝ)) ^ k := by linarith
        _ = K_pow * (R : ℝ) * ∑ k ∈ Finset.range ((s + 1) + 1), (√(R : ℝ)) ^ k := by
            rw [Finset.sum_range_succ _ (s + 1)]; ring
  refine ⟨2 * K_pow * (R : ℝ), by positivity, fun M hM1 ↦ ?_⟩
  let s := Nat.log R M
  have hgeom : ∑ k ∈ Finset.range (s + 1), (√(R : ℝ)) ^ k ≤ 2 * (√(R : ℝ)) ^ s := by
    have h16 : (4 : ℝ) = √(16 : ℝ) := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have hsqrt_ge4 : (4 : ℝ) ≤ √(R : ℝ) := h16 ▸ Real.sqrt_le_sqrt (by exact_mod_cast hR_ge16)
    rw [geom_sum_eq (by linarith) (s + 1), div_le_iff₀ (by linarith), pow_succ']
    nlinarith [pow_nonneg (Real.sqrt_nonneg (R : ℝ)) s]
  have hsqrt_pow : (√(R : ℝ)) ^ s ≤ √(M : ℝ) := by
    rw [← sqrt_nat_pow_eq R s]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_log_le_self R (by omega))
  calc (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) (M : ℤ), X t ω) (ENNReal.ofReal q) μ).toReal
      ≤ K_pow * (R : ℝ) * ∑ k ∈ Finset.range (s + 1), (√(R : ℝ)) ^ k :=
        hR_digit s M (Nat.lt_pow_succ_log_self (by omega) M)
    _ ≤ K_pow * (R : ℝ) * (2 * (√(R : ℝ)) ^ s) := by gcongr
    _ ≤ K_pow * (R : ℝ) * (2 * √(M : ℝ)) := by gcongr
    _ = (2 * K_pow * (R : ℝ)) * √(M : ℝ) := by ring

/-- **Uniform shifted-interval $O(\sqrt{L})$ partial-sum $L^q$ bound**: under the hypotheses of
`ProbabilityTheory.IsIntStationary.exists_eLpNorm_sum_Icc_le_mul_sqrt_of_isMMixingWith`, there
exists $C \ge 0$ such that $\|\sum_{t = a + 1}^{a + L} X_t\|_{L^q(\mu)} \le C \sqrt{L}$
uniformly for all $a \in \mathbb{Z}$ and all $L \ge 1$. -/
theorem IsIntStationary.exists_eLpNorm_sum_Icc_add_le_mul_sqrt.{u}
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {p A : ℝ} {ϱ : ℕ → ℝ}
    (hX : IsIntStationary X μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmix : IsMMixingWith p X μ ϱ) (hp : 2 < p) (hA : 1 < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    let q : ℝ := min p 3
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℤ) (L : ℕ), 1 ≤ L →
      (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (a + 1) (a + (L : ℤ)), X t ω)
        (ENNReal.ofReal q) μ).toReal ≤ C * √(L : ℝ) := by
  intro q
  obtain ⟨C, hC_nn, hC⟩ :=
    hX.exists_eLpNorm_sum_Icc_le_mul_sqrt_of_isMMixingWith hmean hmix hp hA hO
  refine ⟨C, hC_nn, fun a L hL ↦ ?_⟩
  rw [congrArg ENNReal.toReal (hX.eLpNorm_sum_Icc_add_eq (ENNReal.ofReal q) a L)]
  exact hC L hL

end RadixBlockBound

/-! ### 3. Concrete Nontrivial Witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness: a causal AR(1) process with parameter $\varphi = 1 / 2$
driven by i.i.d. Rademacher innovations is centered, strictly stationary, $M_3$-mixing with rate
$O(m^{-2})$, has strictly positive variance, and satisfies the uniform $O(\sqrt{L})$ partial-sum
$L^3(\mu)$ bound across all integer intervals `Finset.Icc (a + 1) (a + L)` ($L \ge 1$). -/
theorem exists_nontrivial_mMixing_block_bound_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ) (ϱ : ℕ → ℝ) (C : ℝ),
      IsIntStationary X μ ∧ ∫ ω, X 0 ω ∂μ = 0 ∧ IsMMixingWith 3 X μ ϱ ∧
      (ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-2 : ℝ)) ∧ 0 < Var[X 0; μ] ∧ 0 ≤ C ∧
      ∀ (a : ℤ) (L : ℕ), 1 ≤ L →
        (eLpNorm (fun ω ↦ ∑ t ∈ Finset.Icc (a + 1) (a + (L : ℤ)), X t ω)
          (ENNReal.ofReal 3) μ).toReal ≤ C * √(L : ℝ) := by
  obtain ⟨Ω, mΩ, hnt, μ, hprob, X, ϱ, hX_stat, hX_mean0, _, hX_mix3, hϱ_bigO, hvar_pos, _, _⟩ :=
    exists_nontrivial_mMixing_summable_autocovariance
  obtain ⟨C, hC_nn, hC⟩ := hX_stat.exists_eLpNorm_sum_Icc_add_le_mul_sqrt hX_mean0 hX_mix3
    (by norm_num) (by norm_num) hϱ_bigO
  simp only [min_self] at hC
  exact ⟨Ω, mΩ, hnt, μ, hprob, X, ϱ, C, hX_stat, hX_mean0, hX_mix3, hϱ_bigO, hvar_pos, hC_nn, hC⟩

end Witnesses

end ProbabilityTheory
