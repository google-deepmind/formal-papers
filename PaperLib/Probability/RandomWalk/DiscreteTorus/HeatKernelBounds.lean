module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.RandomWalk.DiscreteTorus.KernelMonotonicity

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Heat Kernel, Dirichlet Dissipation, and Total Variation Bounds on Discrete Tori

On the $d$-dimensional finite discrete torus $(\mathbb{Z}/N\mathbb{Z})^d$ modeled canonically as
`Fin d → ZMod N`, this module establishes non-asymptotic multi-scale heat-kernel upper bounds,
matching two-sided bounds on the reversible Dirichlet dissipation along the relative heat-kernel
density, and spectral-gap total variation lower bounds:

1. **One-dimensional and $d$-dimensional heat-kernel upper bounds**: origin maximization
   `ProbabilityTheory.torusDoubleSrw1D_le_zero`, uniform multi-scale $1$-dimensional upper bounds
   `ProbabilityTheory.exists_torusDoubleSrw1D_zero_le` and
   `ProbabilityTheory.exists_heatKernelMatrix_torusSrwRate_one_le`, and $d$-fold tensorization to
   `ProbabilityTheory.exists_heatKernelMatrix_torusSrwRate_le` across ballistic/diffusive/ergodic
   regimes $\max(\min(t^{d/2}, N^d), 1)^{-1}$ for all $d \in \mathbb{N}$, $N \ge 1$, and $t \ge 0$.
2. **Multi-scale Dirichlet dissipation profile and two-sided bounds**:
   `ProbabilityTheory.torusDirichletScale`, two-sided matching bounds
   `ProbabilityTheory.exists_torusDirichletForm_heatKernelMatrix_bounds` for $d \ge 1$, $N \ge 3$,
   and $t \ge 0$, and the $N = 2$ collapse sharpness witness
   `ProbabilityTheory.not_exists_torusDirichletForm_heatKernelMatrix_le_two`.
3. **Spectral-gap total variation lower bound and witnessing event**:
   `ProbabilityTheory.half_mul_exp_le_tvDistVec_heatKernelMatrix` via Fourier character duality and
   the variational event lower bound
   `ProbabilityTheory.exists_finset_heatKernelMatrix_sub_torusUniform_ge`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.torusDoubleSrw1D_le_zero`,
  `ProbabilityTheory.exists_torusDoubleSrw1D_zero_le`,
  `ProbabilityTheory.exists_heatKernelMatrix_torusSrwRate_one_le`,
  `ProbabilityTheory.exists_heatKernelMatrix_torusSrwRate_le`.
* `ProbabilityTheory.torusDirichletScale`,
  `ProbabilityTheory.exists_torusDirichletForm_heatKernelMatrix_bounds`,
  `ProbabilityTheory.not_exists_torusDirichletForm_heatKernelMatrix_le_two`.
* `ProbabilityTheory.half_mul_exp_le_tvDistVec_heatKernelMatrix`,
  `ProbabilityTheory.exists_finset_heatKernelMatrix_sub_torusUniform_ge`.

## References

* Federico Sau, *Concentration and local smoothness of the averaging process*, arXiv:2311.14176
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set

namespace ProbabilityTheory

/-! ### 1. One-Dimensional and Multi-Dimensional Heat Kernel Upper Bounds -/

section HeatKernelUpperBounds

private lemma sum_pow_le_one_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  induction n with
  | zero => simp [hsub.le]
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero,
      show ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' r k]
    calc
      r * ∑ k ∈ Finset.range n, r ^ k + 1 ≤ r * (1 / (1 - r)) + 1 := by
        linarith [mul_le_mul_of_nonneg_left ih hr0]
      _ = 1 / (1 - r) := by field_simp [hsub.ne']; ring

private lemma torusEigenvalue1D_sub {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    torusEigenvalue1D N (N - j) = torusEigenvalue1D N j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [torusEigenvalue1D_eq_two_mul_sq_sin, torusEigenvalue1D_eq_two_mul_sq_sin, Nat.cast_sub hj,
    show Real.pi * ((N : ℝ) - (j : ℝ)) / (N : ℝ) =
      Real.pi - Real.pi * (j : ℝ) / (N : ℝ) by field_simp [hN0],
    Real.sin_pi_sub]

private lemma torusEigenvalue1D_le_mul_sq (N j : ℕ) :
    torusEigenvalue1D N j ≤ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
  rw [torusEigenvalue1D_eq_two_mul_sq_sin]
  linarith [Real.sin_sq_le_sq (x := Real.pi * (j : ℝ) / (N : ℝ)),
    show 2 * (Real.pi * (j : ℝ) / (N : ℝ)) ^ 2 =
      2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (N : ℝ) ^ 2 by ring]

private lemma eight_mul_sq_div_sq_le_torusEigenvalue1D {N j : ℕ} (hN : 0 < N) (hj : j ≤ N / 2) :
    8 * (j : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ torusEigenvalue1D N j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj2 : 2 * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ N)
  have habs : |2 * Real.pi * (j : ℝ) / (N : ℝ)| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hN_pos]; nlinarith [Real.pi_pos]
  have hcos := Real.cos_le_one_sub_mul_cos_sq habs
  have hpi : 2 / Real.pi ^ 2 * (2 * Real.pi * (j : ℝ) / (N : ℝ)) ^ 2 =
      8 * (j : ℝ) ^ 2 / (N : ℝ) ^ 2 := by field_simp [Real.pi_ne_zero]; ring
  rw [torusEigenvalue1D_def]; linarith

private lemma sum_range_le_add_two_mul_sum_Icc {N : ℕ} {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf_sym : ∀ j, 1 ≤ j → j < N → f (N - j) = f j) :
    ∑ j ∈ Finset.range N, f j ≤ f 0 + 2 * ∑ j ∈ Finset.Icc 1 (N / 2), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· ≤ N / 2)]
  have hle1 : ∑ j ∈ (Finset.range N).filter (· ≤ N / 2), f j ≤
      f 0 + ∑ j ∈ Finset.Icc 1 (N / 2), f j := by
    have hsub : (Finset.range N).filter (· ≤ N / 2) ⊆ insert 0 (Finset.Icc 1 (N / 2)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hj ⊢
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf_nn j).trans_eq
      (Finset.sum_insert (by simp))
  let S₂ := (Finset.range N).filter (fun j ↦ ¬ j ≤ N / 2)
  have hle2 : ∑ j ∈ S₂, f j ≤ ∑ j ∈ Finset.Icc 1 (N / 2), f j := by
    have himg : ∑ k ∈ S₂.image (N - ·), f k = ∑ j ∈ S₂, f j := by
      rw [Finset.sum_image fun j₁ hj₁ j₂ hj₂ _ ↦ by
        simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_range] at hj
        exact hf_sym j (by omega) hj.1
    have hsub : S₂.image (N - ·) ⊆ Finset.Icc 1 (N / 2) := by
      intro k hk
      simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at hk ⊢
      rcases hk with ⟨j, _, rfl⟩; omega
    exact himg ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nn k
  linarith

private lemma sum_Icc_bucket_le {M B : ℕ} (hB : 1 ≤ B) {g h : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hgh : ∀ j ∈ Finset.Icc 1 M, h j ≤ g (j / B)) :
    ∑ j ∈ Finset.Icc 1 M, h j ≤ (B : ℝ) * ∑ k ∈ Finset.range (M / B + 1), g k := by
  let φ : ℕ → ℕ × ℕ := fun j ↦ (j / B, j % B)
  have hφ_inj : ∀ j₁ ∈ (Finset.Icc 1 M : Set ℕ), ∀ j₂ ∈ (Finset.Icc 1 M : Set ℕ),
      φ j₁ = φ j₂ → j₁ = j₂ := fun j₁ _ j₂ _ heq ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [← Nat.div_add_mod j₁ B, ← Nat.div_add_mod j₂ B, h1, h2]
  have hsub : (Finset.Icc 1 M).image φ ⊆ Finset.range (M / B + 1) ×ˢ Finset.range B := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hj).2),
      Nat.mod_lt j (by omega)⟩
  calc
    ∑ j ∈ Finset.Icc 1 M, h j ≤ ∑ j ∈ Finset.Icc 1 M, g (j / B) := Finset.sum_le_sum hgh
    _ = ∑ p ∈ (Finset.Icc 1 M).image φ, g p.1 :=
        (Finset.sum_image (f := fun p ↦ g p.1) hφ_inj).symm
    _ ≤ ∑ p ∈ Finset.range (M / B + 1) ×ˢ Finset.range B, g p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hg_nn p.1
    _ = ∑ k ∈ Finset.range (M / B + 1), ∑ _r ∈ Finset.range B, g k :=
        Finset.sum_product _ _ (fun p ↦ g p.1)
    _ = (B : ℝ) * ∑ k ∈ Finset.range (M / B + 1), g k := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]

private lemma bucket_step_bounds {N : ℕ} (hN : 0 < N) {t : ℝ} (ht1 : 1 ≤ t)
    (htN : t ≤ (N : ℝ) ^ 2) :
    1 ≤ ⌊(N : ℝ) / √t⌋₊ ∧ (⌊(N : ℝ) / √t⌋₊ : ℝ) ≤ (N : ℝ) / √t ∧
      ∀ j ∈ Finset.Icc 1 (N / 2),
        4 * ((j / ⌊(N : ℝ) / √t⌋₊ : ℕ) : ℝ) ≤ 2 * torusEigenvalue1D N j * t := by
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  let s : ℝ := √t
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr ht1)
  have hs_le_N : s ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨hN_rpos.le, htN⟩
  let B : ℕ := ⌊(N : ℝ) / s⌋₊
  have hB_ge1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr
    (Nat.floor_pos.mpr ((one_le_div hs_pos).mpr hs_le_N)).ne'
  have hB_le : (B : ℝ) ≤ (N : ℝ) / s := Nat.floor_le (by positivity)
  have hBs_ge : (1 / 2 : ℝ) ≤ (B : ℝ) * s / (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) / s)
    have hB1 : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr hB_ge1
    rw [div_le_div_iff₀ (by norm_num) hN_rpos]
    have := (div_lt_iff₀ hs_pos).mp (by linarith : (N : ℝ) / s < 2 * (B : ℝ))
    linarith
  refine ⟨hB_ge1, hB_le, fun j hj ↦ ?_⟩
  let k := j / B
  have hlam := eight_mul_sq_div_sq_le_torusEigenvalue1D hN (Finset.mem_Icc.mp hj).2
  have hkB : (k : ℝ) * (B : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.div_mul_le_self j B
  have hjs : (k : ℝ) / 2 ≤ (j : ℝ) * s / (N : ℝ) := calc
    (k : ℝ) / 2 = (k : ℝ) * (1 / 2) := by ring
    _ ≤ (k : ℝ) * ((B : ℝ) * s / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hBs_ge (Nat.cast_nonneg k)
    _ = ((k : ℝ) * (B : ℝ)) * s / (N : ℝ) := by ring
    _ ≤ (j : ℝ) * s / (N : ℝ) := by gcongr
  have hjs_sq : ((k : ℝ) / 2) ^ 2 ≤ ((j : ℝ) * s / (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hjs 2
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) k
  calc
    4 * (k : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by linarith
    _ = 16 * ((k : ℝ) / 2) ^ 2 := by ring
    _ ≤ 16 * ((j : ℝ) * s / (N : ℝ)) ^ 2 := by linarith
    _ = 2 * (8 * (j : ℝ) ^ 2 / (N : ℝ) ^ 2) * s ^ 2 := by ring
    _ = 2 * (8 * (j : ℝ) ^ 2 / (N : ℝ) ^ 2) * t := by rw [Real.sq_sqrt ht0]
    _ ≤ 2 * torusEigenvalue1D N j * t := mul_le_mul_of_nonneg_right (by linarith) ht0

/-- For every `N : ℕ`, `t : ℝ`, and `x : ZMod N`, `torusDoubleSrw1D N t` is maximized at `0`. -/
theorem torusDoubleSrw1D_le_zero {N : ℕ} (t : ℝ) (x : ZMod N) :
    torusDoubleSrw1D N t x ≤ torusDoubleSrw1D N t 0 := by
  rw [torusDoubleSrw1D_def, torusDoubleSrw1D_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  rw [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, one_mul]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.cos_le_one _)

private def torus1DUpperConst : ℝ := 1 + 2 / (1 - Real.exp (-4))

private lemma one_lt_torus1DUpperConst : 1 < torus1DUpperConst := by
  rw [torus1DUpperConst]
  have hexp : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith [div_pos zero_lt_two (sub_pos.mpr hexp)]

private lemma torusDoubleSrw1D_zero_le_const_div (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    torusDoubleSrw1D N t 0 ≤
      torus1DUpperConst / max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1 := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_pos
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hexp4_lt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp4_nn : 0 ≤ Real.exp (-4) := Real.exp_nonneg _
  rw [← Real.sqrt_eq_rpow]
  by_cases ht1 : t ≤ 1
  · rw [max_eq_right ((min_le_left _ _).trans (Real.sqrt_le_one.mpr ht1)), div_one]
    exact (torusDoubleSrw1D_zero_le_one ht).trans one_lt_torus1DUpperConst.le
  · replace ht1 : 1 < t := not_le.mp ht1
    have hsum_fold : torusDoubleSrw1D N t 0 ≤
        (N : ℝ)⁻¹ * (1 + 2 * ∑ j ∈ Finset.Icc 1 (N / 2),
          Real.exp (-2 * torusEigenvalue1D N j * t)) := by
      rw [torusDoubleSrw1D_def]
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
        one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using sum_range_le_add_two_mul_sum_Icc (N := N)
        (f := fun j ↦ Real.exp (-2 * torusEigenvalue1D N j * t))
        (fun _ ↦ Real.exp_nonneg _)
        (fun j _ hjN ↦ by rw [torusEigenvalue1D_sub hN_pos hjN.le])
    by_cases htN : (N : ℝ) ^ 2 ≤ t
    · rw [min_eq_right (Real.le_sqrt_of_sq_le htN), max_eq_left hN_ge1]
      have hsub : Finset.Icc 1 (N / 2) ⊆ Finset.range (N / 2 + 1) := fun j hj ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
      have htail : ∑ j ∈ Finset.Icc 1 (N / 2), Real.exp (-2 * torusEigenvalue1D N j * t) ≤
          1 / (1 - Real.exp (-4)) := calc
        ∑ j ∈ Finset.Icc 1 (N / 2), Real.exp (-2 * torusEigenvalue1D N j * t)
          ≤ ∑ j ∈ Finset.Icc 1 (N / 2), Real.exp (-4) ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hlam := eight_mul_sq_div_sq_le_torusEigenvalue1D hN_pos (Finset.mem_Icc.mp hj).2
            have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) j
            have ht_div : 1 ≤ t / (N : ℝ) ^ 2 := (one_le_div (by positivity)).mpr htN
            have hexp_le : 4 * (j : ℝ) ≤ 2 * torusEigenvalue1D N j * t := calc
              4 * (j : ℝ) ≤ 16 * (j : ℝ) ^ 2 * (t / (N : ℝ) ^ 2) := by
                nlinarith [mul_le_mul_of_nonneg_left ht_div (sq_nonneg (j : ℝ))]
              _ = 2 * (8 * (j : ℝ) ^ 2 / (N : ℝ) ^ 2) * t := by ring
              _ ≤ 2 * torusEigenvalue1D N j * t := mul_le_mul_of_nonneg_right (by linarith) ht
            rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ ∑ j ∈ Finset.range (N / 2 + 1), Real.exp (-4) ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ pow_nonneg hexp4_nn j
        _ ≤ 1 / (1 - Real.exp (-4)) := sum_pow_le_one_div hexp4_nn hexp4_lt _
      calc
        torusDoubleSrw1D N t 0 ≤ (N : ℝ)⁻¹ * (1 + 2 * (1 / (1 - Real.exp (-4)))) :=
          hsum_fold.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = torus1DUpperConst / (N : ℝ) := by rw [torus1DUpperConst]; ring
    · replace htN : t < (N : ℝ) ^ 2 := not_le.mp htN
      let s : ℝ := √t
      have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr ht1.le
      have hs_pos : 0 < s := by positivity
      have hs_le_N : s ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨hN_rpos.le, htN.le⟩
      rw [min_eq_left hs_le_N, max_eq_left hs_ge1]
      obtain ⟨hB_ge1, hB_le, hB_exp⟩ := bucket_step_bounds hN_pos ht1.le htN.le
      let B : ℕ := ⌊(N : ℝ) / s⌋₊
      have hbucket : ∑ j ∈ Finset.Icc 1 (N / 2), Real.exp (-2 * torusEigenvalue1D N j * t) ≤
          ((N : ℝ) / s) * (1 / (1 - Real.exp (-4))) := by
        have hstep := sum_Icc_bucket_le (M := N / 2) hB_ge1 (g := fun k ↦ Real.exp (-4) ^ k)
          (h := fun j ↦ Real.exp (-2 * torusEigenvalue1D N j * t))
          (fun k ↦ pow_nonneg hexp4_nn k) fun j hj ↦ by
            rw [← Real.exp_natCast_mul]
            exact Real.exp_le_exp.mpr (by linarith [hB_exp j hj])
        exact hstep.trans (mul_le_mul hB_le (sum_pow_le_one_div hexp4_nn hexp4_lt _)
          (Finset.sum_nonneg fun k _ ↦ pow_nonneg hexp4_nn k) (by positivity))
      have hinv_le : (N : ℝ)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos hs_le_N
      calc
        torusDoubleSrw1D N t 0 ≤
            (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * (2 * (((N : ℝ) / s) * (1 / (1 - Real.exp (-4))))) := by
          have := mul_le_mul_of_nonneg_left (by linarith :
            1 + 2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.exp (-2 * torusEigenvalue1D N j * t) ≤
              1 + 2 * (((N : ℝ) / s) * (1 / (1 - Real.exp (-4))))) (inv_nonneg.mpr hN_rpos.le)
          linarith [hsum_fold]
        _ = (N : ℝ)⁻¹ + (2 / (1 - Real.exp (-4))) * s⁻¹ := by field_simp [hN_rpos.ne', hs_pos.ne']
        _ ≤ s⁻¹ + (2 / (1 - Real.exp (-4))) * s⁻¹ := by linarith
        _ = torus1DUpperConst / s := by rw [torus1DUpperConst]; ring

/-- Uniform multi-scale upper bound on `torusDoubleSrw1D N t 0` for `N ≥ 1` and `0 ≤ t`. -/
theorem exists_torusDoubleSrw1D_zero_le :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] {t : ℝ}, 0 ≤ t →
      torusDoubleSrw1D N t 0 ≤ C / max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1 :=
  ⟨torus1DUpperConst, zero_lt_one.trans one_lt_torus1DUpperConst,
    fun N _ _ ht ↦ torusDoubleSrw1D_zero_le_const_div N ht⟩

/-- Uniform multi-scale upper bound on the $1$-dimensional torus heat kernel
`heatKernelMatrix (torusSrwRate 1 N) t x y` for all `N ≥ 1` and `0 ≤ t`. -/
theorem exists_heatKernelMatrix_torusSrwRate_one_le :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] {t : ℝ}, 0 ≤ t → ∀ x y : Fin 1 → ZMod N,
      heatKernelMatrix (torusSrwRate 1 N) t x y ≤
        C / max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1 := by
  let C : ℝ := max (2 * torus1DUpperConst) 2
  refine ⟨C, lt_of_lt_of_le zero_lt_two (le_max_right _ _), fun N _ {t} ht x y ↦ ?_⟩
  have hrow_le_one : heatKernelMatrix (torusSrwRate 1 N) t x y ≤ 1 := by
    have hprob := isProbDist_heatKernelMatrix_torusSrwRate_row ht x
    exact hprob.sum_eq_one ▸ Finset.single_le_sum (fun z _ ↦ hprob.nonneg z) (Finset.mem_univ y)
  by_cases hN3 : 3 ≤ N
  · have hform : heatKernelMatrix (torusSrwRate 1 N) t x y =
        torusDoubleSrw1D N (t / 2) (x 0 - y 0) := by
      conv_lhs => rw [show t = 2 * (t / 2) by ring]
      exact heatKernelMatrix_torusSrwRate_one_two_mul_sub hN3 (t / 2) x y
    have hbd := torusDoubleSrw1D_zero_le_const_div N (by positivity : 0 ≤ t / 2)
    rw [← Real.sqrt_eq_rpow] at hbd ⊢
    have hsqrt_half : √t ≤ 2 * √(t / 2) := by
      rw [Real.sqrt_div ht 2, show 2 * (√t / √2) = 2 * √t / √2 by ring,
        le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      have h2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [Real.sqrt_nonneg t]
    have hdenom_pos2 : 0 < max (min (√t) (N : ℝ)) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hdenom_le : max (min (√t) (N : ℝ)) 1 ≤ 2 * max (min (√(t / 2)) (N : ℝ)) 1 := by
      rw [mul_max_of_nonneg _ _ zero_le_two]
      refine max_le_max ?_ (by norm_num)
      rw [mul_min_of_nonneg _ _ zero_le_two]
      exact min_le_min hsqrt_half (by linarith [Nat.cast_nonneg (α := ℝ) N])
    calc
      heatKernelMatrix (torusSrwRate 1 N) t x y
        ≤ torusDoubleSrw1D N (t / 2) 0 := hform ▸ torusDoubleSrw1D_le_zero (t / 2) _
      _ ≤ torus1DUpperConst / max (min (√(t / 2)) (N : ℝ)) 1 := hbd
      _ = (2 * torus1DUpperConst) / (2 * max (min (√(t / 2)) (N : ℝ)) 1) := by ring
      _ ≤ (2 * torus1DUpperConst) / max (min (√t) (N : ℝ)) 1 :=
          div_le_div_of_nonneg_left (by linarith [one_lt_torus1DUpperConst]) hdenom_pos2 hdenom_le
      _ ≤ C / max (min (√t) (N : ℝ)) 1 :=
          div_le_div_of_nonneg_right (le_max_left _ _) hdenom_pos2.le
  · have hN_le2 : (N : ℝ) ≤ 2 := by have := NeZero.pos N; exact_mod_cast (by omega : N ≤ 2)
    have hmax_le2 : max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1 ≤ 2 :=
      max_le ((min_le_right _ _).trans hN_le2) (by norm_num)
    have hmax_pos : 0 < max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc
      heatKernelMatrix (torusSrwRate 1 N) t x y ≤ 2 / 2 := by linarith
      _ ≤ 2 / max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1 :=
          div_le_div_of_nonneg_left zero_le_two hmax_pos hmax_le2
      _ ≤ C / max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1 :=
          div_le_div_of_nonneg_right (le_max_right _ _) hmax_pos.le

/-- Uniform multi-scale upper bound on the $d$-dimensional discrete torus heat kernel
`heatKernelMatrix (torusSrwRate d N) t x y` for every dimension `d : ℕ`, modulus `N ≥ 1`, and
time `0 ≤ t`. -/
theorem exists_heatKernelMatrix_torusSrwRate_le (d : ℕ) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] {t : ℝ}, 0 ≤ t → ∀ x y : Fin d → ZMod N,
      heatKernelMatrix (torusSrwRate d N) t x y ≤
        C / max (min (t ^ ((d : ℝ) / 2)) ((N : ℝ) ^ d)) 1 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_heatKernelMatrix_torusSrwRate_one_le
  refine ⟨C₁ ^ d, pow_pos hC₁_pos d, fun N _ {t} ht x y ↦ ?_⟩
  have hpow_denom : (max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1) ^ d =
      max (min (t ^ ((d : ℝ) / 2)) ((N : ℝ) ^ d)) 1 := by
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hmono : MonotoneOn (fun u : ℝ ↦ u ^ d) (Set.Ici 0) :=
        fun a ha b _ hab ↦ pow_le_pow_left₀ ha hab d
      have ht_nn : 0 ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ht _
      have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [hmono.map_max (le_min ht_nn hN_nn) zero_le_one, hmono.map_min ht_nn hN_nn,
        ← Real.rpow_natCast, ← Real.rpow_mul ht,
        show (1 : ℝ) / 2 * (d : ℝ) = (d : ℝ) / 2 by ring, one_pow]
  rw [heatKernelMatrix_torusSrwRate_eq_prod, ← hpow_denom, ← div_pow,
    show (C₁ / max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1) ^ d =
      ∏ _i : Fin d, (C₁ / max (min (t ^ ((1 : ℝ) / 2)) (N : ℝ)) 1) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  gcongr with i
  · exact fun j _ ↦ heatKernelMatrix_nonneg (hasNonnegOffDiag_torusSrwRate 1 N) ht _ _
  · exact hC₁ N ht (fun _ ↦ x i) (fun _ ↦ y i)

end HeatKernelUpperBounds

/-! ### 2. Multi-Scale Dirichlet Dissipation Rate and Two-Sided Heat-Kernel Bounds -/

section DirichletBounds

/-- Multi-scale dissipation profile $\Xi_{d, N}(t) = N^d e^{-2 t / \tau_{\mathrm{rel}}(N)} /
\max(\min(N^{d+2}, t^{d/2+1}), 1)$ governing `torusDirichletForm` along the relative heat-kernel
density. -/
def torusDirichletScale (d N : ℕ) (t : ℝ) : ℝ :=
  (N : ℝ) ^ d * Real.exp (-2 * t / torusRelaxationTime N) /
    max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1

/-- Definitional expansion of `ProbabilityTheory.torusDirichletScale`. -/
theorem torusDirichletScale_def (d N : ℕ) (t : ℝ) :
    torusDirichletScale d N t =
      (N : ℝ) ^ d * Real.exp (-2 * t / torusRelaxationTime N) /
        max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 := by
  rfl

/-- Pointwise nonnegativity of `torusDirichletScale d N t`. -/
theorem torusDirichletScale_nonneg (d N : ℕ) (t : ℝ) :
    0 ≤ torusDirichletScale d N t := by
  rw [torusDirichletScale_def]
  exact div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) d) (Real.exp_nonneg _))
    (zero_le_one.trans (le_max_right _ _))

/-- Strict positivity of `torusDirichletScale d N t` for `2 ≤ N` (where
`0 < torusRelaxationTime N`). -/
theorem torusDirichletScale_pos {d N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    0 < torusDirichletScale d N t := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [torusDirichletScale_def]
  exact div_pos (mul_pos (pow_pos hN_pos d) (Real.exp_pos _))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

private lemma rpow_half_add_one_eq_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    t ^ ((d : ℝ) / 2 + 1) = √t ^ (d + 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1; push_cast; ring

private lemma torusDirichletScale_denom_of_le_one (d N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 = 1 := by
  rw [rpow_half_add_one_eq_sqrt_pow ht0 d]
  exact max_eq_right ((min_le_right _ _).trans
    (pow_le_one₀ (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr ht1)))

private lemma torusDirichletScale_denom_of_mem_Icc (d : ℕ) {N : ℕ} {t : ℝ} (ht1 : 1 ≤ t)
    (htN : t ≤ (N : ℝ) ^ 2) :
    max (min ((N : ℝ) ^ (d + 2)) (t ^ ((d : ℝ) / 2 + 1))) 1 = √t ^ (d + 2) := by
  rw [rpow_half_add_one_eq_sqrt_pow (zero_le_one.trans ht1) d,
    min_eq_right (pow_le_pow_left₀ (Real.sqrt_nonneg t)
      (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg N, htN⟩) (d + 2)),
    max_eq_left (one_le_pow₀ (Real.one_le_sqrt.mpr ht1))]

private lemma torusDirichletScale_of_sq_le (d : ℕ) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (htN : (N : ℝ) ^ 2 ≤ t) :
    torusDirichletScale d N t =
      ((N : ℝ) ^ 2)⁻¹ * Real.exp (-2 * t / torusRelaxationTime N) := by
  have ht0 : 0 ≤ t := (sq_nonneg (N : ℝ)).trans htN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [torusDirichletScale_def, rpow_half_add_one_eq_sqrt_pow ht0 d,
    min_eq_left (pow_le_pow_left₀ hN_pos.le (Real.le_sqrt_of_sq_le htN) (d + 2)),
    max_eq_left (one_le_pow₀ (Nat.one_le_cast.mpr hN)), pow_add]
  field_simp [hN_pos.ne']

private lemma exp_neg_four_pi_sq_le_exp_relax {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (htN : t ≤ (N : ℝ) ^ 2) :
    Real.exp (-4 * Real.pi ^ 2) ≤ Real.exp (-2 * t / torusRelaxationTime N) := by
  have hτ_pos : 0 < torusRelaxationTime N := torusRelaxationTime_pos hN
  have hdiv : 2 * t / torusRelaxationTime N ≤ 4 * Real.pi ^ 2 := by
    rw [div_le_iff₀ hτ_pos]
    calc
      2 * t ≤ 4 * Real.pi ^ 2 * ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) := by
        have : 4 * Real.pi ^ 2 * ((N : ℝ) ^ 2 / (2 * Real.pi ^ 2)) = 2 * (N : ℝ) ^ 2 := by
          field_simp [Real.pi_ne_zero]; ring
        linarith
      _ ≤ 4 * Real.pi ^ 2 * torusRelaxationTime N :=
        mul_le_mul_of_nonneg_left (sq_div_two_mul_pi_sq_le_torusRelaxationTime hN) (by positivity)
  refine Real.exp_le_exp.mpr ?_
  rw [show -2 * t / torusRelaxationTime N = -(2 * t / torusRelaxationTime N) by ring]; linarith

private lemma torusEigenvalue_single_one {d N : ℕ} (hN : 2 ≤ N) (i : Fin d) :
    torusEigenvalue d N (Pi.single i 1) = torusSpectralGap N := by
  have _ : Fact (1 < N) := ⟨by omega⟩
  rw [torusEigenvalue_def, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp [ZMod.val_one, torusSpectralGap_def]

private lemma torusEigenvalue_single_sign {d N : ℕ} (hN : 3 ≤ N) (i : Fin d) (b : Bool) :
    torusEigenvalue d N (Pi.single i (if b then (1 : ZMod N) else -1)) = torusSpectralGap N := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hneg1 : (-1 : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by
      have hcast : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self, Nat.cast_one, sub_add_cancel]
      exact (eq_neg_of_add_eq_zero_left hcast).symm
    rw [torusEigenvalue_def, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Pi.single_eq_same, hneg1,
      ZMod.val_natCast_of_lt (by omega : N - 1 < N),
      torusEigenvalue1D_sub (by omega) (by omega), ← torusSpectralGap_def]
  · simpa using torusEigenvalue_single_one (by omega) i

private lemma antitone_torusDirichletForm_heatKernel {d N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Antitone (fun t : ℝ ↦ torusDirichletForm d N
      (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x)) :=
  fun _ _ hst ↦ by
    simp_rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq hN]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [torusEigenvalue_nonneg d N m]))
      (torusEigenvalue_nonneg d N m)

private lemma torusDoubleSrw1D_zero_sub_one_le_div_cube {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht1 : 1 ≤ t) (htN : t ≤ (N : ℝ) ^ 2) :
    torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 ≤
      (4 * Real.pi ^ 2 / (1 - Real.exp (-2))) / √t ^ 3 := by
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let s : ℝ := √t
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr ht1)
  have hexp2_nn : 0 ≤ Real.exp (-2) := Real.exp_nonneg _
  have hexp2_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨hB_ge1, hB_le, hB_exp⟩ := bucket_step_bounds hN_pos ht1 htN
  let B : ℕ := ⌊(N : ℝ) / s⌋₊
  have hfold : torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 ≤
      2 * (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N / 2),
        torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t) := by
    rw [torusDoubleSrw1D_zero_sub_one_eq hN t,
      show 2 * (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N / 2),
        torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t) =
        (N : ℝ)⁻¹ * (2 * ∑ j ∈ Finset.Icc 1 (N / 2),
          torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_rpos.le)
    simpa using sum_range_le_add_two_mul_sum_Icc (N := N)
      (f := fun j ↦ torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t))
      (fun j ↦ mul_nonneg (torusEigenvalue1D_nonneg N j) (Real.exp_nonneg _))
      (fun j _ hjN ↦ by rw [torusEigenvalue1D_sub hN_pos hjN.le])
  have hbucket := sum_Icc_bucket_le (M := N / 2) hB_ge1
    (g := fun k ↦ (2 * Real.pi ^ 2 / s ^ 2) * Real.exp (-2) ^ k)
    (h := fun j ↦ torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t))
    (fun k ↦ mul_nonneg (div_nonneg (by positivity) (sq_nonneg s)) (pow_nonneg hexp2_nn k))
    (fun j hj ↦ by
      let k := j / B
      have hj_lt : j < (k + 1) * B := calc
        j = B * k + j % B := (Nat.div_add_mod j B).symm
        _ < B * k + B := Nat.add_lt_add_left (Nat.mod_lt j (by dsimp [B, s]; omega)) _
        _ = (k + 1) * B := by ring
      have hj_le_kB : (j : ℝ) ≤ ((k : ℝ) + 1) * (B : ℝ) := by exact_mod_cast hj_lt.le
      have hjN_le : (j : ℝ) / (N : ℝ) ≤ ((k : ℝ) + 1) / s := by
        rw [div_le_div_iff₀ hN_rpos hs_pos]
        have h2 : (B : ℝ) * s ≤ (N : ℝ) := (le_div_iff₀ hs_pos).mp hB_le
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hlam_up : torusEigenvalue1D N j ≤
          (2 * Real.pi ^ 2 / s ^ 2) * ((k : ℝ) + 1) ^ 2 := calc
        torusEigenvalue1D N j ≤ 2 * Real.pi ^ 2 * ((j : ℝ) / (N : ℝ)) ^ 2 := by
          simpa [div_pow, mul_div_assoc] using torusEigenvalue1D_le_mul_sq N j
        _ ≤ 2 * Real.pi ^ 2 * (((k : ℝ) + 1) / s) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjN_le 2) (by positivity)
        _ = (2 * Real.pi ^ 2 / s ^ 2) * ((k : ℝ) + 1) ^ 2 := by ring
      have hsq_exp : ((k : ℝ) + 1) ^ 2 ≤ Real.exp (2 * (k : ℝ)) := calc
        ((k : ℝ) + 1) ^ 2 ≤ Real.exp (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (k : ℝ)) 2
        _ = Real.exp (2 * (k : ℝ)) := by rw [← Real.exp_natCast_mul]; push_cast; ring
      have hprod_exp : ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * torusEigenvalue1D N j * t) ≤
          Real.exp (-2) ^ k := calc
        ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * torusEigenvalue1D N j * t)
          ≤ Real.exp (2 * (k : ℝ)) * Real.exp (-4 * (k : ℝ)) :=
            mul_le_mul hsq_exp (Real.exp_le_exp.mpr (by linarith [hB_exp j hj]))
              (Real.exp_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (-2) ^ k := by rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
      calc
        torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t)
          ≤ ((2 * Real.pi ^ 2 / s ^ 2) * ((k : ℝ) + 1) ^ 2) *
              Real.exp (-2 * torusEigenvalue1D N j * t) :=
            mul_le_mul_of_nonneg_right hlam_up (Real.exp_nonneg _)
        _ = (2 * Real.pi ^ 2 / s ^ 2) *
              (((k : ℝ) + 1) ^ 2 * Real.exp (-2 * torusEigenvalue1D N j * t)) := by ring
        _ ≤ (2 * Real.pi ^ 2 / s ^ 2) * Real.exp (-2) ^ k :=
            mul_le_mul_of_nonneg_left hprod_exp (by positivity))
  rw [← Finset.mul_sum] at hbucket
  have hsum_bd := hbucket.trans (mul_le_mul hB_le
    (mul_le_mul_of_nonneg_left (sum_pow_le_one_div hexp2_nn hexp2_lt _) (by positivity))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ pow_nonneg hexp2_nn k))
    (by positivity))
  calc
    torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1
      ≤ 2 * (N : ℝ)⁻¹ * (((N : ℝ) / s) *
          ((2 * Real.pi ^ 2 / s ^ 2) * (1 / (1 - Real.exp (-2))))) :=
        hfold.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
    _ = (4 * Real.pi ^ 2 / (1 - Real.exp (-2))) / s ^ 3 := by
        field_simp [hN_rpos.ne', hs_pos.ne']; ring

private lemma torusDoubleSrw1D_lower_of_le_div_64 {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht1 : 1 ≤ t)
    (ht64 : 64 * t ≤ (N : ℝ) ^ 2) :
    (Real.exp (-1) / 16) / √t ≤ torusDoubleSrw1D N t 0 ∧
      (Real.exp (-1) / 4096) / √t ^ 3 ≤ torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 := by
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  let s : ℝ := √t
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr ht1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht0
  have h8s_le_N : 8 * s ≤ (N : ℝ) := by
    have hsq : (8 * s) ^ 2 ≤ (N : ℝ) ^ 2 := by rw [mul_pow, hs_sq]; linarith
    nlinarith
  let K : ℕ := ⌊(N : ℝ) / (8 * s)⌋₊
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr
    (Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr h8s_le_N)).ne'
  have hK_le : (K : ℝ) ≤ (N : ℝ) / (8 * s) := Nat.floor_le (by positivity)
  have h8K_le_N : 8 * K ≤ N := by
    have := (le_div_iff₀ (by positivity : 0 < 8 * s)).mp hK_le
    exact_mod_cast (by nlinarith : 8 * (K : ℝ) ≤ (N : ℝ))
  have hK_ge_div : (N : ℝ) / (16 * s) ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) / (8 * s))
    have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_ge1
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : 0 < 8 * s)).mp (by linarith : (N : ℝ) / (8 * s) < 2 * K)
    linarith
  have hexp_ge : ∀ j ≤ K, Real.exp (-1) ≤ Real.exp (-2 * torusEigenvalue1D N j * t) := by
    intro j hjK
    have hj_le_K : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hjK
    have hjN : (j : ℝ) / (N : ℝ) ≤ 1 / (8 * s) := by
      rw [div_le_div_iff₀ hN_rpos (by positivity)]
      have := (le_div_iff₀ (by positivity : 0 < 8 * s)).mp hK_le; nlinarith
    have hsq : ((j : ℝ) / (N : ℝ)) ^ 2 ≤ (1 / (8 * s)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hjN 2
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hlam_le : 2 * torusEigenvalue1D N j * t ≤ 1 := calc
      2 * torusEigenvalue1D N j * t
        ≤ 2 * (2 * Real.pi ^ 2 * ((j : ℝ) / (N : ℝ)) ^ 2) * s ^ 2 := by
          rw [hs_sq]; refine mul_le_mul_of_nonneg_right ?_ ht0
          linarith [torusEigenvalue1D_le_mul_sq N j, show 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 /
            (N : ℝ) ^ 2 = 2 * Real.pi ^ 2 * ((j : ℝ) / (N : ℝ)) ^ 2 by ring]
      _ ≤ 2 * (2 * Real.pi ^ 2 * (1 / (8 * s)) ^ 2) * s ^ 2 := by gcongr
      _ = Real.pi ^ 2 / 16 := by field_simp [hs_pos.ne']; ring
      _ ≤ 1 := by linarith
    exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · have hsub : Finset.Icc 1 K ⊆ Finset.range N := fun j hj ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
    rw [torusDoubleSrw1D_def]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, one_mul]
    have hsum_ge : (K : ℝ) * Real.exp (-1) ≤
        ∑ j ∈ Finset.range N, Real.exp (-2 * torusEigenvalue1D N j * t) := calc
      (K : ℝ) * Real.exp (-1) = ∑ _j ∈ Finset.Icc 1 K, Real.exp (-1) := by
        simp [Nat.card_Icc, show K + 1 - 1 = K by omega]
      _ ≤ ∑ j ∈ Finset.Icc 1 K, Real.exp (-2 * torusEigenvalue1D N j * t) :=
        Finset.sum_le_sum fun j hj ↦ hexp_ge j (Finset.mem_Icc.mp hj).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.exp_nonneg _
    calc
      (Real.exp (-1) / 16) / s = (N : ℝ)⁻¹ * (((N : ℝ) / (16 * s)) * Real.exp (-1)) := by
        field_simp [hN_rpos.ne', hs_pos.ne']
      _ ≤ (N : ℝ)⁻¹ * ((K : ℝ) * Real.exp (-1)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  · let K₀ : ℕ := (K + 1) / 2
    have hsub : Finset.Icc K₀ K ⊆ Finset.range N := fun j hj ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
    have hcard_ge : (K : ℝ) / 2 ≤ ((Finset.Icc K₀ K).card : ℝ) := by
      rw [Nat.card_Icc]
      have h2r : (K : ℝ) ≤ 2 * ((K + 1 - K₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ _)
      linarith
    have hterm_ge : ∀ j ∈ Finset.Icc K₀ K,
        (2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2) * Real.exp (-1) ≤
          torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t) := fun j hj ↦ by
      have hj_mem := Finset.mem_Icc.mp hj
      have hj_ge : (K : ℝ) / 2 ≤ (j : ℝ) := by
        have h2jr : (K : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : K ≤ 2 * j)
        linarith
      have hlam_ge : 2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ torusEigenvalue1D N j := calc
        2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2 = 8 * ((K : ℝ) / 2) ^ 2 / (N : ℝ) ^ 2 := by ring
        _ ≤ 8 * (j : ℝ) ^ 2 / (N : ℝ) ^ 2 := by gcongr
        _ ≤ torusEigenvalue1D N j := eight_mul_sq_div_sq_le_torusEigenvalue1D hN_pos (by omega)
      exact mul_le_mul hlam_ge (hexp_ge j hj_mem.2) (Real.exp_nonneg _)
        (torusEigenvalue1D_nonneg N j)
    rw [torusDoubleSrw1D_zero_sub_one_eq (by omega) t]
    have hsum_ge : ((K : ℝ) ^ 3 / (N : ℝ) ^ 2) * Real.exp (-1) ≤
        ∑ j ∈ Finset.range N,
          torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t) := calc
      ((K : ℝ) ^ 3 / (N : ℝ) ^ 2) * Real.exp (-1)
        = ((K : ℝ) / 2) * ((2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2) * Real.exp (-1)) := by ring
      _ ≤ ((Finset.Icc K₀ K).card : ℝ) *
            ((2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2) * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ = ∑ _j ∈ Finset.Icc K₀ K, (2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2) * Real.exp (-1) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc K₀ K,
            torusEigenvalue1D N j * Real.exp (-2 * torusEigenvalue1D N j * t) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun j _ _ ↦ mul_nonneg (torusEigenvalue1D_nonneg N j) (Real.exp_nonneg _)
    have hKN_ge : 1 / (16 * s) ≤ (K : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_rpos]
      have := (div_le_iff₀ (by positivity : 0 < 16 * s)).mp hK_ge_div; linarith
    calc
      (Real.exp (-1) / 4096) / s ^ 3 = (1 / (16 * s)) ^ 3 * Real.exp (-1) := by
        field_simp [hs_pos.ne']; ring
      _ ≤ ((K : ℝ) / (N : ℝ)) ^ 3 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKN_ge 3) (Real.exp_nonneg _)
      _ = (N : ℝ)⁻¹ * (((K : ℝ) ^ 3 / (N : ℝ) ^ 2) * Real.exp (-1)) := by field_simp [hN_rpos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)

private lemma torusSpectralGap_le_torusEigenvalue1D {N j : ℕ} (hN : 3 ≤ N) (hj1 : 1 ≤ j)
    (hjN : j < N) : torusSpectralGap N ≤ torusEigenvalue1D N j := by
  have hle_half : ∀ m : ℕ, 1 ≤ m → m ≤ N / 2 → torusSpectralGap N ≤ torusEigenvalue1D N m := by
    intro m hm1 hm2
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
    have h2m : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ N)
    have hsin : Real.sin (Real.pi * (1 : ℝ) / (N : ℝ)) ≤
        Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, div_nonneg (mul_nonneg Real.pi_pos.le zero_le_one) hN_pos.le])
        (by rw [div_le_div_iff₀ hN_pos zero_lt_two]; nlinarith [Real.pi_pos]) (by gcongr)
    rw [torusSpectralGap_def, torusEigenvalue1D_eq_two_mul_sq_sin,
      torusEigenvalue1D_eq_two_mul_sq_sin, Nat.cast_one]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (1 : ℝ) / (N : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        ((div_le_iff₀ hN_pos).mpr
          (by nlinarith [Real.pi_pos, show (3 : ℝ) ≤ N by exact_mod_cast hN]))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nn hsin 2) zero_le_two
  by_cases hj2 : j ≤ N / 2
  · exact hle_half j hj1 hj2
  · rw [← torusEigenvalue1D_sub (by omega) hjN.le]; exact hle_half (N - j) (by omega) (by omega)

private lemma two_mul_torusSpectralGap_le_torusEigenvalue1D {N j : ℕ} (hN : 3 ≤ N) (hj2 : 2 ≤ j)
    (hjN2 : j ≤ N - 2) : 2 * torusSpectralGap N ≤ torusEigenvalue1D N j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge4 : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have h2_ge : 2 * torusSpectralGap N ≤ torusEigenvalue1D N 2 := by
    rw [torusSpectralGap_def, torusEigenvalue1D_eq_two_mul_sq_sin,
      torusEigenvalue1D_eq_two_mul_sq_sin, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show Real.pi * 2 / (N : ℝ) = 2 * (Real.pi / (N : ℝ)) by ring, Real.sin_two_mul]
    have hcos_ge : √2 / 2 ≤ Real.cos (Real.pi / (N : ℝ)) :=
      Real.cos_pi_div_four ▸ Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (by gcongr)
    have hcos_sq : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (N : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ √2 / 2) hcos_ge 2
      have hval : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
      linarith
    calc
      2 * (2 * Real.sin (Real.pi / (N : ℝ)) ^ 2)
        = 4 * (1 / 2) * (2 * Real.sin (Real.pi / (N : ℝ)) ^ 2) := by ring
      _ ≤ 4 * Real.cos (Real.pi / (N : ℝ)) ^ 2 * (2 * Real.sin (Real.pi / (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (2 * Real.sin (Real.pi / (N : ℝ)) * Real.cos (Real.pi / (N : ℝ))) ^ 2 := by ring
  have hle_half : ∀ m : ℕ, 2 ≤ m → m ≤ N / 2 → torusEigenvalue1D N 2 ≤ torusEigenvalue1D N m := by
    intro m hm2 hm_half
    have h2m : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ N)
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hsin : Real.sin (Real.pi * (2 : ℝ) / (N : ℝ)) ≤ Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, div_nonneg (by positivity : 0 ≤ Real.pi * 2) hN_pos.le])
        (by rw [div_le_div_iff₀ hN_pos zero_lt_two]; nlinarith [Real.pi_pos]) (by gcongr)
    rw [torusEigenvalue1D_eq_two_mul_sq_sin, torusEigenvalue1D_eq_two_mul_sq_sin, Nat.cast_ofNat]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * 2 / (N : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        ((div_le_iff₀ hN_pos).mpr (by nlinarith [Real.pi_pos]))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nn hsin 2) zero_le_two
  by_cases hj_half : j ≤ N / 2
  · exact h2_ge.trans (hle_half j hj2 hj_half)
  · rw [← torusEigenvalue1D_sub (by omega) (by omega)]
    exact h2_ge.trans (hle_half (N - j) (by omega) (by omega))

private lemma mem_image_single_of_torusEigenvalue_lt {d N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {m : Fin d → ZMod N} (hm0 : m ≠ 0)
    (hlt : torusEigenvalue d N m < 2 * torusSpectralGap N) :
    m ∈ Finset.univ.image
      (fun p : Fin d × Bool ↦ Pi.single p.1 (if p.2 then (1 : ZMod N) else -1)) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, m i ≠ 0 := by by_contra! h; exact hm0 (funext h)
  have hi_val1 : 1 ≤ (m i).val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (m i)).mpr hi)
  have hi_ltN : (m i).val < N := ZMod.val_lt (m i)
  have hother : ∀ k : Fin d, k ≠ i → m k = 0 := fun k hki ↦ by
    by_contra hmk
    have hk_val1 : 1 ≤ (m k).val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (m k)).mpr hmk)
    have hsum2 : torusEigenvalue1D N (m i).val + torusEigenvalue1D N (m k).val ≤
        torusEigenvalue d N m := by
      rw [torusEigenvalue_def,
        ← Finset.sum_pair (f := fun j ↦ torusEigenvalue1D N (m j).val) hki.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ torusEigenvalue1D_nonneg N (m j).val
    linarith [torusSpectralGap_le_torusEigenvalue1D hN hi_val1 hi_ltN,
      torusSpectralGap_le_torusEigenvalue1D hN hk_val1 (ZMod.val_lt (m k))]
  have hnot_mid : ¬ (2 ≤ (m i).val ∧ (m i).val ≤ N - 2) := fun ⟨h2, hN2⟩ ↦ by
    have hsingle : torusEigenvalue1D N (m i).val ≤ torusEigenvalue d N m := by
      rw [torusEigenvalue_def]
      exact Finset.single_le_sum (fun j _ ↦ torusEigenvalue1D_nonneg N (m j).val)
        (Finset.mem_univ i)
    linarith [two_mul_torusSpectralGap_le_torusEigenvalue1D hN h2 hN2]
  rcases (by omega : (m i).val = 1 ∨ (m i).val = N - 1) with hv1 | hvN1
  · refine Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, funext fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; simpa [hv1] using ZMod.natCast_zmod_val (m k)
    · simp [Pi.single_eq_of_ne hki, hother k hki]
  · refine Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, funext fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki
      have hcast : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self, Nat.cast_one, sub_add_cancel]
      have hm_eq : m k = -1 := by
        rw [← ZMod.natCast_zmod_val (m k), hvN1]; exact eq_neg_of_add_eq_zero_left hcast
      simp [hm_eq]
    · simp [Pi.single_eq_of_ne hki, hother k hki]

private lemma exists_torusDirichletForm_heatKernelMatrix_ge {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₁ > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      C₁ * torusDirichletScale d N t ≤
        torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) := by
  let cA : ℝ := (d : ℝ) * Real.exp (-4) ^ d
  let cB1 : ℝ := 8 * Real.exp (-4 * Real.pi ^ 2) / 8 ^ (d + 2)
  let cB2 : ℝ := (d : ℝ) * (Real.exp (-1) / 16) ^ (d - 1) * (Real.exp (-1) / 4096)
  let C₁ : ℝ := min (min cA 8) (min cB1 cB2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hcA_pos : 0 < cA := by positivity
  have hcB1_pos : 0 < cB1 := by positivity
  have hcB2_pos : 0 < cB2 := by positivity
  have hC₁_pos : 0 < C₁ := lt_min (lt_min hcA_pos (by norm_num)) (lt_min hcB1_pos hcB2_pos)
  refine ⟨C₁, hC₁_pos, fun {N} _ hN {t} ht ↦ ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hτ_pos : 0 < torusRelaxationTime N := torusRelaxationTime_pos hN2
  have hexp_le_one : Real.exp (-2 * t / torusRelaxationTime N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ_pos.le)
  have hsingle_lb : ∀ u : ℝ, 0 ≤ u →
      (8 / (N : ℝ) ^ 2) * Real.exp (-2 * u / torusRelaxationTime N) ≤
        torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) u 0 x / torusUniform d N x) := fun u _ ↦ by
    let i₀ : Fin d := ⟨0, by omega⟩
    let m₀ : Fin d → ZMod N := Pi.single i₀ 1
    have h10 : (1 : ZMod N) ≠ 0 := by have _ : Fact (1 < N) := ⟨by omega⟩; exact one_ne_zero
    have hm₀_ne : m₀ ≠ 0 := fun h ↦ h10 (by simpa [m₀] using congrFun h i₀)
    rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq hN u]
    have hterm := Finset.single_le_sum
      (f := fun m ↦ torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * u))
      (fun m _ ↦ mul_nonneg (torusEigenvalue_nonneg d N m) (Real.exp_nonneg _))
      (Finset.mem_erase.mpr ⟨hm₀_ne, Finset.mem_univ m₀⟩)
    rw [torusEigenvalue_single_one hN2 i₀, show -2 * torusSpectralGap N * u =
      -2 * u / torusRelaxationTime N by rw [torusRelaxationTime_def, div_inv_eq_mul]; ring] at hterm
    exact (mul_le_mul_of_nonneg_right (eight_div_sq_le_torusSpectralGap hN2)
      (Real.exp_nonneg _)).trans hterm
  have hΞ_nn : 0 ≤ torusDirichletScale d N t := torusDirichletScale_nonneg d N t
  by_cases ht1 : t ≤ 1
  · have hΞ_le : torusDirichletScale d N t ≤ (N : ℝ) ^ d := by
      rw [torusDirichletScale_def, torusDirichletScale_denom_of_le_one d N ht ht1, div_one]
      exact mul_le_of_le_one_right (by positivity) hexp_le_one
    have hp0_ge : Real.exp (-4) ≤ torusDoubleSrw1D N t 0 :=
      (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_four_mul_le_torusDoubleSrw1D_zero ht)
    have hdiff_ge : Real.exp (-4) ≤ torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 :=
      (Real.exp_le_exp.mpr (by linarith)).trans
        (exp_neg_four_mul_le_torusDoubleSrw1D_zero_sub_one hN2 ht)
    have hpow_ge : Real.exp (-4) ^ (d - 1) ≤ torusDoubleSrw1D N t 0 ^ (d - 1) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hp0_ge (d - 1)
    have hC₁_le : C₁ ≤ cA := (min_le_left _ _).trans (min_le_left _ _)
    rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_mul_sub hN t]
    calc
      C₁ * torusDirichletScale d N t ≤ cA * (N : ℝ) ^ d :=
        mul_le_mul hC₁_le hΞ_le hΞ_nn hcA_pos.le
      _ = (d : ℝ) * (N : ℝ) ^ d * (Real.exp (-4) ^ (d - 1) * Real.exp (-4)) := by
          simp only [cA, ← pow_succ, Nat.sub_add_cancel hd]; ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_ge hdiff_ge (Real.exp_nonneg _)
              (pow_nonneg (torusDoubleSrw1D_zero_pos t).le _))
            (by positivity : 0 ≤ (d : ℝ) * (N : ℝ) ^ d)
          linarith
  · replace ht1 : 1 < t := not_le.mp ht1
    by_cases htN : (N : ℝ) ^ 2 ≤ t
    · calc
        C₁ * torusDirichletScale d N t ≤ 8 * torusDirichletScale d N t :=
          mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hΞ_nn
        _ = (8 / (N : ℝ) ^ 2) * Real.exp (-2 * t / torusRelaxationTime N) := by
            rw [torusDirichletScale_of_sq_le d hN1 htN]; ring
        _ ≤ _ := hsingle_lb t ht
    · replace htN : t < (N : ℝ) ^ 2 := not_le.mp htN
      have hΞ_le : torusDirichletScale d N t ≤ (N : ℝ) ^ d / √t ^ (d + 2) := by
        rw [torusDirichletScale_def, torusDirichletScale_denom_of_mem_Icc d ht1.le htN.le]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) hexp_le_one) (by positivity)
      by_cases ht64 : 64 * t ≤ (N : ℝ) ^ 2
      · obtain ⟨hp0_ge, hdiff_ge⟩ := torusDoubleSrw1D_lower_of_le_div_64 hN ht1.le ht64
        have hpow_ge : (Real.exp (-1) / 16) ^ (d - 1) / √t ^ (d - 1) ≤
            torusDoubleSrw1D N t 0 ^ (d - 1) :=
          div_pow (Real.exp (-1) / 16) (√t) (d - 1) ▸
            pow_le_pow_left₀ (by positivity) hp0_ge (d - 1)
        have hsu_pos : 0 < √t := Real.sqrt_pos.mpr (zero_lt_one.trans ht1)
        have hC₁_le : C₁ ≤ cB2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_mul_sub hN t]
        calc
          C₁ * torusDirichletScale d N t ≤ cB2 * ((N : ℝ) ^ d / √t ^ (d + 2)) :=
            mul_le_mul hC₁_le hΞ_le hΞ_nn hcB2_pos.le
          _ = (d : ℝ) * (N : ℝ) ^ d *
                (((Real.exp (-1) / 16) ^ (d - 1) / √t ^ (d - 1)) *
                  ((Real.exp (-1) / 4096) / √t ^ 3)) := by
              rw [show d + 2 = d - 1 + 3 by omega, pow_add]; simp only [cB2]
              field_simp [hsu_pos.ne']
          _ ≤ _ := by
              have := mul_le_mul_of_nonneg_left
                (mul_le_mul hpow_ge hdiff_ge (by positivity)
                  (pow_nonneg (torusDoubleSrw1D_zero_pos t).le _))
                (by positivity : 0 ≤ (d : ℝ) * (N : ℝ) ^ d)
              linarith
      · replace ht64 : (N : ℝ) ^ 2 < 64 * t := not_le.mp ht64
        have hN_le_8s : (N : ℝ) ≤ 8 * √t := by
          have hsq : (N : ℝ) ^ 2 ≤ (8 * √t) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht]; linarith
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq hN_rpos.le, Real.sqrt_sq (by positivity)] at this
        have hsu_pos : 0 < √t := Real.sqrt_pos.mpr (zero_lt_one.trans ht1)
        have hdiv_ge : (N : ℝ) ^ d / √t ^ (d + 2) ≤ 8 ^ (d + 2) / (N : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← mul_pow]
          exact pow_le_pow_left₀ hN_rpos.le hN_le_8s (d + 2)
        have hC₁_le : C₁ ≤ cB1 := (min_le_right _ _).trans (min_le_left _ _)
        have hexp_N2 := exp_neg_four_pi_sq_le_exp_relax hN2 (le_rfl : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2)
        calc
          C₁ * torusDirichletScale d N t ≤ cB1 * ((N : ℝ) ^ d / √t ^ (d + 2)) :=
            mul_le_mul hC₁_le hΞ_le hΞ_nn hcB1_pos.le
          _ ≤ cB1 * (8 ^ (d + 2) / (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv_ge hcB1_pos.le
          _ = (8 / (N : ℝ) ^ 2) * Real.exp (-4 * Real.pi ^ 2) := by
              simp only [cB1]; field_simp [hN_rpos.ne']
          _ ≤ (8 / (N : ℝ) ^ 2) * Real.exp (-2 * (N : ℝ) ^ 2 / torusRelaxationTime N) :=
              mul_le_mul_of_nonneg_left hexp_N2 (by positivity)
          _ ≤ torusDirichletForm d N
                (fun x ↦ heatKernelMatrix (torusSrwRate d N) ((N : ℝ) ^ 2) 0 x /
                  torusUniform d N x) := hsingle_lb ((N : ℝ) ^ 2) (by positivity)
          _ ≤ _ := antitone_torusDirichletForm_heatKernel hN htN.le

private def torusDirichletDiffConst (d : ℕ) : ℝ :=
  (d : ℝ) * torus1DUpperConst ^ (d - 1) * (4 * Real.pi ^ 2 / (1 - Real.exp (-2)))

private lemma torusDirichletDiffConst_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < torusDirichletDiffConst d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hexp2_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mul_pos (mul_pos hd_pos (pow_pos (zero_lt_one.trans one_lt_torus1DUpperConst) _))
    (div_pos (by positivity) (sub_pos.mpr hexp2_lt))

private lemma torusDirichletForm_heatKernel_le_of_mem_Icc {d N : ℕ} [NeZero N] (hd : 1 ≤ d)
    (hN : 3 ≤ N) {u : ℝ} (hu1 : 1 ≤ u) (huN : u ≤ (N : ℝ) ^ 2) :
    torusDirichletForm d N
      (fun x ↦ heatKernelMatrix (torusSrwRate d N) u 0 x / torusUniform d N x) ≤
      torusDirichletDiffConst d * (N : ℝ) ^ d / √u ^ (d + 2) := by
  have hN2 : 2 ≤ N := by omega
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hsu_pos : 0 < √u := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hu1)
  have hp0_le : torusDoubleSrw1D N u 0 ≤ torus1DUpperConst / √u := by
    have h := torusDoubleSrw1D_zero_le_const_div N hu0
    rwa [← Real.sqrt_eq_rpow, min_eq_left (Real.sqrt_le_iff.mpr ⟨hN_rpos.le, huN⟩),
      max_eq_left (Real.one_le_sqrt.mpr hu1)] at h
  have hp0_pow : torusDoubleSrw1D N u 0 ^ (d - 1) ≤
      torus1DUpperConst ^ (d - 1) / √u ^ (d - 1) :=
    div_pow torus1DUpperConst (√u) (d - 1) ▸
      pow_le_pow_left₀ (torusDoubleSrw1D_zero_pos u).le hp0_le (d - 1)
  have hdiff_le := torusDoubleSrw1D_zero_sub_one_le_div_cube hN2 hu1 huN
  have hdiff_nn : 0 ≤ torusDoubleSrw1D N u 0 - torusDoubleSrw1D N u 1 :=
    sub_nonneg.mpr (torusDoubleSrw1D_one_lt_zero hN2 u).le
  rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_mul_sub hN u]
  have hC0_nn : 0 ≤ torus1DUpperConst ^ (d - 1) / √u ^ (d - 1) :=
    div_nonneg (pow_nonneg (zero_lt_one.trans one_lt_torus1DUpperConst).le _)
      (pow_nonneg hsu_pos.le _)
  calc
    (d : ℝ) * (N : ℝ) ^ d * torusDoubleSrw1D N u 0 ^ (d - 1) *
        (torusDoubleSrw1D N u 0 - torusDoubleSrw1D N u 1)
      ≤ (d : ℝ) * (N : ℝ) ^ d * (torus1DUpperConst ^ (d - 1) / √u ^ (d - 1)) *
          ((4 * Real.pi ^ 2 / (1 - Real.exp (-2))) / √u ^ 3) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul hp0_pow hdiff_le hdiff_nn hC0_nn)
          (by positivity : 0 ≤ (d : ℝ) * (N : ℝ) ^ d)
        linarith
    _ = torusDirichletDiffConst d * (N : ℝ) ^ d / (√u ^ (d - 1) * √u ^ 3) := by
        simp only [torusDirichletDiffConst]; field_simp [hsu_pos.ne']
    _ = torusDirichletDiffConst d * (N : ℝ) ^ d / √u ^ (d + 2) := by
        rw [← pow_add, show d - 1 + 3 = d + 2 by omega]

private lemma exists_torusDirichletForm_heatKernelMatrix_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₂ > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) ≤
        C₂ * torusDirichletScale d N t := by
  let K_B : ℝ := torusDirichletDiffConst d
  let C₂_A : ℝ := (d : ℝ) * Real.exp (4 * Real.pi ^ 2)
  let C₂_B : ℝ := K_B * Real.exp (4 * Real.pi ^ 2)
  let C₂_C : ℝ := 4 * Real.pi ^ 2 * (d : ℝ) + K_B * 2 ^ (d + 2)
  let C₂ : ℝ := max (max C₂_A C₂_B) C₂_C
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hKB_pos : 0 < K_B := torusDirichletDiffConst_pos hd
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity : 0 < C₂_A)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hexp_cancel : Real.exp (4 * Real.pi ^ 2) * Real.exp (-4 * Real.pi ^ 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  refine ⟨C₂, hC₂_pos, fun {N} _ hN {t} ht ↦ ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hΞ_nn : 0 ≤ torusDirichletScale d N t := torusDirichletScale_nonneg d N t
  by_cases ht1 : t ≤ 1
  · have hexp_ge := exp_neg_four_pi_sq_le_exp_relax hN2
      (ht1.trans (one_le_pow₀ (Nat.one_le_cast.mpr hN1)))
    have hΞ_ge : Real.exp (-4 * Real.pi ^ 2) * (N : ℝ) ^ d ≤ torusDirichletScale d N t := by
      rw [torusDirichletScale_def, torusDirichletScale_denom_of_le_one d N ht ht1, div_one,
        mul_comm ((N : ℝ) ^ d)]
      exact mul_le_mul_of_nonneg_right hexp_ge (pow_nonneg hN_rpos.le d)
    have hp0_pow : torusDoubleSrw1D N t 0 ^ (d - 1) ≤ 1 :=
      pow_le_one₀ (torusDoubleSrw1D_zero_pos t).le (torusDoubleSrw1D_zero_le_one ht)
    have hdiff_le : torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 ≤ 1 := by
      linarith [torusDoubleSrw1D_zero_le_one (N := N) ht, torusDoubleSrw1D_nonneg hN ht 1]
    have hdiff_nn : 0 ≤ torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1 :=
      sub_nonneg.mpr (torusDoubleSrw1D_one_lt_zero hN2 t).le
    rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_mul_sub hN t]
    calc
      (d : ℝ) * (N : ℝ) ^ d * torusDoubleSrw1D N t 0 ^ (d - 1) *
          (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1)
        ≤ (d : ℝ) * (N : ℝ) ^ d * (1 * 1) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul hp0_pow hdiff_le hdiff_nn zero_le_one)
            (by positivity : 0 ≤ (d : ℝ) * (N : ℝ) ^ d)
          linarith
      _ = (d : ℝ) * (Real.exp (4 * Real.pi ^ 2) * Real.exp (-4 * Real.pi ^ 2)) *
            (N : ℝ) ^ d := by rw [hexp_cancel]; ring
      _ = C₂_A * (Real.exp (-4 * Real.pi ^ 2) * (N : ℝ) ^ d) := by simp only [C₂_A]; ring
      _ ≤ C₂_A * torusDirichletScale d N t := mul_le_mul_of_nonneg_left hΞ_ge (by positivity)
      _ ≤ C₂ * torusDirichletScale d N t :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hΞ_nn
  · replace ht1 : 1 < t := not_le.mp ht1
    by_cases htN : t ≤ (N : ℝ) ^ 2
    · have hΞ_ge : Real.exp (-4 * Real.pi ^ 2) * ((N : ℝ) ^ d / √t ^ (d + 2)) ≤
          torusDirichletScale d N t := by
        rw [torusDirichletScale_def, torusDirichletScale_denom_of_mem_Icc d ht1.le htN,
          mul_div_assoc', mul_comm (Real.exp _)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_neg_four_pi_sq_le_exp_relax hN2 htN) (by positivity))
          (by positivity)
      calc
        torusDirichletForm d N
            (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x)
          ≤ K_B * (N : ℝ) ^ d / √t ^ (d + 2) :=
            torusDirichletForm_heatKernel_le_of_mem_Icc hd hN ht1.le htN
        _ = K_B * (Real.exp (4 * Real.pi ^ 2) * Real.exp (-4 * Real.pi ^ 2)) *
              ((N : ℝ) ^ d / √t ^ (d + 2)) := by rw [hexp_cancel]; ring
        _ = C₂_B * (Real.exp (-4 * Real.pi ^ 2) * ((N : ℝ) ^ d / √t ^ (d + 2))) := by
            simp only [C₂_B]; ring
        _ ≤ C₂_B * torusDirichletScale d N t := mul_le_mul_of_nonneg_left hΞ_ge (by positivity)
        _ ≤ C₂ * torusDirichletScale d N t :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hΞ_nn
    · replace htN : (N : ℝ) ^ 2 < t := not_le.mp htN
      let γ : ℝ := torusSpectralGap N
      have hexp_γ : -2 * γ * t = -2 * t / torusRelaxationTime N := by
        simp only [γ, torusRelaxationTime_def, div_inv_eq_mul]; ring
      rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq hN t,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : Fin d → ZMod N))
          (fun m ↦ torusEigenvalue d N m < 2 * γ)]
      let S_low := (Finset.univ.erase (0 : Fin d → ZMod N)).filter
        (fun m ↦ torusEigenvalue d N m < 2 * γ)
      let S_high := (Finset.univ.erase (0 : Fin d → ZMod N)).filter
        (fun m ↦ ¬ torusEigenvalue d N m < 2 * γ)
      have hlow_bd : ∑ m ∈ S_low,
          torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t) ≤
          (4 * Real.pi ^ 2 * (d : ℝ)) * torusDirichletScale d N t := by
        have hsub_img : S_low ⊆ Finset.univ.image
            (fun p : Fin d × Bool ↦ Pi.single p.1 (if p.2 then (1 : ZMod N) else -1)) :=
          fun m hm ↦ mem_image_single_of_torusEigenvalue_lt hN
            (Finset.ne_of_mem_erase (Finset.mem_filter.mp hm).1) (Finset.mem_filter.mp hm).2
        have hcard_le : (S_low.card : ℝ) ≤ 2 * (d : ℝ) := by
          have hc1 : S_low.card ≤ (Finset.univ : Finset (Fin d × Bool)).card :=
            (Finset.card_le_card hsub_img).trans Finset.card_image_le
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc1
          exact_mod_cast (by omega : S_low.card ≤ 2 * d)
        have hterm_low : ∀ m ∈ S_low,
            torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t) ≤
              γ * Real.exp (-2 * γ * t) := fun m hm ↦ by
          rcases Finset.mem_image.mp (hsub_img hm) with ⟨⟨i, b⟩, _, rfl⟩
          rw [torusEigenvalue_single_sign hN i b]
        calc
          ∑ m ∈ S_low, torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t)
            ≤ ∑ _m ∈ S_low, γ * Real.exp (-2 * γ * t) := Finset.sum_le_sum hterm_low
          _ = (S_low.card : ℝ) * (γ * Real.exp (-2 * γ * t)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (d : ℝ)) * ((2 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
                Real.exp (-2 * t / torusRelaxationTime N)) := by
              rw [hexp_γ]
              exact mul_le_mul hcard_le
                (mul_le_mul_of_nonneg_right (torusSpectralGap_le N) (Real.exp_nonneg _))
                (mul_nonneg (torusSpectralGap_pos hN2).le (Real.exp_nonneg _)) (by positivity)
          _ = (4 * Real.pi ^ 2 * (d : ℝ)) * torusDirichletScale d N t := by
              rw [torusDirichletScale_of_sq_le d hN1 htN.le]; ring
      have hhigh_bd : ∑ m ∈ S_high,
          torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t) ≤
          (K_B * 2 ^ (d + 2)) * torusDirichletScale d N t := by
        let t' : ℝ := (N : ℝ) ^ 2 / 2
        have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
        have ht'1 : 1 ≤ t' := by simp only [t']; nlinarith
        have ht'N : t' ≤ (N : ℝ) ^ 2 := by simp only [t']; nlinarith
        have hterm_high : ∀ m ∈ S_high,
            torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t) ≤
              Real.exp (-2 * γ * t) *
                (torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t')) :=
          fun m hm ↦ by
            have hm_ge : 2 * γ ≤ torusEigenvalue d N m := not_lt.mp (Finset.mem_filter.mp hm).2
            have hlam_nn := torusEigenvalue_nonneg d N m
            have hexp_split : -2 * torusEigenvalue d N m * t ≤
                -2 * γ * t + -2 * torusEigenvalue d N m * t' := by
              have h1 := mul_le_mul_of_nonneg_right
                (by linarith : 2 * γ + torusEigenvalue d N m ≤ 2 * torusEigenvalue d N m) ht
              have h2 := mul_le_mul_of_nonneg_left htN.le hlam_nn
              simp only [t']; linarith
            rw [mul_left_comm (Real.exp (-2 * γ * t)), ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_split) hlam_nn
        have hE_t' : torusDirichletForm d N
            (fun x ↦ heatKernelMatrix (torusSrwRate d N) t' 0 x / torusUniform d N x) ≤
            K_B * 2 ^ (d + 2) * ((N : ℝ) ^ 2)⁻¹ := by
          have hsqrt_t' : (N : ℝ) / 2 ≤ √t' := by
            rw [Real.sqrt_div (by positivity) 2, Real.sqrt_sq hN_rpos.le]
            exact div_le_div_of_nonneg_left hN_rpos.le (Real.sqrt_pos.mpr zero_lt_two)
              (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
          calc
            torusDirichletForm d N
                (fun x ↦ heatKernelMatrix (torusSrwRate d N) t' 0 x / torusUniform d N x)
              ≤ K_B * (N : ℝ) ^ d / ((N : ℝ) / 2) ^ (d + 2) :=
                (torusDirichletForm_heatKernel_le_of_mem_Icc hd hN ht'1 ht'N).trans
                  (div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (pow_le_pow_left₀ (by positivity) hsqrt_t' (d + 2)))
            _ = K_B * 2 ^ (d + 2) * ((N : ℝ) ^ 2)⁻¹ := by
                rw [div_pow, pow_add]; field_simp [hN_rpos.ne']
        calc
          ∑ m ∈ S_high, torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t)
            ≤ Real.exp (-2 * γ * t) * ∑ m ∈ S_high,
                torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t') :=
              (Finset.sum_le_sum hterm_high).trans_eq (Finset.mul_sum _ _ _).symm
          _ ≤ Real.exp (-2 * t / torusRelaxationTime N) *
                torusDirichletForm d N
                  (fun x ↦ heatKernelMatrix (torusSrwRate d N) t' 0 x / torusUniform d N x) := by
              rw [hexp_γ, torusDirichletForm_heatKernelMatrix_div_torusUniform_eq hN t']
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun m _ _ ↦ mul_nonneg (torusEigenvalue_nonneg d N m) (Real.exp_nonneg _))
                (Real.exp_nonneg _)
          _ ≤ Real.exp (-2 * t / torusRelaxationTime N) *
                (K_B * 2 ^ (d + 2) * ((N : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hE_t' (Real.exp_nonneg _)
          _ = (K_B * 2 ^ (d + 2)) * torusDirichletScale d N t := by
              rw [torusDirichletScale_of_sq_le d hN1 htN.le]; ring
      calc
        (∑ m ∈ S_low, torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t)) +
            ∑ m ∈ S_high, torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t)
          ≤ C₂_C * torusDirichletScale d N t := by
            linarith [add_le_add hlow_bd hhigh_bd,
              show (4 * Real.pi ^ 2 * (d : ℝ)) * torusDirichletScale d N t +
                (K_B * 2 ^ (d + 2)) * torusDirichletScale d N t =
                C₂_C * torusDirichletScale d N t by simp only [C₂_C]; ring]
        _ ≤ C₂ * torusDirichletScale d N t :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hΞ_nn

/-- Matching two-sided multi-scale bounds on `torusDirichletForm` along the relative heat-kernel
density for every dimension `1 ≤ d`, modulus `3 ≤ N`, and time `0 ≤ t`. -/
theorem exists_torusDirichletForm_heatKernelMatrix_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      C₁ * torusDirichletScale d N t ≤
        torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) ∧
      torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) ≤
        C₂ * torusDirichletScale d N t := by
  obtain ⟨C₁, hC₁, hge⟩ := exists_torusDirichletForm_heatKernelMatrix_ge hd
  obtain ⟨C₂, hC₂, hle⟩ := exists_torusDirichletForm_heatKernelMatrix_le hd
  exact ⟨C₁, hC₁, C₂, hC₂, fun {N} _ hN {t} ht ↦ ⟨hge hN ht, hle hN ht⟩⟩

/-- Hypothesis-sharpness witness at `N = 2`: because `discreteTorusGraph 1 2` collapses `+1` and
`-1` into a single edge of jump rate `1 / 2` (decay rate `2` rather than `2 * γ_2 = 4`), no finite
constant `C₂` can bound `torusDirichletForm 1 2` above by `C₂ * torusDirichletScale 1 2 t` for all
`0 ≤ t`. -/
theorem not_exists_torusDirichletForm_heatKernelMatrix_le_two :
    ¬ ∃ C₂ > 0, ∀ {t : ℝ}, 0 ≤ t →
      torusDirichletForm 1 2
          (fun x ↦ heatKernelMatrix (torusSrwRate 1 2) t 0 x / torusUniform 1 2 x) ≤
        C₂ * torusDirichletScale 1 2 t := by
  rintro ⟨C₂, _, hbd⟩
  let t : ℝ := max (2 * C₂) 0 + 1
  have ht : 0 ≤ t := by positivity
  have hlhs : Real.exp (-2 * t) ≤
      torusDirichletForm 1 2
        (fun x ↦ heatKernelMatrix (torusSrwRate 1 2) t 0 x / torusUniform 1 2 x) := by
    rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_sum_neighborFinset]
    let z₁ : Fin 1 → ZMod 2 := fun _ ↦ 1
    have hadj : z₁ ∈ (SimpleGraph.discreteTorusGraph 1 2).neighborFinset 0 := by
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.discreteTorusGraph_adj]
      refine ⟨0, 1, Or.inl rfl, fun h ↦ ?_, funext fun i ↦ by fin_cases i; simp [z₁]⟩
      have h0 : (0 : ZMod 2) = 1 := congrFun h 0; revert h0; decide
    have hnn : ∀ z ∈ (SimpleGraph.discreteTorusGraph 1 2).neighborFinset 0,
        0 ≤ heatKernelMatrix (torusSrwRate 1 2) (2 * t) 0 0 -
          heatKernelMatrix (torusSrwRate 1 2) (2 * t) 0 z := fun z _ ↦ by
      rw [heatKernelMatrix_torusSrwRate_one_two (2 * t) 0 0,
        heatKernelMatrix_torusSrwRate_one_two (2 * t) 0 z]
      simp only [sub_self, Pi.zero_apply, ↓reduceIte]
      split_ifs <;> linarith [Real.exp_pos (-(2 * t))]
    have hz1 : ((0 : Fin 1 → ZMod 2) - z₁) 0 ≠ 0 := by simp [z₁]
    calc
      Real.exp (-2 * t)
        = heatKernelMatrix (torusSrwRate 1 2) (2 * t) 0 0 -
            heatKernelMatrix (torusSrwRate 1 2) (2 * t) 0 z₁ := by
          rw [heatKernelMatrix_torusSrwRate_one_two (2 * t) 0 0,
            heatKernelMatrix_torusSrwRate_one_two (2 * t) 0 z₁]
          simp only [sub_self, Pi.zero_apply, ↓reduceIte, hz1]
          rw [show -(2 * t) = -2 * t by ring]; ring
      _ ≤ ∑ z ∈ (SimpleGraph.discreteTorusGraph 1 2).neighborFinset 0,
            (heatKernelMatrix (torusSrwRate 1 2) (2 * t) 0 0 -
              heatKernelMatrix (torusSrwRate 1 2) (2 * t) 0 z) :=
          Finset.single_le_sum hnn hadj
      _ = (2 : ℝ) ^ 1 / 2 * ∑ z ∈ (SimpleGraph.discreteTorusGraph 1 2).neighborFinset 0,
            (heatKernelMatrix (torusSrwRate 1 2) (2 * t) 0 0 -
              heatKernelMatrix (torusSrwRate 1 2) (2 * t) 0 z) := by ring
  have hτ2 : torusRelaxationTime 2 = (2 : ℝ)⁻¹ := by
    rw [torusRelaxationTime_def, torusSpectralGap_def, torusEigenvalue1D_def, Nat.cast_one,
      Nat.cast_ofNat, show 2 * Real.pi * 1 / 2 = Real.pi by ring, Real.cos_pi]; norm_num
  have hrhs : torusDirichletScale 1 2 t ≤ 2 * Real.exp (-4 * t) := by
    rw [torusDirichletScale_def, hτ2, pow_one, Nat.cast_ofNat,
      show -2 * t / (2 : ℝ)⁻¹ = -4 * t by ring]
    exact div_le_self (by positivity) (le_max_right _ _)
  have hexp_ineq : Real.exp (-2 * t) ≤ 2 * C₂ * Real.exp (-4 * t) :=
    hlhs.trans ((hbd ht).trans (by nlinarith [le_max_left (2 * C₂) 0, Real.exp_nonneg (-4 * t)]))
  have hmul := mul_le_mul_of_nonneg_right hexp_ineq (Real.exp_nonneg (4 * t))
  rw [← Real.exp_add, show -2 * t + 4 * t = 2 * t by ring, mul_assoc, ← Real.exp_add,
    show -4 * t + 4 * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  linarith [Real.add_one_le_exp (2 * t), show 2 * C₂ ≤ t - 1 by simp [t]]

end DirichletBounds

/-! ### 3. Spectral-Gap Total Variation Lower Bound and Witnessing Event -/

section TotalVariationLowerBound

private lemma sum_mul_sub_le_tvDistVec {S : Type*} [Fintype S] {μ ν ψ : S → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1) :
    ∑ x : S, ψ x * μ x - ∑ x : S, ψ x * ν x ≤ tvDistVec μ ν := by
  classical
  let A : Finset S := Finset.univ.filter (fun x ↦ ν x ≤ μ x)
  have heq : ∑ x : S, μ x = ∑ x : S, ν x := hμ.sum_eq_one.trans hν.sum_eq_one.symm
  have hpos : ∑ x ∈ A, ψ x * (μ x - ν x) ≤ ∑ x ∈ A, (μ x - ν x) :=
    Finset.sum_le_sum fun x hx ↦
      mul_le_of_le_one_left (sub_nonneg.mpr (Finset.mem_filter.mp hx).2) (hψ1 x)
  have hneg : ∑ x ∈ Aᶜ, ψ x * (μ x - ν x) ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos (hψ0 x)
      (sub_nonpos.mpr (le_of_not_ge fun h ↦ Finset.mem_compl.mp hx (Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, h⟩)))
  calc
    ∑ x : S, ψ x * μ x - ∑ x : S, ψ x * ν x
      = ∑ x : S, ψ x * (μ x - ν x) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x ∈ A, ψ x * (μ x - ν x) + ∑ x ∈ Aᶜ, ψ x * (μ x - ν x) :=
          (Finset.sum_add_sum_compl A _).symm
    _ ≤ ∑ x ∈ A, (μ x - ν x) := by linarith
    _ ≤ |∑ x ∈ A, (μ x - ν x)| := le_abs_self _
    _ ≤ tvDistVec μ ν := abs_sum_sub_le_tvDistVec heq A

/-- Spectral-gap total variation lower bound on the discrete torus: for `1 ≤ d`, `3 ≤ N`, and
`0 ≤ t`, the total variation distance between `heatKernelMatrix (torusSrwRate d N) t 0` and
`torusUniform d N` is at least `(1 / 2) * exp(-t / torusRelaxationTime N)`. -/
theorem half_mul_exp_le_tvDistVec_heatKernelMatrix {d N : ℕ} [NeZero N]
    (hd : 1 ≤ d) (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-t / torusRelaxationTime N) ≤
      tvDistVec (heatKernelMatrix (torusSrwRate d N) t 0) (torusUniform d N) := by
  let μ : (Fin d → ZMod N) → ℝ := heatKernelMatrix (torusSrwRate d N) t 0
  let π : (Fin d → ZMod N) → ℝ := torusUniform d N
  have hμ_prob : IsProbDist μ := isProbDist_heatKernelMatrix_torusSrwRate_row ht 0
  have hπ_prob : IsProbDist π := isProbDist_torusUniform d N
  let i₀ : Fin d := ⟨0, hd⟩
  let m₀ : Fin d → ZMod N := Pi.single i₀ 1
  let ψ : (Fin d → ZMod N) → ℝ := fun x ↦ (1 + (star (ZMod.piAddChar N m₀ x)).re) / 2
  have hre_abs : ∀ x : Fin d → ZMod N, |(star (ZMod.piAddChar N m₀ x)).re| ≤ 1 := fun x ↦
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_star, ZMod.norm_piAddChar])
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ by simp only [ψ]; linarith [(abs_le.mp (hre_abs x)).1]
  have hψ1 : ∀ x, ψ x ≤ 1 := fun x ↦ by simp only [ψ]; linarith [(abs_le.mp (hre_abs x)).2]
  have h10 : (1 : ZMod N) ≠ 0 := by have _ : Fact (1 < N) := ⟨by omega⟩; exact one_ne_zero
  have hm₀_ne : m₀ ≠ 0 := fun h ↦ h10 (by simpa [m₀] using congrFun h i₀)
  have hchar_sum_zero : ∑ x : Fin d → ZMod N, (star (ZMod.piAddChar N m₀ x)).re = 0 := by
    have hne_char : ZMod.piAddChar N (-m₀) ≠ 0 := fun h ↦
      hm₀_ne (neg_eq_zero.mp (ZMod.piAddChar_injective N
        (h.trans (ZMod.piAddChar_zero_left N).symm)))
    have hsum_c : ∑ x : Fin d → ZMod N, star (ZMod.piAddChar N m₀ x) = 0 := by
      simp_rw [ZMod.star_piAddChar]; rw [AddChar.sum_eq_ite]; simp [hne_char]
    rw [← Complex.re_sum, hsum_c, Complex.zero_re]
  have hdft_re : ∑ x : Fin d → ZMod N, (star (ZMod.piAddChar N m₀ x)).re * μ x =
      Real.exp (-t / torusRelaxationTime N) := by
    have hdft := congrArg Complex.re (piDFT_heatKernelMatrix_torusSrwRate_zero hN t m₀)
    rw [Complex.ofReal_re, torusEigenvalue_single_one (by omega) i₀,
      show -torusSpectralGap N * t = -t / torusRelaxationTime N by
        rw [torusRelaxationTime_def, div_inv_eq_mul]; ring] at hdft
    rw [← hdft, ZMod.piDFT_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [μ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hexp_μ : ∑ x : Fin d → ZMod N, ψ x * μ x =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-t / torusRelaxationTime N) := by
    simp_rw [show ∀ x, ψ x * μ x = (1 / 2 : ℝ) * μ x +
      (1 / 2 : ℝ) * ((star (ZMod.piAddChar N m₀ x)).re * μ x) from fun _ ↦ by simp only [ψ]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hμ_prob.sum_eq_one, hdft_re, mul_one]
  have hexp_π : ∑ x : Fin d → ZMod N, ψ x * π x = 1 / 2 := by
    simp_rw [show ∀ x, ψ x * π x = (1 / 2 : ℝ) * π x +
      ((star (ZMod.piAddChar N m₀ x)).re * ((1 / 2 : ℝ) * ((N : ℝ) ^ d)⁻¹)) from
        fun _ ↦ by simp only [ψ, π, torusUniform_apply]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hπ_prob.sum_eq_one,
      hchar_sum_zero, zero_mul, mul_one, add_zero]
  linarith [sum_mul_sub_le_tvDistVec hμ_prob hπ_prob hψ0 hψ1]

/-- Variational event formulation of `half_mul_exp_le_tvDistVec_heatKernelMatrix`: for `1 ≤ d`,
`3 ≤ N`, and `0 ≤ t`, there exists an event `B : Finset (Fin d → ZMod N)` on which the heat-kernel
mass exceeds the uniform mass by at least `(1 / 2) * exp(-t / torusRelaxationTime N)`. -/
theorem exists_finset_heatKernelMatrix_sub_torusUniform_ge {d N : ℕ} [NeZero N]
    (hd : 1 ≤ d) (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    ∃ B : Finset (Fin d → ZMod N),
      ∑ x ∈ B, torusUniform d N x + (1 / 2 : ℝ) * Real.exp (-t / torusRelaxationTime N) ≤
        ∑ x ∈ B, heatKernelMatrix (torusSrwRate d N) t 0 x := by
  classical
  let μ : (Fin d → ZMod N) → ℝ := heatKernelMatrix (torusSrwRate d N) t 0
  let π : (Fin d → ZMod N) → ℝ := torusUniform d N
  have heq : ∑ x : Fin d → ZMod N, μ x = ∑ x : Fin d → ZMod N, π x :=
    (isProbDist_heatKernelMatrix_torusSrwRate_row ht 0).sum_eq_one.trans
      (isProbDist_torusUniform d N).sum_eq_one.symm
  have htv_lb := half_mul_exp_le_tvDistVec_heatKernelMatrix hd hN ht
  rw [tvDistVec_eq_sup' heq] at htv_lb
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun A : Finset (Fin d → ZMod N) ↦ |∑ x ∈ A, (μ x - π x)|)
  rw [hA] at htv_lb
  by_cases hsign : 0 ≤ ∑ x ∈ A, (μ x - π x)
  · refine ⟨A, ?_⟩
    rw [abs_of_nonneg hsign, Finset.sum_sub_distrib] at htv_lb; linarith
  · refine ⟨Aᶜ, ?_⟩
    have hcompl : ∑ x ∈ Aᶜ, (μ x - π x) = -∑ x ∈ A, (μ x - π x) := by
      linarith [Finset.sum_add_sum_compl A (fun x ↦ μ x - π x),
        show ∑ x : Fin d → ZMod N, (μ x - π x) = 0 by rw [Finset.sum_sub_distrib, heq, sub_self]]
    rw [abs_of_neg (not_le.mp hsign), ← hcompl, Finset.sum_sub_distrib] at htv_lb; linarith

end TotalVariationLowerBound

end ProbabilityTheory

end
