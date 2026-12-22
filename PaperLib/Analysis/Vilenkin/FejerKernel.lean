module

public import PaperLib.Analysis.Fourier.Vilenkin.System

import Mathlib.Algebra.Ring.GeomSum

/-!
# Vilenkin Fejér Kernels, Dirichlet Partial Sum Identities, and Lacunary Lower Bounds

This module develops the Vilenkin Fej\'er kernel `K_n(x) = n^{-1} \sum_{k < n} D_k(x)` on
`Vilenkin.Group m`, convolution representation of Fej\'er means `\sigma_n f`, exact shifting and
one-step radix-block recurrences for partial sums of Dirichlet kernels `\sum_{u < n} D_u(x)`,
and the Blahota--G\'at--Goginava pointwise lower bound along the lacunary index sequence
`n_A = \sum_{j = 0}^A M_{2j}`.

## Main declarations

- `Vilenkin.fejerKernel`, `Vilenkin.fejerKernel_def`, `Vilenkin.fejerKernel_zero`,
  `Vilenkin.fejerKernel_one`, `Vilenkin.natCast_mul_fejerKernel`, `Vilenkin.norm_fejerKernel_le`,
  `Vilenkin.continuous_fejerKernel`, `Vilenkin.measurable_fejerKernel`,
  `Vilenkin.integrable_fejerKernel`, `Vilenkin.dependsOn_fejerKernel`,
  `Vilenkin.fejerMean_eq_integral_fejerKernel`: definition, regularity, finite-coordinate
  dependence, and convolution identity for the Vilenkin Fej\'er kernel.
- `Vilenkin.sum_dirichletKernel_add_radix`, `Vilenkin.sum_dirichletKernel_radix_succ`,
  `Vilenkin.sum_range_rademacher_eq_zero_of_ne`, `Vilenkin.one_sub_rademacher_mul_sum_geom`,
  `Vilenkin.sum_dirichletKernel_radix_eq_zero_of_ne`,
  `Vilenkin.one_sub_rademacher_mul_sum_dirichletKernel_radix`: radix-shifted and radix-block
  summation formulas for Vilenkin Dirichlet kernels.
- `Vilenkin.lacunaryIndex`, `Vilenkin.lacunaryIndex_def`, `Vilenkin.lacunaryIndex_zero`,
  `Vilenkin.lacunaryIndex_succ`, `Vilenkin.lacunaryIndex_pos`,
  `Vilenkin.three_mul_lacunaryIndex_le`, `Vilenkin.lacunaryIndex_lt_radix_succ`,
  `Vilenkin.lacunaryIndex_lt_radix_add_two`, `Vilenkin.lacunaryIndex_le_two_mul_radix`,
  `Vilenkin.lacunaryFejerKernel_lower`, `Vilenkin.lacunaryFejerKernel_lower_of_lt`: the lacunary
  index sequence `n_A` and the Blahota--G\'at--Goginava lower bound for
  `n_{A - 1} |K_{n_{A - 1}}(x)|`.

## References

* George Tephnadze, *Fejér means of Vilenkin-Fourier series*, arXiv:1410.6186 (2014) (source
  licensed under CC-PDDC).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace Vilenkin

open PaperLib.Vilenkin

/-! ### Section 1: Vilenkin Fejér kernel -/

/-- The `n`-th Vilenkin Fej\'er kernel `K_n(x) = n^{-1} \sum_{k < n} D_k(x)`. -/
noncomputable def fejerKernel (m : ℕ → ℕ) (n : ℕ) (x : Group m) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x

/-- Definitional unfolding of `Vilenkin.fejerKernel`. -/
theorem fejerKernel_def (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    fejerKernel m n x = (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x :=
  rfl

/-- The `0`-th Vilenkin Fej\'er kernel vanishes identically. -/
@[simp]
theorem fejerKernel_zero (m : ℕ → ℕ) (x : Group m) : fejerKernel m 0 x = 0 := by
  simp [fejerKernel_def]

/-- The `1`-st Vilenkin Fej\'er kernel vanishes identically. -/
@[simp]
theorem fejerKernel_one (m : ℕ → ℕ) (x : Group m) : fejerKernel m 1 x = 0 := by
  simp [fejerKernel_def]

/-- Unnormalized Fej\'er kernel identity `n * K_n(x) = \sum_{k < n} D_k(x)` for all `n : ℕ`. -/
theorem natCast_mul_fejerKernel (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    (n : ℂ) * fejerKernel m n x = ∑ k ∈ Finset.range n, dirichletKernel m k x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [fejerKernel_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul]

/-- Pointwise norm bound `‖dirichletKernel m n x‖ ≤ n`. -/
theorem norm_dirichletKernel_le (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    ‖dirichletKernel m n x‖ ≤ (n : ℝ) := by
  rw [dirichletKernel_def]
  exact (norm_sum_le _ _).trans (by simp [norm_vilenkinFun])

/-- Pointwise norm bound `‖fejerKernel m n x‖ ≤ n`. -/
theorem norm_fejerKernel_le (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    ‖fejerKernel m n x‖ ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [fejerKernel_def, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, dirichletKernel m k x‖
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖dirichletKernel m k x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (n : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k hk ↦
            (norm_dirichletKernel_le m k x).trans (Nat.cast_le.2 (Finset.mem_range.1 hk).le))
          (by positivity)
      _ = (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul]

/-- Every Vilenkin Fej\'er kernel `fejerKernel m n` is continuous on `Vilenkin.Group m`. -/
@[fun_prop]
theorem continuous_fejerKernel (m : ℕ → ℕ) (n : ℕ) : Continuous (fejerKernel m n) := by
  change Continuous fun x ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_dirichletKernel m k)

/-- Every Vilenkin Fej\'er kernel `fejerKernel m n` is measurable on `Vilenkin.Group m`. -/
@[fun_prop]
theorem measurable_fejerKernel (m : ℕ → ℕ) (n : ℕ) : Measurable (fejerKernel m n) := by
  change Measurable fun x ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_dirichletKernel m k)

/-- Every Vilenkin Fej\'er kernel `fejerKernel m n` is `haarMeasure m hm`-integrable. -/
theorem integrable_fejerKernel (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    Integrable (fejerKernel m n) (haarMeasure m hm) := by
  change Integrable (fun x ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x) _
  exact (integrable_finsetSum _ fun k _ ↦ integrable_dirichletKernel m hm k).const_mul _

/-- For `n ≤ radix m N + 1`, `fejerKernel m n` depends only on coordinates `k < N`. -/
theorem dependsOn_fejerKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n N : ℕ}
    (hn : n ≤ radix m N + 1) : DependsOn (fejerKernel m n) (Finset.range N) := fun x y hxy ↦ by
  rw [fejerKernel_def, fejerKernel_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact dependsOn_dirichletKernel hm
    (Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.mem_range.1 hk) hn)) hxy

/-- Convolution representation of Vilenkin Fej\'er means:
`\sigma_n f(x) = \int f(y) K_n(x - y)\,d\mu(y)`. -/
theorem fejerMean_eq_integral_fejerKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (x : Group m) :
    fejerMean m hm n f x = ∫ y, f y * fejerKernel m n (x - y) ∂haarMeasure m hm := by
  have hint_k :
      ∀ k ∈ Finset.range n,
        Integrable (fun y ↦ f y * dirichletKernel m k (x - y)) (haarMeasure m hm) := fun k _ ↦ by
    have hm_sub : Measurable (fun y : Group m ↦ dirichletKernel m k (x - y)) := by
      have heq :
          (fun y : Group m ↦ dirichletKernel m k (x - y)) =
            dirichletKernel m k ∘ (fun y ↦ x + (-y)) := by
        ext y; rw [Function.comp_apply, sub_eq_add_neg]
      rw [heq]
      exact (measurable_dirichletKernel m k).comp ((measurable_const_add x).comp measurable_neg)
    exact hf.mul_bdd hm_sub.aestronglyMeasurable
      (ae_of_all _ fun y ↦ norm_dirichletKernel_le m k (x - y))
  rw [fejerMean_def]
  simp_rw [partialSum_eq_integral_dirichletKernel hm _ hf x]
  rw [← integral_finsetSum _ hint_k, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [fejerKernel_def, ← Finset.mul_sum, mul_left_comm]

/-! ### Section 2: Dirichlet partial sum shifting and radix-block identities -/

private lemma sum_range_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (s M : ℕ) :
    ∑ n ∈ Finset.range (s * M), f n =
      ∑ b ∈ Finset.range s, ∑ r ∈ Finset.range M, f (r + b * M) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_comm]

private lemma rademacher_eq_one_of_apply_eq_zero {m : ℕ → ℕ} {k : ℕ} {x : Group m}
    (hx : x k = 0) : rademacher m k x = 1 := by
  rw [rademacher_def, hx, ZMod.val_zero]
  simp

private lemma dirichletKernel_radix_eq_zero_of_lt {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {a b : ℕ} (hab : a < b) {x : Group m} (hxa : x a ≠ 0) :
    dirichletKernel m (radix m b) x = 0 := by
  refine dirichletKernel_radix_of_notMem hm fun hx ↦ ?_
  exact hxa (mem_zeroCylinder_iff.1 hx a hab)

/-- Shifted Dirichlet partial sum identity: for `r ≤ M_N`,
`\sum_{u < M_N + r} D_u(x) = \sum_{u < M_N} D_u(x) + r D_{M_N}(x) +`
`\psi_{M_N}(x) \sum_{j < r} D_j(x)`. -/
theorem sum_dirichletKernel_add_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {r N : ℕ}
    (hr : r ≤ radix m N) (x : Group m) :
    ∑ u ∈ Finset.range (radix m N + r), dirichletKernel m u x =
      (∑ u ∈ Finset.range (radix m N), dirichletKernel m u x) +
        (r : ℂ) * dirichletKernel m (radix m N) x +
        vilenkinFun m (radix m N) x * ∑ j ∈ Finset.range r, dirichletKernel m j x := by
  rw [Finset.sum_range_add]
  have hterm :
      ∀ j ∈ Finset.range r,
        dirichletKernel m (radix m N + j) x =
          dirichletKernel m (radix m N) x +
            vilenkinFun m (radix m N) x * dirichletKernel m j x := fun j hj ↦ by
    rw [add_comm]
    exact dirichletKernel_add_radix hm (le_trans (Finset.mem_range.1 hj).le hr) x
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, add_assoc]

/-- One-step radix-block recurrence for `\sum_{u < M_{N + 1}} D_u(x)`. -/
theorem sum_dirichletKernel_radix_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (N : ℕ)
    (x : Group m) :
    ∑ u ∈ Finset.range (radix m (N + 1)), dirichletKernel m u x =
      (radix m N : ℂ) * dirichletKernel m (radix m N) x *
          (∑ b ∈ Finset.range (m N), ∑ t ∈ Finset.range b, rademacher m N x ^ t) +
        (∑ b ∈ Finset.range (m N), rademacher m N x ^ b) *
          ∑ r ∈ Finset.range (radix m N), dirichletKernel m r x := by
  rw [radix_succ, sum_range_mul _ (m N) (radix m N)]
  have hpt :
      ∀ b ∈ Finset.range (m N), ∀ r ∈ Finset.range (radix m N),
        dirichletKernel m (r + b * radix m N) x =
          dirichletKernel m (radix m N) x * (∑ t ∈ Finset.range b, rademacher m N x ^ t) +
            rademacher m N x ^ b * dirichletKernel m r x := by
    intro b hb r hr
    have hb' : b < m N := Finset.mem_range.1 hb
    have hr' : r < radix m N := Finset.mem_range.1 hr
    rw [add_comm r (b * radix m N), dirichletKernel_def, Finset.sum_range_add,
      ← dirichletKernel_def, dirichletKernel_mul_radix hm hb'.le x]
    congr 1
    rw [dirichletKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [add_comm (b * radix m N) j,
      vilenkinFun_add_mul_radix hm (lt_trans (Finset.mem_range.1 hj) hr') hb' x]
  have hinner :
      ∀ b ∈ Finset.range (m N),
        (∑ r ∈ Finset.range (radix m N), dirichletKernel m (r + b * radix m N) x) =
          (radix m N : ℂ) * dirichletKernel m (radix m N) x *
              (∑ t ∈ Finset.range b, rademacher m N x ^ t) +
            rademacher m N x ^ b * ∑ r ∈ Finset.range (radix m N), dirichletKernel m r x := by
    intro b hb
    rw [Finset.sum_congr rfl (hpt b hb), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Character orthogonality sum `\sum_{b < m_k} r_k(x)^b = 0` when `0 < m_k` and `x_k \ne 0`. -/
theorem sum_range_rademacher_eq_zero_of_ne {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k)
    {x : Group m} (hxk : x k ≠ 0) :
    ∑ b ∈ Finset.range (m k), rademacher m k x ^ b = 0 := by
  have hne : NeZero (m k) := ⟨hk.ne'⟩
  have hbij :
      ∑ b ∈ Finset.range (m k), rademacher m k x ^ b =
        ∑ t : ZMod (m k), (ZMod.stdAddChar (N := m k)).mulShift (x k) t := by
    refine Finset.sum_bij (fun b _ ↦ (b : ZMod (m k))) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_ fun b _ ↦ ?_
    · intro b₁ hb₁ b₂ hb₂ h_eq
      have hval := congrArg ZMod.val h_eq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 hb₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 hb₂)] at hval
    · intro t _
      exact ⟨t.val, Finset.mem_range.2 (ZMod.val_lt t), ZMod.natCast_zmod_val t⟩
    · rw [rademacher_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        AddChar.mulShift_apply, mul_comm]
  rw [hbij]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (m k) hxk)

/-- Telescoping geometric-sum identity
`(1 - r_k(x)) \sum_{b < m_k} \sum_{t < b} r_k(x)^t = m_k` when `0 < m_k` and `x_k \ne 0`. -/
theorem one_sub_rademacher_mul_sum_geom {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k)
    {x : Group m} (hxk : x k ≠ 0) :
    (1 - rademacher m k x) *
        ∑ b ∈ Finset.range (m k), ∑ t ∈ Finset.range b, rademacher m k x ^ t =
      (m k : ℂ) := by
  rw [Finset.mul_sum]
  simp_rw [mul_neg_geom_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, sum_range_rademacher_eq_zero_of_ne hk hxk, sub_zero]

/-- Vanishing of `\sum_{u < M_N} D_u(x)` when `k < s`, `2 * s < N`, `x_{2k} \ne 0`,
and `x_{2s} \ne 0`. -/
theorem sum_dirichletKernel_radix_eq_zero_of_ne {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {k s N : ℕ} (hks : k < s) (hsN : 2 * s < N) {x : Group m}
    (hxk : x (2 * k) ≠ 0) (hxs : x (2 * s) ≠ 0) :
    ∑ u ∈ Finset.range (radix m N), dirichletKernel m u x = 0 := by
  induction N, hsN using Nat.le_induction with
  | base =>
    rw [sum_dirichletKernel_radix_succ hm (2 * s) x,
      dirichletKernel_radix_eq_zero_of_lt hm (by omega : 2 * k < 2 * s) hxk,
      sum_range_rademacher_eq_zero_of_ne (lt_of_lt_of_le (by omega) (hm (2 * s))) hxs]
    simp
  | succ n hn ih =>
    rw [sum_dirichletKernel_radix_succ hm n x,
      dirichletKernel_radix_eq_zero_of_lt hm (by omega : 2 * k < n) hxk, ih]
    simp

/-- Exact formula `(1 - r_{2k}(x)) \sum_{u < M_N} D_u(x) = M_N M_{2k}` when `2 * k < N`,
`x_{2k} \ne 0`, and `x_j = 0` for all `j < N` with `j \ne 2 * k`. -/
theorem one_sub_rademacher_mul_sum_dirichletKernel_radix {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {k N : ℕ} (hkN : 2 * k < N) {x : Group m}
    (hx0 : ∀ j < N, j ≠ 2 * k → x j = 0) (hxk : x (2 * k) ≠ 0) :
    (1 - rademacher m (2 * k) x) * ∑ u ∈ Finset.range (radix m N), dirichletKernel m u x =
      (radix m N : ℂ) * (radix m (2 * k) : ℂ) := by
  have hrec :
      ∀ n, 2 * k + 1 ≤ n → n ≤ N →
        (1 - rademacher m (2 * k) x) * ∑ u ∈ Finset.range (radix m n), dirichletKernel m u x =
          (radix m n : ℂ) * (radix m (2 * k) : ℂ) := by
    intro n hkn hnN
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hkn) with rfl | hgt
      · have hxcyl : x ∈ zeroCylinder m (2 * k) :=
          mem_zeroCylinder_iff.2 fun j hj ↦ hx0 j (by omega) (by omega)
        rw [sum_dirichletKernel_radix_succ hm (2 * k) x,
          dirichletKernel_radix_of_mem hm hxcyl,
          sum_range_rademacher_eq_zero_of_ne (lt_of_lt_of_le (by omega) (hm (2 * k))) hxk,
          zero_mul, add_zero]
        calc
          (1 - rademacher m (2 * k) x) *
              ((radix m (2 * k) : ℂ) * (radix m (2 * k) : ℂ) *
                ∑ b ∈ Finset.range (m (2 * k)),
                  ∑ t ∈ Finset.range b, rademacher m (2 * k) x ^ t)
              = (radix m (2 * k) : ℂ) * (radix m (2 * k) : ℂ) *
                  ((1 - rademacher m (2 * k) x) *
                    ∑ b ∈ Finset.range (m (2 * k)),
                      ∑ t ∈ Finset.range b, rademacher m (2 * k) x ^ t) := by ring
          _ = (radix m (2 * k) : ℂ) * (radix m (2 * k) : ℂ) * (m (2 * k) : ℂ) := by
            rw [one_sub_rademacher_mul_sum_geom
              (lt_of_lt_of_le (by omega) (hm (2 * k))) hxk]
          _ = (radix m (2 * k + 1) : ℂ) * (radix m (2 * k) : ℂ) := by
            rw [radix_succ, Nat.cast_mul]; ring
      · have hxn : x n = 0 := hx0 n (by omega) (by omega)
        have hrad1 : rademacher m n x = 1 := rademacher_eq_one_of_apply_eq_zero hxn
        rw [sum_dirichletKernel_radix_succ hm n x,
          dirichletKernel_radix_eq_zero_of_lt hm (by omega : 2 * k < n) hxk]
        simp only [mul_zero, zero_mul, zero_add, hrad1, one_pow, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
        calc
          (1 - rademacher m (2 * k) x) *
              ((m n : ℂ) * ∑ r ∈ Finset.range (radix m n), dirichletKernel m r x)
              = (m n : ℂ) * ((1 - rademacher m (2 * k) x) *
                  ∑ r ∈ Finset.range (radix m n), dirichletKernel m r x) := by ring
          _ = (m n : ℂ) * ((radix m n : ℂ) * (radix m (2 * k) : ℂ)) := by
            rw [ih hgt (by omega)]
          _ = (radix m (n + 1) : ℂ) * (radix m (2 * k) : ℂ) := by
            rw [radix_succ, Nat.cast_mul]; ring
  exact hrec N hkN le_rfl

/-! ### Section 3: Lacunary index sequence and Blahota–Gát–Goginava lower bound -/

/-- The lacunary index sequence `n_0 = M_0`, `n_{A + 1} = M_{2(A + 1)} + n_A`. -/
def lacunaryIndex (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => radix m 0
  | A + 1 => radix m (2 * (A + 1)) + lacunaryIndex m A

/-- Base case `lacunaryIndex m 0 = radix m 0`. -/
@[simp]
theorem lacunaryIndex_zero (m : ℕ → ℕ) : lacunaryIndex m 0 = radix m 0 :=
  rfl

/-- Recursive step `lacunaryIndex m (A + 1) = radix m (2 * (A + 1)) + lacunaryIndex m A`. -/
@[simp]
theorem lacunaryIndex_succ (m : ℕ → ℕ) (A : ℕ) :
    lacunaryIndex m (A + 1) = radix m (2 * (A + 1)) + lacunaryIndex m A :=
  rfl

/-- Closed-form sum representation `lacunaryIndex m A = \sum_{j = 0}^A M_{2j}`. -/
theorem lacunaryIndex_def (m : ℕ → ℕ) (A : ℕ) :
    lacunaryIndex m A = ∑ j ∈ Finset.range (A + 1), radix m (2 * j) := by
  induction A with
  | zero => simp
  | succ A ih => rw [lacunaryIndex_succ, Finset.sum_range_succ, ih, add_comm]

/-- Every lacunary index `lacunaryIndex m A` is positive. -/
theorem lacunaryIndex_pos (m : ℕ → ℕ) (A : ℕ) : 0 < lacunaryIndex m A := by
  induction A with
  | zero => simp
  | succ A ih => rw [lacunaryIndex_succ]; omega

private lemma four_mul_radix_le_radix_add_two {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (j : ℕ) :
    4 * radix m j ≤ radix m (j + 2) := by
  rw [radix_succ, radix_succ, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith [hm j, hm (j + 1)])

/-- Growth bound `3 * lacunaryIndex m A ≤ 4 * radix m (2 * A)`. -/
theorem three_mul_lacunaryIndex_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    3 * lacunaryIndex m A ≤ 4 * radix m (2 * A) := by
  induction A with
  | zero => simp
  | succ A ih =>
    have hstep : 4 * radix m (2 * A) ≤ radix m (2 * (A + 1)) := by
      simpa [Nat.mul_add] using four_mul_radix_le_radix_add_two hm (2 * A)
    rw [lacunaryIndex_succ]
    omega

/-- Upper bound `lacunaryIndex m A < radix m (2 * A + 1)`. -/
theorem lacunaryIndex_lt_radix_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    lacunaryIndex m A < radix m (2 * A + 1) := by
  have h3 : 3 * lacunaryIndex m A ≤ 4 * radix m (2 * A) := three_mul_lacunaryIndex_le hm A
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  have hMpos : 0 < radix m (2 * A) := radix_pos hmpos (2 * A)
  have h2 : 2 * radix m (2 * A) ≤ radix m (2 * A + 1) := by
    rw [radix_succ]
    exact Nat.mul_le_mul_right _ (hm (2 * A))
  omega

/-- Upper bound `lacunaryIndex m A < radix m (2 * A + 2)`. -/
theorem lacunaryIndex_lt_radix_add_two {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    lacunaryIndex m A < radix m (2 * A + 2) :=
  lt_trans (lacunaryIndex_lt_radix_succ hm A) (radix_strictMono hm (by omega))

/-- Upper bound `lacunaryIndex m A ≤ 2 * radix m (2 * A)`. -/
theorem lacunaryIndex_le_two_mul_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    lacunaryIndex m A ≤ 2 * radix m (2 * A) := by
  have h3 : 3 * lacunaryIndex m A ≤ 4 * radix m (2 * A) := three_mul_lacunaryIndex_le hm A
  omega

private lemma norm_sum_dirichletKernel_le (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    ‖∑ u ∈ Finset.range n, dirichletKernel m u x‖ ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : 2 * ∑ u ∈ Finset.range n, u ≤ n * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith
  have hreal : 2 * ∑ u ∈ Finset.range n, (u : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h : ((2 * ∑ u ∈ Finset.range n, u : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) :=
      Nat.cast_le.2 hnat
    push_cast at h
    simpa [sq] using h
  calc
    ‖∑ u ∈ Finset.range n, dirichletKernel m u x‖
        ≤ ∑ u ∈ Finset.range n, ‖dirichletKernel m u x‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ Finset.range n, (u : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ norm_dirichletKernel_le m u x
    _ ≤ (n : ℝ) ^ 2 / 2 := by linarith

private lemma norm_sum_dirichletKernel_lacunaryIndex_tail {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {k s B : ℕ} (hks : k < s) (hsB : s ≤ B) {x : Group m}
    (hxk : x (2 * k) ≠ 0) (hxs : x (2 * s) ≠ 0) :
    ‖∑ u ∈ Finset.range (lacunaryIndex m B), dirichletKernel m u x‖ =
      ‖∑ u ∈ Finset.range (lacunaryIndex m s), dirichletKernel m u x‖ := by
  induction B, hsB using Nat.le_induction with
  | base => rfl
  | succ B hsB ih =>
    have hle : lacunaryIndex m B ≤ radix m (2 * (B + 1)) := by
      simpa [Nat.mul_add] using (lacunaryIndex_lt_radix_add_two hm B).le
    rw [lacunaryIndex_succ, sum_dirichletKernel_add_radix hm hle x,
      sum_dirichletKernel_radix_eq_zero_of_ne hm hks (by omega : 2 * s < 2 * (B + 1)) hxk hxs,
      dirichletKernel_radix_eq_zero_of_lt hm (by omega : 2 * k < 2 * (B + 1)) hxk,
      zero_add, mul_zero, zero_add, norm_mul, norm_vilenkinFun, one_mul, ih]

private lemma sum_dirichletKernel_lacunaryIndex_succ_of_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {k j : ℕ} (hkj : k ≤ j) {x : Group m} (hxk : x (2 * k) ≠ 0) :
    ∑ u ∈ Finset.range (lacunaryIndex m (j + 1)), dirichletKernel m u x =
      (∑ u ∈ Finset.range (radix m (2 * (j + 1))), dirichletKernel m u x) +
        rademacher m (2 * (j + 1)) x *
          ∑ u ∈ Finset.range (lacunaryIndex m j), dirichletKernel m u x := by
  have hle : lacunaryIndex m j ≤ radix m (2 * (j + 1)) := by
    simpa [Nat.mul_add] using (lacunaryIndex_lt_radix_add_two hm j).le
  rw [lacunaryIndex_succ, sum_dirichletKernel_add_radix hm hle x,
    dirichletKernel_radix_eq_zero_of_lt hm (by omega : 2 * k < 2 * (j + 1)) hxk,
    vilenkinFun_radix hm (2 * (j + 1)) x, mul_zero, add_zero]

/-- Blahota--G\'at--Goginava lower bound for Vilenkin Fej\'er kernels along the lacunary index
sequence `lacunaryIndex m`: when `k + 3 ≤ A`, `k + 2 ≤ s < A`, `x_{2k} \ne 0`, `x_{2s} \ne 0`,
and `x_j = 0` for all `j < 2 * s` with `j \ne 2 * k`,
`(M_{2k} * M_{2s}) / 4 ≤ n_{A - 1} * ‖K_{n_{A - 1}}(x)‖`. -/
theorem lacunaryFejerKernel_lower {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {A k s : ℕ}
    (hk : k + 3 ≤ A) (hks : k + 2 ≤ s) (hsA : s < A) (x : Group m)
    (hx0 : ∀ j < 2 * s, j ≠ 2 * k → x j = 0) (hxk : x (2 * k) ≠ 0) (hxs : x (2 * s) ≠ 0) :
    (radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ) / 4 ≤
      (lacunaryIndex m (A - 1) : ℝ) * ‖fejerKernel m (lacunaryIndex m (A - 1)) x‖ := by
  have hA : 2 < A := lt_of_lt_of_le (by omega) hk
  have hsA1 : s ≤ A - 1 := by omega
  let S : ℕ → ℂ := fun n ↦ ∑ u ∈ Finset.range n, dirichletKernel m u x
  have htele :
      ∀ B, k ≤ B → B ≤ s - 1 →
        (1 - rademacher m (2 * k) x) * S (lacunaryIndex m B) =
          (1 - rademacher m (2 * k) x) * S (lacunaryIndex m k) +
            ∑ u ∈ Finset.Ico (k + 1) (B + 1),
              (radix m (2 * u) : ℂ) * (radix m (2 * k) : ℂ) := by
    intro B hkB hBs
    induction B with
    | zero =>
      obtain rfl : k = 0 := by omega
      simp [S]
    | succ B ih =>
      rcases eq_or_lt_of_le hkB with rfl | hkB_lt
      · simp [S]
      · have hB1s : 2 * (B + 1) < 2 * s := by omega
        have hxB1 : x (2 * (B + 1)) = 0 := hx0 (2 * (B + 1)) hB1s (by omega)
        have hrad1 : rademacher m (2 * (B + 1)) x = 1 := rademacher_eq_one_of_apply_eq_zero hxB1
        have hstep := sum_dirichletKernel_lacunaryIndex_succ_of_le hm (by omega : k ≤ B) hxk
        have hrad_sum :
            (1 - rademacher m (2 * k) x) * S (radix m (2 * (B + 1))) =
              (radix m (2 * (B + 1)) : ℂ) * (radix m (2 * k) : ℂ) :=
          one_sub_rademacher_mul_sum_dirichletKernel_radix hm (by omega : 2 * k < 2 * (B + 1))
            (fun j hj hjk ↦ hx0 j (lt_trans hj hB1s) hjk) hxk
        have hIco :
            Finset.Ico (k + 1) (B + 2) = insert (B + 1) (Finset.Ico (k + 1) (B + 1)) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        dsimp only [S] at hstep ih ⊢
        rw [hstep, mul_add, hrad1, one_mul, hrad_sum, ih (by omega) (by omega),
          hIco, Finset.sum_insert (by simp)]
        ring
  have hs1_eq : s - 1 + 1 = s := by omega
  have hpre :
      (1 - rademacher m (2 * k) x) * S (lacunaryIndex m (s - 1)) =
        (1 - rademacher m (2 * k) x) * S (lacunaryIndex m k) +
          ∑ u ∈ Finset.Ico (k + 1) s,
            (radix m (2 * u) : ℂ) * (radix m (2 * k) : ℂ) := by
    simpa [hs1_eq] using htele (s - 1) (by omega) le_rfl
  have hs_step :
      S (lacunaryIndex m s) =
        S (radix m (2 * s)) + rademacher m (2 * s) x * S (lacunaryIndex m (s - 1)) := by
    have h := sum_dirichletKernel_lacunaryIndex_succ_of_le hm (by omega : k ≤ s - 1) hxk
    simpa [hs1_eq] using h
  have hs_main :
      (1 - rademacher m (2 * k) x) * S (radix m (2 * s)) =
        (radix m (2 * s) : ℂ) * (radix m (2 * k) : ℂ) :=
    one_sub_rademacher_mul_sum_dirichletKernel_radix hm (by omega : 2 * k < 2 * s) hx0 hxk
  have hdecomp :
      (1 - rademacher m (2 * k) x) * S (lacunaryIndex m s) =
        (radix m (2 * s) : ℂ) * (radix m (2 * k) : ℂ) +
          rademacher m (2 * s) x *
            (∑ u ∈ Finset.Ico (k + 1) s, (radix m (2 * u) : ℂ) * (radix m (2 * k) : ℂ)) +
          rademacher m (2 * s) x *
            ((1 - rademacher m (2 * k) x) * S (lacunaryIndex m k)) := by
    calc
      (1 - rademacher m (2 * k) x) * S (lacunaryIndex m s)
          = (1 - rademacher m (2 * k) x) * S (radix m (2 * s)) +
              rademacher m (2 * s) x *
                ((1 - rademacher m (2 * k) x) * S (lacunaryIndex m (s - 1))) := by
            rw [hs_step]; ring
      _ = (radix m (2 * s) : ℂ) * (radix m (2 * k) : ℂ) +
            rademacher m (2 * s) x *
              (∑ u ∈ Finset.Ico (k + 1) s, (radix m (2 * u) : ℂ) * (radix m (2 * k) : ℂ)) +
            rademacher m (2 * s) x *
              ((1 - rademacher m (2 * k) x) * S (lacunaryIndex m k)) := by
          rw [hs_main, hpre]; ring
  set M2k : ℝ := (radix m (2 * k) : ℝ)
  set M2s : ℝ := (radix m (2 * s) : ℝ)
  have hrad_diff : ‖1 - rademacher m (2 * k) x‖ ≤ 2 := by
    calc
      ‖1 - rademacher m (2 * k) x‖ ≤ ‖(1 : ℂ)‖ + ‖rademacher m (2 * k) x‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_rademacher]; norm_num
  have hSk_le : ‖S (lacunaryIndex m k)‖ ≤ (8 / 9 : ℝ) * M2k ^ 2 := by
    have h3 : (lacunaryIndex m k : ℝ) ≤ (4 / 3 : ℝ) * M2k := by
      have h3nat : ((3 * lacunaryIndex m k : ℕ) : ℝ) ≤ ((4 * radix m (2 * k) : ℕ) : ℝ) :=
        Nat.cast_le.2 (three_mul_lacunaryIndex_le hm k)
      push_cast at h3nat
      linarith
    calc
      ‖S (lacunaryIndex m k)‖ ≤ (lacunaryIndex m k : ℝ) ^ 2 / 2 :=
        norm_sum_dirichletKernel_le m (lacunaryIndex m k) x
      _ ≤ ((4 / 3 : ℝ) * M2k) ^ 2 / 2 := by
        gcongr
      _ = (8 / 9 : ℝ) * M2k ^ 2 := by ring
  have h16M : 16 * M2k ≤ M2s := by
    have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
    have hnat : 16 * radix m (2 * k) ≤ radix m (2 * s) := by
      calc
        16 * radix m (2 * k) = 4 * (4 * radix m (2 * k)) := by ring
        _ ≤ 4 * radix m (2 * k + 2) :=
          Nat.mul_le_mul_left 4 (four_mul_radix_le_radix_add_two hm (2 * k))
        _ ≤ radix m (2 * k + 4) := four_mul_radix_le_radix_add_two hm (2 * k + 2)
        _ ≤ radix m (2 * s) := radix_le_radix hmpos (by omega)
    have hreal : ((16 * radix m (2 * k) : ℕ) : ℝ) ≤ ((radix m (2 * s) : ℕ) : ℝ) :=
      Nat.cast_le.2 hnat
    push_cast at hreal
    exact hreal
  have herr_k :
      ‖rademacher m (2 * s) x * ((1 - rademacher m (2 * k) x) * S (lacunaryIndex m k))‖ ≤
        (1 / 9 : ℝ) * M2s * M2k := by
    have hM2k_nonneg : 0 ≤ M2k := Nat.cast_nonneg _
    rw [norm_mul, norm_rademacher, one_mul, norm_mul]
    calc
      ‖1 - rademacher m (2 * k) x‖ * ‖S (lacunaryIndex m k)‖
          ≤ 2 * ((8 / 9 : ℝ) * M2k ^ 2) :=
        mul_le_mul hrad_diff hSk_le (norm_nonneg _) (by positivity)
      _ = (1 / 9 : ℝ) * (16 * M2k) * M2k := by ring
      _ ≤ (1 / 9 : ℝ) * M2s * M2k := by gcongr
  have herr_ico :
      ‖rademacher m (2 * s) x *
          ∑ u ∈ Finset.Ico (k + 1) s, (radix m (2 * u) : ℂ) * (radix m (2 * k) : ℂ)‖ ≤
        (1 / 3 : ℝ) * M2s * M2k := by
    have hsub : Finset.Ico (k + 1) s ⊆ Finset.range s := fun u hu ↦
      Finset.mem_range.2 (Finset.mem_Ico.1 hu).2
    have hsum_nat : ∑ u ∈ Finset.Ico (k + 1) s, radix m (2 * u) ≤ lacunaryIndex m (s - 1) := by
      calc
        ∑ u ∈ Finset.Ico (k + 1) s, radix m (2 * u)
            ≤ ∑ u ∈ Finset.range s, radix m (2 * u) := Finset.sum_le_sum_of_subset hsub
        _ = lacunaryIndex m (s - 1) := by
          rw [lacunaryIndex_def, hs1_eq]
    have h3s : 3 * lacunaryIndex m (s - 1) ≤ radix m (2 * s) := by
      calc
        3 * lacunaryIndex m (s - 1) ≤ 4 * radix m (2 * (s - 1)) :=
          three_mul_lacunaryIndex_le hm (s - 1)
        _ ≤ radix m (2 * (s - 1) + 2) :=
          four_mul_radix_le_radix_add_two hm (2 * (s - 1))
        _ = radix m (2 * s) := by
          congr 1; omega
    have hsum_real :
        ((∑ u ∈ Finset.Ico (k + 1) s, radix m (2 * u) : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * M2s := by
      have h3nat :
          ((3 * ∑ u ∈ Finset.Ico (k + 1) s, radix m (2 * u) : ℕ) : ℝ) ≤
            ((radix m (2 * s) : ℕ) : ℝ) :=
        Nat.cast_le.2 (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h3nat
      linarith
    have hcast_eq :
        (∑ u ∈ Finset.Ico (k + 1) s, (radix m (2 * u) : ℂ) * (radix m (2 * k) : ℂ)) =
          (((∑ u ∈ Finset.Ico (k + 1) s, radix m (2 * u)) * radix m (2 * k) : ℕ) : ℂ) := by
      push_cast
      rw [← Finset.sum_mul]
    rw [norm_mul, norm_rademacher, one_mul, hcast_eq, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hsum_real (Nat.cast_nonneg _)
  have hmain_norm : ‖(radix m (2 * s) : ℂ) * (radix m (2 * k) : ℂ)‖ = M2s * M2k := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have htri :
      ‖(radix m (2 * s) : ℂ) * (radix m (2 * k) : ℂ)‖ ≤
        ‖(1 - rademacher m (2 * k) x) * S (lacunaryIndex m s)‖ +
          ‖rademacher m (2 * s) x *
            ∑ u ∈ Finset.Ico (k + 1) s, (radix m (2 * u) : ℂ) * (radix m (2 * k) : ℂ)‖ +
          ‖rademacher m (2 * s) x * ((1 - rademacher m (2 * k) x) * S (lacunaryIndex m k))‖ := by
    rw [hdecomp]
    set a : ℂ := (radix m (2 * s) : ℂ) * (radix m (2 * k) : ℂ)
    set b : ℂ := rademacher m (2 * s) x *
      ∑ u ∈ Finset.Ico (k + 1) s, (radix m (2 * u) : ℂ) * (radix m (2 * k) : ℂ)
    set c : ℂ := rademacher m (2 * s) x * ((1 - rademacher m (2 * k) x) * S (lacunaryIndex m k))
    calc
      ‖a‖ = ‖(a + b + c) + (-b) + (-c)‖ := by ring_nf
      _ ≤ ‖(a + b + c) + (-b)‖ + ‖-c‖ := norm_add_le _ _
      _ ≤ ‖a + b + c‖ + ‖-b‖ + ‖-c‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖a + b + c‖ + ‖b‖ + ‖c‖ := by simp
  have hSs_lower : (5 / 18 : ℝ) * M2s * M2k ≤ ‖S (lacunaryIndex m s)‖ := by
    have hmul_le :
        ‖(1 - rademacher m (2 * k) x) * S (lacunaryIndex m s)‖ ≤
          2 * ‖S (lacunaryIndex m s)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hrad_diff (norm_nonneg _)
    linarith
  have hSA_eq : ‖S (lacunaryIndex m (A - 1))‖ = ‖S (lacunaryIndex m s)‖ :=
    norm_sum_dirichletKernel_lacunaryIndex_tail hm (by omega : k < s) hsA1 hxk hxs
  have hfejer_eq :
      (lacunaryIndex m (A - 1) : ℝ) * ‖fejerKernel m (lacunaryIndex m (A - 1)) x‖ =
        ‖S (lacunaryIndex m (A - 1))‖ := by
    rw [← Complex.norm_natCast (lacunaryIndex m (A - 1)), ← norm_mul,
      natCast_mul_fejerKernel]
  rw [hfejer_eq, hSA_eq]
  have hM_nonneg : 0 ≤ M2s * M2k := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    M2k * M2s / 4 = (1 / 4 : ℝ) * (M2s * M2k) := by ring
    _ ≤ (5 / 18 : ℝ) * (M2s * M2k) := by linarith
    _ = (5 / 18 : ℝ) * M2s * M2k := by ring
    _ ≤ ‖S (lacunaryIndex m s)‖ := hSs_lower

/-- Blahota--G\'at--Goginava lower bound for Vilenkin Fej\'er kernels along `lacunaryIndex m`,
stated with `2 < A` and `k ≤ A - 3`. -/
theorem lacunaryFejerKernel_lower_of_lt {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {A k s : ℕ}
    (hA : 2 < A) (hk : k ≤ A - 3) (hks : k + 2 ≤ s) (hsA : s < A) (x : Group m)
    (hx0 : ∀ j < 2 * s, j ≠ 2 * k → x j = 0) (hxk : x (2 * k) ≠ 0) (hxs : x (2 * s) ≠ 0) :
    (radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ) / 4 ≤
      (lacunaryIndex m (A - 1) : ℝ) * ‖fejerKernel m (lacunaryIndex m (A - 1)) x‖ :=
  lacunaryFejerKernel_lower hm (Nat.add_le_of_le_sub (Nat.succ_le_of_lt hA) hk) hks hsA x hx0
    hxk hxs

end Vilenkin
