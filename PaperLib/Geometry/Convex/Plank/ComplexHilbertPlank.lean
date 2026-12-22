module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Keith Ball's Complex Hilbert Plank Theorems and Hermitian Inverse-Eigenvector Proposition

Reusable complex inner-product space and Hermitian matrix infrastructure following
Keith Ball (2001):
- **Weighted finite complex plank theorem**: for unit vectors $v_i$ and weights $t_i \ge 0$ with
  $\sum t_i^2 \le 1$, there exists a unit vector $z$ with $|\langle v_i, z \rangle| \ge t_i$ for
  all $i$, proved via the 1D polynomial maximum modulus principle on the span of $(v_i)$.
- **Hermitian inverse-eigenvector proposition**: every complex Hermitian positive semidefinite
  matrix $H$ with unit diagonal ($H_{ii} = 1$) admits $w$ with $|w_i| \le 1$ and
  $w_i \sum_j H_{ij} \overline{w_j} = 1$ for all $i$.
- **Countable complex Hilbert plank theorem**: extension to countable families in any complex
  Hilbert space via weak-$*$ compactness of the closed unit ball, with strict and rescaled forms.
- **Sharpness witnesses**: orthonormal and non-orthonormal witnesses on $\mathbb{C}^2$ and
  $\mathbb{C}^n$.

## Main declarations

- `InnerProductSpace.exists_unit_norm_inner_ge_sqrt_div`
- `InnerProductSpace.exists_unit_norm_inner_ge_of_sum_sq_le_one`
- `InnerProductSpace.exists_unit_norm_inner_ge_inv_sqrt`
- `InnerProductSpace.exists_unit_norm_inner_gt_of_sum_sq_lt_one`
- `InnerProductSpace.one_le_sum_sq_of_closedCovers_closedBall`
- `Matrix.exists_norm_le_one_mul_sum_mul_conj_eq_one`
- `InnerProductSpace.exists_mem_closedBall_norm_inner_ge_of_countable`
- `InnerProductSpace.exists_mem_closedBall_norm_inner_gt_of_countable`
- `InnerProductSpace.exists_mem_closedBall_norm_inner_ge_of_summable`
- `InnerProductSpace.one_le_tsum_sq_of_closedCovers_closedBall`
- `InnerProductSpace.nonOrthogonalFinTwo` and sharpness witnesses

## References

* Oscar Ortega-Moreno, *The complex plank problem, revisited*, arXiv:2111.03961 (2021) (source
  licensed under CC BY 4.0).
-/

open Metric Set Filter
open scoped Topology ComplexConjugate ComplexOrder InnerProductSpace Matrix

/-! ### 1. Hyperplane avoidance and rational-weight complex plank theorem -/

section ComplexPlankCore

private lemma exists_mem_span_forall_inner_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [Nonempty ι] (v : ι → H) (hv : ∀ i, ‖v i‖ = 1)
    (s : Finset ι) :
    ∃ x ∈ Submodule.span ℂ (Set.range v), x ≠ 0 ∧ ∀ i ∈ s, ⟪v i, x⟫_ℂ ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨v i₀, Submodule.subset_span ⟨i₀, rfl⟩, ?_, fun _ hi ↦ by simp at hi⟩
    intro h0; simpa [h0] using hv i₀
  | insert k s hks ih =>
    obtain ⟨x, hxS, hx0, hxs⟩ := ih
    by_cases hkx : ⟪v k, x⟫_ℂ = 0
    · let bad : Finset ℂ := insert 0 (s.image fun i ↦ -(⟪v i, x⟫_ℂ / ⟪v i, v k⟫_ℂ))
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      have hc0 : c ≠ 0 := fun h ↦ hc (by simp [bad, h])
      have hvk_mem : v k ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨k, rfl⟩
      have hinner_k : ⟪v k, x + c • v k⟫_ℂ = c := by
        rw [inner_add_right, hkx, zero_add, inner_smul_right, inner_self_eq_norm_sq_to_K, hv k]
        simp
      refine ⟨x + c • v k, Submodule.add_mem _ hxS (Submodule.smul_mem _ c hvk_mem), ?_, ?_⟩
      · intro h0; apply hc0; rw [← hinner_k, h0, inner_zero_right]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [hinner_k]; exact hc0
        · rw [inner_add_right, inner_smul_right]
          by_cases hik : ⟪v i, v k⟫_ℂ = 0
          · simpa [hik] using hxs i his
          · intro h0; apply hc
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, his, ?_⟩)
            have h1 : c * ⟪v i, v k⟫_ℂ = -⟪v i, x⟫_ℂ :=
              eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)
            rw [eq_div_of_mul_eq hik h1, neg_div]
    · refine ⟨x, hxS, hx0, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hkx
      · exact hxs i his

private lemma exists_isMaxOn_prod_pow_sphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → H)
    (hv : ∀ i, ‖v i‖ = 1) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    let S := Submodule.span ℂ (Set.range v)
    ∃ z ∈ Metric.sphere (0 : S) 1,
      IsMaxOn (fun x : S ↦ ∏ j, ‖⟪v j, (x : H)⟫_ℂ‖ ^ m j) (Metric.sphere (0 : S) 1) z ∧
      (∀ j, ⟪v j, (z : H)⟫_ℂ ≠ 0) ∧
      ∀ k, Real.sqrt ((m k : ℝ) / (∑ j, m j : ℝ)) ≤ ‖⟪v k, (z : H)⟫_ℂ‖ := by
  classical
  intro S
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  obtain ⟨x₀, hx₀S, hx₀_ne, hx₀_inner⟩ := exists_mem_span_forall_inner_ne_zero v hv Finset.univ
  let u₀ : S := (‖x₀‖⁻¹ : ℂ) • ⟨x₀, hx₀S⟩
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : S) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖(‖x₀‖⁻¹ : ℂ) • x₀‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne)]
  let f : S → ℝ := fun x ↦ ∏ j, ‖⟪v j, (x : H)⟫_ℂ‖ ^ m j
  have hf_cont : Continuous f := by fun_prop
  obtain ⟨z, hz_mem, hz_max⟩ :=
    (isCompact_sphere (0 : S) 1).exists_isMaxOn ⟨u₀, hu₀_mem⟩ hf_cont.continuousOn
  have hu₀_pos : 0 < f u₀ := Finset.prod_pos fun j _ ↦ pow_pos (by
    change 0 < ‖⟪v j, (‖x₀‖⁻¹ : ℂ) • x₀⟫_ℂ‖
    rw [inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx₀_ne))
      (norm_pos_iff.mpr (hx₀_inner j (Finset.mem_univ j)))) (m j)
  have hf_pos : 0 < f z := hu₀_pos.trans_le (hz_max hu₀_mem)
  have hz_inner_ne : ∀ j, ⟪v j, (z : H)⟫_ℂ ≠ 0 := fun j hj ↦ by
    have h0 : f z = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, (hm j).ne'])
    linarith
  refine ⟨z, hz_mem, hz_max, hz_inner_ne, fun k ↦ ?_⟩
  let M : ℕ := ∑ j, m j
  have hM_pos : 0 < M := Finset.sum_pos (fun j _ ↦ hm j) Finset.univ_nonempty
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  by_contra hlt; push Not at hlt
  let α : ℂ := ⟪v k, (z : H)⟫_ℂ
  let y : H := (z : H) - α • v k
  have hα_ne : α ≠ 0 := hz_inner_ne k
  have hy_mem : y ∈ S := Submodule.sub_mem _ z.property
    (Submodule.smul_mem _ α (Submodule.subset_span ⟨k, rfl⟩))
  have hy_orth : ⟪v k, y⟫_ℂ = 0 := by
    simp only [y, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv k]
    simp [α]
  have hz_norm : ‖(z : H)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz_mem
  let a : ℝ := ‖α‖ ^ 2
  let b : ℝ := ‖y‖ ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hα_ne)
  have hb_nn : 0 ≤ b := sq_nonneg ‖y‖
  have hab : a + b = 1 := by
    have horth : ⟪α • v k, y⟫_ℂ = 0 := by rw [inner_smul_left, hy_orth, mul_zero]
    have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (α • v k) y horth
    rw [show α • v k + y = (z : H) by simp [y]] at hsum
    simp only [hz_norm, norm_smul, hv k, mul_one, ← sq, one_pow] at hsum
    exact hsum.symm
  let g : ℝ → ℝ := fun r ↦ (r ^ 2 * a + b) ^ M / r ^ (2 * m k)
  have hg1 : g 1 = 1 := by simp [g, hab]
  have hnum_deriv :
      HasDerivAt (fun r : ℝ ↦ (r ^ 2 * a + b) ^ M) (↑M * 1 ^ (M - 1) * (2 * 1 * a)) 1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * a + b) (2 * 1 * a) 1 := by
      simpa using (((hasDerivAt_pow 2 (1 : ℝ)).mul_const a).add_const b)
    simpa [one_pow, mul_one, hab] using h1.fun_pow M
  have hden_deriv : HasDerivAt (fun r : ℝ ↦ r ^ (2 * m k)) (↑(2 * m k) * 1 ^ (2 * m k - 1)) 1 := by
    simpa using hasDerivAt_pow (2 * m k) (1 : ℝ)
  have hg_deriv : HasDerivAt g (2 * (↑M * a - ↑(m k))) 1 := by
    have hd := hnum_deriv.div hden_deriv (by norm_num)
    simp only [one_pow, mul_one, one_mul, hab, div_one, Nat.cast_mul, Nat.cast_ofNat] at hd
    convert hd using 1; ring
  have hderiv_neg : 2 * (↑M * a - ↑(m k)) < 0 := by
    have : a < (m k : ℝ) / (M : ℝ) := by simpa [a, M] using hlt
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hM_pos)] at this
    linarith
  have htend := hg_deriv.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (g (1 + t) - g 1) < 0 :=
    htend (Iio_mem_nhds hderiv_neg)
  obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  change 0 < t at ht_pos
  let r : ℝ := 1 + t
  have hr1 : 1 < r := lt_add_of_pos_right 1 ht_pos
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hgr_lt : g r < 1 := by
    have hmul : t * (t⁻¹ * (g r - g 1)) < 0 := mul_neg_of_pos_of_neg ht_pos ht_neg
    rw [mul_inv_cancel_left₀ ht_pos.ne', hg1] at hmul
    linarith
  have hgr_nn : 0 ≤ g r := div_nonneg (pow_nonneg (by positivity) M) (pow_nonneg hr0.le _)
  let F : Polynomial ℂ :=
    Polynomial.C (α ^ m k) *
      ∏ j ∈ Finset.univ.erase k,
        (Polynomial.C ⟪v j, α • v k⟫_ℂ * Polynomial.X + Polynomial.C ⟪v j, y⟫_ℂ) ^ m j
  have hF1 : ‖F.eval 1‖ = f z := by
    simp only [F, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, mul_one, norm_mul, norm_pow,
      norm_prod]
    have hterm : ∀ j, ⟪v j, α • v k⟫_ℂ + ⟪v j, y⟫_ℂ = ⟪v j, (z : H)⟫_ℂ := fun j ↦ by
      rw [← inner_add_right]; simp [y]
    simp_rw [hterm]
    exact Finset.mul_prod_erase Finset.univ (fun j ↦ ‖⟪v j, (z : H)⟫_ℂ‖ ^ m j) (Finset.mem_univ k)
  have hF_bd : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) r), ‖F.eval ζ‖ ≤ Real.sqrt (g r) * f z := by
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hζ
    let w : H := (ζ * α) • v k + y
    have hwS : w ∈ S := Submodule.add_mem _
      (Submodule.smul_mem _ (ζ * α) (Submodule.subset_span ⟨k, rfl⟩)) hy_mem
    have hw_sq : ‖w‖ ^ 2 = r ^ 2 * a + b := by
      have horth : ⟪(ζ * α) • v k, y⟫_ℂ = 0 := by rw [inner_smul_left, hy_orth, mul_zero]
      have hsum :=
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) ((ζ * α) • v k) y horth
      simp only [norm_smul, hv k, mul_one, norm_mul, hζ, ← sq] at hsum
      nlinarith
    have hw_pos : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne' (sq_pos_iff.mp (by rw [hw_sq]; positivity))
    let u : S := (‖w‖⁻¹ : ℂ) • ⟨w, hwS⟩
    have hu_mem : u ∈ Metric.sphere (0 : S) 1 := by
      rw [mem_sphere_zero_iff_norm]
      change ‖(‖w‖⁻¹ : ℂ) • w‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hw_pos.ne']
    have hprod_w : ∏ j, ‖⟪v j, w⟫_ℂ‖ ^ m j = ‖w‖ ^ M * f u := by
      have hterm : ∀ j, ‖⟪v j, w⟫_ℂ‖ ^ m j = ‖w‖ ^ m j * ‖⟪v j, (u : H)⟫_ℂ‖ ^ m j := fun j ↦ by
        change _ = ‖w‖ ^ m j * ‖⟪v j, (‖w‖⁻¹ : ℂ) • w⟫_ℂ‖ ^ m j
        rw [inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), mul_pow, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hw_pos.ne', one_pow, one_mul]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    have hprod_le : ∏ j, ‖⟪v j, w⟫_ℂ‖ ^ m j ≤ ‖w‖ ^ M * f z := by
      rw [hprod_w]
      exact mul_le_mul_of_nonneg_left (hz_max hu_mem) (pow_nonneg hw_pos.le M)
    have hF_mul : ‖F.eval ζ‖ * r ^ m k = ∏ j, ‖⟪v j, w⟫_ℂ‖ ^ m j := by
      have hvk_w : ‖⟪v k, w⟫_ℂ‖ = ‖α‖ * r := by
        have h1 : ⟪v k, w⟫_ℂ = ζ * α := by
          simp only [w, inner_add_right, inner_smul_right, hy_orth, add_zero,
            inner_self_eq_norm_sq_to_K, hv k]
          simp
        rw [h1, norm_mul, hζ, mul_comm]
      have hj_w : ∀ j, ⟪v j, α • v k⟫_ℂ * ζ + ⟪v j, y⟫_ℂ = ⟪v j, w⟫_ℂ := fun j ↦ by
        simp only [w, inner_add_right, inner_smul_right]; ring
      simp only [F, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, norm_mul, norm_pow, norm_prod]
      simp_rw [hj_w]
      calc ‖α‖ ^ m k * (∏ j ∈ Finset.univ.erase k, ‖⟪v j, w⟫_ℂ‖ ^ m j) * r ^ m k
          = (‖α‖ * r) ^ m k * ∏ j ∈ Finset.univ.erase k, ‖⟪v j, w⟫_ℂ‖ ^ m j := by
            rw [mul_pow]; ring
        _ = ‖⟪v k, w⟫_ℂ‖ ^ m k * ∏ j ∈ Finset.univ.erase k, ‖⟪v j, w⟫_ℂ‖ ^ m j := by rw [hvk_w]
        _ = ∏ j, ‖⟪v j, w⟫_ℂ‖ ^ m j :=
            Finset.mul_prod_erase Finset.univ (fun j ↦ ‖⟪v j, w⟫_ℂ‖ ^ m j) (Finset.mem_univ k)
    have hsq : (‖F.eval ζ‖ * r ^ m k) ^ 2 ≤ (r ^ 2 * a + b) ^ M * (f z) ^ 2 := by
      rw [hF_mul]
      calc (∏ j, ‖⟪v j, w⟫_ℂ‖ ^ m j) ^ 2
          ≤ (‖w‖ ^ M * f z) ^ 2 := pow_le_pow_left₀
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) hprod_le 2
        _ = (‖w‖ ^ 2) ^ M * (f z) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm M 2]
        _ = (r ^ 2 * a + b) ^ M * (f z) ^ 2 := by rw [hw_sq]
    have hsq_div : ‖F.eval ζ‖ ^ 2 ≤ (Real.sqrt (g r) * f z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hgr_nn]
      refine le_of_mul_le_mul_right ?_ (pow_pos hr0 (2 * m k))
      calc ‖F.eval ζ‖ ^ 2 * r ^ (2 * m k)
          = (‖F.eval ζ‖ * r ^ m k) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (m k) 2]
        _ ≤ (r ^ 2 * a + b) ^ M * (f z) ^ 2 := hsq
        _ = g r * (f z) ^ 2 * r ^ (2 * m k) := by
          dsimp only [g]
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_pos hr0 (2 * m k)).ne']
    exact le_of_sq_le_sq hsq_div (mul_nonneg (Real.sqrt_nonneg _) hf_pos.le)
  have hmax_mod := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball)
    (Polynomial.differentiable F).diffContOnCl hF_bd
    (subset_closure (show (1 : ℂ) ∈ Metric.ball 0 r by simpa using hr1))
  rw [hF1] at hmax_mod
  have hsqrt_lt : Real.sqrt (g r) < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hgr_lt)
  nlinarith

/-- **Keith Ball's Complex Plank Theorem (rational/natural-weight core)**: for any nonempty finite
family of unit vectors `v : ι → H` in a complex inner product space `H` and positive natural weights
`m : ι → ℕ`, there exists a unit vector `z : H` with `√(m i / ∑ j, m j) ≤ ‖⟪v i, z⟫_ℂ‖` for all
`i`. -/
public theorem InnerProductSpace.exists_unit_norm_inner_ge_sqrt_div {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → H) (hv : ∀ i, ‖v i‖ = 1) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ i, Real.sqrt ((m i : ℝ) / (∑ j, m j : ℝ)) ≤ ‖⟪v i, z⟫_ℂ‖ := by
  obtain ⟨z, hz_mem, _, _, hz_ge⟩ := exists_isMaxOn_prod_pow_sphere v hv m hm
  exact ⟨z, by simpa [mem_sphere_zero_iff_norm] using hz_mem, hz_ge⟩

end ComplexPlankCore

/-! ### 2. Extension to arbitrary nonnegative weights and covering form -/

section FiniteComplexPlank

private lemma exists_unit_norm_inner_ge_of_sum_sq_le_one_nonempty {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → H) (hv : ∀ i, ‖v i‖ = 1) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hsum : ∑ i, t i ^ 2 ≤ 1) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ i, t i ≤ ‖⟪v i, z⟫_ℂ‖ := by
  classical
  let S := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let N : ℕ := Fintype.card ι
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let m : ℕ → ι → ℕ := fun k i ↦ Nat.floor (((k + 1 : ℝ) * N) * t i ^ 2) + 1
  have hrat : ∀ k : ℕ, ∃ z : S, z ∈ Metric.sphere (0 : S) 1 ∧
      ∀ i, Real.sqrt (((k + 1 : ℝ) / (k + 2 : ℝ)) * t i ^ 2) ≤ ‖⟪v i, (z : H)⟫_ℂ‖ := fun k ↦ by
    obtain ⟨z, hz_mem, _, _, hz_ge⟩ :=
      exists_isMaxOn_prod_pow_sphere v hv (m k) fun _ ↦ Nat.succ_pos _
    refine ⟨z, hz_mem, fun i ↦ (Real.sqrt_le_sqrt ?_).trans (hz_ge i)⟩
    have hnum : ((k + 1 : ℝ) * N) * t i ^ 2 ≤ (m k i : ℝ) := by
      simpa [m] using (Nat.lt_floor_add_one (((k + 1 : ℝ) * N) * t i ^ 2)).le
    have hden : (∑ j, (m k j : ℝ)) ≤ (k + 2 : ℝ) * N := by
      have hle : ∀ j, (m k j : ℝ) ≤ ((k + 1 : ℝ) * N) * t j ^ 2 + 1 := fun j ↦ by
        simpa [m] using add_le_add_right (Nat.floor_le (mul_nonneg
          (mul_nonneg (by positivity) hN_pos.le) (sq_nonneg _))) (1 : ℝ)
      calc ∑ j, (m k j : ℝ) ≤ ∑ j, (((k + 1 : ℝ) * N) * t j ^ 2 + 1) :=
            Finset.sum_le_sum fun j _ ↦ hle j
        _ = ((k + 1 : ℝ) * N) * (∑ j, t j ^ 2) + N := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, N]
        _ ≤ ((k + 1 : ℝ) * N) * 1 + N := by gcongr
        _ = (k + 2 : ℝ) * N := by ring
    have hM_pos : (0 : ℝ) < ∑ j, (m k j : ℝ) :=
      Finset.sum_pos (fun j _ ↦ Nat.cast_pos.mpr (Nat.succ_pos _)) Finset.univ_nonempty
    calc ((k + 1 : ℝ) / (k + 2 : ℝ)) * t i ^ 2
        = (((k + 1 : ℝ) * N) * t i ^ 2) / ((k + 2 : ℝ) * N) := by
          field_simp [hN_pos.ne']
      _ ≤ (m k i : ℝ) / ∑ j, (m k j : ℝ) := by gcongr
  choose z_seq hz_mem hz_ge using hrat
  obtain ⟨z, hz_lim_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : S) 1).isSeqCompact fun k ↦ hz_mem k
  refine ⟨z, by simpa [mem_sphere_zero_iff_norm] using hz_lim_mem, fun i ↦ ?_⟩
  have hratio : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 1) := by
    have hsub : (fun k : ℕ ↦ (k + 1 : ℝ) / (k + 2 : ℝ)) = fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2) := by
      ext k; field_simp; ring
    rw [hsub]
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h1
    simpa [one_div] using tendsto_const_nhds.sub h0
  have hlhs : Tendsto (fun k ↦ Real.sqrt (((φ k + 1 : ℝ) / (φ k + 2 : ℝ)) * t i ^ 2)) atTop
      (𝓝 (t i)) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt (((φ k + 1 : ℝ) / (φ k + 2 : ℝ)) * t i ^ 2)) atTop
        (𝓝 (Real.sqrt (1 * t i ^ 2))) :=
      ((hratio.comp hφ_mono.tendsto_atTop).mul_const (t i ^ 2)).sqrt
    simpa [Real.sqrt_sq (ht i)] using h1
  have hrhs : Tendsto (fun k ↦ ‖⟪v i, (z_seq (φ k) : H)⟫_ℂ‖) atTop (𝓝 ‖⟪v i, (z : H)⟫_ℂ‖) :=
    ((continuous_const.inner (continuous_id : Continuous (fun x : H ↦ x))).norm).continuousAt
      |>.tendsto.comp (continuous_subtypeVal.continuousAt.tendsto.comp hφ_tend)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ hz_ge (φ k) i)

/-- **Keith Ball's Complex Plank Theorem**: given finitely many unit
vectors `v : ι → H` in a nontrivial complex inner product space `H` and nonnegative weights
`t : ι → ℝ` with `∑ i, t i ^ 2 ≤ 1`, there exists a unit vector `z : H` with `t i ≤ ‖⟪v i, z⟫_ℂ‖`
for every `i`. -/
public theorem InnerProductSpace.exists_unit_norm_inner_ge_of_sum_sq_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {ι : Type*} [Fintype ι]
    (v : ι → H) (hv : ∀ i, ‖v i‖ = 1) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hsum : ∑ i, t i ^ 2 ≤ 1) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ i, t i ≤ ‖⟪v i, z⟫_ℂ‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    refine ⟨‖x‖⁻¹ • x, ?_, isEmptyElim⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · exact exists_unit_norm_inner_ge_of_sum_sq_le_one_nonempty v hv t ht hsum

/-- Equal-weight `Fin n` specialization of Keith Ball's complex plank theorem: for `0 < n` unit
vectors `v : Fin n → H` in a complex inner product space `H`, there exists a unit vector `z : H`
with `1 / √n ≤ ‖⟪v i, z⟫_ℂ‖` for every `i`. -/
public theorem InnerProductSpace.exists_unit_norm_inner_ge_inv_sqrt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} (hn : 0 < n) (v : Fin n → H)
    (hv : ∀ i, ‖v i‖ = 1) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ i, 1 / Real.sqrt n ≤ ‖⟪v i, z⟫_ℂ‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨z, hz, hge⟩ :=
    InnerProductSpace.exists_unit_norm_inner_ge_sqrt_div v hv (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  refine ⟨z, hz, fun i ↦ ?_⟩
  simpa [Real.sqrt_div zero_le_one] using hge i

/-- Strict finite complex plank theorem: when `∑ i, t i ^ 2 < 1` in a nontrivial complex inner
product space `H`, there exists a unit vector `z : H` with `t i < ‖⟪v i, z⟫_ℂ‖` for every `i`. -/
public theorem InnerProductSpace.exists_unit_norm_inner_gt_of_sum_sq_lt_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {ι : Type*} [Fintype ι]
    (v : ι → H) (hv : ∀ i, ‖v i‖ = 1) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hlt : ∑ i, t i ^ 2 < 1) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ i, t i < ‖⟪v i, z⟫_ℂ‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    refine ⟨‖x‖⁻¹ • x, ?_, isEmptyElim⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · let N : ℕ := Fintype.card ι
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
    let ε : ℝ := 1 - ∑ i, t i ^ 2
    have hε : 0 < ε := sub_pos.mpr hlt
    let s : ι → ℝ := fun i ↦ Real.sqrt (t i ^ 2 + ε / N)
    have hs_gt : ∀ i, t i < s i := fun i ↦ by
      rw [← Real.sqrt_sq (ht i)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (div_pos hε hN))
    have hs_sum : ∑ i, s i ^ 2 = 1 := by
      have hsq : ∀ i, s i ^ 2 = t i ^ 2 + ε / N := fun i ↦
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_pos hε hN).le)
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (∑ i, t i ^ 2) + (N : ℝ) * (ε / N) = 1
      rw [mul_div_cancel₀ _ hN.ne']; dsimp only [ε]; ring
    obtain ⟨z, hz, hge⟩ := exists_unit_norm_inner_ge_of_sum_sq_le_one_nonempty v hv s
      (fun _ ↦ Real.sqrt_nonneg _) hs_sum.le
    exact ⟨z, hz, fun i ↦ (hs_gt i).trans_le (hge i)⟩

/-- Finite covering form of Keith Ball's complex plank theorem: if finitely many closed complex
planks `{z | ‖⟪v i, z⟫_ℂ‖ ≤ t i}` (`‖v i‖ = 1`, `0 ≤ t i`) cover the closed unit ball of a
nontrivial complex inner product space `H`, then `1 ≤ ∑ i, t i ^ 2`. -/
public theorem InnerProductSpace.one_le_sum_sq_of_closedCovers_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {ι : Type*} [Fintype ι]
    (v : ι → H) (hv : ∀ i, ‖v i‖ = 1) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hcov : Metric.closedBall (0 : H) 1 ⊆ ⋃ i, {z : H | ‖⟪v i, z⟫_ℂ‖ ≤ t i}) :
    1 ≤ ∑ i, t i ^ 2 := by
  by_contra hlt; push Not at hlt
  obtain ⟨z, hz, hgt⟩ :=
    InnerProductSpace.exists_unit_norm_inner_gt_of_sum_sq_lt_one v hv t ht hlt
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (mem_closedBall_zero_iff.mpr hz.le))
  exact not_le_of_gt (hgt i) hi

end FiniteComplexPlank

/-! ### 3. Keith Ball's Hermitian inverse-eigenvector proposition -/

section HermitianInverseEigenvector

/-- **Keith Ball's Hermitian Inverse-Eigenvector Proposition**: for every
finite complex positive semidefinite matrix `H : Matrix ι ι ℂ` with unit diagonal (`H i i = 1`),
there exists `w : ι → ℂ` with `‖w i‖ ≤ 1` and `w i * ∑ j, H i j * star (w j) = 1` for all `i`. -/
public theorem Matrix.exists_norm_le_one_mul_sum_mul_conj_eq_one {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (hdiag : ∀ i, H i i = 1) :
    ∃ w : ι → ℂ, (∀ i, ‖w i‖ ≤ 1) ∧ ∀ i, w i * (∑ j, H i j * star (w j)) = 1 := by
  classical
  rcases isEmpty_or_nonempty ι with _ | hne
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  let n : ℕ := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  let U : Matrix ι ι ℂ := (hH.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let evals : ι → ℝ := hH.1.eigenvalues
  let v : ι → EuclideanSpace ℂ ι :=
    fun i ↦ WithLp.toLp 2 (fun k ↦ (Real.sqrt (evals k) : ℂ) * star (U i k))
  have hgram : ∀ i j, ⟪v i, v j⟫_ℂ = H i j := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    conv_rhs => rw [hH.1.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [v, U, evals]
    simp only [Pi.star_apply, Matrix.mul_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.star_apply, star_mul, star_star]
    have hst : star (Real.sqrt (hH.1.eigenvalues k) : ℂ) =
        (Real.sqrt (hH.1.eigenvalues k) : ℂ) := by
      simpa only [Complex.star_def] using Complex.conj_ofReal (Real.sqrt (hH.1.eigenvalues k))
    have hsq : (Real.sqrt (hH.1.eigenvalues k) : ℂ) *
        (Real.sqrt (hH.1.eigenvalues k) : ℂ) = (hH.1.eigenvalues k : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hH.eigenvalues_nonneg k)
    rw [hst]
    calc (Real.sqrt (hH.1.eigenvalues k) : ℂ) * star (hH.1.eigenvectorUnitary.val j k) *
          (hH.1.eigenvectorUnitary.val i k * (Real.sqrt (hH.1.eigenvalues k) : ℂ))
        = hH.1.eigenvectorUnitary.val i k *
            ((Real.sqrt (hH.1.eigenvalues k) : ℂ) * (Real.sqrt (hH.1.eigenvalues k) : ℂ)) *
            star (hH.1.eigenvectorUnitary.val j k) := by ring
      _ = hH.1.eigenvectorUnitary.val i k * (hH.1.eigenvalues k : ℂ) *
            star (hH.1.eigenvectorUnitary.val j k) := by rw [hsq]
  have hv : ∀ i, ‖v i‖ = 1 := fun i ↦ by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v i)
    rw [hgram i i, hdiag i] at h1
    have h2 : ((‖v i‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; exact h1.symm
    have hsq : ‖v i‖ ^ 2 = 1 := Complex.ofReal_injective h2
    nlinarith [norm_nonneg (v i)]
  let S := Submodule.span ℂ (Set.range v)
  obtain ⟨z, hz_mem, hz_max, hz_inner_ne, hz_ge⟩ :=
    exists_isMaxOn_prod_pow_sphere v hv (fun _ ↦ 2) (fun _ ↦ by norm_num)
  let z₀ : EuclideanSpace ℂ ι := z
  have hz₀_mem : z₀ ∈ S := z.property
  have hz₀_norm : ‖z₀‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz_mem
  let P : EuclideanSpace ℂ ι → ℝ := fun x ↦ ∏ j, ‖⟪v j, x⟫_ℂ‖ ^ 2
  have hPz₀_pos : 0 < P z₀ :=
    Finset.prod_pos fun j _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hz_inner_ne j))
  let uSum : EuclideanSpace ℂ ι := ∑ j, (star ⟪v j, z₀⟫_ℂ)⁻¹ • v j
  have huSum_mem : uSum ∈ S :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let ξ : EuclideanSpace ℂ ι := uSum - (n : ℂ) • z₀
  have hξ_mem : ξ ∈ S := Submodule.sub_mem _ huSum_mem (Submodule.smul_mem _ _ hz₀_mem)
  let φ : ℝ → ℝ := fun t ↦ P (z₀ + (t : ℂ) • ξ) / (‖z₀ + (t : ℂ) • ξ‖ ^ 2) ^ n
  have hlocal : IsLocalMax φ 0 := by
    have hcont : Continuous fun t : ℝ ↦ ‖z₀ + (t : ℂ) • ξ‖ := by fun_prop
    have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z₀ + (t : ℂ) • ξ ≠ 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < ‖z₀ + (t : ℂ) • ξ‖ :=
        hcont.continuousAt.eventually (Ioi_mem_nhds (by simp [hz₀_norm]))
      exact hpos.mono fun t ht ↦ norm_pos_iff.mp ht
    filter_upwards [hne] with t ht
    have hmemS : z₀ + (t : ℂ) • ξ ∈ S :=
      Submodule.add_mem _ hz₀_mem (Submodule.smul_mem _ _ hξ_mem)
    let u : S := (‖z₀ + (t : ℂ) • ξ‖⁻¹ : ℂ) • ⟨z₀ + (t : ℂ) • ξ, hmemS⟩
    have hu_mem : u ∈ Metric.sphere (0 : S) 1 := by
      rw [mem_sphere_zero_iff_norm]
      change ‖(‖z₀ + (t : ℂ) • ξ‖⁻¹ : ℂ) • (z₀ + (t : ℂ) • ξ)‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
    have hPu : P (u : EuclideanSpace ℂ ι) = φ t := by
      have hterm : ∀ j, ‖⟪v j, (u : EuclideanSpace ℂ ι)⟫_ℂ‖ ^ 2 =
          (‖z₀ + (t : ℂ) • ξ‖ ^ 2)⁻¹ * ‖⟪v j, z₀ + (t : ℂ) • ξ⟫_ℂ‖ ^ 2 := fun j ↦ by
        change ‖⟪v j, (‖z₀ + (t : ℂ) • ξ‖⁻¹ : ℂ) • (z₀ + (t : ℂ) • ξ)⟫_ℂ‖ ^ 2 = _
        rw [inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), mul_pow, inv_pow]
      simp only [P, hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← inv_pow,
        φ, div_eq_inv_mul, n]
    rw [← hPu]
    simpa [φ, P, hz₀_norm] using hz_max hu_mem
  have hterm_deriv : ∀ j : ι, HasDerivAt (fun t : ℝ ↦ ‖⟪v j, z₀ + (t : ℂ) • ξ⟫_ℂ‖ ^ 2)
      (2 * Complex.re (star ⟪v j, z₀⟫_ℂ * ⟪v j, ξ⟫_ℂ)) 0 := fun j ↦ by
    let a := ⟪v j, z₀⟫_ℂ
    let b := ⟪v j, ξ⟫_ℂ
    have hsq : ∀ t : ℝ, ‖⟪v j, z₀ + (t : ℂ) • ξ⟫_ℂ‖ ^ 2 =
        (a.re + t * b.re) ^ 2 + (a.im + t * b.im) ^ 2 := fun t ↦ by
      rw [inner_add_right, inner_smul_right, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [a, b, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    simp_rw [hsq]
    have hre : HasDerivAt (fun t : ℝ ↦ (a.re + t * b.re) ^ 2) (2 * a.re * b.re) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const b.re).const_add a.re
      simpa using h1.fun_pow 2
    have him : HasDerivAt (fun t : ℝ ↦ (a.im + t * b.im) ^ 2) (2 * a.im * b.im) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const b.im).const_add a.im
      simpa using h1.fun_pow 2
    convert hre.fun_add him using 1
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hnum_deriv : HasDerivAt (fun t : ℝ ↦ P (z₀ + (t : ℂ) • ξ))
      (∑ j : ι, (2 * Complex.re (star ⟪v j, z₀⟫_ℂ * ⟪v j, ξ⟫_ℂ)) *
        ∏ k ∈ Finset.univ.erase j, ‖⟪v k, z₀⟫_ℂ‖ ^ 2) 0 := by
    convert HasDerivAt.fun_finsetProd (u := Finset.univ) fun j _ ↦ hterm_deriv j using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.ofReal_zero, zero_smul, add_zero]; ring
  have hden_deriv : HasDerivAt (fun t : ℝ ↦ (‖z₀ + (t : ℂ) • ξ‖ ^ 2) ^ n)
      (2 * ↑n * Complex.re ⟪z₀, ξ⟫_ℂ) 0 := by
    have hnorm_sq : ∀ t : ℝ, ‖z₀ + (t : ℂ) • ξ‖ ^ 2 =
        1 + 2 * Complex.re ⟪z₀, ξ⟫_ℂ * t + ‖ξ‖ ^ 2 * t ^ 2 := fun t ↦ by
      have h := norm_add_sq (𝕜 := ℂ) z₀ ((t : ℂ) • ξ)
      rw [hz₀_norm, one_pow, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
      linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ ‖z₀ + (t : ℂ) • ξ‖ ^ 2) (2 * Complex.re ⟪z₀, ξ⟫_ℂ) 0 := by
      simp_rw [hnorm_sq]
      have hd1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Complex.re ⟪z₀, ξ⟫_ℂ)).const_add (1 : ℝ)
      have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖ξ‖ ^ 2)
      simpa using hd1.fun_add hd2
    convert h1.fun_pow n using 1
    simp [hz₀_norm]; ring
  have hφ_deriv := hnum_deriv.div hden_deriv (by simp [hz₀_norm])
  have hderiv0 := hlocal.hasDerivAt_eq_zero hφ_deriv
  simp only [hz₀_norm, one_pow, div_one, mul_one, zero_smul, add_zero,
    Complex.ofReal_zero] at hderiv0
  have hsum_re : Complex.re ⟪uSum, ξ⟫_ℂ = Complex.re ⟪(n : ℂ) • z₀, ξ⟫_ℂ := by
    have hprod_eq : ∀ j : ι, ∏ k ∈ Finset.univ.erase j, ‖⟪v k, z₀⟫_ℂ‖ ^ 2 =
        P z₀ / ‖⟪v j, z₀⟫_ℂ‖ ^ 2 := fun j ↦ by
      have hj0 : ‖⟪v j, z₀⟫_ℂ‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (hz_inner_ne j))).ne'
      rw [eq_div_iff hj0, mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun k ↦ ‖⟪v k, z₀⟫_ℂ‖ ^ 2) (Finset.mem_univ j)
    have hdiv0 : (∑ j : ι, (2 * Complex.re (star ⟪v j, z₀⟫_ℂ * ⟪v j, ξ⟫_ℂ)) *
        (P z₀ / ‖⟪v j, z₀⟫_ℂ‖ ^ 2)) - P z₀ * (2 * ↑n * Complex.re ⟪z₀, ξ⟫_ℂ) = 0 := by
      simpa [hprod_eq] using hderiv0
    have hfactor : 2 * P z₀ * ((∑ j : ι, Complex.re (star ⟪v j, z₀⟫_ℂ * ⟪v j, ξ⟫_ℂ) /
        ‖⟪v j, z₀⟫_ℂ‖ ^ 2) - ↑n * Complex.re ⟪z₀, ξ⟫_ℂ) = 0 := by
      calc _ = (∑ j : ι, (2 * Complex.re (star ⟪v j, z₀⟫_ℂ * ⟪v j, ξ⟫_ℂ)) *
            (P z₀ / ‖⟪v j, z₀⟫_ℂ‖ ^ 2)) - P z₀ * (2 * ↑n * Complex.re ⟪z₀, ξ⟫_ℂ) := by
            rw [mul_sub, Finset.mul_sum]; congr 1
            · exact Finset.sum_congr rfl fun j _ ↦ by ring
            · ring
        _ = 0 := hdiv0
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by positivity))
    have hlhs : ⟪uSum, ξ⟫_ℂ =
        ∑ j : ι, (star ⟪v j, z₀⟫_ℂ * ⟪v j, ξ⟫_ℂ) / (‖⟪v j, z₀⟫_ℂ‖ ^ 2 : ℂ) := by
      simp only [uSum, sum_inner, inner_smul_left, starRingEnd_apply, star_inv₀, star_star]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmc : ⟪v j, z₀⟫_ℂ * star ⟪v j, z₀⟫_ℂ = (‖⟪v j, z₀⟫_ℂ‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hne0 : ⟪v j, z₀⟫_ℂ ≠ 0 := hz_inner_ne j
      have hstar_ne : star ⟪v j, z₀⟫_ℂ ≠ 0 := star_ne_zero.mpr hne0
      rw [← hmc, mul_comm ⟪v j, z₀⟫_ℂ, mul_div_mul_left _ _ hstar_ne, div_eq_mul_inv, mul_comm]
    have hrhs : ⟪(n : ℂ) • z₀, ξ⟫_ℂ = (n : ℂ) * ⟪z₀, ξ⟫_ℂ := by
      rw [inner_smul_left]; simp
    rw [hlhs, hrhs, Complex.re_sum]
    simp_rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    simpa [Complex.mul_re] using heq
  have hξ_zero : ξ = 0 := by
    have h0 : Complex.re ⟪ξ, ξ⟫_ℂ = 0 := by
      simp only [ξ, inner_sub_left, Complex.sub_re]
      linarith [hsum_re]
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ
    have hre := congrArg Complex.re h1
    rw [h0] at hre
    norm_cast at hre
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre.symm)
  have huSum_eq : uSum = (n : ℂ) • z₀ := sub_eq_zero.mp hξ_zero
  let w : ι → ℂ := fun i ↦ ((Real.sqrt n : ℂ) * ⟪v i, z₀⟫_ℂ)⁻¹
  refine ⟨w, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hge : 1 / Real.sqrt n ≤ ‖⟪v i, z₀⟫_ℂ‖ := by
      have h := hz_ge i
      rw [show ((2 : ℕ) : ℝ) / (∑ _ : ι, (2 : ℕ) : ℝ) = 1 / n by simp [n]; ring,
        Real.sqrt_div zero_le_one, Real.sqrt_one] at h
      exact h
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, inv_le_one_iff₀]
    right
    exact (div_le_iff₀' hsqrt_pos).mp hge
  · have hsqn : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hsum_eq : ∑ j, H i j * star (w j) = (Real.sqrt n : ℂ) * ⟪v i, z₀⟫_ℂ := by
      have hstar : ∀ j, H i j * star (w j) =
          (Real.sqrt n : ℂ)⁻¹ * ⟪v i, (star ⟪v j, z₀⟫_ℂ)⁻¹ • v j⟫_ℂ := fun j ↦ by
        simp only [w, star_inv₀, star_mul, mul_inv, Complex.star_def, Complex.conj_ofReal,
          hgram i j, inner_smul_right]
        ring
      simp_rw [hstar, ← Finset.mul_sum, ← inner_sum]
      rw [show (∑ j, (star ⟪v j, z₀⟫_ℂ)⁻¹ • v j) = uSum from rfl, huSum_eq, inner_smul_right]
      calc (Real.sqrt n : ℂ)⁻¹ * (↑n * ⟪v i, z₀⟫_ℂ)
          = (Real.sqrt n : ℂ)⁻¹ * ((Real.sqrt n : ℂ) * (Real.sqrt n : ℂ)) * ⟪v i, z₀⟫_ℂ := by
            rw [hsqn]; ring
        _ = (Real.sqrt n : ℂ) * ⟪v i, z₀⟫_ℂ := by
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    rw [hsum_eq]
    exact inv_mul_cancel₀ (mul_ne_zero hsqrt_ne (hz_inner_ne i))

end HermitianInverseEigenvector

/-! ### 4. Countable complex Hilbert plank theorem -/

section CountableComplexPlank

/-- **Countable Complex Hilbert Plank Theorem**: in any complex Hilbert space `H`, given unit
vectors `v : ℕ → H` (`‖v i‖ = 1`) and nonnegative `t : ℕ → ℝ` with `∑' i, t i ^ 2 ≤ 1`, there
exists `z ∈ Metric.closedBall (0 : H) 1` such that `t i ≤ ‖⟪v i, z⟫_ℂ‖` for every `i`. -/
public theorem InnerProductSpace.exists_mem_closedBall_norm_inner_ge_of_countable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : ℕ → H)
    (hv : ∀ i, ‖v i‖ = 1) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i)
    (ht_sum : Summable (fun i ↦ t i ^ 2)) (hsum : ∑' i, t i ^ 2 ≤ 1) :
    ∃ z ∈ Metric.closedBall (0 : H) 1, ∀ i, t i ≤ ‖⟪v i, z⟫_ℂ‖ := by
  have : Nontrivial H := ⟨⟨v 0, 0, fun h ↦ by simpa [h] using hv 0⟩⟩
  let K : Set (WeakDual ℂ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) 1
  let F : ℕ → Set (WeakDual ℂ H) := fun i ↦ {φ | t i ≤ ‖φ (v i)‖}
  have hF_closed : ∀ i, IsClosed (F i) := fun i ↦
    isClosed_le continuous_const (WeakDual.continuous_eval continuous_id (v i)).norm
  have hfip : ∀ s : Finset ℕ, (K ∩ ⋂ i ∈ s, F i).Nonempty := fun s ↦ by
    have hsub : ∑ i : s, t i.val ^ 2 ≤ 1 :=
      ((Finset.sum_coe_sort s fun i ↦ t i ^ 2).trans_le
        (ht_sum.sum_le_tsum s fun _ _ ↦ sq_nonneg _)).trans hsum
    obtain ⟨z, hz_norm, hz_ge⟩ := InnerProductSpace.exists_unit_norm_inner_ge_of_sum_sq_le_one
      (fun i : s ↦ v i.val) (fun i ↦ hv i.val) (fun i : s ↦ t i.val) (fun i ↦ ht i.val) hsub
    refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H z), ?_, ?_⟩
    · simp only [K, mem_preimage, mem_closedBall_zero_iff]
      change ‖InnerProductSpace.toDual ℂ H z‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map, hz_norm]
    · refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      change t i ≤ ‖⟪z, v i⟫_ℂ‖
      rw [← inner_conj_symm, RCLike.norm_conj]
      exact hz_ge ⟨i, hi⟩
  obtain ⟨φ, hφK, hφF⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) 1).inter_iInter_nonempty F hF_closed hfip
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual φ), ?_, fun i ↦ ?_⟩
  · simpa [K, mem_closedBall_zero_iff] using hφK
  · have hi : t i ≤ ‖φ (v i)‖ := Set.mem_iInter.mp hφF i
    have heq : ‖⟪v i, (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual φ)⟫_ℂ‖ =
        ‖φ (v i)‖ := by
      rw [← inner_conj_symm, RCLike.norm_conj, InnerProductSpace.toDual_symm_apply]
      rfl
    exact hi.trans_eq heq.symm

/-- Strict countable complex Hilbert plank theorem: when `∑' i, t i ^ 2 < 1`, there exists
`z ∈ Metric.closedBall (0 : H) 1` such that `t i < ‖⟪v i, z⟫_ℂ‖` for every `i`. -/
public theorem InnerProductSpace.exists_mem_closedBall_norm_inner_gt_of_countable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : ℕ → H)
    (hv : ∀ i, ‖v i‖ = 1) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i)
    (ht_sum : Summable (fun i ↦ t i ^ 2)) (hlt : ∑' i, t i ^ 2 < 1) :
    ∃ z ∈ Metric.closedBall (0 : H) 1, ∀ i, t i < ‖⟪v i, z⟫_ℂ‖ := by
  let ε : ℝ := 1 - ∑' i, t i ^ 2
  have hε : 0 < ε := sub_pos.mpr hlt
  let s : ℕ → ℝ := fun i ↦ Real.sqrt (t i ^ 2 + ε / 2 / (2 : ℝ) ^ i)
  have hs_gt : ∀ i, t i < s i := fun i ↦ by
    rw [← Real.sqrt_sq (ht i)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  have hgeom : Summable fun i : ℕ ↦ ε / 2 / (2 : ℝ) ^ i := by
    simpa [one_div, inv_pow, div_eq_mul_inv] using summable_geometric_two.mul_left (ε / 2)
  have hs_sq : ∀ i, s i ^ 2 = t i ^ 2 + ε / 2 / (2 : ℝ) ^ i := fun i ↦
    Real.sq_sqrt (by positivity)
  have hs_sum : Summable (fun i ↦ s i ^ 2) := by
    simp_rw [hs_sq]; exact ht_sum.add hgeom
  have hs_tsum : ∑' i, s i ^ 2 = 1 := by
    simp_rw [hs_sq]
    rw [ht_sum.tsum_add hgeom, tsum_geometric_two' ε]; dsimp only [ε]; ring
  obtain ⟨z, hz, hge⟩ := InnerProductSpace.exists_mem_closedBall_norm_inner_ge_of_countable
    v hv s (fun _ ↦ Real.sqrt_nonneg _) hs_sum hs_tsum.le
  exact ⟨z, hz, fun i ↦ (hs_gt i).trans_le (hge i)⟩

/-- Rescaled countable complex Hilbert plank theorem without `∑' i, t i ^ 2 ≤ 1`: for any
summable square-norm sequence `t`, there exists `z ∈ Metric.closedBall (0 : H) √(∑' i, t i ^ 2)`
with `t i ≤ ‖⟪v i, z⟫_ℂ‖` for every `i`. -/
public theorem InnerProductSpace.exists_mem_closedBall_norm_inner_ge_of_summable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : ℕ → H)
    (hv : ∀ i, ‖v i‖ = 1) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i)
    (ht_sum : Summable (fun i ↦ t i ^ 2)) :
    ∃ z ∈ Metric.closedBall (0 : H) (Real.sqrt (∑' i, t i ^ 2)), ∀ i, t i ≤ ‖⟪v i, z⟫_ℂ‖ := by
  let R : ℝ := Real.sqrt (∑' i, t i ^ 2)
  rcases (Real.sqrt_nonneg (∑' i, t i ^ 2)).eq_or_lt with hR0 | hRpos
  · have htsum0 : ∑' i, t i ^ 2 = 0 :=
      (Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hR0.symm
    have ht0 : ∀ i, t i = 0 := fun i ↦ sq_eq_zero_iff.mp <| le_antisymm
      ((ht_sum.le_tsum i fun _ _ ↦ sq_nonneg _).trans_eq htsum0) (sq_nonneg _)
    refine ⟨0, Metric.mem_closedBall_self (Real.sqrt_nonneg _), fun i ↦ ?_⟩
    simp [ht0 i]
  · let t' : ℕ → ℝ := fun i ↦ t i / R
    have ht'_sum : Summable (fun i ↦ t' i ^ 2) := by
      simpa [t', div_pow] using ht_sum.div_const (R ^ 2)
    have hRsq : R ^ 2 = ∑' i, t i ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
    have ht'_tsum : ∑' i, t' i ^ 2 = 1 := by
      simp_rw [t', div_pow, div_eq_mul_inv, tsum_mul_right, ← div_eq_mul_inv, ← hRsq]
      exact div_self (pow_pos hRpos 2).ne'
    obtain ⟨z, hz, hge⟩ := InnerProductSpace.exists_mem_closedBall_norm_inner_ge_of_countable
      v hv t' (fun i ↦ div_nonneg (ht i) hRpos.le) ht'_sum ht'_tsum.le
    refine ⟨(R : ℂ) • z, ?_, fun i ↦ ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
      exact mul_le_of_le_one_right hRpos.le (mem_closedBall_zero_iff.mp hz)
    · rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
      exact (div_le_iff₀' hRpos).mp (hge i)

/-- Countable covering form of Keith Ball's complex Hilbert plank theorem: if countably many closed
complex planks `{z | ‖⟪v i, z⟫_ℂ‖ ≤ t i}` (`‖v i‖ = 1`, `0 ≤ t i`, `Summable (fun i ↦ t i ^ 2)`)
cover `Metric.closedBall (0 : H) 1`, then `1 ≤ ∑' i, t i ^ 2`. -/
public theorem InnerProductSpace.one_le_tsum_sq_of_closedCovers_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : ℕ → H)
    (hv : ∀ i, ‖v i‖ = 1) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i)
    (ht_sum : Summable (fun i ↦ t i ^ 2))
    (hcov : Metric.closedBall (0 : H) 1 ⊆ ⋃ i, {z : H | ‖⟪v i, z⟫_ℂ‖ ≤ t i}) :
    1 ≤ ∑' i, t i ^ 2 := by
  by_contra hlt; push Not at hlt
  obtain ⟨z, hz, hgt⟩ :=
    InnerProductSpace.exists_mem_closedBall_norm_inner_gt_of_countable v hv t ht ht_sum hlt
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hz)
  exact not_le_of_gt (hgt i) hi

end CountableComplexPlank

/-! ### 5. Sharpness and non-vacuity witnesses on $\mathbb{C}^2$ and $\mathbb{C}^n$ -/

section Witnesses

/-- Orthonormal equality witness in `EuclideanSpace ℂ (Fin 2)`: `(1/√2, 1/√2)` achieves
`1/√2 ≤ ‖⟪e_i, z⟫_ℂ‖` for both standard basis vectors. -/
public theorem InnerProductSpace.exists_unit_norm_inner_ge_of_orthonormal_fin_two :
    ∃ z : EuclideanSpace ℂ (Fin 2), ‖z‖ = 1 ∧
      ∀ i : Fin 2, 1 / Real.sqrt 2 ≤ ‖⟪EuclideanSpace.basisFun (Fin 2) ℂ i, z⟫_ℂ‖ := by
  let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / Real.sqrt 2 : ℂ))
  refine ⟨z, ?_, fun i ↦ ?_⟩
  · have hsq : ‖z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [z, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt zero_le_two]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg z])
  · rw [EuclideanSpace.basisFun_inner]
    simp [z, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Orthonormal negative sharpness witness in `EuclideanSpace ℂ (Fin n)`: whenever
`1 < ∑ i, t i ^ 2` for an orthonormal basis, no `z ∈ Metric.closedBall 0 1` satisfies
`t i ≤ ‖⟪e_i, z⟫_ℂ‖` for all `i`. -/
public theorem InnerProductSpace.not_exists_mem_closedBall_inner_ge_of_sum_sq_gt_one {n : ℕ}
    {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (hgt : 1 < ∑ i, t i ^ 2) :
    ¬ ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∀ i, t i ≤ ‖⟪EuclideanSpace.basisFun (Fin n) ℂ i, z⟫_ℂ‖ := by
  rintro ⟨z, hz, hge⟩
  have hsum_le : ∑ i : Fin n, t i ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hge i
    rw [EuclideanSpace.basisFun_inner] at hi
    exact pow_le_pow_left₀ (ht i) hi 2
  have hz1 : ‖z‖ ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  linarith

/-- Concrete non-orthogonal unit pair in `EuclideanSpace ℂ (Fin 2)`: `(1, 0)` and `(3/5, 4/5)`. -/
@[expose] public noncomputable def InnerProductSpace.nonOrthogonalFinTwo :
    Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun i ↦ if i = 0 then WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 1 else 0)
    else WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 / 5 : ℂ) else 4 / 5)

@[simp]
public lemma InnerProductSpace.nonOrthogonalFinTwo_zero :
    InnerProductSpace.nonOrthogonalFinTwo 0 =
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 0) := rfl

@[simp]
public lemma InnerProductSpace.nonOrthogonalFinTwo_one :
    InnerProductSpace.nonOrthogonalFinTwo 1 =
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 / 5 : ℂ) else 4 / 5) := by
  simp [InnerProductSpace.nonOrthogonalFinTwo]

/-- Both vectors in `InnerProductSpace.nonOrthogonalFinTwo` have unit norm. -/
public theorem InnerProductSpace.norm_nonOrthogonalFinTwo (i : Fin 2) :
    ‖InnerProductSpace.nonOrthogonalFinTwo i‖ = 1 := by
  fin_cases i
  · have hsq : ‖InnerProductSpace.nonOrthogonalFinTwo 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (InnerProductSpace.nonOrthogonalFinTwo 0)])
  · have hsq : ‖InnerProductSpace.nonOrthogonalFinTwo 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (InnerProductSpace.nonOrthogonalFinTwo 1)])

/-- The two unit vectors in `InnerProductSpace.nonOrthogonalFinTwo` are not orthogonal:
`⟪v 0, v 1⟫_ℂ = 3 / 5`. -/
public theorem InnerProductSpace.inner_nonOrthogonalFinTwo :
    ⟪InnerProductSpace.nonOrthogonalFinTwo 0, InnerProductSpace.nonOrthogonalFinTwo 1⟫_ℂ =
      3 / 5 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp

/-- Negative sharpness witness for the non-orthogonal pair `InnerProductSpace.nonOrthogonalFinTwo`:
the target `(1, 4/5)` (with sum of squares `41/25 > 1`) cannot be attained on the unit ball. -/
public theorem InnerProductSpace.not_exists_mem_closedBall_nonOrthogonalFinTwo_ge :
    ¬ ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1,
        1 ≤ ‖⟪InnerProductSpace.nonOrthogonalFinTwo 0, z⟫_ℂ‖ ∧
        4 / 5 ≤ ‖⟪InnerProductSpace.nonOrthogonalFinTwo 1, z⟫_ℂ‖ := by
  rintro ⟨z, hz, h0, h1⟩
  have hz_sq : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp hz
    rw [← sq_le_sq₀ (norm_nonneg z) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two] at h
    simpa using h
  have hz0_ge : 1 ≤ ‖z 0‖ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] using h0
  have hz0_sq : 1 ≤ ‖z 0‖ ^ 2 := by nlinarith
  have hz1_zero : z 1 = 0 := by
    have : ‖z 1‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
  have hinner1 : ‖⟪InnerProductSpace.nonOrthogonalFinTwo 1, z⟫_ℂ‖ = (3 / 5 : ℝ) * ‖z 0‖ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [hz1_zero]; ring
  have hz0_le : ‖z 0‖ ≤ 1 := by nlinarith [sq_nonneg (‖z 1‖), norm_nonneg (z 0)]
  linarith

end Witnesses

