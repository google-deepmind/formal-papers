module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Discrete Schur Test, Subset Splits, and Bipartite Spectral Reductions on `ℓ^p`

This module provides reusable `ℓ^p` operator-theoretic tools for discrete kernel operators and
bipartite block operators on sequence spaces `lp (fun _ : α ↦ ℂ) p` (`1 ≤ p ≤ ∞`):

1. **Kernel operators and Schur's test (`lp.boundedKernelCLM`, `lp.norm_boundedKernelCLM_le`)**:
   bounded `ℓ^p(β) → ℓ^p(α)` realization of kernels `K : α → β → ℂ` with uniformly summable rows
   and columns across `1 ≤ p ≤ ∞`, plus dual-transpose norm transfer
   `lp.norm_boundedKernelCLM_le_dual`.
2. **Subset split and invertible diagonal similarity (`lp.restrictCLM`, `lp.extendCLM`,
   `lp.subtypeSplitEquiv`, `lp.diagonalEquiv`)**: continuous linear decomposition of `ℓ^p(α)`
   along a subset `S : Set α` and similarity of bounded invertible diagonal multipliers.
3. **Bipartite block-swap spectral reductions (`ContinuousLinearMap.bipartiteSwapCLM`,
   `ContinuousLinearMap.spectrum_nonzero_mul_comm`)**: heterogeneous Jacobson lemma for
   `A : F →L[𝕜] E`, `B : E →L[𝕜] F`, anti-commuting symmetry `spectrum R (-a) = spectrum R a`,
   square-spectral equivalence `γ ∈ spectrum R a ↔ γ ^ 2 ∈ spectrum R (a ^ 2)`, and exact
   block-swap spectrum `γ ∈ spectrum ℂ (bipartiteSwapCLM p A B)` iff
   `γ ^ 2 ∈ spectrum ℂ (A ∘L B) ∪ spectrum ℂ (B ∘L A)`.

## Main declarations

- `lp.boundedKernelCLM`, `lp.boundedKernelCLM_def`, `lp.boundedKernelCLM_apply`,
  `lp.summable_boundedKernelCLM_mul`, `lp.norm_boundedKernelCLM_le`,
  `lp.norm_boundedKernelCLM_le_dual`.
- `lp.restrictCLM`, `lp.restrictCLM_apply`, `lp.extendCLM`, `lp.extendCLM_apply_mem`,
  `lp.extendCLM_apply_notMem`, `lp.subtypeSplitEquiv`, `lp.diagonalEquiv`,
  `lp.diagonalEquiv_apply`, `lp.diagonalEquiv_symm_apply`.
- `spectrum.neg_eq_of_unit_anti_comm`, `spectrum.mem_sq_iff_of_unit_anti_comm`,
  `ContinuousLinearMap.spectrum_nonzero_mul_comm`,
  `ContinuousLinearMap.bipartiteSwapCLM`,
  `ContinuousLinearMap.bipartiteSwapCLM_apply`, `ContinuousLinearMap.bipartiteSwapCLM_sq`,
  `ContinuousLinearMap.mem_spectrum_bipartiteSwapCLM_iff`.

## References

* Enrico Casadio Tarabusi, Massimo A. Picardello, *Spherical functions and spectrum of the
  Laplacian on semi-homogeneous trees*, arXiv:2208.00910 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped ENNReal NNReal

/-! ### 1. Discrete Kernel Operators and Schur's Test on `ℓ^p` -/

namespace lp

section SchurTest

variable {α β : Type*}

/-- Row-wise summability and `ℓ¹` bound for the discrete kernel series `∑' y, K x y * f y`. -/
lemma norm_mul_le_norm_of_le_top {K : α → β → ℂ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {x : α} (hrow : Summable fun y ↦ ‖K x y‖) (f : lp (fun _ : β ↦ ℂ) p) :
    Summable (fun y ↦ K x y * f y) ∧ ‖∑' y, K x y * f y‖ ≤ (∑' y, ‖K x y‖) * ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hnorm_sum : Summable fun y ↦ ‖K x y‖ * ‖f y‖ :=
    (hrow.mul_right ‖f‖).of_nonneg_of_le (fun _ ↦ by positivity) fun y ↦
      mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 f y) (norm_nonneg _)
  have hnorm_sum' : Summable fun y ↦ ‖K x y * f y‖ :=
    hnorm_sum.congr fun y ↦ (norm_mul _ _).symm
  have hsumm : Summable fun y ↦ K x y * f y := hnorm_sum'.of_norm
  have hbound : ‖∑' y, K x y * f y‖ ≤ (∑' y, ‖K x y‖) * ‖f‖ := by
    calc ‖∑' y, K x y * f y‖ ≤ ∑' y, ‖K x y * f y‖ := norm_tsum_le_tsum_norm hnorm_sum'
      _ = ∑' y, ‖K x y‖ * ‖f y‖ := tsum_congr fun y ↦ norm_mul _ _
      _ ≤ ∑' y, ‖K x y‖ * ‖f‖ := hnorm_sum.tsum_le_tsum
            (fun y ↦ mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 f y) (norm_nonneg _))
            (hrow.mul_right ‖f‖)
      _ = (∑' y, ‖K x y‖) * ‖f‖ := tsum_mul_right
  exact ⟨hsumm, hbound⟩

/-- Row-wise summability of `y ↦ ‖K x y‖ * ‖f y‖` for a kernel with `ℓ¹`-summable rows. -/
lemma summable_norm_mul_of_row {K : α → β → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hrow : ∀ x, Summable fun y ↦ ‖K x y‖) (f : lp (fun _ : β ↦ ℂ) p) (x : α) :
    Summable fun y ↦ ‖K x y‖ * ‖f y‖ :=
  (norm_mul_le_norm_of_le_top (hrow x) f).1.norm.congr fun y ↦ norm_mul (K x y) (f y)

/-- `ℓ^p` membership and Schur-test norm estimate for the discrete kernel action on `f`. -/
lemma memℓp_and_norm_kernel_le {K : α → β → ℂ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ A)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ B)
    (f : lp (fun _ : β ↦ ℂ) p) :
    ∃ hmem : Memℓp (fun x ↦ ∑' y, K x y * f y) p,
      ‖(⟨fun x ↦ ∑' y, K x y * f y, hmem⟩ : lp (fun _ : α ↦ ℂ) p)‖ ≤
        A ^ (1 - 1 / p.toReal) * B ^ (1 / p.toReal) * ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · have hmem : Memℓp (fun x ↦ ∑' y, K x y * f y) ∞ := by
      refine memℓp_infty ⟨A * ‖f‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ((norm_mul_le_norm_of_le_top (hrow x).1 f).2).trans
        (mul_le_mul_of_nonneg_right (hrow x).2 (norm_nonneg f))
    refine ⟨hmem, lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_⟩
    change ‖∑' y, K x y * f y‖ ≤
      A ^ (1 - 1 / (∞ : ℝ≥0∞).toReal) * B ^ (1 / (∞ : ℝ≥0∞).toReal) * ‖f‖
    simp only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact ((norm_mul_le_norm_of_le_top (hrow x).1 f).2).trans
      (mul_le_mul_of_nonneg_right (hrow x).2 (norm_nonneg f))
  have h1p : (1 : ℝ≥0∞) ≤ p := Fact.out
  rcases h1p.eq_or_lt with rfl | h1ltp
  · have hf1_sum : Summable fun y : β ↦ ‖f y‖ := (lp.hasSum_norm_one f).summable
    have hf1_eq : ∑' y : β, ‖f y‖ = ‖f‖ := (lp.hasSum_norm_one f).tsum_eq
    have hcol_norm_sum : ∀ y : β, Summable fun x : α ↦ ‖K x y‖ * ‖f y‖ :=
      fun y ↦ (hcol y).1.mul_right ‖f y‖
    have hprod_symm : Summable fun z : β × α ↦ ‖K z.2 z.1‖ * ‖f z.1‖ := by
      rw [summable_prod_of_nonneg fun z ↦ by positivity]
      refine ⟨hcol_norm_sum, ?_⟩
      refine (hf1_sum.mul_left B).of_nonneg_of_le
        (fun y ↦ tsum_nonneg fun x ↦ by positivity) fun y ↦ ?_
      dsimp only
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hcol y).2 (norm_nonneg _)
    have hprod_sum : Summable fun z : α × β ↦ ‖K z.1 z.2‖ * ‖f z.2‖ :=
      (Equiv.prodComm β α).summable_iff.mp hprod_symm
    have hrow_norm_sum : ∀ x : α, Summable fun y ↦ ‖K x y‖ * ‖f y‖ :=
      fun x ↦ summable_norm_mul_of_row (fun z ↦ (hrow z).1) f x
    have hprod_fst : Summable fun x : α ↦ ∑' y : β, ‖K x y‖ * ‖f y‖ :=
      ((summable_prod_of_nonneg fun z ↦ by positivity).mp hprod_sum).2
    have hprod_symm_fst : Summable fun y : β ↦ ∑' x : α, ‖K x y‖ * ‖f y‖ :=
      ((summable_prod_of_nonneg fun z ↦ by positivity).mp hprod_symm).2
    have hnorm_sum : Summable fun x ↦ ‖∑' y, K x y * f y‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hprod_fst
      have hxs : Summable fun y ↦ ‖K x y * f y‖ :=
        (hrow_norm_sum x).congr fun y ↦ (norm_mul _ _).symm
      exact (norm_tsum_le_tsum_norm hxs).trans_eq (tsum_congr fun y ↦ norm_mul _ _)
    have hmem : Memℓp (fun x ↦ ∑' y, K x y * f y) 1 := memℓp_gen' (p := 1) fun s ↦ by
      simpa using hnorm_sum.sum_le_tsum s fun _ _ ↦ norm_nonneg _
    refine ⟨hmem, ?_⟩
    have htsum_eq : ‖(⟨fun x ↦ ∑' y, K x y * f y, hmem⟩ : lp (fun _ : α ↦ ℂ) 1)‖ =
        ∑' x, ‖∑' y, K x y * f y‖ := (lp.hasSum_norm_one _).tsum_eq.symm
    rw [htsum_eq]
    simp only [ENNReal.toReal_one, div_one, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
    have hcomm : (∑' x : α, ∑' y : β, ‖K x y‖ * ‖f y‖) =
        ∑' y : β, (∑' x : α, ‖K x y‖) * ‖f y‖ := by
      calc (∑' x : α, ∑' y : β, ‖K x y‖ * ‖f y‖) =
            ∑' z : α × β, ‖K z.1 z.2‖ * ‖f z.2‖ := (hprod_sum.tsum_prod' hrow_norm_sum).symm
        _ = ∑' z : β × α, ‖K z.2 z.1‖ * ‖f z.1‖ :=
            (Equiv.prodComm β α).tsum_eq (fun z : α × β ↦ ‖K z.1 z.2‖ * ‖f z.2‖) |>.symm
        _ = ∑' y : β, ∑' x : α, ‖K x y‖ * ‖f y‖ := hprod_symm.tsum_prod' hcol_norm_sum
        _ = ∑' y : β, (∑' x : α, ‖K x y‖) * ‖f y‖ := tsum_congr fun y ↦ tsum_mul_right
    calc ∑' x, ‖∑' y, K x y * f y‖
        ≤ ∑' x : α, ∑' y : β, ‖K x y‖ * ‖f y‖ :=
            hnorm_sum.tsum_le_tsum (fun x ↦ by
              have hxs : Summable fun y ↦ ‖K x y * f y‖ :=
                (hrow_norm_sum x).congr fun y ↦ (norm_mul _ _).symm
              exact (norm_tsum_le_tsum_norm hxs).trans_eq (tsum_congr fun y ↦ norm_mul _ _))
              hprod_fst
      _ = ∑' y : β, (∑' x : α, ‖K x y‖) * ‖f y‖ := hcomm
      _ ≤ ∑' y : β, B * ‖f y‖ :=
            (hprod_symm_fst.congr fun y ↦ tsum_mul_right).tsum_le_tsum
              (fun y ↦ mul_le_mul_of_nonneg_right (hcol y).2 (norm_nonneg _))
              (hf1_sum.mul_left B)
      _ = B * ‖f‖ := by rw [tsum_mul_left, hf1_eq]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans h1ltp).ne' hptop
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpq : p.HolderConjugate q := by
    refine ENNReal.holderConjugate_iff.mpr ?_
    have hpinv : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr h1ltp
    rw [inv_inv]
    exact add_tsub_cancel_of_le hpinv.le
  have : p.HolderConjugate q := hpq
  have hqtop : q ≠ ∞ := by
    have : (0 : ℝ≥0∞) < 1 - p⁻¹ := tsub_pos_iff_lt.mpr (ENNReal.inv_lt_one.mpr h1ltp)
    rw [← ENNReal.inv_ne_zero]
    simpa [q] using this.ne'
  have hpq_real := ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop
  have hq_inv : 1 / q.toReal = 1 - 1 / p.toReal := by
    have := hpq_real.inv_add_inv_eq_one; simp only [one_div]; linarith
  have hp_div_q : p.toReal / q.toReal = p.toReal - 1 := by
    rw [div_eq_mul_inv, ← one_div, hq_inv, mul_sub, mul_one, mul_one_div_cancel hp_pos.ne']
  have hb_sum : Summable fun y ↦ ‖f y‖ ^ p.toReal := (memℓp_gen_iff hp_pos).1 (lp.memℓp f)
  have h_holder_x : ∀ x : α,
      ‖∑' y, K x y * f y‖ ^ p.toReal ≤
        A ^ (p.toReal - 1) * ∑' y, ‖K x y‖ * ‖f y‖ ^ p.toReal := fun x ↦ by
    have ha_sum : Summable fun y ↦ ‖K x y‖ := (hrow x).1
    have hKu_mem : Memℓp (fun y ↦ ((‖K x y‖ ^ (1 / q.toReal) : ℝ) : ℂ)) q := by
      refine memℓp_gen' (p := q) (C := A) fun s ↦ ?_
      have h1 : ∑ y ∈ s, ‖((‖K x y‖ ^ (1 / q.toReal) : ℝ) : ℂ)‖ ^ q.toReal =
          ∑ y ∈ s, ‖K x y‖ := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hpq_real.symm.pos.ne', Real.rpow_one]
      rw [h1]
      exact (ha_sum.sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans (hrow x).2
    have hK_le_A : ∀ y, ‖K x y‖ ≤ A :=
      fun y ↦ (ha_sum.le_tsum y fun _ _ ↦ norm_nonneg _).trans (hrow x).2
    have hKf_mem : Memℓp (fun y ↦ ((‖K x y‖ ^ (1 / p.toReal) * ‖f y‖ : ℝ) : ℂ)) p := by
      refine memℓp_gen' (p := p) (C := A * ‖f‖ ^ p.toReal) fun s ↦ ?_
      have h1 : ∑ y ∈ s, ‖((‖K x y‖ ^ (1 / p.toReal) * ‖f y‖ : ℝ) : ℂ)‖ ^ p.toReal =
          ∑ y ∈ s, ‖K x y‖ * ‖f y‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [h1]
      have hdom : Summable fun y ↦ ‖K x y‖ * ‖f y‖ ^ p.toReal :=
        (hb_sum.mul_left A).of_nonneg_of_le (fun _ ↦ by positivity) fun y ↦
          mul_le_mul_of_nonneg_right (hK_le_A y) (by positivity)
      exact (hdom.sum_le_tsum s fun _ _ ↦ by positivity).trans (by
        calc ∑' y, ‖K x y‖ * ‖f y‖ ^ p.toReal
            ≤ ∑' y, A * ‖f y‖ ^ p.toReal := hdom.tsum_le_tsum
                (fun y ↦ mul_le_mul_of_nonneg_right (hK_le_A y) (by positivity))
                (hb_sum.mul_left A)
          _ = A * ∑' y, ‖f y‖ ^ p.toReal := tsum_mul_left
          _ = A * ‖f‖ ^ p.toReal := by rw [lp.norm_rpow_eq_tsum (f := f) hp_pos])
    let uLp : lp (fun _ : β ↦ ℂ) q := ⟨_, hKu_mem⟩
    let vLp : lp (fun _ : β ↦ ℂ) p := ⟨_, hKf_mem⟩
    have huv_eq : ∀ y : β, ‖vLp y * uLp y‖ = ‖K x y‖ * ‖f y‖ := fun y ↦ by
      change ‖((‖K x y‖ ^ (1 / p.toReal) * ‖f y‖ : ℝ) : ℂ) *
        ((‖K x y‖ ^ (1 / q.toReal) : ℝ) : ℂ)‖ = _
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_right_comm, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) (by positivity),
        hq_inv, add_sub_cancel, Real.rpow_one]
    have : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
    have hholder : ∑' y, ‖vLp y * uLp y‖ ≤ ‖vLp‖ * ‖uLp‖ :=
      tsum_le_of_sum_le' (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s ↦ by
        simpa only [norm_mul] using lp.sum_norm_mul_norm_le vLp uLp s
    have hnorm_u : ‖uLp‖ ≤ A ^ (1 / q.toReal) := by
      refine lp.norm_le_of_forall_sum_le hpq_real.symm.pos (by positivity) fun s ↦ ?_
      have h1 : ∑ y ∈ s, ‖uLp y‖ ^ q.toReal = ∑ y ∈ s, ‖K x y‖ := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        change ‖((‖K x y‖ ^ (1 / q.toReal) : ℝ) : ℂ)‖ ^ q.toReal = ‖K x y‖
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hpq_real.symm.pos.ne', Real.rpow_one]
      rw [h1, ← Real.rpow_mul hA (1 / q.toReal) q.toReal,
        one_div_mul_cancel hpq_real.symm.pos.ne', Real.rpow_one]
      exact (ha_sum.sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans (hrow x).2
    have hnorm_v_pow : ‖vLp‖ ^ p.toReal = ∑' y, ‖K x y‖ * ‖f y‖ ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hp_pos]
      refine tsum_congr fun y ↦ ?_
      change ‖((‖K x y‖ ^ (1 / p.toReal) * ‖f y‖ : ℝ) : ℂ)‖ ^ p.toReal = _
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hlin : ∑' y, ‖K x y‖ * ‖f y‖ ≤ ‖vLp‖ * ‖uLp‖ := by
      simpa only [huv_eq] using hholder
    have hlin_nonneg : 0 ≤ ∑' y, ‖K x y‖ * ‖f y‖ := tsum_nonneg fun _ ↦ by positivity
    have hnorm_row_p : ‖∑' y, K x y * f y‖ ^ p.toReal ≤ (∑' y, ‖K x y‖ * ‖f y‖) ^ p.toReal := by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
      have hxs : Summable fun y ↦ ‖K x y * f y‖ :=
        (summable_norm_mul_of_row (fun z ↦ (hrow z).1) f x).congr fun y ↦ (norm_mul _ _).symm
      exact (norm_tsum_le_tsum_norm hxs).trans_eq (tsum_congr fun y ↦ norm_mul _ _)
    calc ‖∑' y, K x y * f y‖ ^ p.toReal
        ≤ (∑' y, ‖K x y‖ * ‖f y‖) ^ p.toReal := hnorm_row_p
      _ ≤ (‖vLp‖ * ‖uLp‖) ^ p.toReal := Real.rpow_le_rpow hlin_nonneg hlin hp_pos.le
      _ = ‖uLp‖ ^ p.toReal * ‖vLp‖ ^ p.toReal := by
          rw [mul_comm, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      _ ≤ (A ^ (1 / q.toReal)) ^ p.toReal * (∑' y, ‖K x y‖ * ‖f y‖ ^ p.toReal) := by
          rw [hnorm_v_pow]
          refine mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) hnorm_u hp_pos.le)
            (tsum_nonneg fun _ ↦ by positivity)
      _ = A ^ (p.toReal - 1) * ∑' y, ‖K x y‖ * ‖f y‖ ^ p.toReal := by
          rw [← Real.rpow_mul hA, one_div_mul_eq_div, hp_div_q]
  have hcol_p_sum : ∀ y : β, Summable fun x : α ↦ ‖K x y‖ * ‖f y‖ ^ p.toReal :=
    fun y ↦ (hcol y).1.mul_right (‖f y‖ ^ p.toReal)
  have hprod_symm : Summable fun z : β × α ↦ ‖K z.2 z.1‖ * ‖f z.1‖ ^ p.toReal := by
    rw [summable_prod_of_nonneg fun z ↦ by positivity]
    refine ⟨hcol_p_sum, ?_⟩
    refine (hb_sum.mul_left B).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
      fun y ↦ ?_
    dsimp only
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hcol y).2 (by positivity)
  have hprod_sum : Summable fun z : α × β ↦ ‖K z.1 z.2‖ * ‖f z.2‖ ^ p.toReal :=
    (Equiv.prodComm β α).summable_iff.mp hprod_symm
  have hrow_p_sum : ∀ x : α, Summable fun y : β ↦ ‖K x y‖ * ‖f y‖ ^ p.toReal :=
    ((summable_prod_of_nonneg fun z ↦ by positivity).mp hprod_sum).1
  have hprod_fst : Summable fun x : α ↦ ∑' y : β, ‖K x y‖ * ‖f y‖ ^ p.toReal :=
    ((summable_prod_of_nonneg fun z ↦ by positivity).mp hprod_sum).2
  have hprod_symm_fst : Summable fun y : β ↦ ∑' x : α, ‖K x y‖ * ‖f y‖ ^ p.toReal :=
    ((summable_prod_of_nonneg fun z ↦ by positivity).mp hprod_symm).2
  have hnorm_p_sum : Summable fun x : α ↦ ‖∑' y, K x y * f y‖ ^ p.toReal :=
    (hprod_fst.mul_left (A ^ (p.toReal - 1))).of_nonneg_of_le
      (fun _ ↦ by positivity) h_holder_x
  have hmem : Memℓp (fun x ↦ ∑' y, K x y * f y) p := memℓp_gen' fun s ↦
    hnorm_p_sum.sum_le_tsum s fun _ _ ↦ by positivity
  refine ⟨hmem, lp.norm_le_of_forall_sum_le hp_pos (by positivity) fun s ↦ ?_⟩
  have hcomm : (∑' x : α, ∑' y : β, ‖K x y‖ * ‖f y‖ ^ p.toReal) =
      ∑' y : β, (∑' x : α, ‖K x y‖) * ‖f y‖ ^ p.toReal := by
    calc (∑' x : α, ∑' y : β, ‖K x y‖ * ‖f y‖ ^ p.toReal) =
          ∑' z : α × β, ‖K z.1 z.2‖ * ‖f z.2‖ ^ p.toReal := (hprod_sum.tsum_prod' hrow_p_sum).symm
      _ = ∑' z : β × α, ‖K z.2 z.1‖ * ‖f z.1‖ ^ p.toReal :=
          (Equiv.prodComm β α).tsum_eq (fun z : α × β ↦ ‖K z.1 z.2‖ * ‖f z.2‖ ^ p.toReal) |>.symm
      _ = ∑' y : β, ∑' x : α, ‖K x y‖ * ‖f y‖ ^ p.toReal := hprod_symm.tsum_prod' hcol_p_sum
      _ = ∑' y : β, (∑' x : α, ‖K x y‖) * ‖f y‖ ^ p.toReal :=
          tsum_congr fun y ↦ tsum_mul_right
  have hf_pow_eq : ∑' y : β, ‖f y‖ ^ p.toReal = ‖f‖ ^ p.toReal :=
    (lp.norm_rpow_eq_tsum (f := f) hp_pos).symm
  have hpow_le : ∑ x ∈ s, ‖∑' y, K x y * f y‖ ^ p.toReal ≤
      (A ^ (1 - 1 / p.toReal) * B ^ (1 / p.toReal) * ‖f‖) ^ p.toReal := by
    calc ∑ x ∈ s, ‖∑' y, K x y * f y‖ ^ p.toReal
        ≤ ∑' x : α, ‖∑' y, K x y * f y‖ ^ p.toReal :=
            hnorm_p_sum.sum_le_tsum s fun _ _ ↦ by positivity
      _ ≤ ∑' x : α, A ^ (p.toReal - 1) * ∑' y : β, ‖K x y‖ * ‖f y‖ ^ p.toReal :=
            hnorm_p_sum.tsum_le_tsum h_holder_x (hprod_fst.mul_left _)
      _ = A ^ (p.toReal - 1) * ∑' x : α, ∑' y : β, ‖K x y‖ * ‖f y‖ ^ p.toReal := tsum_mul_left
      _ = A ^ (p.toReal - 1) * ∑' y : β, (∑' x : α, ‖K x y‖) * ‖f y‖ ^ p.toReal := by rw [hcomm]
      _ ≤ A ^ (p.toReal - 1) * ∑' y : β, B * ‖f y‖ ^ p.toReal := by
            refine mul_le_mul_of_nonneg_left
              ((hprod_symm_fst.congr fun y ↦ tsum_mul_right).tsum_le_tsum
                (fun y ↦ mul_le_mul_of_nonneg_right (hcol y).2 (by positivity))
                (hb_sum.mul_left B)) (by positivity)
      _ = A ^ (p.toReal - 1) * B * ‖f‖ ^ p.toReal := by
            rw [tsum_mul_left, hf_pow_eq, mul_assoc]
      _ = (A ^ (1 - 1 / p.toReal) * B ^ (1 / p.toReal) * ‖f‖) ^ p.toReal := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hA, ← Real.rpow_mul hB]
            have h1 : (1 - 1 / p.toReal) * p.toReal = p.toReal - 1 := by field_simp
            have h2 : 1 / p.toReal * p.toReal = 1 := one_div_mul_cancel hp_pos.ne'
            rw [h1, h2, Real.rpow_one]
  exact hpow_le

/-- The continuous linear kernel operator `lp (fun _ : β ↦ ℂ) p →L[ℂ] lp (fun _ : α ↦ ℂ) p`
associated with a kernel `K : α → β → ℂ` having uniformly bounded `ℓ¹` row and column sums. -/
@[expose] noncomputable def boundedKernelCLM (K : α → β → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ A)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ B) :
    lp (fun _ : β ↦ ℂ) p →L[ℂ] lp (fun _ : α ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∑' y, K x y * f y,
        (memℓp_and_norm_kernel_le p hA hB hrow hcol f).choose⟩
      map_add' := fun f g ↦ lp.ext <| funext fun x ↦ by
        simp only [lp.coe_mk, add_apply, mul_add]
        rw [Summable.tsum_add (norm_mul_le_norm_of_le_top (hrow x).1 f).1
          (norm_mul_le_norm_of_le_top (hrow x).1 g).1]
      map_smul' := fun c f ↦ lp.ext <| funext fun x ↦ by
        simp only [lp.coe_mk, smul_apply, RingHom.id_apply]
        rw [← Summable.tsum_const_smul c (norm_mul_le_norm_of_le_top (hrow x).1 f).1]
        refine tsum_congr fun y ↦ ?_
        simp only [smul_eq_mul]
        ring }
    (A ^ (1 - 1 / p.toReal) * B ^ (1 / p.toReal))
    fun f ↦ (memℓp_and_norm_kernel_le p hA hB hrow hcol f).choose_spec

/-- Definitional characterization of `lp.boundedKernelCLM`. -/
theorem boundedKernelCLM_def (K : α → β → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ A)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ B)
    (f : lp (fun _ : β ↦ ℂ) p) :
    (boundedKernelCLM K p hA hB hrow hcol f : α → ℂ) = fun x ↦ ∑' y, K x y * f y := rfl

/-- Pointwise coordinate evaluation of `lp.boundedKernelCLM`. -/
@[simp, grind =]
theorem boundedKernelCLM_apply (K : α → β → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ A)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ B)
    (f : lp (fun _ : β ↦ ℂ) p) (x : α) :
    boundedKernelCLM K p hA hB hrow hcol f x = ∑' y, K x y * f y := rfl

/-- Coordinatewise summability of the kernel series `∑' y, K x y * f y`. -/
theorem summable_boundedKernelCLM_mul (K : α → β → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A B : ℝ}
    (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ A)
    (_hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ B)
    (f : lp (fun _ : β ↦ ℂ) p) (x : α) :
    Summable (fun y ↦ K x y * f y) :=
  (norm_mul_le_norm_of_le_top (hrow x).1 f).1

/-- **Discrete Schur test**: `‖boundedKernelCLM K p‖ ≤ A ^ (1 - 1 / p) * B ^ (1 / p)` for
`1 ≤ p ≤ ∞`. -/
theorem norm_boundedKernelCLM_le (K : α → β → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ A)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ B) :
    ‖boundedKernelCLM K p hA hB hrow hcol‖ ≤ A ^ (1 - 1 / p.toReal) * B ^ (1 / p.toReal) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Dual-transpose norm transfer**: for conjugate exponents `p, q` with `q < ∞`, the operator
norm of `boundedKernelCLM K p` is bounded by the operator norm of the transposed kernel
`boundedKernelCLM (fun y x ↦ K x y) q`. -/
theorem norm_boundedKernelCLM_le_dual (K : α → β → ℂ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q] (hqtop : q ≠ ∞) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖) ∧ ∑' y, ‖K x y‖ ≤ A)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖) ∧ ∑' x, ‖K x y‖ ≤ B) :
    ‖boundedKernelCLM K p hA hB hrow hcol‖ ≤
      ‖boundedKernelCLM (fun y x ↦ K x y) q hB hA hcol hrow‖ := by
  let T := boundedKernelCLM K p hA hB hrow hcol
  let T' := boundedKernelCLM (fun y x ↦ K x y) q hB hA hcol hrow
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg T') fun f ↦ ?_
  rw [← (lp.dualEquiv ℂ α p q hqtop).norm_map (T f)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  rw [lp.dualEquiv_apply hqtop (T f) g]
  have hrow_sum : ∀ x, Summable fun y ↦ ‖g x‖ * ‖K x y‖ * ‖f y‖ := fun x ↦ by
    simpa only [mul_assoc] using (summable_norm_mul_of_row (fun z ↦ (hrow z).1) f x).mul_left _
  have hcol_sum : ∀ y, Summable fun x ↦ ‖g x‖ * ‖K x y‖ * ‖f y‖ := fun y ↦ by
    have hgK := summable_norm_mul_of_row (fun z ↦ (hcol z).1) g y
    refine (hgK.mul_right ‖f y‖).congr fun x ↦ ?_
    ring
  let absK := boundedKernelCLM (fun x y ↦ ((‖K x y‖ : ℝ) : ℂ)) p hA hB
    (fun x ↦ by simpa using hrow x) (fun y ↦ by simpa using hcol y)
  let absf : lp (fun _ : β ↦ ℂ) p := ⟨fun y ↦ ((‖f y‖ : ℝ) : ℂ),
    Memℓp.mono (Memℓp.norm (lp.memℓp f)) fun y ↦ by simp⟩
  let absg : lp (fun _ : α ↦ ℂ) q := ⟨fun x ↦ ((‖g x‖ : ℝ) : ℂ),
    Memℓp.mono (Memℓp.norm (lp.memℓp g)) fun x ↦ by simp⟩
  have : q.HolderConjugate p := hpq.symm
  have hholder : Summable fun x ↦ ‖absg x * absK absf x‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ by
      simpa only [norm_mul] using lp.sum_norm_mul_norm_le absg (absK absf) s
  have hprod_norm : Summable fun z : α × β ↦ ‖g z.1‖ * ‖K z.1 z.2‖ * ‖f z.2‖ := by
    rw [summable_prod_of_nonneg fun _ ↦ by positivity]
    refine ⟨hrow_sum, ?_⟩
    refine hholder.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun x ↦ le_of_eq ?_
    have hsum_nonneg : 0 ≤ ∑' y, ‖K x y‖ * ‖f y‖ := tsum_nonneg fun _ ↦ by positivity
    have hK_eq : absK absf x = (((∑' y, ‖K x y‖ * ‖f y‖ : ℝ)) : ℂ) := by
      rw [boundedKernelCLM_apply]
      change (∑' y, ((‖K x y‖ : ℝ) : ℂ) * ((‖f y‖ : ℝ) : ℂ)) = _
      simp_rw [← Complex.ofReal_mul]
      exact (Complex.ofReal_tsum _).symm
    calc ∑' y, ‖g x‖ * ‖K x y‖ * ‖f y‖
        = ∑' y, ‖g x‖ * (‖K x y‖ * ‖f y‖) := tsum_congr fun y ↦ mul_assoc _ _ _
      _ = ‖g x‖ * ∑' y, ‖K x y‖ * ‖f y‖ := tsum_mul_left
      _ = ‖absg x * absK absf x‖ := by
          rw [norm_mul, hK_eq, show absg x = ((‖g x‖ : ℝ) : ℂ) from rfl,
            Complex.norm_real, norm_norm, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
  have hprod_comp : Summable fun z : α × β ↦ g z.1 * (K z.1 z.2 * f z.2) :=
    (hprod_norm.congr fun z ↦ by rw [← norm_mul, ← norm_mul, mul_assoc]).of_norm
  have hrow_comp : ∀ x : α, Summable fun y : β ↦ g x * (K x y * f y) :=
    fun x ↦ (summable_boundedKernelCLM_mul K p hA hB hrow hcol f x).mul_left (g x)
  have hcol_comp : ∀ y : β, Summable fun x : α ↦ g x * (K x y * f y) := fun y ↦ by
    have hgK := (summable_boundedKernelCLM_mul (fun y x ↦ K x y) q hB hA hcol hrow g y).mul_right
      (f y)
    refine hgK.congr fun x ↦ ?_
    ring
  have hprod_symm_comp : Summable fun z : β × α ↦ g z.2 * (K z.2 z.1 * f z.1) :=
    (Equiv.prodComm β α).summable_iff.mpr hprod_comp
  have hcomm : (∑' x : α, g x * T f x) = ∑' y : β, T' g y * f y := by
    calc ∑' x : α, g x * T f x
        = ∑' x : α, ∑' y : β, g x * (K x y * f y) :=
            tsum_congr fun x ↦
              ((summable_boundedKernelCLM_mul K p hA hB hrow hcol f x).tsum_mul_left (g x)).symm
      _ = ∑' z : α × β, g z.1 * (K z.1 z.2 * f z.2) := (hprod_comp.tsum_prod' hrow_comp).symm
      _ = ∑' z : β × α, g z.2 * (K z.2 z.1 * f z.1) :=
          (Equiv.prodComm β α).tsum_eq (fun z : α × β ↦ g z.1 * (K z.1 z.2 * f z.2)) |>.symm
      _ = ∑' y : β, ∑' x : α, g x * (K x y * f y) := hprod_symm_comp.tsum_prod' hcol_comp
      _ = ∑' y : β, (∑' x : α, K x y * g x) * f y := by
          refine tsum_congr fun y ↦ ?_
          rw [← (summable_boundedKernelCLM_mul (fun y x ↦ K x y) q hB hA hcol hrow g
            y).tsum_mul_right]
          exact tsum_congr fun x ↦ by ring
      _ = ∑' y : β, T' g y * f y := rfl
  have hcomm0 : (∑' x : α, T f x * g x) = ∑' x : α, g x * T f x :=
    tsum_congr fun x ↦ mul_comm _ _
  rw [hcomm0, hcomm]
  have hsum_T' : Summable fun y : β ↦ ‖T' g y * f y‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ by
      simpa only [norm_mul] using lp.sum_norm_mul_norm_le (T' g) f s
  calc ‖∑' y : β, T' g y * f y‖
      ≤ ∑' y : β, ‖T' g y * f y‖ := norm_tsum_le_tsum_norm hsum_T'
    _ ≤ ‖T' g‖ * ‖f‖ := hsum_T'.tsum_le_of_sum_le fun s ↦ by
        simpa only [norm_mul] using lp.sum_norm_mul_norm_le (T' g) f s
    _ ≤ (‖T'‖ * ‖g‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (T'.le_opNorm g) (norm_nonneg f)
    _ = (‖T'‖ * ‖f‖) * ‖g‖ := by ring

end SchurTest

/-! ### 2. Subset Split and Invertible Diagonal Similarity on `ℓ^p` -/

section SplitAndDiagonal

variable {α : Type*}

/-- Restriction of `lp (fun _ : α ↦ ℂ) p` to a subtype `S : Set α` as a contraction. -/
@[expose] noncomputable def restrictCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set α) :
    lp (fun _ : α ↦ ℂ) p →L[ℂ] lp (fun _ : S ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun s ↦ f s.val, by
        have h1 : Memℓp (Set.univ.indicator (⇑f ∘ Subtype.val)) p :=
          Memℓp.indicator_comp (lp.memℓp f) (s := Set.univ)
            (Subtype.val_injective (p := (· ∈ S))).injOn
        rwa [Set.indicator_univ] at h1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (s := Set.univ) (Subtype.val_injective (p := (· ∈ S))).injOn
        fun x ↦ congrFun (Set.indicator_univ (⇑f ∘ Subtype.val)).symm x

/-- Coordinate evaluation of `lp.restrictCLM`. -/
@[simp, grind =]
theorem restrictCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set α)
    (f : lp (fun _ : α ↦ ℂ) p) (s : S) :
    restrictCLM p S f s = f s.val := by
  rw [restrictCLM]
  rfl

/-- Zero-extension of an `ℓ^p(S)` function to `α` belongs to `ℓ^p(α)`. -/
lemma memℓp_extend (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set α) [DecidablePred (· ∈ S)]
    (g : lp (fun _ : S ↦ ℂ) p) :
    Memℓp (fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else 0) p := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases p.trichotomy with rfl | rfl | hp'
  · exact absurd rfl hp
  · refine memℓp_infty ⟨‖g‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ S
    · simpa [hx] using lp.norm_apply_le_norm hp g ⟨x, hx⟩
    · simp [hx, lp.norm_nonneg' g]
  · classical
    refine memℓp_gen' (C := ‖g‖ ^ p.toReal) fun t ↦ ?_
    have hsum : ∑ x ∈ t, ‖if hx : x ∈ S then g ⟨x, hx⟩ else 0‖ ^ p.toReal =
        ∑ s ∈ t.subtype (· ∈ S), ‖g s‖ ^ p.toReal := by
      rw [← Finset.sum_filter_of_ne (p := (· ∈ S))]
      · refine (Finset.sum_bij (fun (s : S) (_ : s ∈ t.subtype (· ∈ S)) ↦ s.val)
          (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hs, s.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩,
            Finset.mem_subtype.mpr (Finset.mem_filter.mp hx).1, rfl⟩)
          (fun s _ ↦ by simp [s.property])).symm
      · intro x _ hx0
        by_contra hxS
        simp [hxS, Real.zero_rpow hp'.ne'] at hx0
    rw [hsum]
    exact lp.sum_rpow_le_norm_rpow hp' g _

/-- Contractive norm bound for zero-extension from `ℓ^p(S)` to `ℓ^p(α)`. -/
lemma norm_extend_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set α) [DecidablePred (· ∈ S)]
    (g : lp (fun _ : S ↦ ℂ) p) :
    ‖(⟨fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else 0, memℓp_extend p S g⟩ :
        lp (fun _ : α ↦ ℂ) p)‖ ≤ 1 * ‖g‖ := by
  rw [one_mul]
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases p.trichotomy with rfl | rfl | hp'
  · exact absurd rfl hp
  · refine lp.norm_le_of_forall_le (lp.norm_nonneg' g) fun x ↦ ?_
    by_cases hx : x ∈ S
    · simpa [hx] using lp.norm_apply_le_norm hp g ⟨x, hx⟩
    · simp [hx, lp.norm_nonneg' g]
  · classical
    refine lp.norm_le_of_forall_sum_le hp' (lp.norm_nonneg' g) fun t ↦ ?_
    have hsum : ∑ x ∈ t, ‖(⟨fun y ↦ if hy : y ∈ S then g ⟨y, hy⟩ else 0,
          memℓp_extend p S g⟩ : lp (fun _ : α ↦ ℂ) p) x‖ ^ p.toReal =
        ∑ s ∈ t.subtype (· ∈ S), ‖g s‖ ^ p.toReal := by
      rw [← Finset.sum_filter_of_ne (p := (· ∈ S))]
      · refine (Finset.sum_bij (fun (s : S) (_ : s ∈ t.subtype (· ∈ S)) ↦ s.val)
          (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hs, s.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩,
            Finset.mem_subtype.mpr (Finset.mem_filter.mp hx).1, rfl⟩)
          (fun s _ ↦ by
            change ‖g s‖ ^ p.toReal = ‖if hy : s.val ∈ S then g ⟨s.val, hy⟩ else 0‖ ^ p.toReal
            simp [s.property])).symm
      · intro x _ hx0
        by_contra hxS
        change ‖if hy : x ∈ S then g ⟨x, hy⟩ else 0‖ ^ p.toReal ≠ 0 at hx0
        simp [hxS, Real.zero_rpow hp'.ne'] at hx0
    rw [hsum]
    exact lp.sum_rpow_le_norm_rpow hp' g _

/-- Zero-extension of `lp (fun _ : S ↦ ℂ) p` to `lp (fun _ : α ↦ ℂ) p` as a contraction. -/
@[expose] noncomputable def extendCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set α)
    [DecidablePred (· ∈ S)] :
    lp (fun _ : S ↦ ℂ) p →L[ℂ] lp (fun _ : α ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else 0, memℓp_extend p S g⟩
      map_add' := fun g₁ g₂ ↦ lp.ext <| funext fun x ↦ by
        simp only [FunLike.coe_add, Pi.add_apply]
        by_cases hx : x ∈ S <;> simp [hx]
      map_smul' := fun c g ↦ lp.ext <| funext fun x ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases hx : x ∈ S <;> simp [hx] }
    1
    (norm_extend_le p S)

/-- Coordinate evaluation of `lp.extendCLM` inside `S`. -/
@[simp]
theorem extendCLM_apply_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set α)
    [DecidablePred (· ∈ S)] (g : lp (fun _ : S ↦ ℂ) p) {x : α} (hx : x ∈ S) :
    extendCLM p S g x = g ⟨x, hx⟩ := by
  change (if hx' : x ∈ S then g ⟨x, hx'⟩ else 0) = g ⟨x, hx⟩
  simp [hx]

/-- Coordinate evaluation of `lp.extendCLM` outside `S`. -/
@[simp]
theorem extendCLM_apply_notMem (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set α)
    [DecidablePred (· ∈ S)] (g : lp (fun _ : S ↦ ℂ) p) {x : α} (hx : x ∉ S) :
    extendCLM p S g x = 0 := by
  change (if hx' : x ∈ S then g ⟨x, hx'⟩ else 0) = 0
  simp [hx]

/-- Continuous linear direct-sum decomposition
`lp (fun _ : α ↦ ℂ) p ≃L[ℂ] WithLp p (ℓ^p(S) × ℓ^p(Sᶜ))`. -/
@[expose] noncomputable def subtypeSplitEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set α)
    [DecidablePred (· ∈ S)] :
    lp (fun _ : α ↦ ℂ) p ≃L[ℂ]
      WithLp p (lp (fun _ : S ↦ ℂ) p × lp (fun _ : {x : α // x ∉ S} ↦ ℂ) p) :=
  let e := WithLp.prodContinuousLinearEquiv p ℂ (lp (fun _ : S ↦ ℂ) p)
    (lp (fun _ : {x : α // x ∉ S} ↦ ℂ) p)
  let fwd : lp (fun _ : α ↦ ℂ) p →L[ℂ]
      WithLp p (lp (fun _ : S ↦ ℂ) p × lp (fun _ : {x : α // x ∉ S} ↦ ℂ) p) :=
    e.symm.toContinuousLinearMap ∘L
      (restrictCLM p S).prod (restrictCLM p {x : α | x ∉ S})
  let bwd : WithLp p (lp (fun _ : S ↦ ℂ) p × lp (fun _ : {x : α // x ∉ S} ↦ ℂ) p) →L[ℂ]
      lp (fun _ : α ↦ ℂ) p :=
    (extendCLM p S ∘L WithLp.fstL p ℂ (lp (fun _ : S ↦ ℂ) p)
        (lp (fun _ : {x : α // x ∉ S} ↦ ℂ) p)) +
      (extendCLM p {x : α | x ∉ S} ∘L WithLp.sndL p ℂ (lp (fun _ : S ↦ ℂ) p)
        (lp (fun _ : {x : α // x ∉ S} ↦ ℂ) p))
  ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (ContinuousLinearMap.ext fun u ↦ by
      have h1 : bwd u = extendCLM p S u.fst + extendCLM p {x : α | x ∉ S} u.snd := rfl
      have h2 : restrictCLM p S (bwd u) = u.fst := lp.ext <| funext fun s ↦ by
        have hns : s.val ∉ {y : α | y ∉ S} := not_not.mpr s.property
        rw [h1]
        simp [extendCLM_apply_mem _ _ _ s.property, extendCLM_apply_notMem _ _ _ hns]
      have h3 : restrictCLM p {x : α | x ∉ S} (bwd u) = u.snd := lp.ext <| funext fun s ↦ by
        have hs : s.val ∈ {y : α | y ∉ S} := s.property
        rw [h1]
        simp [extendCLM_apply_notMem _ _ _ s.property, extendCLM_apply_mem _ _ _ hs]
      change e.symm (restrictCLM p S (bwd u), restrictCLM p {x : α | x ∉ S} (bwd u)) = u
      rw [h2, h3]
      exact e.symm_apply_apply u)
    (ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun x ↦ by
      by_cases hx : x ∈ S
      · simp [fwd, bwd, e, hx]
      · have hx' : x ∈ {y : α | y ∉ S} := hx
        simp only [fwd, bwd, ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply,
          WithLp.fstL_apply, WithLp.sndL_apply, extendCLM_apply_notMem _ _ _ hx,
          extendCLM_apply_mem _ _ _ hx', zero_add, ContinuousLinearMap.id_apply]
        have hfst : (e.symm (restrictCLM p S f, restrictCLM p {y : α | y ∉ S} f)).snd =
            restrictCLM p {y : α | y ∉ S} f :=
          congrArg Prod.snd (e.apply_symm_apply _)
        rw [hfst]
        rfl)

/-- Bounded invertible diagonal multiplication operator on `lp (fun _ : α ↦ ℂ) p`. -/
@[expose] noncomputable def diagonalEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (w wInv : α → ℂ)
    (hw : Memℓp w ⊤) (hwInv : Memℓp wInv ⊤)
    (h1 : ∀ x, w x * wInv x = 1) (h2 : ∀ x, wInv x * w x = 1) :
    lp (fun _ : α ↦ ℂ) p ≃L[ℂ] lp (fun _ : α ↦ ℂ) p :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (lp.diagonalCLM (p := p) (⟨w, hw⟩ : lp (fun _ : α ↦ ℂ) ⊤))
    (lp.diagonalCLM (p := p) (⟨wInv, hwInv⟩ : lp (fun _ : α ↦ ℂ) ⊤))
    (ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun x ↦ by
      simp [lp.diagonalCLM_apply, ← mul_assoc, h1 x])
    (ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun x ↦ by
      simp [lp.diagonalCLM_apply, ← mul_assoc, h2 x])

/-- Coordinate evaluation of `lp.diagonalEquiv`. -/
@[simp]
theorem diagonalEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w wInv : α → ℂ)
    (hw : Memℓp w ⊤) (hwInv : Memℓp wInv ⊤)
    (h1 : ∀ x, w x * wInv x = 1) (h2 : ∀ x, wInv x * w x = 1)
    (f : lp (fun _ : α ↦ ℂ) p) (x : α) :
    diagonalEquiv p w wInv hw hwInv h1 h2 f x = w x * f x := by
  simp [diagonalEquiv, lp.diagonalCLM_apply]

/-- Coordinate evaluation of `(lp.diagonalEquiv ...).symm`. -/
@[simp]
theorem diagonalEquiv_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w wInv : α → ℂ)
    (hw : Memℓp w ⊤) (hwInv : Memℓp wInv ⊤)
    (h1 : ∀ x, w x * wInv x = 1) (h2 : ∀ x, wInv x * w x = 1)
    (f : lp (fun _ : α ↦ ℂ) p) (x : α) :
    (diagonalEquiv p w wInv hw hwInv h1 h2).symm f x = wInv x * f x := by
  simp [diagonalEquiv, lp.diagonalCLM_apply]

end SplitAndDiagonal

end lp

/-! ### 3. Bipartite Block-Swap Spectral Reductions -/

namespace spectrum

/-- If a unit `u` anti-commutes with `a` (`u * a = -a * u`), then
`spectrum R (-a) = spectrum R a`. -/
theorem neg_eq_of_unit_anti_comm {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (a : A) (u : Aˣ) (hu : (u : A) * a = -a * (u : A)) :
    spectrum R (-a) = spectrum R a := by
  ext r
  simp only [spectrum.mem_iff]
  have hconj : (u : A) * (algebraMap R A r - a) * (↑u⁻¹ : A) = algebraMap R A r - (-a) := by
    calc (u : A) * (algebraMap R A r - a) * (↑u⁻¹ : A)
        = ((u : A) * algebraMap R A r - (u : A) * a) * (↑u⁻¹ : A) := by rw [mul_sub]
      _ = (algebraMap R A r * (u : A) - -a * (u : A)) * (↑u⁻¹ : A) := by
          rw [Algebra.commutes, hu]
      _ = (algebraMap R A r - -a) * ((u : A) * (↑u⁻¹ : A)) := by
          rw [← sub_mul, mul_assoc]
      _ = algebraMap R A r - -a := by simp
  constructor
  · intro h hunit
    exact h (hconj ▸ (u.isUnit.mul hunit).mul u⁻¹.isUnit)
  · intro h hunit
    have h1 : IsUnit ((↑u⁻¹ : A) * (algebraMap R A r - -a) * (u : A)) :=
      (u⁻¹.isUnit.mul hunit).mul u.isUnit
    have h2 : (↑u⁻¹ : A) * (algebraMap R A r - -a) * (u : A) = algebraMap R A r - a := by
      rw [← hconj]
      simp [mul_assoc]
    exact h (h2 ▸ h1)

/-- If a unit `u` anti-commutes with `a`, then `γ ∈ spectrum R a ↔ γ ^ 2 ∈ spectrum R (a ^ 2)`. -/
theorem mem_sq_iff_of_unit_anti_comm {R A : Type*} [CommRing R]
    [Ring A] [Algebra R A] (a : A) (u : Aˣ) (hu : (u : A) * a = -a * (u : A)) (γ : R) :
    γ ∈ spectrum R a ↔ γ ^ 2 ∈ spectrum R (a ^ 2) := by
  simp only [spectrum.mem_iff]
  have hcomm_r : algebraMap R A γ * a = a * algebraMap R A γ := Algebra.commutes γ a
  have hfact : algebraMap R A (γ ^ 2) - a ^ 2 =
      (algebraMap R A γ - a) * (algebraMap R A γ + a) := by
    rw [map_pow, sq, sq, mul_add, sub_mul, sub_mul, hcomm_r]
    abel
  have hcomm : Commute (algebraMap R A γ - a) (algebraMap R A γ + a) := by
    unfold Commute SemiconjBy
    calc (algebraMap R A γ - a) * (algebraMap R A γ + a)
        = algebraMap R A γ * algebraMap R A γ + algebraMap R A γ * a -
            a * algebraMap R A γ - a * a := by noncomm_ring
      _ = (algebraMap R A γ + a) * (algebraMap R A γ - a) := by
          rw [add_mul, mul_sub, mul_sub, hcomm_r]
          abel
  rw [hfact, hcomm.isUnit_mul_iff, not_and_or]
  have hneg : IsUnit (algebraMap R A γ + a) ↔ IsUnit (algebraMap R A γ - a) := by
    have hmem : (-γ) ∈ spectrum R a ↔ γ ∈ spectrum R (-a) := by
      simp only [spectrum.mem_iff, map_neg]
      have heq : -algebraMap R A γ - a = -(algebraMap R A γ - -a) := by abel
      rw [heq, IsUnit.neg_iff]
    have hsym := Set.ext_iff.mp (spectrum.neg_eq_of_unit_anti_comm (R := R) a u hu) γ
    simp only [spectrum.mem_iff] at hmem hsym
    have heq2 : algebraMap R A (-γ) - a = -(algebraMap R A γ + a) := by
      rw [map_neg]; abel
    rw [heq2, IsUnit.neg_iff] at hmem
    tauto
  rw [hneg, or_self]

end spectrum

namespace ContinuousLinearMap

/-- Nonzero resolvent transfer from `P ∘L Q` to `Q ∘L P` (Jacobson resolvent identity). -/
lemma isUnit_sub_comp_of_isUnit {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (P : Y →L[𝕜] X) (Q : X →L[𝕜] Y) {γ : 𝕜} (hγ : γ ≠ 0)
    (hu : IsUnit (algebraMap 𝕜 (X →L[𝕜] X) γ - P ∘L Q)) :
    IsUnit (algebraMap 𝕜 (Y →L[𝕜] Y) γ - Q ∘L P) := by
  rcases hu with ⟨U, hU⟩
  let R : X →L[𝕜] X := (U⁻¹ : (X →L[𝕜] X)ˣ)
  have hUR : (algebraMap 𝕜 (X →L[𝕜] X) γ - P ∘L Q) * R = 1 := by
    rw [← hU]; exact U.mul_inv
  have hRU : R * (algebraMap 𝕜 (X →L[𝕜] X) γ - P ∘L Q) = 1 := by
    rw [← hU]; exact U.inv_mul
  let S : Y →L[𝕜] Y := γ⁻¹ • (1 + Q ∘L R ∘L P)
  have hleft : (algebraMap 𝕜 (Y →L[𝕜] Y) γ - Q ∘L P) * S = 1 := by
    ext y
    have h1 := ContinuousLinearMap.ext_iff.mp hUR (P y)
    have hP : P (Q (R (P y))) = γ • R (P y) - P y := by
      have h1' : γ • R (P y) - P (Q (R (P y))) = P y := by simpa using h1
      rw [sub_eq_iff_eq_add.mp h1']
      abel
    change (γ • S y) - Q (P (S y)) = y
    have hSy : S y = γ⁻¹ • y + γ⁻¹ • Q (R (P y)) := by
      simp [S, smul_add]
    calc (γ • S y) - Q (P (S y))
        = (γ • (γ⁻¹ • y + γ⁻¹ • Q (R (P y)))) -
            Q (P (γ⁻¹ • y + γ⁻¹ • Q (R (P y)))) := by rw [hSy]
      _ = y + γ • γ⁻¹ • Q (R (P y)) -
            (γ⁻¹ • Q (P y) + γ⁻¹ • (γ • Q (R (P y)) - Q (P y))) := by
          rw [map_add, map_smul, map_smul, hP, map_add, map_smul, map_smul, map_sub, map_smul,
            smul_add, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hγ, one_smul]
      _ = y := by
          rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hγ, one_smul, smul_sub,
            ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hγ, one_smul]
          abel
  have hright : S * (algebraMap 𝕜 (Y →L[𝕜] Y) γ - Q ∘L P) = 1 := by
    ext y
    have h1 := ContinuousLinearMap.ext_iff.mp hRU (P y)
    have h2 : γ • R (P y) - R (P (Q (P y))) = P y := by
      simpa [map_sub, map_smul] using h1
    have h3 : Q (R (P (Q (P y)))) = γ • Q (R (P y)) - Q (P y) := by
      have h4 := congrArg Q h2
      simp only [map_sub, map_smul] at h4
      rw [sub_eq_iff_eq_add.mp h4]
      abel
    calc S ((algebraMap 𝕜 (Y →L[𝕜] Y) γ - Q ∘L P) y)
        = γ⁻¹ • ((γ • y - Q (P y)) + Q (R (P (γ • y - Q (P y))))) := rfl
      _ = γ⁻¹ • ((γ • y - Q (P y)) +
            (γ • Q (R (P y)) - (γ • Q (R (P y)) - Q (P y)))) := by
          rw [map_sub, map_smul, map_sub, map_smul, map_sub, map_smul, h3]
      _ = γ⁻¹ • (γ • y) := by abel_nf
      _ = y := by rw [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hγ, one_smul]
  exact ⟨⟨algebraMap 𝕜 (Y →L[𝕜] Y) γ - Q ∘L P, S, hleft, hright⟩, rfl⟩

/-- Heterogeneous Jacobson lemma: for bounded operators `A : F →L[𝕜] E` and `B : E →L[𝕜] F` on
normed spaces, nonzero spectrum is invariant under swapping the composition order. -/
theorem spectrum_nonzero_mul_comm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : F →L[𝕜] E) (B : E →L[𝕜] F) {γ : 𝕜} (hγ : γ ≠ 0) :
    γ ∈ spectrum 𝕜 (A ∘L B) ↔ γ ∈ spectrum 𝕜 (B ∘L A) := by
  simp only [spectrum.mem_iff]
  exact ⟨fun hn hu ↦ hn (isUnit_sub_comp_of_isUnit B A hγ hu),
    fun hn hu ↦ hn (isUnit_sub_comp_of_isUnit A B hγ hu)⟩

/-- Off-diagonal bipartite block operator `(x, y) ↦ (A y, B x)` on `WithLp p (E × F)`. -/
@[expose] noncomputable def bipartiteSwapCLM {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) (A : F →L[𝕜] E) (B : E →L[𝕜] F) :
    WithLp p (E × F) →L[𝕜] WithLp p (E × F) :=
  (WithLp.prodContinuousLinearEquiv p 𝕜 E F).symm.toContinuousLinearMap ∘L
    ((A ∘L WithLp.sndL p 𝕜 E F).prod (B ∘L WithLp.fstL p 𝕜 E F))

/-- Coordinate action of `bipartiteSwapCLM`. -/
@[simp]
theorem bipartiteSwapCLM_apply {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) (A : F →L[𝕜] E) (B : E →L[𝕜] F) (u : WithLp p (E × F)) :
    bipartiteSwapCLM p A B u = WithLp.toLp p (A u.snd, B u.fst) := rfl

/-- The square of `bipartiteSwapCLM p A B` is the block-diagonal operator `(A ∘L B, B ∘L A)`. -/
theorem bipartiteSwapCLM_sq {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : F →L[𝕜] E) (B : E →L[𝕜] F) :
    (bipartiteSwapCLM p A B) ^ 2 = (A ∘L B).withLpProdMap p (B ∘L A) := by
  ext u; simp [sq, withLpProdMap_apply]

/-- Exact spectral equivalence for bipartite swap operators:
`γ ∈ spectrum ℂ (bipartiteSwapCLM p A B) ↔ γ ^ 2 ∈ spectrum ℂ (A ∘L B) ∪ spectrum ℂ (B ∘L A)`. -/
theorem mem_spectrum_bipartiteSwapCLM_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : F →L[ℂ] E) (B : E →L[ℂ] F) (γ : ℂ) :
    γ ∈ spectrum ℂ (bipartiteSwapCLM p A B) ↔
      γ ^ 2 ∈ spectrum ℂ (A ∘L B) ∪ spectrum ℂ (B ∘L A) := by
  let J0 : WithLp p (E × F) →L[ℂ] WithLp p (E × F) :=
    (ContinuousLinearMap.id ℂ E).withLpProdMap p (-ContinuousLinearMap.id ℂ F)
  have hJ2 : J0 * J0 = 1 := by
    ext u
    exact WithLp.ofLp_injective p <| Prod.ext (by simp [J0, withLpProdMap_apply])
      (by simp [J0, withLpProdMap_apply])
  let J : (WithLp p (E × F) →L[ℂ] WithLp p (E × F))ˣ := ⟨J0, J0, hJ2, hJ2⟩
  have hanti : (J : WithLp p (E × F) →L[ℂ] WithLp p (E × F)) * bipartiteSwapCLM p A B =
      -(bipartiteSwapCLM p A B) * (J : WithLp p (E × F) →L[ℂ] WithLp p (E × F)) := by
    ext u
    exact WithLp.ofLp_injective p <| Prod.ext
      (by simp [J, J0, neg_apply, withLpProdMap_apply])
      (by simp [J, J0, neg_apply, withLpProdMap_apply])
  rw [spectrum.mem_sq_iff_of_unit_anti_comm (bipartiteSwapCLM p A B) J hanti γ,
    bipartiteSwapCLM_sq, spectrum_withLpProdMap]

end ContinuousLinearMap
