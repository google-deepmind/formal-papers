/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Bounded Operators and $\ell^1$ Logarithmic Norms on Arbitrary Index Sets

Develops the operator norm and Lozinskii--Dahlquist logarithmic norm theory for bounded linear
operators out of and on real $\ell^1(\iota)$ spaces over arbitrary (possibly uncountable) index
types $\iota$ and $\kappa$, together with bounded infinite matrix operators
$\ell^1(\kappa) \to \ell^1(\iota)$ induced by uniformly $\ell^1$-column-bounded kernels.

## Main declarations

* **$\ell^1(\iota)$ logarithmic norm** (reusing `TauCeti`'s
  `ContinuousLinearMap.opNorm_lpOne_le` and `ContinuousLinearMap.norm_eq_ciSup_norm_lp_single`):
  `ContinuousLinearMap.lpOne_logNorm_eq_ciSup`, `ContinuousLinearMap.lpOne_logNorm_le`.
* **Column-bounded infinite matrix operators on $\ell^1$**: `SequenceSpace.lpOneMatrixCLM`,
  `SequenceSpace.lpOneMatrixCLM_def`, `SequenceSpace.lpOneMatrixCLM_apply`,
  `SequenceSpace.lpOneMatrixCLM_single`, `SequenceSpace.norm_lpOneMatrixCLM_single_one`,
  `SequenceSpace.norm_lpOneMatrixCLM_le`, `SequenceSpace.norm_lpOneMatrixCLM_eq_ciSup`,
  `SequenceSpace.lpOneMatrixCLM_logNorm_eq_ciSup`, `SequenceSpace.lpOneMatrixCLM_logNorm_le`,
  `SequenceSpace.lpOneMatrixCLM_logNorm_le_of_nonneg_offDiag`,
  `SequenceSpace.lpOneMatrixCLM_logNorm_eq_ciSup_of_nonneg_offDiag`.
* **Infinite-dimensional and sign-sharpness witnesses**: `SequenceSpace.dampedShiftMatrix`,
  `SequenceSpace.dampedShiftMatrix_def`, `SequenceSpace.dampedShiftMatrix_apply`,
  `SequenceSpace.summable_abs_dampedShiftMatrix`, `SequenceSpace.tsum_abs_dampedShiftMatrix`,
  `SequenceSpace.dampedShiftMatrix_lpOne_witness`, `SequenceSpace.twoByTwoCoupledMatrix`,
  `SequenceSpace.twoByTwoCoupledMatrix_def`, `SequenceSpace.twoByTwoCoupledMatrix_apply`,
  `SequenceSpace.summable_abs_twoByTwoCoupledMatrix`,
  `SequenceSpace.tsum_abs_twoByTwoCoupledMatrix`,
  `SequenceSpace.twoByTwoCoupledMatrix_sign_sharpness`.

## References

* Yacov Satin, Rostislav Razumchik, Alexander Zeifman, Ivan Kovalev, *Upper bound on the rate of
  convergence and truncation bound for nonhomogeneous birth and death processes on
  $\mathbb{Z}$*, arXiv:2110.02191 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Topology
open scoped ENNReal

section Helpers

private lemma lpOne_summable_abs {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    Summable fun i : ι ↦ |x i| := by
  simpa [Real.norm_eq_abs] using (lp.hasSum_norm_one x).summable

private lemma lpOne_norm_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    ‖x‖ = ∑' i : ι, |x i| := by
  simpa [Real.norm_eq_abs] using (lp.hasSum_norm_one x).tsum_eq.symm

private lemma tsum_eq_add_tsum_ne {ι : Type*} {f : ι → ℝ} (hf : Summable f) (j : ι) :
    ∑' i : ι, f i = f j + ∑' i : {i : ι // i ≠ j}, f i.val := by
  have h := (hf.subtype (· ∈ ({j} : Set ι))).tsum_add_tsum_compl
    (hf.subtype (· ∈ ({j} : Set ι)ᶜ))
  let e : {i : ι // i ≠ j} ≃ ↑({j} : Set ι)ᶜ :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_singleton_iff.not.symm
  rw [tsum_singleton, ← e.tsum_eq] at h
  exact h.symm

private lemma norm_lpOne_single_one {ι : Type*} [DecidableEq ι] (j : ι) :
    ‖lp.single (E := fun _ : ι ↦ ℝ) 1 j 1‖ = 1 := by
  simp

end Helpers

/-! ### Section 1: Logarithmic norm on $\ell^1(\iota)$ -/

namespace ContinuousLinearMap

section LogNorm

variable {ι : Type*} [DecidableEq ι] [Nonempty ι]

/-- **Exact $\ell^1$ logarithmic norm formula**: for any nonempty index type `ι` and bounded
operator `T : ℓ¹(ι, ℝ) →L[ℝ] ℓ¹(ι, ℝ)`,
`T.logNorm = ⨆ j, (T (lp.single 1 j 1) j + ∑' i : {i : ι // i ≠ j}, |T (lp.single 1 j 1) i.1|)`.
-/
theorem lpOne_logNorm_eq_ciSup (T : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1) :
    T.logNorm = ⨆ j : ι,
      (T (lp.single 1 j 1) j + ∑' i : {i : ι // i ≠ j}, |T (lp.single 1 j 1) i.val|) := by
  have : Nontrivial (lp (fun _ : ι ↦ ℝ) 1) := lp.instNontrivialOfNonempty
  let c : ι → ℝ := fun j ↦
    T (lp.single 1 j 1) j + ∑' i : {i : ι // i ≠ j}, |T (lp.single 1 j 1) i.val|
  have hcol_le : ∀ j : ι, c j ≤ ‖T‖ := fun j ↦ by
    have hv := lpOne_summable_abs (T (lp.single 1 j 1))
    have hsplit := tsum_eq_add_tsum_ne hv j
    have hj_le : T (lp.single 1 j 1) j ≤ |T (lp.single 1 j 1) j| := le_abs_self _
    have hnorm : ‖T (lp.single 1 j 1)‖ ≤ ‖T‖ := by
      simpa [norm_lpOne_single_one j] using T.le_opNorm (lp.single 1 j 1)
    have htsum : ∑' i : ι, |T (lp.single 1 j 1) i| = ‖T (lp.single 1 j 1)‖ :=
      (lpOne_norm_eq_tsum _).symm
    linarith
  have hbdd : BddAbove (Set.range c) := ⟨‖T‖, Set.forall_mem_range.2 hcol_le⟩
  set μ : ℝ := ⨆ j : ι, c j
  have hT1_pos : 0 < ‖T‖ + 1 := by linarith [norm_nonneg T]
  have hev : (fun h : ℝ ↦ (‖(1 : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1) +
      h • T‖ - 1) / h) =ᶠ[𝓝[>] 0] fun _ ↦ μ := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hT1_pos)] with h ⟨hh_pos, hh_lt⟩
    have hhT : h * ‖T‖ < 1 := by
      have hm := mul_lt_mul_of_pos_right hh_lt hT1_pos
      rw [inv_mul_cancel₀ hT1_pos.ne'] at hm
      nlinarith
    let L : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1 :=
      (1 : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1) + h • T
    have hL_single : ∀ j : ι, ‖L (lp.single 1 j 1)‖ = 1 + h * c j := fun j ↦ by
      let v : lp (fun _ : ι ↦ ℝ) 1 := T (lp.single 1 j 1)
      have hv_sum : Summable fun i : ι ↦ |v i| := lpOne_summable_abs v
      have hdiag_le : |v j| ≤ ‖T‖ := by
        calc |v j| = ‖v j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖v‖ := lp.norm_apply_le_norm one_ne_zero v j
          _ ≤ ‖T‖ := by simpa [v, norm_lpOne_single_one j] using T.le_opNorm (lp.single 1 j 1)
      have hdiag_nn : 0 ≤ 1 + h * v j := by
        have hneg : -‖T‖ ≤ v j := (abs_le.1 hdiag_le).1
        nlinarith
      have hL_sum := lpOne_summable_abs (L (lp.single 1 j 1))
      rw [lpOne_norm_eq_tsum, tsum_eq_add_tsum_ne hL_sum j]
      have hj_coord : (L (lp.single 1 j 1)) j = 1 + h * v j := by
        change (lp.single (E := fun _ : ι ↦ ℝ) 1 j (1 : ℝ) + h • v) j = 1 + h * v j
        rw [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self]
      have hne_coord : ∀ i : {i : ι // i ≠ j},
          |L (lp.single 1 j 1) i.val| = h * |v i.val| := fun i ↦ by
        change |(lp.single (E := fun _ : ι ↦ ℝ) 1 j (1 : ℝ) + h • v) i.val| = h * |v i.val|
        rw [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_ne (E := fun _ : ι ↦ ℝ) 1 j (1 : ℝ) i.property, zero_add, abs_mul,
          abs_of_nonneg hh_pos.le]
      rw [hj_coord, abs_of_nonneg hdiag_nn]
      simp_rw [hne_coord, tsum_mul_left]
      dsimp [c, v]
      ring
    have hL_norm : ‖L‖ = 1 + h * μ := by
      rw [L.norm_eq_ciSup_norm_lp_single]
      simp_rw [hL_single]
      have hbdd1 : BddAbove (Set.range fun j : ι ↦ 1 + h * c j) :=
        ⟨1 + h * ‖T‖, by
          rintro _ ⟨j, rfl⟩
          exact add_le_add_right (mul_le_mul_of_nonneg_left (hcol_le j) hh_pos.le) 1⟩
      refine le_antisymm (ciSup_le fun j ↦ by gcongr; exact le_ciSup hbdd j) ?_
      have hsup_le : μ ≤ ((⨆ j : ι, (1 + h * c j)) - 1) / h := by
        refine ciSup_le fun j ↦ ?_
        have h1 := le_ciSup hbdd1 j
        exact (le_div_iff₀ hh_pos).2 (by linarith)
      have h2 := (le_div_iff₀ hh_pos).1 hsup_le
      linarith
    change (‖L‖ - 1) / h = μ
    rw [hL_norm]
    field_simp [hh_pos.ne']
    ring
  exact tendsto_nhds_unique (T.tendsto_div_norm_one_add_smul_sub_one_nhdsGT)
    ((tendsto_const_nhds (x := μ)).congr' hev.symm)

/-- **Column logarithmic-norm bound on $\ell^1(\iota)$**: if every column `j : ι` satisfies
`T (lp.single 1 j 1) j + ∑' i ≠ j, |T (lp.single 1 j 1) i| ≤ μ`, then `T.logNorm ≤ μ`. -/
theorem lpOne_logNorm_le (T : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1) {μ : ℝ}
    (hμ : ∀ j : ι,
      T (lp.single 1 j 1) j + ∑' i : {i : ι // i ≠ j}, |T (lp.single 1 j 1) i.val| ≤ μ) :
    T.logNorm ≤ μ :=
  (T.lpOne_logNorm_eq_ciSup).trans_le (ciSup_le hμ)

end LogNorm

end ContinuousLinearMap

/-! ### Section 2: Infinite matrix operators $\ell^1(\kappa) \to \ell^1(\iota)$ -/

namespace SequenceSpace

section MatrixCLM

private lemma lpOneMatrix_summable_prod {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C)
    (x : lp (fun _ : κ ↦ ℝ) 1) :
    Summable fun p : ι × κ ↦ |A p.1 p.2| * |x p.2| := by
  obtain ⟨C, _, hC⟩ := hbdd
  have hx := lpOne_summable_abs x
  have hprod : Summable fun p : κ × ι ↦ |A p.2 p.1| * |x p.1| := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).2 ⟨?_, ?_⟩
    · exact fun j ↦ (hcol j).mul_right |x j|
    · refine (hx.mul_left C).of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ by positivity)
        fun j ↦ ?_
      dsimp only
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hC j) (abs_nonneg _)
  exact hprod.comp_injective (Equiv.prodComm ι κ).injective

private lemma lpOneMatrix_row_summable {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C)
    (x : lp (fun _ : κ ↦ ℝ) 1) (i : ι) :
    Summable fun j : κ ↦ A i j * x j := by
  have hfactor := (lpOneMatrix_summable_prod A hcol hbdd x).prod_factor i
  refine .of_norm ?_
  simpa [Real.norm_eq_abs, abs_mul] using hfactor

private lemma lpOneMatrix_row_abs_le {ι κ : Type*} (A : ι → κ → ℝ)
    {x : lp (fun _ : κ ↦ ℝ) 1}
    (hprod : Summable fun p : ι × κ ↦ |A p.1 p.2| * |x p.2|) (i : ι) :
    |∑' j : κ, A i j * x j| ≤ ∑' j : κ, |A i j| * |x j| := by
  have hrow_norm : Summable fun j : κ ↦ ‖A i j * x j‖ := by
    simpa [Real.norm_eq_abs, abs_mul] using hprod.prod_factor i
  calc |∑' j : κ, A i j * x j|
      ≤ ∑' j : κ, ‖A i j * x j‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hrow_norm
    _ = ∑' j : κ, |A i j| * |x j| := by simp [Real.norm_eq_abs]

private lemma lpOneMatrix_memℓp {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C)
    (x : lp (fun _ : κ ↦ ℝ) 1) :
    Memℓp (fun i : ι ↦ ∑' j : κ, A i j * x j) 1 := by
  refine memℓp_gen ?_
  have hprod := lpOneMatrix_summable_prod A hcol hbdd x
  refine hprod.prod.of_nonneg_of_le (fun i ↦ by positivity) fun i ↦ ?_
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    lpOneMatrix_row_abs_le A hprod i

private noncomputable def lpOneMatrixLM {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C) :
    lp (fun _ : κ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ι ↦ ℝ) 1 where
  toFun x := ⟨fun i ↦ ∑' j : κ, A i j * x j, lpOneMatrix_memℓp A hcol hbdd x⟩
  map_add' x y := by
    ext i
    simp only [FunLike.coe_add, Pi.add_apply, mul_add]
    exact (lpOneMatrix_row_summable A hcol hbdd x i).tsum_add
      (lpOneMatrix_row_summable A hcol hbdd y i)
  map_smul' c x := by
    ext i
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simpa [smul_eq_mul, mul_left_comm] using
      (lpOneMatrix_row_summable A hcol hbdd x i).tsum_const_smul c

private lemma lpOneMatrixLM_norm_le {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C)
    (x : lp (fun _ : κ ↦ ℝ) 1) :
    ‖lpOneMatrixLM A hcol hbdd x‖ ≤ Classical.choose hbdd * ‖x‖ := by
  set C := Classical.choose hbdd
  have hC : ∀ j : κ, ∑' i : ι, |A i j| ≤ C := (Classical.choose_spec hbdd).2
  have hprod := lpOneMatrix_summable_prod A hcol hbdd x
  have hx := lpOne_summable_abs x
  have hLx_sum : Summable fun i : ι ↦ |∑' j : κ, A i j * x j| := by
    simpa [Real.norm_eq_abs] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1
        (lpOneMatrix_memℓp A hcol hbdd x)
  have houter_col : Summable fun j : κ ↦ ∑' i : ι, |A i j| * |x j| :=
    (hx.mul_left C).of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ by positivity) fun j ↦ by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hC j) (abs_nonneg _)
  calc ‖lpOneMatrixLM A hcol hbdd x‖
      = ∑' i : ι, |∑' j : κ, A i j * x j| := lpOne_norm_eq_tsum (lpOneMatrixLM A hcol hbdd x)
    _ ≤ ∑' i : ι, ∑' j : κ, |A i j| * |x j| :=
        hLx_sum.tsum_le_tsum (fun i ↦ lpOneMatrix_row_abs_le A hprod i) hprod.prod
    _ = ∑' j : κ, ∑' i : ι, |A i j| * |x j| := hprod.tsum_comm.symm
    _ ≤ ∑' j : κ, C * |x j| := houter_col.tsum_le_tsum (fun j ↦ by
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (hC j) (abs_nonneg _)) (hx.mul_left C)
    _ = C * ∑' j : κ, |x j| := tsum_mul_left
    _ = C * ‖x‖ := by rw [← lpOne_norm_eq_tsum]

/-- **Column-bounded infinite matrix operator on $\ell^1$**: given a kernel `A : ι → κ → ℝ`
with absolutely summable columns uniformly bounded in $\ell^1(\iota)$,
`lpOneMatrixCLM A hcol hbdd` is the continuous linear operator `ℓ¹(κ, ℝ) →L[ℝ] ℓ¹(ι, ℝ)` acting by
`(lpOneMatrixCLM A hcol hbdd x) i = ∑' j, A i j * x j`. -/
noncomputable def lpOneMatrixCLM {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C) :
    lp (fun _ : κ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1 :=
  LinearMap.mkContinuous (lpOneMatrixLM A hcol hbdd) (Classical.choose hbdd)
    (lpOneMatrixLM_norm_le A hcol hbdd)

/-- Function-level unfolding of `SequenceSpace.lpOneMatrixCLM`. -/
theorem lpOneMatrixCLM_def {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C)
    (x : lp (fun _ : κ ↦ ℝ) 1) :
    ⇑(lpOneMatrixCLM A hcol hbdd x) = fun i : ι ↦ ∑' j : κ, A i j * x j := by
  rfl

/-- Coordinatewise action of `SequenceSpace.lpOneMatrixCLM`:
`(lpOneMatrixCLM A hcol hbdd x) i = ∑' j, A i j * x j`. -/
@[simp, grind =]
theorem lpOneMatrixCLM_apply {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C)
    (x : lp (fun _ : κ ↦ ℝ) 1) (i : ι) :
    lpOneMatrixCLM A hcol hbdd x i = ∑' j : κ, A i j * x j := by
  rfl

/-- Evaluating `lpOneMatrixCLM A hcol hbdd` on a single-coordinate vector `lp.single 1 j c`
extracts the scaled `j`-th column `c * A i j`. -/
theorem lpOneMatrixCLM_single {ι κ : Type*} [DecidableEq κ] (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C)
    (j : κ) (c : ℝ) (i : ι) :
    lpOneMatrixCLM A hcol hbdd (lp.single 1 j c) i = c * A i j := by
  rw [lpOneMatrixCLM_apply, tsum_eq_single j]
  · simp [mul_comm]
  · intro k hk
    rw [lp.single_apply_ne (E := fun _ : κ ↦ ℝ) 1 j c hk, mul_zero]

/-- The $\ell^1(\iota)$ norm of the image of the `j`-th standard unit vector under
`lpOneMatrixCLM A hcol hbdd` equals the `j`-th column $\ell^1$-norm `∑' i, |A i j|`. -/
theorem norm_lpOneMatrixCLM_single_one {ι κ : Type*} [DecidableEq κ] (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C) (j : κ) :
    ‖lpOneMatrixCLM A hcol hbdd (lp.single 1 j 1)‖ = ∑' i : ι, |A i j| := by
  rw [lpOne_norm_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [lpOneMatrixCLM_single, one_mul]

/-- Any uniform column $\ell^1$-norm bound `∀ j, ∑' i, |A i j| ≤ C` (`0 ≤ C`) bounds the
operator norm of `lpOneMatrixCLM A hcol hbdd`. -/
theorem norm_lpOneMatrixCLM_le {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ j : κ, ∑' i : ι, |A i j| ≤ C) :
    ‖lpOneMatrixCLM A hcol hbdd‖ ≤ C := by
  classical
  refine (lpOneMatrixCLM A hcol hbdd).opNorm_lpOne_le hC0 fun j ↦ ?_
  rw [norm_lpOneMatrixCLM_single_one]
  exact hC j

/-- **Exact operator norm of an $\ell^1$ matrix operator**:
`‖lpOneMatrixCLM A hcol hbdd‖ = ⨆ j : κ, ∑' i : ι, |A i j|`. -/
theorem norm_lpOneMatrixCLM_eq_ciSup {ι κ : Type*} (A : ι → κ → ℝ)
    (hcol : ∀ j : κ, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : κ, ∑' i : ι, |A i j| ≤ C) :
    ‖lpOneMatrixCLM A hcol hbdd‖ = ⨆ j : κ, ∑' i : ι, |A i j| := by
  classical
  rw [(lpOneMatrixCLM A hcol hbdd).norm_eq_ciSup_norm_lp_single]
  exact iSup_congr fun j ↦ norm_lpOneMatrixCLM_single_one A hcol hbdd j

/-- **Exact $\ell^1$ matrix logarithmic norm formula**: for nonempty `ι`,
`(lpOneMatrixCLM A hcol hbdd).logNorm = ⨆ j : ι, (A j j + ∑' i : {i : ι // i ≠ j}, |A i.1 j|)`.
-/
theorem lpOneMatrixCLM_logNorm_eq_ciSup {ι : Type*} [Nonempty ι] (A : ι → ι → ℝ)
    (hcol : ∀ j : ι, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : ι, ∑' i : ι, |A i j| ≤ C) :
    (lpOneMatrixCLM A hcol hbdd).logNorm =
      ⨆ j : ι, (A j j + ∑' i : {i : ι // i ≠ j}, |A i.val j|) := by
  classical
  rw [(lpOneMatrixCLM A hcol hbdd).lpOne_logNorm_eq_ciSup]
  refine iSup_congr fun j ↦ ?_
  simp only [lpOneMatrixCLM_single, one_mul]

/-- **Column logarithmic-norm bound for $\ell^1$ matrix operators**: if
`A j j + ∑' i ≠ j, |A i j| ≤ μ` for every `j : ι`, then
`(lpOneMatrixCLM A hcol hbdd).logNorm ≤ μ`. -/
theorem lpOneMatrixCLM_logNorm_le {ι : Type*} [Nonempty ι] (A : ι → ι → ℝ)
    (hcol : ∀ j : ι, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : ι, ∑' i : ι, |A i j| ≤ C)
    {μ : ℝ} (hμ : ∀ j : ι, A j j + ∑' i : {i : ι // i ≠ j}, |A i.val j| ≤ μ) :
    (lpOneMatrixCLM A hcol hbdd).logNorm ≤ μ :=
  (lpOneMatrixCLM_logNorm_eq_ciSup A hcol hbdd).trans_le (ciSup_le hμ)

/-- **Metzler exact $\ell^1$ logarithmic norm formula**: when off-diagonal entries of `A` are
nonnegative (`i ≠ j → 0 ≤ A i j`), `(lpOneMatrixCLM A hcol hbdd).logNorm` equals the supremum
of the signed column sums `⨆ j, ∑' i, A i j`. -/
theorem lpOneMatrixCLM_logNorm_eq_ciSup_of_nonneg_offDiag {ι : Type*} [Nonempty ι]
    (A : ι → ι → ℝ) (hcol : ∀ j : ι, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : ι, ∑' i : ι, |A i j| ≤ C)
    (hoff : ∀ i j : ι, i ≠ j → 0 ≤ A i j) :
    (lpOneMatrixCLM A hcol hbdd).logNorm = ⨆ j : ι, ∑' i : ι, A i j := by
  rw [lpOneMatrixCLM_logNorm_eq_ciSup]
  refine iSup_congr fun j ↦ ?_
  have hsum : Summable fun i : ι ↦ A i j := by
    refine .of_norm ?_
    simpa [Real.norm_eq_abs] using hcol j
  rw [tsum_eq_add_tsum_ne hsum j]
  congr 1
  exact tsum_congr fun i ↦ abs_of_nonneg (hoff i.val j i.property)

/-- **Metzler column-sum logarithmic-norm bound**: when off-diagonal entries of `A` are
nonnegative (`i ≠ j → 0 ≤ A i j`) and every column sum satisfies `∑' i, A i j ≤ μ`, we have
`(lpOneMatrixCLM A hcol hbdd).logNorm ≤ μ`. -/
theorem lpOneMatrixCLM_logNorm_le_of_nonneg_offDiag {ι : Type*} [Nonempty ι]
    (A : ι → ι → ℝ) (hcol : ∀ j : ι, Summable fun i : ι ↦ |A i j|)
    (hbdd : ∃ C, 0 ≤ C ∧ ∀ j : ι, ∑' i : ι, |A i j| ≤ C)
    (hoff : ∀ i j : ι, i ≠ j → 0 ≤ A i j)
    {μ : ℝ} (hμ : ∀ j : ι, ∑' i : ι, A i j ≤ μ) :
    (lpOneMatrixCLM A hcol hbdd).logNorm ≤ μ :=
  (lpOneMatrixCLM_logNorm_eq_ciSup_of_nonneg_offDiag A hcol hbdd hoff).trans_le (ciSup_le hμ)

end MatrixCLM

/-! ### Section 3: Non-vacuity and off-diagonal sign-sharpness witnesses -/

section Witnesses

/-- The infinite-dimensional damped bilateral shift Metzler matrix on `ℤ`:
`-2` on the diagonal, `+1` on the subdiagonal `i = j + 1`, and `0` elsewhere. -/
def dampedShiftMatrix (i j : ℤ) : ℝ :=
  if i = j then -2 else if i = j + 1 then 1 else 0

/-- Definitional unfolding of `SequenceSpace.dampedShiftMatrix`. -/
theorem dampedShiftMatrix_def :
    dampedShiftMatrix = fun i j : ℤ ↦ if i = j then -2 else if i = j + 1 then 1 else 0 := by
  rfl

/-- Coordinate evaluation of `SequenceSpace.dampedShiftMatrix`. -/
@[simp, grind =]
theorem dampedShiftMatrix_apply (i j : ℤ) :
    dampedShiftMatrix i j = if i = j then -2 else if i = j + 1 then 1 else 0 := by
  rfl

private lemma hasSum_abs_dampedShiftMatrix (j : ℤ) :
    HasSum (fun i : ℤ ↦ |dampedShiftMatrix i j|) 3 := by
  have hs : ∀ i ∉ ({j, j + 1} : Finset ℤ), |dampedShiftMatrix i j| = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2]
  have h : HasSum (fun i : ℤ ↦ |dampedShiftMatrix i j|)
      (∑ i ∈ ({j, j + 1} : Finset ℤ), |dampedShiftMatrix i j|) :=
    hasSum_sum_of_ne_finset_zero hs
  have hne : j ≠ j + 1 := by omega
  have hval : ∑ i ∈ ({j, j + 1} : Finset ℤ), |dampedShiftMatrix i j| = 3 := by
    rw [Finset.sum_pair hne]
    simp [hne.symm]
    norm_num
  rwa [hval] at h

/-- Every column of `dampedShiftMatrix` is absolutely summable. -/
theorem summable_abs_dampedShiftMatrix (j : ℤ) :
    Summable fun i : ℤ ↦ |dampedShiftMatrix i j| :=
  (hasSum_abs_dampedShiftMatrix j).summable

/-- Every column of `dampedShiftMatrix` has $\ell^1$ norm `3`. -/
theorem tsum_abs_dampedShiftMatrix (j : ℤ) :
    ∑' i : ℤ, |dampedShiftMatrix i j| = 3 :=
  (hasSum_abs_dampedShiftMatrix j).tsum_eq

private lemma tsum_dampedShiftMatrix (j : ℤ) :
    ∑' i : ℤ, dampedShiftMatrix i j = -1 := by
  have hs : ∀ i ∉ ({j, j + 1} : Finset ℤ), dampedShiftMatrix i j = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2]
  have h : HasSum (fun i : ℤ ↦ dampedShiftMatrix i j)
      (∑ i ∈ ({j, j + 1} : Finset ℤ), dampedShiftMatrix i j) :=
    hasSum_sum_of_ne_finset_zero hs
  have hne : j ≠ j + 1 := by omega
  have hval : ∑ i ∈ ({j, j + 1} : Finset ℤ), dampedShiftMatrix i j = -1 := by
    rw [Finset.sum_pair hne]
    simp [hne.symm]
    norm_num
  rw [hval] at h
  exact h.tsum_eq

/-- **Infinite-dimensional $\ell^1(\mathbb{Z})$ Metzler witness**: the damped bilateral shift has
exact operator norm `3` and exact negative logarithmic norm `-1`, under standard Lean axioms. -/
theorem dampedShiftMatrix_lpOne_witness :
    let hbdd : ∃ C, 0 ≤ C ∧ ∀ j : ℤ, ∑' i : ℤ, |dampedShiftMatrix i j| ≤ C :=
      ⟨3, by norm_num, fun j ↦ (tsum_abs_dampedShiftMatrix j).le⟩
    let T := lpOneMatrixCLM dampedShiftMatrix summable_abs_dampedShiftMatrix hbdd
    (∀ i j : ℤ, i ≠ j → 0 ≤ dampedShiftMatrix i j) ∧ ‖T‖ = 3 ∧ T.logNorm = -1 := by
  intro hbdd T
  have hoff : ∀ i j : ℤ, i ≠ j → 0 ≤ dampedShiftMatrix i j := fun i j hij ↦ by
    rw [dampedShiftMatrix_apply]
    split_ifs with h1 h2
    · exact absurd h1 hij
    · norm_num
    · norm_num
  have hnorm : ‖T‖ = 3 := by
    rw [norm_lpOneMatrixCLM_eq_ciSup]
    simp_rw [tsum_abs_dampedShiftMatrix]
    exact ciSup_const
  have hlog : T.logNorm = -1 := by
    rw [lpOneMatrixCLM_logNorm_eq_ciSup_of_nonneg_offDiag _ _ _ hoff]
    simp_rw [tsum_dampedShiftMatrix]
    exact ciSup_const
  exact ⟨hoff, hnorm, hlog⟩

/-- A parametric $2 \times 2$ coupled matrix with diagonal `-2` and off-diagonal entries `s`. -/
def twoByTwoCoupledMatrix (s : ℝ) (i j : Fin 2) : ℝ :=
  if i = j then -2 else s

/-- Definitional unfolding of `SequenceSpace.twoByTwoCoupledMatrix`. -/
theorem twoByTwoCoupledMatrix_def (s : ℝ) :
    twoByTwoCoupledMatrix s = fun i j : Fin 2 ↦ if i = j then -2 else s := by
  rfl

/-- Coordinate evaluation of `SequenceSpace.twoByTwoCoupledMatrix`. -/
@[simp, grind =]
theorem twoByTwoCoupledMatrix_apply (s : ℝ) (i j : Fin 2) :
    twoByTwoCoupledMatrix s i j = if i = j then -2 else s := by
  rfl

/-- Every column of `twoByTwoCoupledMatrix s` is absolutely summable. -/
theorem summable_abs_twoByTwoCoupledMatrix (s : ℝ) (j : Fin 2) :
    Summable fun i : Fin 2 ↦ |twoByTwoCoupledMatrix s i j| :=
  (hasSum_fintype _).summable

/-- Every column of `twoByTwoCoupledMatrix s` has $\ell^1$ norm `2 + |s|`. -/
theorem tsum_abs_twoByTwoCoupledMatrix (s : ℝ) (j : Fin 2) :
    ∑' i : Fin 2, |twoByTwoCoupledMatrix s i j| = 2 + |s| := by
  rw [tsum_fintype, Fin.sum_univ_two]
  fin_cases j <;> simp [add_comm]

private lemma tsum_twoByTwoCoupledMatrix (s : ℝ) (j : Fin 2) :
    ∑' i : Fin 2, twoByTwoCoupledMatrix s i j = -2 + s := by
  rw [tsum_fintype, Fin.sum_univ_two]
  fin_cases j <;> simp [add_comm]

/-- **Off-diagonal sign-sharpness witness on $\ell^1(\mathrm{Fin}\,2)$**: comparing `s = 1`
(Metzler) and `s = -1` (non-Metzler), both matrices have operator norm `3` and $\ell^1$
logarithmic norm `-1`, whereas the signed column sums of `twoByTwoCoupledMatrix (-1)` equal
`-3 < -1`, showing that the off-diagonal nonnegativity hypothesis in
`lpOneMatrixCLM_logNorm_le_of_nonneg_offDiag` is sharp. -/
theorem twoByTwoCoupledMatrix_sign_sharpness :
    let hbdd : ∀ s : ℝ, ∃ C, 0 ≤ C ∧ ∀ j : Fin 2,
        ∑' i : Fin 2, |twoByTwoCoupledMatrix s i j| ≤ C :=
      fun s ↦ ⟨2 + |s|, by positivity, fun j ↦ (tsum_abs_twoByTwoCoupledMatrix s j).le⟩
    let Tpos := lpOneMatrixCLM (twoByTwoCoupledMatrix 1)
      (summable_abs_twoByTwoCoupledMatrix 1) (hbdd 1)
    let Tneg := lpOneMatrixCLM (twoByTwoCoupledMatrix (-1))
      (summable_abs_twoByTwoCoupledMatrix (-1)) (hbdd (-1))
    ‖Tpos‖ = 3 ∧ Tpos.logNorm = -1 ∧ ‖Tneg‖ = 3 ∧
      (∀ j : Fin 2, ∑' i : Fin 2, twoByTwoCoupledMatrix (-1) i j = -3) ∧
      Tneg.logNorm = -1 ∧ ¬ (Tneg.logNorm ≤ -3) := by
  intro hbdd Tpos Tneg
  have hnorm_pos : ‖Tpos‖ = 3 := by
    rw [norm_lpOneMatrixCLM_eq_ciSup]
    simp_rw [tsum_abs_twoByTwoCoupledMatrix]
    norm_num [ciSup_const]
  have hnorm_neg : ‖Tneg‖ = 3 := by
    rw [norm_lpOneMatrixCLM_eq_ciSup]
    simp_rw [tsum_abs_twoByTwoCoupledMatrix]
    norm_num [ciSup_const]
  have hlog_pos : Tpos.logNorm = -1 := by
    rw [lpOneMatrixCLM_logNorm_eq_ciSup_of_nonneg_offDiag _ _ _ fun i j hij ↦ by
      rw [twoByTwoCoupledMatrix_apply]
      split_ifs with h1
      · exact absurd h1 hij
      · norm_num]
    simp_rw [tsum_twoByTwoCoupledMatrix]
    norm_num [ciSup_const]
  have hcol_neg : ∀ j : Fin 2, ∑' i : Fin 2, twoByTwoCoupledMatrix (-1) i j = -3 := fun j ↦ by
    rw [tsum_twoByTwoCoupledMatrix]; norm_num
  have hlog_neg : Tneg.logNorm = -1 := by
    rw [lpOneMatrixCLM_logNorm_eq_ciSup]
    have hterm : ∀ j : Fin 2, twoByTwoCoupledMatrix (-1) j j +
        ∑' i : {i : Fin 2 // i ≠ j}, |twoByTwoCoupledMatrix (-1) i.val j| = -1 := fun j ↦ by
      have hsplit := tsum_eq_add_tsum_ne (summable_abs_twoByTwoCoupledMatrix (-1) j) j
      rw [tsum_abs_twoByTwoCoupledMatrix] at hsplit
      have hdiag : twoByTwoCoupledMatrix (-1) j j = -2 := by simp
      have hdiag_abs : |twoByTwoCoupledMatrix (-1) j j| = 2 := by rw [hdiag]; norm_num
      rw [show (2 : ℝ) + |(-1 : ℝ)| = 3 by norm_num] at hsplit
      linarith
    simp_rw [hterm]
    exact ciSup_const
  exact ⟨hnorm_pos, hlog_pos, hnorm_neg, hcol_neg, hlog_neg, by linarith⟩

end Witnesses

end SequenceSpace
