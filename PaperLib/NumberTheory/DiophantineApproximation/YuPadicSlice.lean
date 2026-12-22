/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicCovolume
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicMinkowski

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Unit-Ball Volume Ratios and Coordinate-Slice Covolumes

This module provides two geometric ingredients for Kunrui Yu's multiplicity estimate:

1. **Sharp unit-ball volume ratios** (`two_pow_le_rpow_mul_unitBallVol`,
   `two_pow_le_sqrt_pow_mul_unitBallVol`, `sqrt_add_two_div_three_le_unitBallVol_div`,
   `factorial_mul_unitBallVol_ratio_le`, `factorial_mul_unitBallVol_ratio_le_zero`).
2. **Hadamard's inequality and exact coordinate-slice covolume** (`det_gram_le_prod_norm_sq`,
   `exists_coord_injective_subset`, `latCovolume_coordSlice_mul_le`): for any coordinate slice
   `M_J = {x ∈ Λ₀ : ∀ j ∈ J, x j = 0}` with `J ⊆ S` (`π_S` injective on `Λ₀`), we prove
   `latCovolume h M_J * ∏ j ∈ J, h j ≤ latCovolume h Λ₀`.
-/

public section

open BigOperators MeasureTheory Metric Set
open scoped Matrix

namespace NumberField.YuPadic

/-- The real linear span of a `ℤ`-basis of a sublattice `M ≤ ℤ^n` under `weightedEmbed h`
coincides with `latSpan h M`. -/
theorem latSpan_eq_span_basis {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    {ι : Type*} [Finite ι] (M : Submodule ℤ (Fin n → ℤ)) (b : Module.Basis ι ℤ M) :
    Submodule.span ℝ (Set.range fun i : ι ↦ weightedEmbed h (b i : Fin n → ℤ)) =
      latSpan h M := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_latSpan_of_mem (b i).property
  · intro y hy
    let bR := latSpanBasis hh M b
    have hval : y = ∑ i : ι, bR.repr ⟨y, hy⟩ i • weightedEmbed h (b i : Fin n → ℤ) := by
      have h1 := congrArg Subtype.val (bR.sum_repr ⟨y, hy⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, bR, latSpanBasis_apply] at h1
      exact h1.symm
    rw [hval]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A saturated sublattice `M ≤ N` of the same rank equals `N`. -/
theorem eq_of_le_of_finrank_eq_of_sat {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    {M N : Submodule ℤ (Fin n → ℤ)} (hle : M ≤ N)
    (hrk : Module.finrank ℤ M = Module.finrank ℤ N)
    (hsat : ∀ x ∈ N, ∀ c : ℤ, c ≠ 0 → c • x ∈ M → x ∈ M) : M = N := by
  refine le_antisymm hle fun x hx ↦ ?_
  have hrel := latCovolume_eq_relIndex_mul hh hle hrk
  have hrel_pos : 0 < M.toAddSubgroup.relIndex N.toAddSubgroup := by
    have h1 := latCovolume_pos hh M
    have h2 := latCovolume_pos hh N
    have hR : (0 : ℝ) < (M.toAddSubgroup.relIndex N.toAddSubgroup : ℝ) := by nlinarith
    exact_mod_cast hR
  let k : ℕ := M.toAddSubgroup.relIndex N.toAddSubgroup
  have hmem : (k : ℤ) • x ∈ M := by
    have hmk := AddSubgroup.nsmul_index_mem
      (M.toAddSubgroup.comap N.toAddSubgroup.subtype) ⟨x, hx⟩
    change k • x ∈ M at hmk
    rwa [natCast_zsmul]
  exact hsat x hx (k : ℤ) (Nat.cast_ne_zero.mpr hrel_pos.ne') hmem

/-! ### Section 1: Sharp Unit-Ball Volume Bounds -/

section UnitBallVolBounds

/-- For every `k ≥ 1`, `2^(2k) ≤ k^k * unitBallVol k ^ 2`. -/
theorem two_pow_le_rpow_mul_unitBallVol (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (2 * k) ≤ (k : ℝ) ^ k * unitBallVol k ^ 2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 =>
      rw [unitBallVol_one]
      norm_num
    | 2 =>
      rw [unitBallVol_two]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      norm_num
      nlinarith
    | m + 3 =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have ihm := ih (m + 1) (by omega) hm1
      have hrec := unitBallVol_add_two (m + 1)
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h16 : (16 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith
      have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (m + 1) ≤ ((m + 3 : ℕ) : ℝ) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
      have hne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have hstep : ((m + 3 : ℕ) : ℝ) ^ (m + 3) * unitBallVol (m + 3) ^ 2 =
          4 * Real.pi ^ 2 * ((m + 3 : ℕ) : ℝ) ^ (m + 1) * unitBallVol (m + 1) ^ 2 := by
        rw [show m + 3 = (m + 1) + 2 by omega, hrec]
        push_cast
        have hne' : ((m : ℝ) + 1 + 2) ≠ 0 := by positivity
        rw [pow_add]
        field_simp [hne']
        ring
      rw [hstep]
      calc (2 : ℝ) ^ (2 * (m + 3))
          = 16 * (2 : ℝ) ^ (2 * (m + 1)) := by
              rw [show 2 * (m + 3) = 4 + 2 * (m + 1) by omega, pow_add]; norm_num
        _ ≤ 16 * (((m + 1 : ℕ) : ℝ) ^ (m + 1) * unitBallVol (m + 1) ^ 2) := by
              gcongr
        _ = 16 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) * unitBallVol (m + 1) ^ 2 := by ring
        _ ≤ 4 * Real.pi ^ 2 * ((m + 3 : ℕ) : ℝ) ^ (m + 1) * unitBallVol (m + 1) ^ 2 := by
              have hw : 0 ≤ unitBallVol (m + 1) ^ 2 := sq_nonneg _
              have hm_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by positivity
              have hprod : 16 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) ≤
                  4 * Real.pi ^ 2 * ((m + 3 : ℕ) : ℝ) ^ (m + 1) :=
                mul_le_mul h16 hpow_le hm_nn (by positivity)
              exact mul_le_mul_of_nonneg_right hprod hw

/-- For every `k : ℕ`, `2^k ≤ (√k)^k * unitBallVol k`. -/
theorem two_pow_le_sqrt_pow_mul_unitBallVol (k : ℕ) :
    (2 : ℝ) ^ k ≤ Real.sqrt (k : ℝ) ^ k * unitBallVol k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [unitBallVol_zero]
  · have hsq := two_pow_le_rpow_mul_unitBallVol k hk
    have hrhs_nn : 0 ≤ Real.sqrt (k : ℝ) ^ k * unitBallVol k :=
      mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (unitBallVol_pos k).le
    have hsq_eq : (Real.sqrt (k : ℝ) ^ k * unitBallVol k) ^ 2 =
        (k : ℝ) ^ k * unitBallVol k ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
    have h2sq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
      rw [← pow_mul, mul_comm]
    nlinarith [hsq, hsq_eq, h2sq]

/-- For every `k : ℕ`, `√(k + 2) / 3 ≤ unitBallVol k / unitBallVol (k + 1)`. -/
theorem sqrt_add_two_div_three_le_unitBallVol_div (k : ℕ) :
    Real.sqrt ((k : ℝ) + 2) / 3 ≤ unitBallVol k / unitBallVol (k + 1) := by
  suffices hsq : ((k : ℝ) + 2) * unitBallVol (k + 1) ^ 2 ≤ 9 * unitBallVol k ^ 2 by
    have hwk1 : 0 < unitBallVol (k + 1) := unitBallVol_pos (k + 1)
    have hwk : 0 < unitBallVol k := unitBallVol_pos k
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hwk1]
    have hsq1 : (Real.sqrt ((k : ℝ) + 2) * unitBallVol (k + 1)) ^ 2 =
        ((k : ℝ) + 2) * unitBallVol (k + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsq2 : (3 * unitBallVol k) ^ 2 = 9 * unitBallVol k ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg ((k : ℝ) + 2)]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [unitBallVol_zero, unitBallVol_one]
      norm_num
    | 1 =>
      rw [unitBallVol_one, unitBallVol_two]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi0 : 0 < Real.pi := Real.pi_pos
      norm_num
      nlinarith
    | m + 2 =>
      have ihm := ih m (by omega)
      have hrec1 := unitBallVol_add_two (m + 1)
      have hrec0 := unitBallVol_add_two m
      have hwk : 0 < unitBallVol m := unitBallVol_pos m
      have hwk1 : 0 < unitBallVol (m + 1) := unitBallVol_pos (m + 1)
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hpi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
      rw [show m + 2 + 1 = (m + 1) + 2 by omega, hrec1, hrec0]
      push_cast
      have hlhs : ((m : ℝ) + 2 + 2) *
            (2 * Real.pi / ((m : ℝ) + 1 + 2) * unitBallVol (m + 1)) ^ 2 =
          (2 * Real.pi) ^ 2 * (((m : ℝ) + 4) / ((m : ℝ) + 3) ^ 2) *
            unitBallVol (m + 1) ^ 2 := by
        field_simp [hm3.ne']; ring
      have hrhs : 9 * (2 * Real.pi / ((m : ℝ) + 2) * unitBallVol m) ^ 2 =
          (2 * Real.pi) ^ 2 * (1 / ((m : ℝ) + 2) ^ 2) * (9 * unitBallVol m ^ 2) := by
        field_simp [hm2.ne']
      rw [hlhs, hrhs]
      have hfrac : ((m : ℝ) + 4) / ((m : ℝ) + 3) ^ 2 ≤
          ((m : ℝ) + 2) / ((m : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (2 * Real.pi) ^ 2 * (((m : ℝ) + 4) / ((m : ℝ) + 3) ^ 2) *
              unitBallVol (m + 1) ^ 2
          ≤ (2 * Real.pi) ^ 2 * (((m : ℝ) + 2) / ((m : ℝ) + 2) ^ 2) *
              unitBallVol (m + 1) ^ 2 := by gcongr
        _ = (2 * Real.pi) ^ 2 * (1 / ((m : ℝ) + 2) ^ 2) *
              (((m : ℝ) + 2) * unitBallVol (m + 1) ^ 2) := by ring
        _ ≤ (2 * Real.pi) ^ 2 * (1 / ((m : ℝ) + 2) ^ 2) * (9 * unitBallVol m ^ 2) := by
              gcongr

/-- Sharp factorial-times-volume ratio bound:
`(r + 1)! / (d + 1)! * (unitBallVol r / unitBallVol d) ≤ (3 √(r + 1)) ^ (r - d)`. -/
theorem factorial_mul_unitBallVol_ratio_le {d r : ℕ} (hdr : d ≤ r) :
    ((r + 1).factorial : ℝ) / ((d + 1).factorial : ℝ) *
        (unitBallVol r / unitBallVol d) ≤
      (3 * Real.sqrt ((r : ℝ) + 1)) ^ (r - d) := by
  induction r, hdr using Nat.le_induction with
  | base =>
    have hf : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hw : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
    simp [div_self hf, div_self hw]
  | succ k hdk ih =>
    have hstep : ((k + 2 : ℕ) : ℝ) * (unitBallVol (k + 1) / unitBallVol k) ≤
        3 * Real.sqrt ((k : ℝ) + 2) := by
      have hdiv := sqrt_add_two_div_three_le_unitBallVol_div k
      have hwk : 0 < unitBallVol k := unitBallVol_pos k
      have hwk1 : 0 < unitBallVol (k + 1) := unitBallVol_pos (k + 1)
      have hsq : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hwk1] at hdiv
      rw [mul_div_assoc', div_le_iff₀ hwk]
      have hmul : ((k + 2 : ℕ) : ℝ) = Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
      rw [hmul]
      nlinarith
    have hmono2 : (3 * Real.sqrt ((k : ℝ) + 1)) ^ (k - d) ≤
        (3 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) ^ (k - d) := by
      gcongr
      linarith
    have hwk : unitBallVol k ≠ 0 := (unitBallVol_pos k).ne'
    have hfac_eq : ((k + 1 + 1).factorial : ℝ) / ((d + 1).factorial : ℝ) *
          (unitBallVol (k + 1) / unitBallVol d) =
        (((k + 1).factorial : ℝ) / ((d + 1).factorial : ℝ) * (unitBallVol k / unitBallVol d)) *
          (((k + 2 : ℕ) : ℝ) * (unitBallVol (k + 1) / unitBallVol k)) := by
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
      field_simp [hwk]
    rw [hfac_eq, show k + 1 - d = (k - d) + 1 by omega, pow_succ]
    have hterm_nn : 0 ≤ ((k + 2 : ℕ) : ℝ) * (unitBallVol (k + 1) / unitBallVol k) := by
      have := unitBallVol_pos k
      have := unitBallVol_pos (k + 1)
      positivity
    have hstep' : ((k + 2 : ℕ) : ℝ) * (unitBallVol (k + 1) / unitBallVol k) ≤
        3 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by
      have : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rwa [this]
    exact mul_le_mul (ih.trans hmono2) hstep' hterm_nn (by positivity)

/-- Variant without the `+ 1` shift in the factorials:
`r! / d! * (unitBallVol r / unitBallVol d) ≤ (3 √(r + 1)) ^ (r - d)`. -/
theorem factorial_mul_unitBallVol_ratio_le_zero {d r : ℕ} (hdr : d ≤ r) :
    (r.factorial : ℝ) / (d.factorial : ℝ) * (unitBallVol r / unitBallVol d) ≤
      (3 * Real.sqrt ((r : ℝ) + 1)) ^ (r - d) := by
  refine le_trans ?_ (factorial_mul_unitBallVol_ratio_le hdr)
  have hw : 0 ≤ unitBallVol r / unitBallVol d :=
    div_nonneg (unitBallVol_pos r).le (unitBallVol_pos d).le
  refine mul_le_mul_of_nonneg_right ?_ hw
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))
    (Nat.cast_pos.mpr (Nat.factorial_pos (d + 1)))]
  rw [Nat.factorial_succ d, Nat.factorial_succ r]
  push_cast
  have hr : (d : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hdr
  have hfac_nn : 0 ≤ (r.factorial : ℝ) * (d.factorial : ℝ) := by positivity
  nlinarith

end UnitBallVolBounds

/-! ### Section 2: Hadamard's Inequality and Exact Coordinate-Slice Covolume -/

section HadamardAndCoordSlice

/-- Coordinate-projection injectivity and adjugate generators for any lattice `Λ₀ ≤ ℤ^n`. -/
theorem exists_coord_injective_subset {n : ℕ} (Λ₀ : Submodule ℤ (Fin n → ℤ)) :
    ∃ (S : Finset (Fin n)) (D : ℤ) (u : S → Λ₀),
      S.card = Module.finrank ℤ Λ₀ ∧ D ≠ 0 ∧
      (∀ (s j : S), (u s : Fin n → ℤ) j.val = if j = s then D else 0) ∧
      (∀ x : Λ₀, D • (x : Fin n → ℤ) = ∑ s : S, (x : Fin n → ℤ) s.val • (u s : Fin n → ℤ)) ∧
      (∀ x : Λ₀, (∀ s ∈ S, (x : Fin n → ℤ) s = 0) → x = 0) := by
  classical
  set r := Module.finrank ℤ Λ₀
  let b : Module.Basis (Fin r) ℤ Λ₀ :=
    (Module.Free.chooseBasis ℤ Λ₀).reindex (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ Λ₀)]))
  let col : Fin n → (Fin r → ℚ) := fun j i ↦ ((b i : Fin n → ℤ) j : ℚ)
  have hspan : Submodule.span ℚ (Set.range col) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span ℚ (Set.range col) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ0, hφker⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span ℚ (Set.range col)) hlt
    let w : Fin r → ℚ := fun i ↦ φ (Pi.single i 1)
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hφ0
      refine LinearMap.ext fun x ↦ ?_
      have hx : x = ∑ i, x i • Pi.single i (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hw0' : ∀ i, φ (Pi.single i 1) = 0 := fun i ↦ congrFun hw0 i
      rw [hx, map_sum]
      simp [hw0']
    let denom : ℕ := ∏ i : Fin r, (w i).den
    have hdenom_pos : 0 < denom := Finset.prod_pos fun i _ ↦ (w i).pos
    let c : Fin r → ℤ := fun i ↦ (w i * (denom : ℚ)).num
    have hc_eq : ∀ i, (c i : ℚ) = w i * (denom : ℚ) := fun i ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i : Fin r ↦ (w i).den) (Finset.mem_univ i)
      have hq' : w i * (denom : ℚ) = ((w i).num * (q : ℤ) : ℤ) := by
        dsimp only [denom]
        rw [hq, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
        push_cast; ring
      dsimp only [c]
      rw [hq', Rat.num_intCast]
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hw_ne
      ext i
      have h1 : (c i : ℚ) = 0 := by rw [hc0]; simp
      rw [hc_eq i] at h1
      exact (mul_eq_zero.mp h1).resolve_right (Nat.cast_ne_zero.mpr hdenom_pos.ne')
    have hsum_zero : ∑ i : Fin r, c i • b i = 0 := by
      apply Subtype.ext
      ext j
      have hφcol : φ (col j) = 0 := hφker (Submodule.subset_span ⟨j, rfl⟩)
      have hφcol_eq : φ (col j) = ∑ i : Fin r, col j i * w i := by
        have hcol : col j = ∑ i : Fin r, col j i • Pi.single i (1 : ℚ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hcol, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      have hq0 : ((∑ i : Fin r, c i * (b i : Fin n → ℤ) j : ℤ) : ℚ) = 0 := by
        calc ((∑ i : Fin r, c i * (b i : Fin n → ℤ) j : ℤ) : ℚ)
            = ∑ i : Fin r, (c i : ℚ) * col j i := by
                simp only [col, Int.cast_sum, Int.cast_mul]
          _ = (denom : ℚ) * ∑ i : Fin r, col j i * w i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq i]; ring
          _ = (denom : ℚ) * φ (col j) := by rw [← hφcol_eq]
          _ = 0 := by rw [hφcol, mul_zero]
      have hz0 : ∑ i : Fin r, c i * (b i : Fin n → ℤ) j = 0 := by exact_mod_cast hq0
      simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] using hz0
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent c hsum_zero
    exact hc_ne (funext hlin)
  obtain ⟨t, ht_sub, htb⟩ := exists_linearIndependent ℚ (Set.range col)
  have ht_span : Submodule.span ℚ t = ⊤ := by rw [htb.1, hspan]
  have ht_fin : t.Finite := Set.Finite.subset (Set.finite_range col) ht_sub
  let _ : Fintype t := ht_fin.fintype
  let bQ : Module.Basis t ℚ (Fin r → ℚ) :=
    Module.Basis.mk htb.2 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span])
  have ht_card : ht_fin.toFinset.card = r := by
    have h1 := Module.finrank_eq_card_basis bQ
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    have h2 : Fintype.card t = ht_fin.toFinset.card := (Set.Finite.card_toFinset ht_fin).symm
    omega
  have hpick : ∀ y : ht_fin.toFinset, ∃ j : Fin n, col j = y.val := fun y ↦
    ht_sub (ht_fin.mem_toFinset.mp y.property)
  choose idx hidx using hpick
  have hidx_inj : Function.Injective idx := fun y₁ y₂ h ↦ Subtype.ext (by
    rw [← hidx y₁, ← hidx y₂, h])
  let S : Finset (Fin n) := Finset.univ.image idx
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe, ht_card]
  let eqvS : Fin r ≃ S := (Fintype.equivOfCardEq (by simp [hS_card])).symm
  let B_S : Matrix S (Fin r) ℤ := fun s i ↦ (b i : Fin n → ℤ) s.val
  let B_Sq : Matrix (Fin r) (Fin r) ℚ := fun i j ↦ (B_S (eqvS j) i : ℚ)
  have hli_S : LinearIndependent ℚ (fun j : Fin r ↦ col (eqvS j).val) := by
    have hmap : ∀ j : Fin r, ∃ y : ht_fin.toFinset, eqvS j = ⟨idx y, Finset.mem_image_of_mem _
        (Finset.mem_univ y)⟩ := fun j ↦ by
      rcases Finset.mem_image.mp (eqvS j).property with ⟨y, _, hy⟩
      exact ⟨y, Subtype.ext hy.symm⟩
    choose g hg using hmap
    have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ eqvS.injective (by
      rw [hg j₁, hg j₂, h])
    have hcomp : (fun j : Fin r ↦ col (eqvS j).val) =
        (fun x : t ↦ (x : Fin r → ℚ)) ∘
          (fun j : Fin r ↦ ⟨(g j).val, ht_fin.mem_toFinset.mp (g j).property⟩) := by
      ext j i
      simp only [Function.comp_apply]
      have hj : (eqvS j).val = idx (g j) := congrArg Subtype.val (hg j)
      rw [hj, hidx (g j)]
    rw [hcomp]
    exact htb.2.comp _ (fun j₁ j₂ h ↦ hg_inj (Subtype.ext (congrArg (Subtype.val : t → _) h)))
  have hdetQ_ne : B_Sq.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin r, v j • col (eqvS j).val = 0 := by
      ext i
      have hi := congrFun hv_mul i
      simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, B_Sq, B_S, col, mul_comm] using hi
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli_S v hsum))
  let B_S_sq : Matrix (Fin r) (Fin r) ℤ := fun i j ↦ B_S (eqvS j) i
  set D : ℤ := B_S_sq.det
  have hD_ne : D ≠ 0 := by
    intro h0
    apply hdetQ_ne
    have hmap : B_Sq = (Int.castRingHom ℚ).mapMatrix B_S_sq := by ext i j; rfl
    rw [hmap, ← RingHom.map_det]
    change (Int.castRingHom ℚ) D = 0
    rw [h0, map_zero]
  let u : S → Λ₀ := fun s ↦ ∑ i : Fin r, (B_S_sq.adjugate (eqvS.symm s) i) • b i
  have hu_coord : ∀ (s j : S), (u s : Fin n → ℤ) j.val = if j = s then D else 0 := by
    intro s j
    have hmul := Matrix.adjugate_mul B_S_sq
    have hent := congrFun (congrFun hmul (eqvS.symm s)) (eqvS.symm j)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at hent
    have hlhs : (u s : Fin n → ℤ) j.val =
        ∑ i : Fin r, B_S_sq.adjugate (eqvS.symm s) i * B_S_sq i (eqvS.symm j) := by
      simp only [u, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, B_S_sq, B_S, Equiv.apply_symm_apply]
    rw [hlhs, hent]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (eqvS.symm.injective h1).symm h2
    · exact absurd (congrArg eqvS.symm h2.symm) h1
    · rfl
  have hinj : ∀ x : Λ₀, (∀ s ∈ S, (x : Fin n → ℤ) s = 0) → x = 0 := by
    intro x hx
    have hcoeff : ∀ k : Fin r, D * b.repr x k = 0 := by
      intro k
      have hmul := Matrix.mul_adjugate B_S_sq
      have hsum : ∑ j : Fin r, (∑ i : Fin r, b.repr x i * B_S_sq i j) *
          B_S_sq.adjugate j k = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : ∑ i : Fin r, b.repr x i * B_S_sq i j = 0 := by
          have hxr := congrArg (fun z : Λ₀ ↦ (z : Fin n → ℤ) (eqvS j).val) (b.sum_repr x)
          rw [hx (eqvS j).val (eqvS j).property] at hxr
          simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, B_S_sq, B_S] using hxr
        rw [h0, zero_mul]
      have hswap : ∑ j : Fin r, (∑ i : Fin r, b.repr x i * B_S_sq i j) *
            B_S_sq.adjugate j k =
          ∑ i : Fin r, b.repr x i * (∑ j : Fin r, B_S_sq i j * B_S_sq.adjugate j k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hswap] at hsum
      have hent : ∀ i : Fin r,
          ∑ j : Fin r, B_S_sq i j * B_S_sq.adjugate j k = if i = k then D else 0 := fun i ↦ by
        have := congrFun (congrFun hmul i) k
        simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero] using this
      simp_rw [hent] at hsum
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
      linarith
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [(mul_eq_zero.mp (hcoeff k)).resolve_left hD_ne, zero_smul]
  have hdecomp : ∀ x : Λ₀, D • (x : Fin n → ℤ) =
      ∑ s : S, (x : Fin n → ℤ) s.val • (u s : Fin n → ℤ) := by
    intro x
    let y : Λ₀ := D • x - ∑ s : S, (x : Fin n → ℤ) s.val • u s
    have hy0 : y = 0 := hinj y fun j hj ↦ by
      simp only [y, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, Pi.sub_apply,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hsum : ∑ s : S, (x : Fin n → ℤ) s.val * (u s : Fin n → ℤ) j =
          D * (x : Fin n → ℤ) j := by
        calc ∑ s : S, (x : Fin n → ℤ) s.val * (u s : Fin n → ℤ) j
            = ∑ s : S, (x : Fin n → ℤ) s.val * (if (⟨j, hj⟩ : S) = s then D else 0) :=
                Finset.sum_congr rfl fun s _ ↦ by rw [hu_coord s ⟨j, hj⟩]
          _ = ∑ s : S, if (⟨j, hj⟩ : S) = s then (x : Fin n → ℤ) s.val * D else 0 :=
                Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
          _ = (x : Fin n → ℤ) j * D := by simp
          _ = D * (x : Fin n → ℤ) j := mul_comm _ _
      linarith
    have hval := congrArg Subtype.val hy0
    simp only [y, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum,
      Submodule.coe_zero, sub_eq_zero] at hval
    exact hval
  exact ⟨S, D, u, hS_card, hD_ne, hu_coord, hdecomp, hinj⟩

/-- **Exact Coordinate-Slice Covolume Theorem** (constant `1`, zero Minkowski loss):
if `π_S : Λ₀ → (S → ℤ)` is injective with `S.card = rank Λ₀`, `I ⊆ S`, `J = S \ I`, and
`M_J = {x ∈ Λ₀ : ∀ j ∈ J, x j = 0}`, then `M_J` is saturated in `Λ₀`, has rank `I.card`, and
`latCovolume h M_J * ∏ j ∈ J, h j ≤ latCovolume h Λ₀`. -/
theorem latCovolume_coordSlice_mul_le {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ₀ : Submodule ℤ (Fin n → ℤ))
    {S : Finset (Fin n)} {D : ℤ} {u : S → Λ₀}
    (hScard : S.card = Module.finrank ℤ Λ₀) (hD : D ≠ 0)
    (hu : ∀ s j : S, (u s : Fin n → ℤ) j.val = if j = s then D else 0)
    {I : Finset (Fin n)} (hIS : I ⊆ S) :
    let J := S \ I
    let M_J : Submodule ℤ (Fin n → ℤ) :=
      { carrier := { x | x ∈ Λ₀ ∧ ∀ j ∈ J, x j = 0 }
        add_mem' := fun hx hy ↦ ⟨Λ₀.add_mem hx.1 hy.1, fun j hj ↦ by simp [hx.2 j hj, hy.2 j hj]⟩
        zero_mem' := ⟨Λ₀.zero_mem, fun _ _ ↦ rfl⟩
        smul_mem' := fun c _ hx ↦ ⟨Λ₀.smul_mem c hx.1, fun j hj ↦ by simp [hx.2 j hj]⟩ }
    M_J ≤ Λ₀ ∧
    (∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ M_J → x ∈ M_J) ∧
    Module.finrank ℤ M_J = I.card ∧
    (∀ i : I, (u ⟨i.val, hIS i.property⟩ : Fin n → ℤ) ∈ M_J) ∧
    latCovolume h M_J * (∏ j ∈ J, h j) ≤ latCovolume h Λ₀ := by
  classical
  dsimp only
  set J := S \ I
  let M_J : Submodule ℤ (Fin n → ℤ) :=
    { carrier := { x | x ∈ Λ₀ ∧ ∀ j ∈ J, x j = 0 }
      add_mem' := fun hx hy ↦ ⟨Λ₀.add_mem hx.1 hy.1, fun j hj ↦ by simp [hx.2 j hj, hy.2 j hj]⟩
      zero_mem' := ⟨Λ₀.zero_mem, fun _ _ ↦ rfl⟩
      smul_mem' := fun c _ hx ↦ ⟨Λ₀.smul_mem c hx.1, fun j hj ↦ by simp [hx.2 j hj]⟩ }
  have hle : M_J ≤ Λ₀ := fun _ hx ↦ hx.1
  have hsat : ∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ M_J → x ∈ M_J := by
    intro x hx m hm hmx
    refine ⟨hx, fun j hj ↦ ?_⟩
    exact (mul_eq_zero.mp (hmx.2 j hj)).resolve_left hm
  have hu_mem : ∀ i : I, (u ⟨i.val, hIS i.property⟩ : Fin n → ℤ) ∈ M_J := by
    intro i
    refine ⟨(u ⟨i.val, hIS i.property⟩).property, fun j hj ↦ ?_⟩
    have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    have hne : (⟨j, hjS⟩ : S) ≠ ⟨i.val, hIS i.property⟩ := fun heq ↦ hjI (by
      have hval : j = i.val := congrArg (Subtype.val : S → Fin n) heq
      exact hval ▸ i.property)
    simpa [hne] using hu ⟨i.val, hIS i.property⟩ ⟨j, hjS⟩
  let πJ : Λ₀ →ₗ[ℤ] (J → ℤ) :=
    { toFun := fun x j ↦ (x : Fin n → ℤ) j.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- Build a `ℤ`-basis `b₀` of `Λ₀` from bases `b₁` of `M_J` and `bQ` of `range πJ`.
  let b₁' := Module.Free.chooseBasis ℤ M_J
  let bQ' := Module.Free.chooseBasis ℤ (LinearMap.range πJ)
  let eQ : Λ₀ →ₗ[ℤ] LinearMap.range πJ := πJ.rangeRestrict
  choose b₂' hb₂' using fun a ↦ LinearMap.mem_range.mp (bQ' a).property
  let f₀' : Module.Free.ChooseBasisIndex ℤ M_J ⊕
      Module.Free.ChooseBasisIndex ℤ (LinearMap.range πJ) → Λ₀ :=
    Sum.elim (fun i ↦ ⟨(b₁' i).val, hle (b₁' i).property⟩) b₂'
  have hf₀'_li : LinearIndependent ℤ f₀' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmap : ∑ a, c (Sum.inr a) • bQ' a = 0 := by
      have h0 := congrArg eQ hc
      rw [map_sum, map_zero, Fintype.sum_sum_type] at h0
      have h1 : ∑ i, eQ (c (Sum.inl i) • f₀' (Sum.inl i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [map_zsmul]
          apply smul_eq_zero_of_right
          apply Subtype.ext; ext j
          exact (b₁' i).property.2 j.val j.property
      rw [h1, zero_add] at h0
      convert h0 using 2 with a
      rw [map_zsmul]; congr 1; exact Subtype.ext (hb₂' a).symm
    have hc2 : ∀ a, c (Sum.inr a) = 0 :=
      Fintype.linearIndependent_iff.mp bQ'.linearIndependent _ hmap
    have hsum1 : ∑ i, c (Sum.inl i) • b₁' i = 0 := by
      rw [Fintype.sum_sum_type] at hc
      have h2 : ∑ a, c (Sum.inr a) • f₀' (Sum.inr a) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hc2 a, zero_smul]
      rw [h2, add_zero] at hc
      apply Subtype.ext
      simpa [f₀'] using congrArg (Subtype.val : Λ₀ → Fin n → ℤ) hc
    have hc1 : ∀ i, c (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp b₁'.linearIndependent _ hsum1
    intro s
    cases s with
    | inl i => exact hc1 i
    | inr a => exact hc2 a
  have hf₀'_span : Submodule.span ℤ (Set.range f₀') = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let y : Λ₀ := ∑ a, bQ'.repr (eQ x) a • b₂' a
    have hy_mem : y ∈ Submodule.span ℤ (Set.range f₀') :=
      Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr a, rfl⟩)
    have hdiff_M : (x - y : Λ₀).val ∈ M_J := by
      refine ⟨(x - y).property, fun j hj ↦ ?_⟩
      have heq : eQ y = eQ x := by
        dsimp only [y]
        rw [map_sum]
        have hterm : ∀ a, eQ (bQ'.repr (eQ x) a • b₂' a) = bQ'.repr (eQ x) a • bQ' a :=
          fun a ↦ by rw [map_zsmul]; congr 1; exact Subtype.ext (hb₂' a)
        simp_rw [hterm]
        exact bQ'.sum_repr (eQ x)
      have hval := congrFun (congrArg Subtype.val heq) ⟨j, hj⟩
      simpa [eQ, πJ] using sub_eq_zero.mpr hval.symm
    have hdiff_mem : x - y ∈ Submodule.span ℤ (Set.range f₀') := by
      have hrepr := b₁'.sum_repr ⟨(x - y).val, hdiff_M⟩
      have hEq : x - y = ∑ i, b₁'.repr ⟨(x - y).val, hdiff_M⟩ i • f₀' (Sum.inl i) := by
        apply Subtype.ext
        have h1 := congrArg Subtype.val hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul, f₀', Sum.elim_inl] using h1.symm
      rw [hEq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    simpa using Submodule.add_mem _ hdiff_mem hy_mem
  let b₀' := Module.Basis.mk hf₀'_li (le_of_eq hf₀'_span.symm)
  have hrk_sum : Module.finrank ℤ M_J + Module.finrank ℤ (LinearMap.range πJ) =
      Module.finrank ℤ Λ₀ := by
    rw [Module.finrank_eq_card_basis b₁', Module.finrank_eq_card_basis bQ',
      Module.finrank_eq_card_basis b₀', Fintype.card_sum]
  have hli_I : LinearIndependent ℤ (fun i : I ↦
      (⟨(u ⟨i.val, hIS i.property⟩).val, hu_mem i⟩ : M_J)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun z : M_J ↦ (z : Fin n → ℤ) i.val) hc
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h0
    have hsum : ∑ k : I, c k * (u ⟨k.val, hIS k.property⟩ : Fin n → ℤ) i.val = c i * D := by
      calc ∑ k : I, c k * (u ⟨k.val, hIS k.property⟩ : Fin n → ℤ) i.val
          = ∑ k : I, c k * (if (⟨i.val, hIS i.property⟩ : S) =
              ⟨k.val, hIS k.property⟩ then D else 0) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hu ⟨k.val, hIS k.property⟩ ⟨i.val, hIS
                  i.property⟩]
        _ = ∑ k : I, if i = k then c k * D else 0 :=
              Finset.sum_congr rfl fun k _ ↦ by
                by_cases h : i = k
                · subst h; simp
                · have h' : (⟨i.val, hIS i.property⟩ : S) ≠ ⟨k.val, hIS k.property⟩ := fun heq ↦
                    h (Subtype.ext (congrArg (Subtype.val : S → Fin n) heq))
                  simp [h, h']
        _ = c i * D := by simp
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right hD
  have hli_J : LinearIndependent ℤ (fun j : J ↦ πJ (u ⟨j.val,
      (Finset.mem_sdiff.mp j.property).1⟩)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, πJ,
      LinearMap.coe_mk, AddHom.coe_mk] at h0
    have hsum : ∑ k : J, c k * (u ⟨k.val, (Finset.mem_sdiff.mp k.property).1⟩ : Fin n → ℤ) j.val =
        c j * D := by
      calc ∑ k : J, c k * (u ⟨k.val, (Finset.mem_sdiff.mp k.property).1⟩ : Fin n → ℤ) j.val
          = ∑ k : J, c k * (if (⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩ : S) =
              ⟨k.val, (Finset.mem_sdiff.mp k.property).1⟩ then D else 0) :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [hu ⟨k.val, (Finset.mem_sdiff.mp k.property).1⟩ ⟨j.val,
                    (Finset.mem_sdiff.mp j.property).1⟩]
        _ = ∑ k : J, if j = k then c k * D else 0 :=
              Finset.sum_congr rfl fun k _ ↦ by
                by_cases h : j = k
                · subst h; simp
                · have h' : (⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩ : S) ≠
                      ⟨k.val, (Finset.mem_sdiff.mp k.property).1⟩ := fun heq ↦
                    h (Subtype.ext (congrArg (Subtype.val : S → Fin n) heq))
                  simp [h, h']
        _ = c j * D := by simp
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right hD
  have hrank_M_ge : I.card ≤ Module.finrank ℤ M_J := by
    simpa [Fintype.card_coe] using hli_I.fintype_card_le_finrank
  have hrank_ran_ge : J.card ≤ Module.finrank ℤ (LinearMap.range πJ) := by
    have hli_ran : LinearIndependent ℤ (fun j : J ↦
        (⟨πJ (u ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩),
          LinearMap.mem_range_self πJ _⟩ : LinearMap.range πJ)) :=
      LinearIndependent.of_comp (LinearMap.range πJ).subtype hli_J
    simpa [Fintype.card_coe] using hli_ran.fintype_card_le_finrank
  have hIJ_card : I.card + J.card = Module.finrank ℤ Λ₀ := by
    rw [← hScard, add_comm]
    exact Finset.card_sdiff_add_card_eq_card hIS
  have hrk_M : Module.finrank ℤ M_J = I.card := by omega
  have hrk_ran : Module.finrank ℤ (LinearMap.range πJ) = J.card := by omega
  refine ⟨hle, hsat, hrk_M, hu_mem, ?_⟩
  set k := J.card
  by_cases hk : k = 0
  · have hJempty : J = ∅ := Finset.card_eq_zero.mp hk
    change latCovolume h M_J * ∏ j ∈ J, h j ≤ latCovolume h Λ₀
    rw [hJempty, Finset.prod_empty, mul_one]
    have hrk_eq : Module.finrank ℤ M_J = Module.finrank ℤ Λ₀ := by omega
    rw [eq_of_le_of_finrank_eq_of_sat hh hle hrk_eq hsat]
  · let eqvM : Module.Free.ChooseBasisIndex ℤ M_J ≃ Fin I.card :=
      Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b₁', hrk_M])
    let eqvR : Module.Free.ChooseBasisIndex ℤ (LinearMap.range πJ) ≃ Fin k :=
      Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis bQ', hrk_ran])
    let b₁ : Module.Basis (Fin I.card) ℤ M_J := b₁'.reindex eqvM
    let bQ : Module.Basis (Fin k) ℤ (LinearMap.range πJ) := bQ'.reindex eqvR
    let b₂ : Fin k → Λ₀ := fun a ↦ b₂' (eqvR.symm a)
    have hb₂ : ∀ a : Fin k, πJ (b₂ a) = (bQ a : J → ℤ) := fun a ↦ by
      simpa [b₂, bQ] using hb₂' (eqvR.symm a)
    let b₀ : Module.Basis (Fin I.card ⊕ Fin k) ℤ Λ₀ :=
      b₀'.reindex (Equiv.sumCongr eqvM eqvR)
    let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := latSpan h M_J
    let _ : W₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W₁
    have hW₁_eq : Submodule.span ℝ (Set.range fun i : Fin I.card ↦
        weightedEmbed h (b₁ i : Fin n → ℤ)) = W₁ :=
      latSpan_eq_span_basis hh M_J b₁
    let z : Fin k → EuclideanSpace ℝ (Fin n) := fun a ↦
      weightedEmbed h (b₂ a : Fin n → ℤ) -
        W₁.starProjection (weightedEmbed h (b₂ a : Fin n → ℤ))
    have hgram0_eq : (fun s : Fin I.card ⊕ Fin k ↦ weightedEmbed h (b₀ s : Fin n → ℤ)) =
        Sum.elim (fun i : Fin I.card ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
          (fun a : Fin k ↦ weightedEmbed h (b₂ a : Fin n → ℤ)) := by
      ext s j
      cases s with
      | inl i => simp [b₀, b₀', f₀', b₁]
      | inr a => simp [b₀, b₀', f₀', b₂]
    have hli_elim : LinearIndependent ℝ
        (Sum.elim (fun i : Fin I.card ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
          (fun a : Fin k ↦ weightedEmbed h (b₂ a : Fin n → ℤ))) := by
      rw [← hgram0_eq]
      exact linearIndependent_weightedEmbed hh
        (b₀.linearIndependent.map' Λ₀.subtype Λ₀.ker_subtype)
    have hfac := det_gram_sumElim_eq_mul
      (fun i : Fin I.card ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
      (fun a : Fin k ↦ weightedEmbed h (b₂ a : Fin n → ℤ)) hli_elim
    rw [hW₁_eq] at hfac
    have hsq0 : latCovolume h Λ₀ ^ 2 =
        (Matrix.gram ℝ (fun s : Fin I.card ⊕ Fin k ↦
          weightedEmbed h (b₀ s : Fin n → ℤ))).det :=
      latCovolume_sq_eq_det_gram hh Λ₀ b₀
    have hsq1 : latCovolume h M_J ^ 2 =
        (Matrix.gram ℝ (fun i : Fin I.card ↦ weightedEmbed h (b₁ i : Fin n → ℤ))).det :=
      latCovolume_sq_eq_det_gram hh M_J b₁
    rw [hgram0_eq] at hsq0
    have hcov_sq : latCovolume h Λ₀ ^ 2 = latCovolume h M_J ^ 2 * (Matrix.gram ℝ z).det := by
      change (Matrix.gram ℝ (Sum.elim _ _)).det =
        (Matrix.gram ℝ (fun i : Fin I.card ↦ weightedEmbed h (b₁ i : Fin n → ℤ))).det *
          (Matrix.gram ℝ z).det at hfac
      rwa [← hsq0, ← hsq1] at hfac
    let eqvJ : Fin k ≃ J := (Fintype.equivOfCardEq (by simp [k])).symm
    let g : Fin k → EuclideanSpace ℝ (Fin n) := fun b ↦
      (1 / h (eqvJ b).val) • EuclideanSpace.single (eqvJ b).val (1 : ℝ)
    have hg_orth : ∀ b : Fin k, g b ∈ W₁ᗮ := by
      intro b
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [← hW₁_eq] at hw
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [inner_add_left, hx₁, hx₂, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
      rcases hy with ⟨i, rfl⟩
      rw [inner_smul_right, EuclideanSpace.inner_single_right, weightedEmbed_apply]
      have hx0 : (b₁ i : Fin n → ℤ) (eqvJ b).val = 0 :=
          (b₁ i).property.2 (eqvJ b).val (eqvJ b).property
      simp [hx0]
    let Zint : Matrix (Fin k) (Fin k) ℤ := fun a b ↦ (b₂ a : Fin n → ℤ) (eqvJ b).val
    have hinner_zg : ∀ a b : Fin k, @inner ℝ _ _ (z a) (g b) = (Zint a b : ℝ) := by
      intro a b
      have horth : @inner ℝ _ _ (W₁.starProjection (weightedEmbed h (b₂ a : Fin n → ℤ)) :
          EuclideanSpace ℝ (Fin n)) (g b) = 0 :=
        (Submodule.mem_orthogonal W₁ (g b)).mp (hg_orth b) _ (Submodule.coe_mem _)
      dsimp only [z]
      rw [inner_sub_left, horth, sub_zero]
      simp only [g, inner_smul_right, EuclideanSpace.inner_single_right, weightedEmbed_apply,
        one_mul, conj_trivial]
      have hpos : h (eqvJ b).val ≠ 0 := (hh _).ne'
      field_simp [hpos]
      rfl
    have hZdet_ne : Zint.det ≠ 0 := by
      intro h0
      let Zq : Matrix (Fin k) (Fin k) ℚ := (Int.castRingHom ℚ).mapMatrix Zint
      have hZq0 : Zq.det = 0 := by rw [← RingHom.map_det, h0, map_zero]
      obtain ⟨c, hc_ne, hcsum⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hZq0
      let denom : ℕ := ∏ a : Fin k, (c a).den
      have hdenom_pos : 0 < denom := Finset.prod_pos fun a _ ↦ (c a).pos
      let ci : Fin k → ℤ := fun a ↦ (c a * (denom : ℚ)).num
      have hci_eq : ∀ a, (ci a : ℚ) = c a * (denom : ℚ) := fun a ↦ by
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun a : Fin k ↦ (c a).den) (Finset.mem_univ a)
        have hq' : c a * (denom : ℚ) = ((c a).num * (q : ℤ) : ℤ) := by
          dsimp only [denom]
          rw [hq, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; ring
        dsimp only [ci]; rw [hq', Rat.num_intCast]
      have hsum_bQ : ∑ a : Fin k, ci a • bQ a = 0 := by
        apply Subtype.ext
        ext j
        have hq0 : ((∑ a : Fin k, ci a * (b₂ a : Fin n → ℤ) j.val : ℤ) : ℚ) = 0 := by
          have hj' : ∑ a : Fin k, c a * ((b₂ a : Fin n → ℤ) j.val : ℚ) = 0 := by
            have hj := congrFun hcsum (eqvJ.symm j)
            rw [Pi.zero_apply] at hj
            rw [← hj]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            change c a * ((b₂ a : Fin n → ℤ) j.val : ℚ) =
              c a * ((b₂ a : Fin n → ℤ) (eqvJ (eqvJ.symm j)).val : ℚ)
            rw [Equiv.apply_symm_apply]
          calc ((∑ a : Fin k, ci a * (b₂ a : Fin n → ℤ) j.val : ℤ) : ℚ)
              = ∑ a : Fin k, (ci a : ℚ) * ((b₂ a : Fin n → ℤ) j.val : ℚ) := by
                  simp only [Int.cast_sum, Int.cast_mul]
            _ = (denom : ℚ) * ∑ a : Fin k, c a * ((b₂ a : Fin n → ℤ) j.val : ℚ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ ↦ by rw [hci_eq a]; ring
            _ = 0 := by rw [hj', mul_zero]
        have hz0 : ∑ a : Fin k, ci a * (b₂ a : Fin n → ℤ) j.val = 0 := by exact_mod_cast hq0
        simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, ← hb₂, πJ, LinearMap.coe_mk,
          AddHom.coe_mk] using hz0
      have hci0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent ci hsum_bQ
      apply hc_ne
      ext a
      have h1 : (ci a : ℚ) = 0 := by rw [hci0 a]; simp
      rw [hci_eq a] at h1
      exact (mul_eq_zero.mp h1).resolve_right (Nat.cast_ne_zero.mpr hdenom_pos.ne')
    let Wz : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range z)
    have hdetz_pos : 0 < (Matrix.gram ℝ z).det := by
      have hpos0 := pow_pos (latCovolume_pos hh Λ₀) 2
      have hpos1 := pow_pos (latCovolume_pos hh M_J) 2
      nlinarith [hcov_sq]
    have hli_z : LinearIndependent ℝ z :=
      Matrix.det_gram_ne_zero_iff_linearIndependent.mp hdetz_pos.ne'
    have hdim_Wz : Module.finrank ℝ Wz = k := by
      rw [finrank_span_eq_card hli_z, Fintype.card_fin]
    let _ : Wz.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Wz
    let ob : OrthonormalBasis (Fin k) ℝ Wz := stdOrthonormalBasis ℝ Wz |>.reindex (finCongr hdim_Wz)
    let A : Matrix (Fin k) (Fin k) ℝ := fun a l ↦
      @inner ℝ _ _ (z a) (ob l : EuclideanSpace ℝ (Fin n))
    let B : Matrix (Fin k) (Fin k) ℝ := fun l b ↦
      @inner ℝ _ _ (ob l : EuclideanSpace ℝ (Fin n)) (g b)
    have hAB : A * B = (Int.castRingHom ℝ).mapMatrix Zint := by
      ext a b
      rw [Matrix.mul_apply]
      change ∑ l, A a l * B l b = (Zint a b : ℝ)
      rw [← hinner_zg a b]
      have hza : z a ∈ Wz := Submodule.subset_span ⟨a, rfl⟩
      have hexp := ob.sum_repr' ⟨z a, hza⟩
      have hval : z a = ∑ l : Fin k, @inner ℝ _ _ (ob l : EuclideanSpace ℝ (Fin n)) (z a) •
          (ob l : EuclideanSpace ℝ (Fin n)) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val hexp).symm
      conv_rhs => rw [hval, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_smul_left]
      dsimp only [A, B]
      rw [real_inner_comm (z a) (ob l : EuclideanSpace ℝ (Fin n))]
    have hAAt : A * Aᵀ = Matrix.gram ℝ z := by
      ext a₁ a₂
      rw [Matrix.mul_apply, Matrix.gram_apply]
      have hz1 : z a₁ ∈ Wz := Submodule.subset_span ⟨a₁, rfl⟩
      have hval : z a₁ = ∑ l : Fin k, @inner ℝ _ _ (ob l : EuclideanSpace ℝ (Fin n)) (z a₁) •
          (ob l : EuclideanSpace ℝ (Fin n)) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using
          (congrArg Subtype.val (ob.sum_repr' ⟨z a₁, hz1⟩)).symm
      conv_rhs => rw [hval, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_smul_left, Matrix.transpose_apply]
      dsimp only [A]
      rw [real_inner_comm (z a₁) (ob l : EuclideanSpace ℝ (Fin n)),
        real_inner_comm (z a₂) (ob l : EuclideanSpace ℝ (Fin n))]
    let gp : Fin k → EuclideanSpace ℝ (Fin n) := fun b ↦ (Wz.starProjection (g b) : _)
    have hBtB : Bᵀ * B = Matrix.gram ℝ gp := by
      ext b₁ b₂
      rw [Matrix.mul_apply, Matrix.gram_apply]
      have hval : gp b₁ = ∑ l : Fin k, @inner ℝ _ _ (ob l : EuclideanSpace ℝ (Fin n)) (gp b₁) •
          (ob l : EuclideanSpace ℝ (Fin n)) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using
          (congrArg Subtype.val
            (ob.sum_repr' ⟨gp b₁, Submodule.starProjection_apply_mem Wz (g b₁)⟩)).symm
      have hproj_inn : ∀ (l b : Fin k),
          @inner ℝ _ _ (ob l : EuclideanSpace ℝ (Fin n)) (gp b) =
            @inner ℝ _ _ (ob l : EuclideanSpace ℝ (Fin n)) (g b) := fun l b ↦ by
        have horth := (Submodule.mem_orthogonal Wz _).mp
          (Submodule.sub_starProjection_mem_orthogonal (g b)) (ob l : EuclideanSpace ℝ (Fin n))
          (ob l).property
        rw [inner_sub_right] at horth
        linarith
      conv_rhs => rw [hval, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_smul_left, hproj_inn l b₁, hproj_inn l b₂]
      rfl
    have hZdet_sq : (1 : ℝ) ≤ ((Zint.det : ℝ)) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |Zint.det| := Int.one_le_abs hZdet_ne
      have h1r : (1 : ℝ) ≤ |(Zint.det : ℝ)| := by exact_mod_cast h1
      nlinarith [sq_abs (Zint.det : ℝ)]
    have hdet_eq : ((Zint.det : ℝ)) ^ 2 = (Matrix.gram ℝ z).det * (Matrix.gram ℝ gp).det := by
      have h1 : (A * B).det = (Zint.det : ℝ) := by
        rw [hAB, ← RingHom.map_det]; rfl
      have h2 : (A * Aᵀ).det = A.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
      have h3 : (Bᵀ * B).det = B.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
      rw [← h1, Matrix.det_mul, mul_pow, ← h2, ← h3, hAAt, hBtB]
    have hhad : (Matrix.gram ℝ gp).det ≤ ∏ b : Fin k, ‖gp b‖ ^ 2 := by
      simpa using Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) gp
    have hnorm_gp : ∀ b : Fin k, ‖gp b‖ ≤ 1 / h (eqvJ b).val := fun b ↦ by
      have h1 : ‖gp b‖ ≤ ‖g b‖ := Submodule.norm_starProjection_apply_le Wz (g b)
      have h2 : ‖g b‖ = 1 / h (eqvJ b).val := by
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (one_div_nonneg.mpr (hh _).le)]
      rwa [h2] at h1
    have hprod_gp : ∏ b : Fin k, ‖gp b‖ ^ 2 ≤ ∏ b : Fin k, (1 / h (eqvJ b).val) ^ 2 := by
      gcongr with b
      exact hnorm_gp b
    have hprod_h : (∏ b : Fin k, (1 / h (eqvJ b).val) ^ 2) = 1 / (∏ j ∈ J, h j) ^ 2 := by
      conv_lhs => rw [Finset.prod_pow]
      have heq : ∏ b : Fin k, (1 / h (eqvJ b).val) = 1 / ∏ j ∈ J, h j := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
        congr 1
        rw [← Finset.prod_attach J h]
        exact Fintype.prod_equiv eqvJ (fun b ↦ h (eqvJ b).val) (fun j ↦ h j.val) (fun _ ↦ rfl)
      rw [heq, one_div_pow]
    have hdetz_ge : (∏ j ∈ J, h j) ^ 2 ≤ (Matrix.gram ℝ z).det := by
      have hprod_pos : 0 < (∏ j ∈ J, h j) ^ 2 :=
        pow_pos (Finset.prod_pos fun j _ ↦ hh j) 2
      have hchain : (1 : ℝ) ≤ (Matrix.gram ℝ z).det * (1 / (∏ j ∈ J, h j) ^ 2) := by
        calc (1 : ℝ) ≤ ((Zint.det : ℝ)) ^ 2 := hZdet_sq
          _ = (Matrix.gram ℝ z).det * (Matrix.gram ℝ gp).det := hdet_eq
          _ ≤ (Matrix.gram ℝ z).det * ∏ b : Fin k, ‖gp b‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hhad hdetz_pos.le
          _ ≤ (Matrix.gram ℝ z).det * (1 / (∏ j ∈ J, h j) ^ 2) := by
                rw [← hprod_h]
                exact mul_le_mul_of_nonneg_left hprod_gp hdetz_pos.le
      rw [mul_one_div, one_le_div hprod_pos] at hchain
      exact hchain
    have hsq_le : (latCovolume h M_J * ∏ j ∈ J, h j) ^ 2 ≤ latCovolume h Λ₀ ^ 2 := by
      rw [mul_pow, hcov_sq]
      exact mul_le_mul_of_nonneg_left hdetz_ge (sq_nonneg _)
    nlinarith [latCovolume_pos hh M_J, latCovolume_pos hh Λ₀,
      Finset.prod_pos (fun j (_ : j ∈ J) ↦ hh j)]

end HadamardAndCoordSlice

end NumberField.YuPadic
