module

public import PaperLib.Optimization.Complementarity.ExtendedHLCPFiniteness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Unique Solvability Characterization of Column `W` for EHLCP

This module proves Sznajder and Gowda's (1995) global unique solvability characterization for
the extended horizontal linear complementarity problem (`EHLCP`): a matrix tuple
`C : Fin (m + 2) → Matrix ι ι ℝ` has the column `W`-property (`Complementarity.HasColumnW C`) if
and only if `EHLCP(C, d, q)` has a unique solution for every right-hand side `q : ι → ℝ` and
every positive threshold tuple `d > 0`, completing the four-way equivalence
`Complementarity.hasColumnW_tfae`.

## Main declarations

- `Complementarity.HasColumnW.eq_of_isEHLCPSolution`: uniqueness of EHLCP solutions under
  `HasColumnW`.
- `Complementarity.HasColumnW.subsingleton_ehlcpSolSet`: subsingleton solution set under
  `HasColumnW`.
- `Complementarity.HasColumnW.exists_isEHLCPSolution`: existence of an EHLCP solution under
  `HasColumnW` via piecewise-linear complementarity chain parameterization.
- `Complementarity.HasColumnW.existsUnique_isEHLCPSolution`: unique solvability under `HasColumnW`.
- `Complementarity.hasColumnW_iff_forall_existsUnique_isEHLCPSolution`: equivalence between
  `HasColumnW C` and global unique solvability of `EHLCP(C, d, q)`.
- `Complementarity.hasColumnW_tfae`: four-way `List.TFAE` equivalence characterizing `HasColumnW`.

## References

* Punit Kumar Yadav, K. Palpandi, *On Column sufficiency and Extended Horizontal Linear
  Complementarity Problem*, arXiv:2504.20377 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped BigOperators Matrix Topology

namespace Complementarity

/-! ### Shared EHLCP Bounds and Cell Helpers -/

private lemma ehlcp_apply_succ_le_d {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {x : Fin (m + 2) → ι → ℝ} (hx : IsEHLCPSolution C d q x) (j : Fin m) (r : ι) :
    x j.castSucc.succ r ≤ d j r := by
  have hstep :=
    (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((isEHLCPSolution_iff.mp hx).2.2 j)).1 r
  simp only [Pi.zero_apply, Pi.sub_apply] at hstep
  linarith

private lemma ehlcp_apply_succ_eq_zero_of_lt {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {y : Fin (m + 2) → ι → ℝ} (hd : ∀ j r, 0 < d j r) (hy : IsEHLCPSolution C d q y)
    {i₀ : Fin m} {r : ι} (hlt : y i₀.castSucc.succ r < d i₀ r) :
    ∀ j : Fin (m + 1), i₀.castSucc < j → y j.succ r = 0 := by
  have hystep := (isEHLCPSolution_iff.mp hy).2.2
  intro j
  induction j using Fin.induction with
  | zero => intro hlt0; exact absurd hlt0 (Fin.not_lt_zero _)
  | succ j' ih =>
    intro hij
    have hmul : (d j' r - y j'.castSucc.succ r) * y j'.succ.succ r = 0 :=
      congr_fun (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hystep j')).2.2 r
    have hle : i₀ ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hij)
    rcases eq_or_lt_of_le hle with rfl | hlt_j'
    · exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlt.ne')
    · have hy0 : y j'.castSucc.succ r = 0 := ih (Fin.castSucc_lt_castSucc_iff.mpr hlt_j')
      rw [hy0, sub_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (hd j' r).ne'

private noncomputable def ehlcpCellOffset {m : ℕ} {ι : Type*} (d : Fin m → ι → ℝ)
    (σ : ι → Fin (m + 2)) (i : Fin (m + 2)) (r : ι) : ℝ :=
  if h : 0 < i.val ∧ i.val < (σ r).val then d ⟨i.val - 1, by omega⟩ r else 0

private lemma ehlcpCellOffset_zero {m : ℕ} {ι : Type*} (d : Fin m → ι → ℝ)
    (σ : ι → Fin (m + 2)) (r : ι) : ehlcpCellOffset d σ 0 r = 0 := by
  simp [ehlcpCellOffset]

private lemma ehlcpCellOffset_eq_zero_of_ge {m : ℕ} {ι : Type*} (d : Fin m → ι → ℝ)
    (σ : ι → Fin (m + 2)) {i : Fin (m + 2)} {r : ι} (hge : (σ r).val ≤ i.val) :
    ehlcpCellOffset d σ i r = 0 := by
  simp [ehlcpCellOffset, not_lt.mpr hge]

private lemma ehlcpCellOffset_succ_lt {m : ℕ} {ι : Type*} (d : Fin m → ι → ℝ)
    (σ : ι → Fin (m + 2)) {j : Fin m} {r : ι} (hlt : j.castSucc.succ < σ r) :
    ehlcpCellOffset d σ j.castSucc.succ r = d j r := by
  have hcond : 0 < (j.castSucc.succ : Fin (m + 2)).val ∧
      (j.castSucc.succ : Fin (m + 2)).val < (σ r).val := ⟨by simp, hlt⟩
  unfold ehlcpCellOffset
  split_ifs with h
  · rfl
  · exact absurd hcond h

private lemma ehlcp_cell_point_comp {m : ℕ} {ι : Type*}
    (σ : ι → Fin (m + 2)) {d : Fin m → ι → ℝ} {a : Fin (m + 2) → ι → ℝ}
    (hd_pos : ∀ j r, 0 < d j r) (ha_nn : ∀ r, 0 ≤ a (σ r) r)
    (ha_le : ∀ (j : Fin m) (r : ι), σ r = j.castSucc.succ → a (σ r) r ≤ d j r) (r : ι) :
    let x : Fin (m + 2) → ℝ := fun i ↦ ehlcpCellOffset d σ i r + if i = σ r then a i r else 0
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 * x 1 = 0 ∧
      ∀ j : Fin m, 0 ≤ d j r - x j.castSucc.succ ∧ 0 ≤ x j.succ.succ ∧
        (d j r - x j.castSucc.succ) * x j.succ.succ = 0 := by
  intro x
  have h01 : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 * x 1 = 0 := by
    by_cases hσ0 : σ r = 0
    · have hcel : ehlcpCellOffset d σ 1 r = 0 :=
        ehlcpCellOffset_eq_zero_of_ge d σ (by rw [hσ0]; exact Fin.zero_le _)
      have hx0 : 0 ≤ x 0 := by simpa [x, ehlcpCellOffset_zero, hσ0] using ha_nn r
      have hx1 : x 1 = 0 := by simp [x, hσ0, hcel]
      exact ⟨hx0, hx1.ge, by simp [hx1]⟩
    · have hx0 : x 0 = 0 := by simp [x, ehlcpCellOffset_zero, Ne.symm hσ0]
      have hx1 : 0 ≤ x 1 := by
        by_cases hσ1 : σ r = 1
        · have hcel : ehlcpCellOffset d σ 1 r = 0 :=
            ehlcpCellOffset_eq_zero_of_ge d σ (by rw [hσ1])
          change 0 ≤ ehlcpCellOffset d σ 1 r + if 1 = σ r then a 1 r else 0
          rw [hcel, zero_add]
          split_ifs with h
          · exact hσ1 ▸ ha_nn r
          · exact absurd hσ1.symm h
        · rcases m with _ | m'
          · exfalso
            rcases Fin.eq_zero_or_eq_succ (σ r) with h0 | ⟨s, hs⟩
            · exact hσ0 h0
            · exact hσ1 (by rw [hs, Fin.eq_zero s]; rfl)
          · have h1_eq : (0 : Fin (m' + 1)).castSucc.succ = (1 : Fin (m' + 3)) := rfl
            have h1_lt : (0 : Fin (m' + 1)).castSucc.succ < σ r := by
              have hval_ne0 : (σ r).val ≠ 0 := fun h ↦ hσ0 (Fin.ext h)
              have h1v : (1 : Fin (m' + 3)).val = 1 := rfl
              have hval_ne1 : (σ r).val ≠ 1 := fun h ↦ hσ1 (Fin.ext (h.trans h1v.symm))
              rw [h1_eq]
              exact Fin.lt_def.mpr (by rw [h1v]; omega)
            have hcel : ehlcpCellOffset d σ 1 r = d 0 r := by
              rw [← h1_eq]; exact ehlcpCellOffset_succ_lt d σ h1_lt
            change 0 ≤ ehlcpCellOffset d σ 1 r + if 1 = σ r then a 1 r else 0
            rw [hcel]
            split_ifs with h
            · exact absurd h.symm hσ1
            · rw [add_zero]; exact (hd_pos 0 r).le
      exact ⟨hx0.ge, hx1, by simp [hx0]⟩
  refine ⟨h01.1, h01.2.1, h01.2.2, fun j ↦ ?_⟩
  rcases Nat.lt_trichotomy (σ r).val (j.val + 1) with hlt | heq | hgt
  · have hne1 : j.castSucc.succ ≠ σ r := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    have hne2 : j.succ.succ ≠ σ r := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    have hcel1 : ehlcpCellOffset d σ j.castSucc.succ r = 0 :=
      ehlcpCellOffset_eq_zero_of_ge d σ (by change (σ r).val ≤ j.val + 1; omega)
    have hxa : x j.castSucc.succ = 0 := by simp [x, hne1, hcel1]
    have hcel2 : ehlcpCellOffset d σ j.succ.succ r = 0 :=
      ehlcpCellOffset_eq_zero_of_ge d σ (by change (σ r).val ≤ j.val + 2; omega)
    have hxb : x j.succ.succ = 0 := by simp [x, hne2, hcel2]
    exact ⟨by simpa [hxa] using (hd_pos j r).le, hxb.ge, by simp [hxb]⟩
  · have hσ_eq : σ r = j.castSucc.succ := Fin.ext (by simp [heq])
    have hcel1 : ehlcpCellOffset d σ j.castSucc.succ r = 0 :=
      ehlcpCellOffset_eq_zero_of_ge d σ (by rw [hσ_eq])
    have hxa : x j.castSucc.succ = a (σ r) r := by
      change ehlcpCellOffset d σ j.castSucc.succ r +
        (if j.castSucc.succ = σ r then a j.castSucc.succ r else 0) = a (σ r) r
      rw [hcel1, zero_add]
      split_ifs with h
      · rw [hσ_eq]
      · exact absurd hσ_eq.symm h
    have hne2 : j.succ.succ ≠ σ r := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    have hcel2 : ehlcpCellOffset d σ j.succ.succ r = 0 :=
      ehlcpCellOffset_eq_zero_of_ge d σ (by change (σ r).val ≤ j.val + 2; omega)
    have hxb : x j.succ.succ = 0 := by simp [x, hne2, hcel2]
    exact ⟨sub_nonneg.mpr (hxa ▸ ha_le j r hσ_eq), hxb.ge, by simp [hxb]⟩
  · have hne1 : j.castSucc.succ ≠ σ r := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    have hlt1 : j.castSucc.succ < σ r := by change j.val + 1 < (σ r).val; exact hgt
    have hxa_eq : x j.castSucc.succ = d j r := by
      simp [x, hne1, ehlcpCellOffset_succ_lt d σ hlt1]
    have hxb_nn : 0 ≤ x j.succ.succ := by
      rcases Nat.eq_or_lt_of_le (show j.val + 2 ≤ (σ r).val by omega) with heq2 | hlt2
      · have hσ_eq : σ r = j.succ.succ := Fin.ext (by simp [heq2])
        have hcel2 : ehlcpCellOffset d σ j.succ.succ r = 0 :=
          ehlcpCellOffset_eq_zero_of_ge d σ (by rw [hσ_eq])
        change 0 ≤ ehlcpCellOffset d σ j.succ.succ r +
          if j.succ.succ = σ r then a j.succ.succ r else 0
        rw [hcel2, zero_add]
        split_ifs with h
        · exact hσ_eq ▸ ha_nn r
        · exact absurd hσ_eq.symm h
      · have hne2 : j.succ.succ ≠ σ r := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv; omega
        have hj1_lt : j.val + 1 < m := by have := (σ r).isLt; omega
        let j' : Fin m := ⟨j.val + 1, hj1_lt⟩
        have hj'_eq : j'.castSucc.succ = j.succ.succ := Fin.ext (by simp [j'])
        have hcel2 : ehlcpCellOffset d σ j.succ.succ r = d j' r := by
          rw [← hj'_eq]
          exact ehlcpCellOffset_succ_lt d σ (by change j.val + 2 < (σ r).val; exact hlt2)
        change 0 ≤ ehlcpCellOffset d σ j.succ.succ r +
          if j.succ.succ = σ r then a j.succ.succ r else 0
        rw [hcel2]
        split_ifs with h
        · exact absurd h hne2
        · rw [add_zero]; exact (hd_pos j' r).le
    exact ⟨by simp [hxa_eq], hxb_nn, by simp [hxa_eq]⟩

private lemma ehlcp_cell_isSolution {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    (σ : ι → Fin (m + 2)) {a : Fin (m + 2) → ι → ℝ}
    (hd_pos : ∀ j r, 0 < d j r) (ha_nn : ∀ r, 0 ≤ a (σ r) r)
    (ha_le : ∀ (j : Fin m) (r : ι), σ r = j.castSucc.succ → a (σ r) r ≤ d j r)
    (x : Fin (m + 2) → ι → ℝ)
    (hx_eq : ∀ i r, x i r = ehlcpCellOffset d σ i r + if i = σ r then a i r else 0)
    (hlin : C 0 *ᵥ x 0 = q + ∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ) :
    IsEHLCPSolution C d q x := by
  rw [isEHLCPSolution_iff]
  refine ⟨hlin, ?_, fun j ↦ ?_⟩
  · rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, funext fun r ↦ ?_⟩
    · simpa [hx_eq] using (ehlcp_cell_point_comp σ hd_pos ha_nn ha_le r).1
    · simpa [hx_eq] using (ehlcp_cell_point_comp σ hd_pos ha_nn ha_le r).2.1
    · simpa [hx_eq] using (ehlcp_cell_point_comp σ hd_pos ha_nn ha_le r).2.2.1
  · rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, funext fun r ↦ ?_⟩
    · simpa [hx_eq] using (ehlcp_cell_point_comp σ hd_pos ha_nn ha_le r).2.2.2 j |>.1
    · simpa [hx_eq] using (ehlcp_cell_point_comp σ hd_pos ha_nn ha_le r).2.2.2 j |>.2.1
    · simpa [hx_eq] using (ehlcp_cell_point_comp σ hd_pos ha_nn ha_le r).2.2.2 j |>.2.2

/-! ### Uniqueness of EHLCP Solutions under Column `W` -/

private lemma mulVec_finset_sum_col {k : ℕ} {ι : Type*} [Fintype ι]
    (A : Fin k → Matrix ι ι ℝ) (y : ι → ℝ) :
    (∑ i : Fin k, A i) *ᵥ y = ∑ i : Fin k, A i *ᵥ y := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma mul_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d y : ι → ℝ) :
    (A * Matrix.diagonal d) *ᵥ y = A *ᵥ (d * y) := by
  rw [← Matrix.mulVec_mulVec]; congr 1; ext r; simp [Matrix.mulVec_diagonal]

private lemma hasColumnW_eq_zero_of_sign {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} (hC : HasColumnW C) {x : Fin (k + 1) → ι → ℝ}
    (hpair : ∀ i j : Fin k, i < j → 0 ≤ x i.succ * x j.succ)
    (hlin : C 0 *ᵥ x 0 = ∑ i : Fin k, C i.succ *ᵥ x i.succ)
    (h0 : ∀ i : Fin k, x 0 * x i.succ ≤ 0) :
    x = 0 := by
  classical
  have hpair_all : ∀ (i j : Fin k) (r : ι), 0 ≤ x i.succ r * x j.succ r := fun i j r ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hpair i j hij r
    · exact mul_self_nonneg (x i.succ r)
    · simpa [mul_comm] using hpair j i hji r
  let y : ι → ℝ := fun r ↦
    if 0 < x 0 r then -1 else if x 0 r < 0 then 1
    else if ∃ i : Fin k, 0 < x i.succ r then 1
    else if ∃ i : Fin k, x i.succ r < 0 then -1 else 0
  let D₀ : ι → ℝ := fun r ↦
    if x 0 r = 0 ∧ ∀ i : Fin k, x i.succ r = 0 then 1 else |x 0 r|
  let D : Fin (k + 1) → ι → ℝ := Fin.cons D₀ (fun i r ↦ |x i.succ r|)
  have hD_nonneg : ∀ m r, 0 ≤ D m r := by
    intro m r
    cases m using Fin.cases with
    | zero => simp only [D, D₀, Fin.cons_zero]; split_ifs <;> positivity
    | succ i => exact abs_nonneg (x i.succ r)
  have hD_pos : ∀ r, 0 < ∑ m : Fin (k + 1), D m r := fun r ↦ by
    by_cases hx0 : x 0 r = 0
    · by_cases hall : ∀ i : Fin k, x i.succ r = 0
      · refine Finset.sum_pos' (fun m _ ↦ hD_nonneg m r) ⟨0, Finset.mem_univ 0, ?_⟩
        simp [D, D₀, hx0, hall]
      · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
        refine Finset.sum_pos' (fun m _ ↦ hD_nonneg m r)
          ⟨i₀.succ, Finset.mem_univ i₀.succ, ?_⟩
        simpa [D] using abs_pos.mpr hi₀
    · refine Finset.sum_pos' (fun m _ ↦ hD_nonneg m r) ⟨0, Finset.mem_univ 0, ?_⟩
      simp [D, D₀, hx0]
  have hx0_eq : x 0 = -(D 0 * y) := by
    ext r; simp only [Pi.neg_apply, Pi.mul_apply, D, D₀, y, Fin.cons_zero]
    rcases lt_trichotomy (x 0 r) 0 with hx0_neg | hx0_zero | hx0_pos
    · have hnot_pos : ¬ (0 < x 0 r) := not_lt.mpr hx0_neg.le
      simp [hx0_neg, hx0_neg.ne, hnot_pos, abs_of_neg hx0_neg]
    · by_cases hall : ∀ i : Fin k, x i.succ r = 0 <;> simp [hx0_zero, hall]
    · simp [hx0_pos, hx0_pos.ne', abs_of_pos hx0_pos]
  have hxi_eq : ∀ i : Fin k, x i.succ = D i.succ * y := fun i ↦ by
    ext r; simp only [Pi.mul_apply, D, y, Fin.cons_succ]
    rcases lt_trichotomy (x 0 r) 0 with hx0_neg | hx0_zero | hx0_pos
    · have hnot_pos : ¬ (0 < x 0 r) := not_lt.mpr hx0_neg.le
      have hxi_nn : 0 ≤ x i.succ r := nonneg_of_mul_nonpos_right (h0 i r) hx0_neg
      simp [hx0_neg, hnot_pos, abs_of_nonneg hxi_nn]
    · simp only [hx0_zero, lt_irrefl, ↓reduceIte]
      by_cases hex_pos : ∃ j : Fin k, 0 < x j.succ r
      · rw [ite_eq_left hex_pos, mul_one]; obtain ⟨j₀, hj₀⟩ := hex_pos
        exact (abs_of_nonneg (nonneg_of_mul_nonneg_right (hpair_all j₀ i r) hj₀)).symm
      · rw [ite_eq_right hex_pos]
        by_cases hex_neg : ∃ j : Fin k, x j.succ r < 0
        · rw [ite_eq_left hex_neg]; push Not at hex_pos; simp [abs_of_nonpos (hex_pos i)]
        · rw [ite_eq_right hex_neg, mul_zero]; push Not at hex_pos hex_neg
          exact le_antisymm (hex_pos i) (hex_neg i)
    · have hxi_np : x i.succ r ≤ 0 := nonpos_of_mul_nonpos_right (h0 i r) hx0_pos
      simp [hx0_pos, abs_of_nonpos hxi_np]
  have hMy : (∑ m : Fin (k + 1), C m * Matrix.diagonal (D m)) *ᵥ y = 0 := by
    rw [mulVec_finset_sum_col, Fin.sum_univ_succ, mul_diagonal_mulVec]
    have h0_term : C 0 *ᵥ (D 0 * y) = -(C 0 *ᵥ x 0) := by
      rw [hx0_eq, Matrix.mulVec_neg, neg_neg]
    have hsucc_sum : (∑ i : Fin k, (C i.succ * Matrix.diagonal (D i.succ)) *ᵥ y) =
        ∑ i : Fin k, C i.succ *ᵥ x i.succ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_diagonal_mulVec, ← hxi_eq i]
    rw [h0_term, hsucc_sum, hlin, neg_add_cancel]
  have hdet_ne := (hasColumnW_iff_forall_det_sum_mul_diagonal_ne_zero.mp hC) D hD_nonneg hD_pos
  have hy0 : y = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet_ne (by simpa using hMy)
  ext m r
  cases m using Fin.cases with
  | zero => simpa [hy0] using congr_fun hx0_eq r
  | succ i => simpa [hy0] using congr_fun (hxi_eq i) r

private lemma ehlcp_sub_succ_mul_nonneg_of_lt {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {u v : Fin (m + 2) → ι → ℝ} (hd : ∀ j r, 0 < d j r)
    (hu : IsEHLCPSolution C d q u) (hv : IsEHLCPSolution C d q v)
    {i j : Fin (m + 1)} (hij : i < j) {r : ι} (hlt : v i.succ r < u i.succ r) :
    0 ≤ (u i.succ r - v i.succ r) * (u j.succ r - v j.succ r) := by
  have hi_lt : i.val < m := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
  let i₀ : Fin m := ⟨i.val, hi_lt⟩
  have hi₀ : i₀.castSucc = i := Fin.ext rfl
  have hv_lt_d : v i₀.castSucc.succ r < d i₀ r := by
    have hud : u i₀.castSucc.succ r ≤ d i₀ r := ehlcp_apply_succ_le_d hu i₀ r
    rw [hi₀] at hud ⊢; exact lt_of_lt_of_le hlt hud
  have hvj0 : v j.succ r = 0 :=
    ehlcp_apply_succ_eq_zero_of_lt hd hv hv_lt_d j (hi₀ ▸ hij)
  have huj_nn : 0 ≤ u j.succ r :=
    (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((hu.inf_eq_zero_forall hd).2 j)).2.1 r
  rw [hvj0, sub_zero]
  exact mul_nonneg (sub_nonneg.mpr hlt.le) huj_nn

private lemma ehlcp_sub_succ_mul_sub_succ_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {x y : Fin (m + 2) → ι → ℝ} (hd : ∀ j r, 0 < d j r)
    (hx : IsEHLCPSolution C d q x) (hy : IsEHLCPSolution C d q y)
    {i j : Fin (m + 1)} (hij : i < j) :
    0 ≤ (x i.succ - y i.succ) * (x j.succ - y j.succ) := by
  intro r
  simp only [Pi.zero_apply, Pi.mul_apply, Pi.sub_apply]
  rcases lt_trichotomy (x i.succ r) (y i.succ r) with hxy | heq | hyx
  · have hsymm := ehlcp_sub_succ_mul_nonneg_of_lt hd hy hx hij hxy
    linarith [show (y i.succ r - x i.succ r) * (y j.succ r - x j.succ r) =
      (x i.succ r - y i.succ r) * (x j.succ r - y j.succ r) by ring]
  · simp [heq]
  · exact ehlcp_sub_succ_mul_nonneg_of_lt hd hx hy hij hyx

/-- **Uniqueness of EHLCP solutions under column `W`**: if `HasColumnW C` and `d > 0`, then
`EHLCP(C, d, q)` has at most one solution for every `q`. -/
theorem HasColumnW.eq_of_isEHLCPSolution {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hW : HasColumnW C) {d : Fin m → ι → ℝ}
    (hd : ∀ j r, 0 < d j r) {q : ι → ℝ} {x y : Fin (m + 2) → ι → ℝ}
    (hx : IsEHLCPSolution C d q x) (hy : IsEHLCPSolution C d q y) : x = y := by
  obtain ⟨hx_lin, hx_all⟩ := hx.inf_eq_zero_forall hd
  obtain ⟨hy_lin, hy_all⟩ := hy.inf_eq_zero_forall hd
  have hx0_nn : 0 ≤ x 0 := (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hx_all 0)).1
  have hy0_nn : 0 ≤ y 0 := (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_all 0)).1
  have hx_succ_nn : ∀ i : Fin (m + 1), 0 ≤ x i.succ :=
    fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hx_all i)).2.1
  have hy_succ_nn : ∀ i : Fin (m + 1), 0 ≤ y i.succ :=
    fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_all i)).2.1
  have hx0_mul : ∀ i : Fin (m + 1), x 0 * x i.succ = 0 :=
    fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hx_all i)).2.2
  have hy0_mul : ∀ i : Fin (m + 1), y 0 * y i.succ = 0 :=
    fun i ↦ (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hy_all i)).2.2
  have hlin_sub : C 0 *ᵥ (x 0 - y 0) = ∑ i : Fin (m + 1), C i.succ *ᵥ (x i.succ - y i.succ) := by
    rw [Matrix.mulVec_sub, hx_lin, hy_lin, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_sub (C i.succ) (x i.succ) (y i.succ)).symm
  have h0_sub : ∀ i : Fin (m + 1), (x 0 - y 0) * (x i.succ - y i.succ) ≤ 0 := by
    intro i r
    have hxr : x 0 r * x i.succ r = 0 := congr_fun (hx0_mul i) r
    have hyr : y 0 r * y i.succ r = 0 := congr_fun (hy0_mul i) r
    have h1 : 0 ≤ x 0 r * y i.succ r := mul_nonneg (hx0_nn r) (hy_succ_nn i r)
    have h2 : 0 ≤ y 0 r * x i.succ r := mul_nonneg (hy0_nn r) (hx_succ_nn i r)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
    linarith [show (x 0 r - y 0 r) * (x i.succ r - y i.succ r) =
      x 0 r * x i.succ r + y 0 r * y i.succ r - x 0 r * y i.succ r - y 0 r * x i.succ r by ring]
  exact sub_eq_zero.mp (hasColumnW_eq_zero_of_sign hW
    (fun i j hij ↦ ehlcp_sub_succ_mul_sub_succ_nonneg hd hx hy hij) hlin_sub h0_sub)

/-- Under `HasColumnW C` and `d > 0`, `ehlcpSolSet C d q` is a subsingleton for every `q`. -/
theorem HasColumnW.subsingleton_ehlcpSolSet {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hW : HasColumnW C) {d : Fin m → ι → ℝ}
    (hd : ∀ j r, 0 < d j r) (q : ι → ℝ) :
    (ehlcpSolSet C d q).Subsingleton :=
  fun _ hx _ hy ↦ hW.eq_of_isEHLCPSolution hd hx hy

/-! ### Existence of EHLCP Solutions via Piecewise-Linear Chain Parameterization -/

private def ehlcpBreaks {m : ℕ} (d : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  ∑ j : Fin m, if j.val < i.val then d j else 0

private lemma ehlcpBreaks_zero {m : ℕ} (d : Fin m → ℝ) : ehlcpBreaks d 0 = 0 := by
  simp [ehlcpBreaks]

private lemma ehlcpBreaks_succ {m : ℕ} (d : Fin m → ℝ) (j : Fin m) :
    ehlcpBreaks d j.succ = ehlcpBreaks d j.castSucc + d j := by
  simp only [ehlcpBreaks, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [lt_add_one, ↓reduceIte, lt_irrefl, zero_add]
  rw [add_comm (d j)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k ≠ j := (Finset.mem_erase.mp hk).1
  by_cases hlt : k.val < j.val
  · simp [hlt, Nat.lt_succ_of_lt hlt]
  · have hnot : ¬ (k.val < j.val + 1) := fun hlt' ↦ hne (Fin.ext (by omega))
    simp [hlt, hnot]

private lemma ehlcpBreaks_le_of_nonneg {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {a b : Fin (m + 1)} (hab : a ≤ b) : ehlcpBreaks d a ≤ ehlcpBreaks d b := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hka : k.val < a.val
  · have hkb : k.val < b.val := lt_of_lt_of_le hka hab
    simp [hka, hkb]
  · by_cases hkb : k.val < b.val <;> simp [hka, hkb, hd k]

private noncomputable def ehlcpChain {m : ℕ} (d : Fin m → ℝ) (u : ℝ) (i : Fin (m + 2)) : ℝ :=
  Fin.cases (max (-u) 0)
    (fun s : Fin (m + 1) ↦
      if h : s.val < m then
        let j : Fin m := ⟨s.val, h⟩
        min (max u 0) (ehlcpBreaks d j.succ) - min (max u 0) (ehlcpBreaks d j.castSucc)
      else max u 0 - min (max u 0) (ehlcpBreaks d (Fin.last m)))
    i

private lemma ehlcpChain_zero {m : ℕ} (d : Fin m → ℝ) (u : ℝ) :
    ehlcpChain d u 0 = max (-u) 0 := by simp [ehlcpChain]

private lemma ehlcpChain_castSucc_succ {m : ℕ} (d : Fin m → ℝ) (u : ℝ) (j : Fin m) :
    ehlcpChain d u j.castSucc.succ =
      min (max u 0) (ehlcpBreaks d j.succ) - min (max u 0) (ehlcpBreaks d j.castSucc) := by
  simp only [ehlcpChain, Fin.cases_succ, Fin.val_castSucc, j.isLt, ↓reduceDIte]

private lemma ehlcpChain_last {m : ℕ} (d : Fin m → ℝ) (u : ℝ) :
    ehlcpChain d u (Fin.last (m + 1)) =
      max u 0 - min (max u 0) (ehlcpBreaks d (Fin.last m)) := by
  have hlast : Fin.last (m + 1) = (Fin.last m).succ := by ext; simp
  rw [hlast, ehlcpChain, Fin.cases_succ]
  simp

private lemma ehlcpChain_nonneg {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    (u : ℝ) (i : Fin (m + 2)) : 0 ≤ ehlcpChain d u i := by
  cases i using Fin.cases with
  | zero => simp [ehlcpChain]
  | succ s =>
    by_cases h : s.val < m
    · let j : Fin m := ⟨s.val, h⟩
      have hj : s = j.castSucc := Fin.ext rfl
      rw [hj, ehlcpChain_castSucc_succ]
      exact sub_nonneg.mpr (min_le_min_left _
        (ehlcpBreaks_le_of_nonneg hd (Fin.le_of_lt Fin.castSucc_lt_succ)))
    · have hs : s = Fin.last m := Fin.ext (by have := s.isLt; simp; omega)
      have hsucc : s.succ = Fin.last (m + 1) := Fin.ext (by simp [hs])
      rw [hsucc, ehlcpChain_last]
      exact sub_nonneg.mpr (min_le_left _ _)

private lemma ehlcpChain_sum_succ {m : ℕ} (d : Fin m → ℝ) (u : ℝ) :
    (∑ s : Fin (m + 1), ehlcpChain d u s.succ) = max u 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp
  rw [hlast, ehlcpChain_last]
  have htel : ∀ k : ℕ, ∀ (hk : k ≤ m),
      (∑ j : Fin k, (min (max u 0) (ehlcpBreaks d ⟨j.val + 1, by omega⟩) -
        min (max u 0) (ehlcpBreaks d ⟨j.val, by omega⟩))) =
        min (max u 0) (ehlcpBreaks d ⟨k, by omega⟩) -
          min (max u 0) (ehlcpBreaks d 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  have hsum_cast : (∑ j : Fin m, ehlcpChain d u j.castSucc.succ) =
      min (max u 0) (ehlcpBreaks d (Fin.last m)) - min (max u 0) (ehlcpBreaks d 0) := by
    have h1 : (∑ j : Fin m, ehlcpChain d u j.castSucc.succ) =
        ∑ j : Fin m, (min (max u 0) (ehlcpBreaks d ⟨j.val + 1, by omega⟩) -
          min (max u 0) (ehlcpBreaks d ⟨j.val, by omega⟩)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ehlcpChain_castSucc_succ]
      have hs : j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
      have hc : j.castSucc = ⟨j.val, by omega⟩ := Fin.ext rfl
      rw [hs, hc]
    have hlast_m : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext rfl
    rw [h1, htel m le_rfl, ← hlast_m]
  rw [hsum_cast, ehlcpBreaks_zero, min_eq_right (le_max_right u 0), sub_zero]
  ring

private lemma ehlcpChain_signed_sum {m : ℕ} (d : Fin m → ℝ) (u : ℝ) :
    -ehlcpChain d u 0 + ∑ s : Fin (m + 1), ehlcpChain d u s.succ = u := by
  rw [ehlcpChain_zero, ehlcpChain_sum_succ]
  rcases le_total u 0 with hu | hu
  · rw [max_eq_left (neg_nonneg.mpr hu), max_eq_right hu]; ring
  · rw [max_eq_right (neg_nonpos.mpr hu), max_eq_left hu]; ring

private lemma min_sub_min_monotone {a b v₁ v₂ : ℝ} (hab : a ≤ b) (hv : v₁ ≤ v₂) :
    min v₁ b - min v₁ a ≤ min v₂ b - min v₂ a := by
  rcases le_total v₁ a with h1a | ha1 <;> rcases le_total v₁ b with h1b | hb1 <;>
    rcases le_total v₂ a with h2a | ha2 <;> rcases le_total v₂ b with h2b | hb2 <;>
    simp only [min_eq_left, min_eq_right, *] <;> linarith

private lemma id_sub_min_monotone {c v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    v₁ - min v₁ c ≤ v₂ - min v₂ c := by
  rcases le_total v₁ c with h1 | h1 <;> rcases le_total v₂ c with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, *] <;> linarith

private lemma ehlcpChain_zero_antitone {m : ℕ} (d : Fin m → ℝ) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    -ehlcpChain d u₁ 0 ≤ -ehlcpChain d u₂ 0 := by
  rw [ehlcpChain_zero, ehlcpChain_zero]
  exact neg_le_neg (max_le_max (neg_le_neg hu) le_rfl)

private lemma ehlcpChain_succ_monotone {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    (s : Fin (m + 1)) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    ehlcpChain d u₁ s.succ ≤ ehlcpChain d u₂ s.succ := by
  have hmax : max u₁ 0 ≤ max u₂ 0 := max_le_max hu le_rfl
  by_cases h : s.val < m
  · let j : Fin m := ⟨s.val, h⟩
    have hj : s = j.castSucc := Fin.ext rfl
    rw [hj, ehlcpChain_castSucc_succ, ehlcpChain_castSucc_succ]
    exact min_sub_min_monotone
      (ehlcpBreaks_le_of_nonneg hd (Fin.le_of_lt Fin.castSucc_lt_succ)) hmax
  · have hs : s = Fin.last m := Fin.ext (by have := s.isLt; simp; omega)
    have hsucc : s.succ = Fin.last (m + 1) := Fin.ext (by simp [hs])
    rw [hsucc, ehlcpChain_last, ehlcpChain_last]
    exact id_sub_min_monotone hmax

private lemma ehlcpChain_comp_zero_one {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) (u : ℝ) :
    ehlcpChain d u 0 ⊓ ehlcpChain d u 1 = 0 := by
  rcases le_total u 0 with hu | hu
  · have hmax : max u 0 = 0 := max_eq_right hu
    have h1 : ehlcpChain d u 1 = 0 := by
      rcases m with _ | m'
      · have hlast : (1 : Fin 2) = Fin.last 1 := rfl
        have hz : (Fin.last 0 : Fin 1) = 0 := rfl
        rw [hlast, ehlcpChain_last, hmax, hz, ehlcpBreaks_zero, min_self, sub_self]
      · have h0 : (0 : Fin (m' + 1)).castSucc.succ = (1 : Fin (m' + 3)) := rfl
        have hcz : (0 : Fin (m' + 1)).castSucc = 0 := rfl
        have h0_nn : 0 ≤ ehlcpBreaks d (0 : Fin (m' + 1)).succ := by
          rw [← ehlcpBreaks_zero d]
          exact ehlcpBreaks_le_of_nonneg hd (Fin.zero_le _)
        rw [← h0, ehlcpChain_castSucc_succ, hmax, hcz, ehlcpBreaks_zero, min_eq_left h0_nn,
          min_self, sub_self]
    rw [h1]
    exact inf_eq_right.mpr (ehlcpChain_nonneg hd u 0)
  · have h0 : ehlcpChain d u 0 = 0 := by
      rw [ehlcpChain_zero, max_eq_right (neg_nonpos.mpr hu)]
    rw [h0]
    exact inf_eq_left.mpr (ehlcpChain_nonneg hd u 1)

private lemma ehlcpChain_comp_step {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    (u : ℝ) (j : Fin m) :
    (d j - ehlcpChain d u j.castSucc.succ) ⊓ ehlcpChain d u j.succ.succ = 0 := by
  rw [ehlcpChain_castSucc_succ]
  have hle_b : ehlcpBreaks d j.castSucc ≤ ehlcpBreaks d j.succ :=
    ehlcpBreaks_le_of_nonneg hd (Fin.le_of_lt Fin.castSucc_lt_succ)
  have hdiff_nn : 0 ≤ d j - (min (max u 0) (ehlcpBreaks d j.succ) -
      min (max u 0) (ehlcpBreaks d j.castSucc)) := by
    have hsub : min (max u 0) (ehlcpBreaks d j.succ) -
        min (max u 0) (ehlcpBreaks d j.castSucc) ≤ d j := by
      rw [ehlcpBreaks_succ d j]
      rcases le_total (max u 0) (ehlcpBreaks d j.castSucc) with h1 | h1 <;>
        rcases le_total (max u 0) (ehlcpBreaks d j.castSucc + d j) with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, *] <;> linarith [hd j]
    linarith
  rcases le_total (max u 0) (ehlcpBreaks d j.succ) with hle | hlt
  · have hnext0 : ehlcpChain d u j.succ.succ = 0 := by
      by_cases hjm : j.val + 1 < m
      · let j' : Fin m := ⟨j.val + 1, hjm⟩
        have hj' : j'.castSucc.succ = j.succ.succ := Fin.ext (by simp [j'])
        have h1 : max u 0 ≤ ehlcpBreaks d j'.castSucc :=
          hle.trans (ehlcpBreaks_le_of_nonneg hd (by change j.val + 1 ≤ j'.val + 0; simp [j']))
        have h2 : max u 0 ≤ ehlcpBreaks d j'.succ :=
          h1.trans (ehlcpBreaks_le_of_nonneg hd (Fin.le_of_lt Fin.castSucc_lt_succ))
        rw [← hj', ehlcpChain_castSucc_succ, min_eq_left h2, min_eq_left h1, sub_self]
      · have hj_last : j.succ = Fin.last m := Fin.ext (by simp; omega)
        have hsucc_last : j.succ.succ = Fin.last (m + 1) := Fin.ext (by simp [hj_last])
        rw [hsucc_last, ehlcpChain_last, min_eq_left (hj_last ▸ hle), sub_self]
    rw [hnext0]
    exact inf_eq_right.mpr hdiff_nn
  · have h1 : ehlcpBreaks d j.succ ≤ max u 0 := hlt
    have h0 : ehlcpBreaks d j.castSucc ≤ max u 0 := hle_b.trans h1
    rw [min_eq_right h1, min_eq_right h0, ehlcpBreaks_succ, add_sub_cancel_left, sub_self]
    exact inf_eq_left.mpr (ehlcpChain_nonneg hd u j.succ.succ)

private noncomputable def evalChain {m n : ℕ} (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (d : Fin m → Fin n → ℝ) (t : Fin n → ℝ) : Fin n → ℝ :=
  -(fun r ↦ ehlcpChain (fun j ↦ d j r) (t r) 0) +
    ∑ i : Fin (m + 1), M i *ᵥ (fun r ↦ ehlcpChain (fun j ↦ d j r) (t r) i.succ)

private lemma evalChain_sub_eq {m n : ℕ} (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    {d : Fin m → Fin n → ℝ} (hd : ∀ j r, 0 ≤ d j r) (t s : Fin n → ℝ) :
    ∃ D : Fin (m + 2) → Fin n → ℝ,
      (∀ i r, 0 ≤ D i r) ∧ (∀ r, ∑ i : Fin (m + 2), D i r = 1) ∧
      evalChain M d t - evalChain M d s =
        (∑ i : Fin (m + 2), Fin.cons (1 : Matrix (Fin n) (Fin n) ℝ) M i *
          Matrix.diagonal (D i)) *ᵥ (t - s) := by
  classical
  let D : Fin (m + 2) → Fin n → ℝ := fun i r ↦
    if t r = s r then (if i = 0 then 1 else 0)
    else Fin.cases
      ((-ehlcpChain (fun j ↦ d j r) (t r) 0 - (-ehlcpChain (fun j ↦ d j r) (s r) 0)) / (t r - s r))
      (fun a : Fin (m + 1) ↦
        (ehlcpChain (fun j ↦ d j r) (t r) a.succ - ehlcpChain (fun j ↦ d j r) (s r) a.succ) /
          (t r - s r)) i
  refine ⟨D, fun i r ↦ ?_, fun r ↦ ?_, ?_⟩
  · by_cases hts : t r = s r
    · by_cases hi : i = 0 <;> simp [D, hts, hi]
    · simp only [D, hts, ↓reduceIte]
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hts) with hlt | hgt
      · have hle : t r ≤ s r := by linarith
        cases i using Fin.cases with
        | zero =>
          exact div_nonneg_of_nonpos
            (sub_nonpos.mpr (ehlcpChain_zero_antitone (fun j ↦ d j r) hle)) hlt.le
        | succ a =>
          exact div_nonneg_of_nonpos
            (sub_nonpos.mpr (ehlcpChain_succ_monotone (fun j ↦ hd j r) a hle)) hlt.le
      · have hle : s r ≤ t r := by linarith
        cases i using Fin.cases with
        | zero =>
          exact div_nonneg (sub_nonneg.mpr (ehlcpChain_zero_antitone (fun j ↦ d j r) hle)) hgt.le
        | succ a =>
          exact div_nonneg (sub_nonneg.mpr (ehlcpChain_succ_monotone (fun j ↦ hd j r) a hle)) hgt.le
  · by_cases hts : t r = s r
    · simp [D, hts]
    · rw [Fin.sum_univ_succ]
      simp only [D, hts, ↓reduceIte, Fin.cases_zero, Fin.cases_succ, ← Finset.sum_div]
      have hnum : (-ehlcpChain (fun j ↦ d j r) (t r) 0 - (-ehlcpChain (fun j ↦ d j r) (s r) 0)) +
          ∑ a : Fin (m + 1),
            (ehlcpChain (fun j ↦ d j r) (t r) a.succ - ehlcpChain (fun j ↦ d j r) (s r) a.succ) =
          t r - s r := by
        calc (-ehlcpChain (fun j ↦ d j r) (t r) 0 - (-ehlcpChain (fun j ↦ d j r) (s r) 0)) +
              ∑ a : Fin (m + 1),
                (ehlcpChain (fun j ↦ d j r) (t r) a.succ -
                  ehlcpChain (fun j ↦ d j r) (s r) a.succ)
            = (-ehlcpChain (fun j ↦ d j r) (t r) 0 +
                ∑ a : Fin (m + 1), ehlcpChain (fun j ↦ d j r) (t r) a.succ) -
              (-ehlcpChain (fun j ↦ d j r) (s r) 0 +
                ∑ a : Fin (m + 1), ehlcpChain (fun j ↦ d j r) (s r) a.succ) := by
                rw [Finset.sum_sub_distrib]; ring
          _ = t r - s r := by rw [ehlcpChain_signed_sum, ehlcpChain_signed_sum]
      rw [← add_div, hnum, div_self (sub_ne_zero.mpr hts)]
  · have hD0 : ∀ r, D 0 r * (t r - s r) =
        (-ehlcpChain (fun j ↦ d j r) (t r) 0) - (-ehlcpChain (fun j ↦ d j r) (s r) 0) := fun r ↦ by
      by_cases hts : t r = s r
      · simp [hts]
      · simp only [D, hts, ↓reduceIte, Fin.cases_zero]
        exact div_mul_cancel₀ _ (sub_ne_zero.mpr hts)
    have hDs : ∀ a : Fin (m + 1), ∀ r, D a.succ r * (t r - s r) =
        ehlcpChain (fun j ↦ d j r) (t r) a.succ - ehlcpChain (fun j ↦ d j r) (s r) a.succ :=
      fun a r ↦ by
        by_cases hts : t r = s r
        · simp [hts]
        · simp only [D, hts, ↓reduceIte, Fin.cases_succ]
          exact div_mul_cancel₀ _ (sub_ne_zero.mpr hts)
    rw [mulVec_finset_sum_col, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_diagonal_mulVec, Matrix.one_mulVec]
    have h0_vec : D 0 * (t - s) =
        -(fun r ↦ ehlcpChain (fun j ↦ d j r) (t r) 0) -
          -(fun r ↦ ehlcpChain (fun j ↦ d j r) (s r) 0) := funext hD0
    have hs_vec : ∀ a : Fin (m + 1), D a.succ * (t - s) =
        (fun r ↦ ehlcpChain (fun j ↦ d j r) (t r) a.succ) -
          (fun r ↦ ehlcpChain (fun j ↦ d j r) (s r) a.succ) := fun a ↦ funext (hDs a)
    rw [h0_vec]
    simp_rw [hs_vec, Matrix.mulVec_sub, Finset.sum_sub_distrib]
    ext r; simp [evalChain]; ring

private def weightSimplex (m n : ℕ) : Set (Fin (m + 2) → Fin n → ℝ) :=
  {D | (∀ i r, 0 ≤ D i r) ∧ (∀ r, ∑ i : Fin (m + 2), D i r = 1)}

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] (s : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have h : (fun a ↦ ∑ c ∈ insert b s, f c a) = f b + fun a ↦ ∑ c ∈ s, f c a :=
      funext fun a ↦ Finset.sum_insert hbs
    rw [h]; exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma isCompact_weightSimplex (m n : ℕ) : IsCompact (weightSimplex m n) := by
  have hsub : weightSimplex m n ⊆
      Set.pi Set.univ fun _ : Fin (m + 2) ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
    intro D hD i _ r _
    refine ⟨hD.1 i r, ?_⟩
    calc D i r ≤ ∑ i' : Fin (m + 2), D i' r :=
          Finset.single_le_sum (fun i' _ ↦ hD.1 i' r) (Finset.mem_univ i)
      _ = 1 := hD.2 r
  have hcomp : IsCompact
      (Set.pi Set.univ fun _ : Fin (m + 2) ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed1 : IsClosed {D : Fin (m + 2) → Fin n → ℝ | ∀ i r, 0 ≤ D i r} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun r ↦
      isClosed_le continuous_const ((continuous_apply r).comp (continuous_apply i))
  have hclosed2 : IsClosed {D : Fin (m + 2) → Fin n → ℝ | ∀ r, ∑ i : Fin (m + 2), D i r = 1} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_eq ?_ continuous_const
    exact continuous_finset_sum_real Finset.univ fun i _ ↦
      (continuous_apply r).comp (continuous_apply i)
  exact hcomp.of_isClosed_subset (hclosed1.inter hclosed2) hsub

private lemma weightSimplex_nonempty (m n : ℕ) : (weightSimplex m n).Nonempty :=
  ⟨fun i _ ↦ if i = 0 then 1 else 0,
    ⟨fun i _ ↦ by by_cases hi : i = 0 <;> simp [hi], fun r ↦ by simp⟩⟩

private lemma det_sum_diag_pos_of_rep_pos {m n : ℕ}
    (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hrep : ∀ σ : Fin n → Fin (m + 2), 0 < (columnRepresentative (Fin.cons 1 M) σ).det)
    {D : Fin (m + 2) → Fin n → ℝ} (hD : D ∈ weightSimplex m n) :
    0 < (∑ i : Fin (m + 2), Fin.cons (1 : Matrix (Fin n) (Fin n) ℝ) M i *
      Matrix.diagonal (D i)).det := by
  rw [det_sum_mul_diagonal_eq_sum_columnRepresentative]
  have hsum_prod : (∑ σ : Fin n → Fin (m + 2), ∏ j : Fin n, D (σ j) j) = 1 := by
    rw [← Fintype.prod_sum fun j i ↦ D i j]
    exact Finset.prod_eq_one fun j _ ↦ hD.2 j
  have hex : ∃ σ₀ : Fin n → Fin (m + 2), 0 < ∏ j : Fin n, D (σ₀ j) j := by
    by_contra hno; push Not at hno
    linarith [Finset.sum_nonpos fun σ (_ : σ ∈ Finset.univ) ↦ hno σ]
  obtain ⟨σ₀, hσ₀⟩ := hex
  refine Finset.sum_pos' (fun σ _ ↦ ?_) ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
  · exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ hD.1 (σ j) j) (hrep σ).le
  · exact mul_pos hσ₀ (hrep σ₀)

private lemma adjugate_diag_eq_det_updateCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    A.adjugate p p = (A.updateCol p (Pi.single p 1)).det := by
  have h1 : A.adjugate p p = Aᵀ.adjugate p p := by rw [← Matrix.adjugate_transpose]; rfl
  rw [h1, Matrix.adjugate_apply, ← Matrix.det_transpose]
  congr 1; ext r c
  by_cases hc : c = p
  · subst hc; simp [Matrix.updateCol_self, Matrix.updateRow_self]
  · simp [Matrix.updateCol_ne hc, Matrix.updateRow_ne hc]

private lemma weightMatrix_updateCol_last {m k : ℕ}
    (M : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (D : Fin (m + 2) → Fin (k + 1) → ℝ) :
    (∑ i : Fin (m + 2), Fin.cons (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) M i *
        Matrix.diagonal (D i)).updateCol (Fin.last k) (Pi.single (Fin.last k) 1) =
      ∑ i : Fin (m + 2), Fin.cons (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) M i *
        Matrix.diagonal (fun r ↦ if r = Fin.last k then (if i = 0 then 1 else 0) else D i r) := by
  ext r c
  by_cases hc : c = Fin.last k
  · subst hc
    simp only [Matrix.updateCol_self, Matrix.sum_apply, Matrix.mul_diagonal]
    by_cases hr : r = Fin.last k
    · subst hr; simp
    · simp [hr, Matrix.one_apply_ne hr]
  · simp [Matrix.sum_apply, Matrix.mul_diagonal, hc]

private lemma exists_inv_last_diag_bounds {m k : ℕ}
    (M : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hrep : ∀ σ : Fin (k + 1) → Fin (m + 2), 0 < (columnRepresentative (Fin.cons 1 M) σ).det) :
    ∃ mLo mHi : ℝ, 0 < mLo ∧ mLo ≤ mHi ∧
      ∀ D ∈ weightSimplex m (k + 1),
        mLo ≤ ((∑ i : Fin (m + 2), Fin.cons (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) M i *
          Matrix.diagonal (D i) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))⁻¹
            (Fin.last k) (Fin.last k) ∧
        ((∑ i : Fin (m + 2), Fin.cons (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) M i *
          Matrix.diagonal (D i) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))⁻¹
            (Fin.last k) (Fin.last k) ≤ mHi := by
  let A : (Fin (m + 2) → Fin (k + 1) → ℝ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun D ↦ ∑ i : Fin (m + 2), Fin.cons (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) M i *
      Matrix.diagonal (D i)
  have hcont_A : Continuous A := by
    refine continuous_matrix fun r c ↦ ?_
    simp_rw [A, Matrix.sum_apply, Matrix.mul_diagonal]
    exact continuous_finset_sum_real Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply c).comp (continuous_apply i))
  let f : (Fin (m + 2) → Fin (k + 1) → ℝ) → ℝ :=
    fun D ↦ (A D).adjugate (Fin.last k) (Fin.last k) / (A D).det
  have hdet_pos : ∀ D ∈ weightSimplex m (k + 1), 0 < (A D).det :=
    fun D hD ↦ det_sum_diag_pos_of_rep_pos M hrep hD
  have hadj_pos : ∀ D ∈ weightSimplex m (k + 1),
      0 < (A D).adjugate (Fin.last k) (Fin.last k) := fun D hD ↦ by
    rw [adjugate_diag_eq_det_updateCol, weightMatrix_updateCol_last]
    refine det_sum_diag_pos_of_rep_pos M hrep ⟨fun i r ↦ ?_, fun r ↦ ?_⟩
    · by_cases hr : r = Fin.last k
      · by_cases hi : i = 0 <;> simp [hr, hi]
      · simp [hr, hD.1 i r]
    · by_cases hr : r = Fin.last k <;> simp [hr, hD.2 r]
  have hcont_f : ContinuousOn f (weightSimplex m (k + 1)) := by
    refine ContinuousOn.div ?_ (hcont_A.matrix_det.continuousOn) fun D hD ↦ (hdet_pos D hD).ne'
    exact ((continuous_apply (Fin.last k)).comp
      ((continuous_apply (Fin.last k)).comp hcont_A.matrix_adjugate)).continuousOn
  obtain ⟨Dmin, hDmin_mem, hDmin⟩ :=
    (isCompact_weightSimplex m (k + 1)).exists_isMinOn (weightSimplex_nonempty m (k + 1)) hcont_f
  obtain ⟨Dmax, hDmax_mem, hDmax⟩ :=
    (isCompact_weightSimplex m (k + 1)).exists_isMaxOn (weightSimplex_nonempty m (k + 1)) hcont_f
  have hf_min_pos : 0 < f Dmin := div_pos (hadj_pos Dmin hDmin_mem) (hdet_pos Dmin hDmin_mem)
  refine ⟨f Dmin, f Dmax, hf_min_pos, hDmin hDmax_mem, fun D hD ↦ ?_⟩
  have hdet_ne : (A D).det ≠ 0 := (hdet_pos D hD).ne'
  have hinv_eq : (A D)⁻¹ (Fin.last k) (Fin.last k) = f D := by
    have hmul : (A D)⁻¹ * (A D * (A D).adjugate) =
        (A D)⁻¹ * ((A D).det • (1 : Matrix _ _ ℝ)) :=
      congrArg ((A D)⁻¹ * ·) (Matrix.mul_adjugate (A D))
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (A D) hdet_ne.isUnit, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at hmul
    have hcoord := congr_fun (congr_fun hmul (Fin.last k)) (Fin.last k)
    simp only [Matrix.smul_apply, smul_eq_mul] at hcoord
    exact eq_div_of_mul_eq hdet_ne (by linarith)
  change f Dmin ≤ (A D)⁻¹ (Fin.last k) (Fin.last k) ∧
    (A D)⁻¹ (Fin.last k) (Fin.last k) ≤ f Dmax
  rw [hinv_eq]
  exact ⟨hDmin hD, hDmax hD⟩

private lemma det_castSucc_of_rep_pos {m k : ℕ}
    (M : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hrep : ∀ σ : Fin (k + 1) → Fin (m + 2), 0 < (columnRepresentative (Fin.cons 1 M) σ).det)
    (σ' : Fin k → Fin (m + 2)) :
    0 < (columnRepresentative (Fin.cons 1 fun i ↦ (M i).submatrix Fin.castSucc Fin.castSucc)
      σ').det := by
  let σ : Fin (k + 1) → Fin (m + 2) := Fin.snoc σ' 0
  let R := columnRepresentative (Fin.cons (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) M) σ
  have hcol_last : ∀ i : Fin (k + 1), R i (Fin.last k) = if i = Fin.last k then 1 else 0 := by
    intro i
    simp only [R, columnRepresentative_apply, σ, Fin.snoc_last, Fin.cons_zero]
    by_cases hi : i = Fin.last k
    · subst hi; simp
    · simp [hi, Matrix.one_apply_ne hi]
  have hdet_eq : R.det =
      (columnRepresentative (Fin.cons 1 fun i ↦ (M i).submatrix Fin.castSucc Fin.castSucc)
        σ').det := by
    rw [Matrix.det_succ_column R (Fin.last k), Fin.sum_univ_castSucc]
    have hzero : (∑ i : Fin k, (-1 : ℝ) ^ ((i.castSucc : Fin (k + 1)).val + (Fin.last k).val) *
        R i.castSucc (Fin.last k) *
        (R.submatrix i.castSucc.succAbove (Fin.last k).succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hcol_last i.castSucc, Fin.castSucc_ne_last i]
    have hself : R (Fin.last k) (Fin.last k) = 1 := by simp [hcol_last (Fin.last k)]
    have hsign : (-1 : ℝ) ^ ((Fin.last k).val + (Fin.last k).val) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hzero, zero_add, hself, hsign, one_mul, one_mul]
    congr 1; ext r c
    simp only [R, Matrix.submatrix_apply, Fin.succAbove_last, columnRepresentative_apply, σ,
      Fin.snoc_castSucc]
    cases σ' c using Fin.cases with
    | zero => simp [Matrix.one_apply]
    | succ s => simp
  rw [← hdet_eq]
  exact hrep σ

private lemma exists_evalChain_eq_aux :
    ∀ (n m : ℕ) (M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ),
      (∀ σ : Fin n → Fin (m + 2), 0 < (columnRepresentative (Fin.cons 1 M) σ).det) →
      ∀ (d : Fin m → Fin n → ℝ), (∀ j r, 0 ≤ d j r) → ∀ rhs : Fin n → ℝ,
      ∃ t : Fin n → ℝ, evalChain M d t = rhs := by
  intro n
  induction n with
  | zero =>
    intro m M _ d _ rhs
    exact ⟨Fin.elim0, funext fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro m M hrep d hd rhs
    let M' : Fin (m + 1) → Matrix (Fin k) (Fin k) ℝ :=
      fun i ↦ (M i).submatrix Fin.castSucc Fin.castSucc
    have hrep' : ∀ σ' : Fin k → Fin (m + 2),
        0 < (columnRepresentative (Fin.cons 1 M') σ').det :=
      fun σ' ↦ det_castSucc_of_rep_pos M hrep σ'
    let d' : Fin m → Fin k → ℝ := fun j r ↦ d j r.castSucc
    have hd' : ∀ j r, 0 ≤ d' j r := fun j r ↦ hd j r.castSucc
    let tailContrib : ℝ → Fin k → ℝ := fun z j ↦
      ∑ i : Fin (m + 1), M i j.castSucc (Fin.last k) *
        ehlcpChain (fun i' ↦ d i' (Fin.last k)) z i.succ
    let rhs' : ℝ → Fin k → ℝ := fun z j ↦ rhs j.castSucc - tailContrib z j
    have hv : ∀ z : ℝ, ∃ v : Fin k → ℝ, evalChain M' d' v = rhs' z :=
      fun z ↦ ih m M' hrep' d' hd' (rhs' z)
    let v : ℝ → Fin k → ℝ := fun z ↦ Classical.choose (hv z)
    have hv_spec : ∀ z : ℝ, evalChain M' d' (v z) = rhs' z :=
      fun z ↦ Classical.choose_spec (hv z)
    have hsnoc_init : ∀ z : ℝ, ∀ j : Fin k,
        evalChain M d (Fin.snoc (v z) z) j.castSucc = rhs j.castSucc := by
      intro z j
      have hj := congr_fun (hv_spec z) j
      have hterm : ∀ i : Fin (m + 1),
          (M i *ᵥ (fun r ↦
            ehlcpChain (fun j' ↦ d j' r) (Fin.snoc (α := fun _ ↦ ℝ) (v z) z r) i.succ))
              j.castSucc =
            (M' i *ᵥ (fun r ↦ ehlcpChain (fun j' ↦ d' j' r) (v z r) i.succ)) j +
              M i j.castSucc (Fin.last k) *
                ehlcpChain (fun i' ↦ d i' (Fin.last k)) z i.succ := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, M', d', Matrix.submatrix_apply]
      simp only [evalChain, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Fin.snoc_castSucc,
        hterm, Finset.sum_add_distrib]
      simp only [evalChain, rhs', tailContrib, Pi.add_apply, Pi.neg_apply, Finset.sum_apply] at hj
      linarith
    let φ : ℝ → ℝ := fun z ↦ evalChain M d (Fin.snoc (v z) z) (Fin.last k)
    obtain ⟨mLo, mHi, hmLo_pos, hmLo_le, hm_bounds⟩ := exists_inv_last_diag_bounds M hrep
    have hφ_bounds : ∀ {z₁ z₂ : ℝ}, z₁ ≤ z₂ →
        (z₂ - z₁) / mHi ≤ φ z₂ - φ z₁ ∧ φ z₂ - φ z₁ ≤ (z₂ - z₁) / mLo := by
      intro z₁ z₂ hle
      let t₁ : Fin (k + 1) → ℝ := Fin.snoc (v z₁) z₁
      let t₂ : Fin (k + 1) → ℝ := Fin.snoc (v z₂) z₂
      obtain ⟨D, hD_nn, hD_sum, hdiff⟩ := evalChain_sub_eq M hd t₂ t₁
      let A := ∑ i : Fin (m + 2), Fin.cons (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) M i *
        Matrix.diagonal (D i)
      have hD_mem : D ∈ weightSimplex m (k + 1) := ⟨hD_nn, hD_sum⟩
      have hunit : IsUnit A.det := (det_sum_diag_pos_of_rep_pos M hrep hD_mem).ne'.isUnit
      have hdiff_vec : evalChain M d t₂ - evalChain M d t₁ =
          (φ z₂ - φ z₁) • Pi.single (Fin.last k) (1 : ℝ) := by
        ext r
        cases r using Fin.lastCases with
        | last => simp [φ, t₁, t₂]
        | cast j => simp [t₁, t₂, hsnoc_init z₁ j, hsnoc_init z₂ j, Fin.castSucc_ne_last j]
      have ht_eq : t₂ - t₁ = (φ z₂ - φ z₁) • (A⁻¹ *ᵥ Pi.single (Fin.last k) 1) := by
        calc t₂ - t₁
            = (A⁻¹ * A) *ᵥ (t₂ - t₁) := by
                rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
          _ = A⁻¹ *ᵥ (A *ᵥ (t₂ - t₁)) := by rw [Matrix.mulVec_mulVec]
          _ = A⁻¹ *ᵥ ((φ z₂ - φ z₁) • Pi.single (Fin.last k) 1) := by rw [← hdiff, hdiff_vec]
          _ = (φ z₂ - φ z₁) • (A⁻¹ *ᵥ Pi.single (Fin.last k) 1) := Matrix.mulVec_smul _ _ _
      have hz_eq : z₂ - z₁ = (φ z₂ - φ z₁) * A⁻¹ (Fin.last k) (Fin.last k) := by
        simpa [t₁, t₂, Matrix.mulVec_single, mul_one] using congr_fun ht_eq (Fin.last k)
      obtain ⟨hlo, hhi⟩ := hm_bounds D hD_mem
      have hm_pos : 0 < A⁻¹ (Fin.last k) (Fin.last k) := lt_of_lt_of_le hmLo_pos hlo
      have hmHi_pos : 0 < mHi := lt_of_lt_of_le hmLo_pos hmLo_le
      have hφ_nn : 0 ≤ φ z₂ - φ z₁ := by nlinarith [sub_nonneg.mpr hle]
      refine ⟨(div_le_iff₀ hmHi_pos).mpr ?_, (le_div_iff₀ hmLo_pos).mpr ?_⟩
      · calc z₂ - z₁ = (φ z₂ - φ z₁) * A⁻¹ (Fin.last k) (Fin.last k) := hz_eq
          _ ≤ (φ z₂ - φ z₁) * mHi := mul_le_mul_of_nonneg_left hhi hφ_nn
      · calc (φ z₂ - φ z₁) * mLo ≤ (φ z₂ - φ z₁) * A⁻¹ (Fin.last k) (Fin.last k) :=
            mul_le_mul_of_nonneg_left hlo hφ_nn
          _ = z₂ - z₁ := hz_eq.symm
    have hcont_φ : Continuous φ := by
      rw [Metric.continuous_iff]
      intro z₀ ε hε
      refine ⟨ε * mLo, mul_pos hε hmLo_pos, fun z hz ↦ ?_⟩
      rw [Real.dist_eq] at hz ⊢
      have hlip : ∀ a b : ℝ, |φ a - φ b| ≤ |a - b| / mLo := fun a b ↦ by
        wlog hab : b ≤ a generalizing a b
        · rw [abs_sub_comm (φ a), abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
        have hsub := (hφ_bounds hab).2
        have hnn : 0 ≤ φ a - φ b :=
          le_trans (div_nonneg (sub_nonneg.mpr hab) (lt_of_lt_of_le hmLo_pos hmLo_le).le)
            (hφ_bounds hab).1
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hsub
      calc |φ z - φ z₀| ≤ |z - z₀| / mLo := hlip z z₀
        _ < (ε * mLo) / mLo := div_lt_div_of_pos_right hz hmLo_pos
        _ = ε := mul_div_cancel_right₀ ε hmLo_pos.ne'
    have hmHi_pos : 0 < mHi := lt_of_lt_of_le hmLo_pos hmLo_le
    let R : ℝ := mHi * |rhs (Fin.last k) - φ 0| + 1
    have hR_nn : 0 ≤ R := by dsimp [R]; positivity
    have hφ_lo : φ (-R) ≤ rhs (Fin.last k) := by
      have h1 := (hφ_bounds (neg_nonpos.mpr hR_nn)).1
      have hdiv : (0 - (-R)) / mHi = |rhs (Fin.last k) - φ 0| + 1 / mHi := by
        dsimp [R]; rw [sub_neg_eq_add, zero_add, add_div, mul_div_cancel_left₀ _ hmHi_pos.ne']
      rw [hdiv] at h1
      linarith [neg_abs_le (rhs (Fin.last k) - φ 0), div_pos one_pos hmHi_pos]
    have hφ_hi : rhs (Fin.last k) ≤ φ R := by
      have h1 := (hφ_bounds hR_nn).1
      have hdiv : (R - 0) / mHi = |rhs (Fin.last k) - φ 0| + 1 / mHi := by
        dsimp [R]; rw [sub_zero, add_div, mul_div_cancel_left₀ _ hmHi_pos.ne']
      rw [hdiv] at h1
      linarith [le_abs_self (rhs (Fin.last k) - φ 0), div_pos one_pos hmHi_pos]
    obtain ⟨z, _, hz_eq⟩ := intermediate_value_Icc (by linarith [hR_nn])
      hcont_φ.continuousOn ⟨hφ_lo, hφ_hi⟩
    refine ⟨Fin.snoc (v z) z, funext fun r ↦ ?_⟩
    cases r using Fin.lastCases with
    | last => exact hz_eq
    | cast j => exact hsnoc_init z j

/-- **Existence of EHLCP solutions under column `W`**: if `HasColumnW C` and `d > 0`, then
`EHLCP(C, d, q)` admits a solution for every `q`. -/
theorem HasColumnW.exists_isEHLCPSolution {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hW : HasColumnW C) {d : Fin m → ι → ℝ}
    (hd : ∀ j r, 0 < d j r) (q : ι → ℝ) :
    ∃ x : Fin (m + 2) → ι → ℝ, IsEHLCPSolution C d q x := by
  obtain ⟨hunit, hW'⟩ := hasColumnW_iff_isUnit_and_inv_mul.mp hW
  let M : Fin (m + 1) → Matrix ι ι ℝ := fun i ↦ (C 0)⁻¹ * C i.succ
  have hrep_pos : ∀ R, IsColumnRepresentative (Fin.cons 1 M) R → 0 < R.det := by
    rcases hW' with hpos | hneg
    · exact hpos
    · exfalso
      have h1_neg := hneg 1 (fun _ ↦ ⟨0, fun _ ↦ rfl⟩)
      rw [Matrix.det_one] at h1_neg; linarith
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let MFin : Fin (m + 1) → Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ :=
    fun i ↦ (M i).submatrix e.symm e.symm
  have hrep_fin : ∀ σ : Fin (Fintype.card ι) → Fin (m + 2),
      0 < (columnRepresentative (Fin.cons 1 MFin) σ).det := by
    intro σ
    let σι : ι → Fin (m + 2) := fun r ↦ σ (e r)
    have hreidx : Matrix.reindex e e (columnRepresentative (Fin.cons 1 M) σι) =
        columnRepresentative (Fin.cons 1 MFin) σ := by
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, columnRepresentative_apply, σι,
        e.apply_symm_apply]
      cases σ c using Fin.cases with
      | zero => simp [Matrix.one_apply, e.symm.injective.eq_iff]
      | succ s => simp [MFin]
    rw [← hreidx, Matrix.det_reindex_self]
    exact hrep_pos _ (isColumnRepresentative_columnRepresentative (Fin.cons 1 M) σι)
  let dFin : Fin m → Fin (Fintype.card ι) → ℝ := fun j r ↦ d j (e.symm r)
  let qFin : Fin (Fintype.card ι) → ℝ := fun r ↦ -((C 0)⁻¹ *ᵥ q) (e.symm r)
  obtain ⟨tFin, htFin⟩ := exists_evalChain_eq_aux (Fintype.card ι) m MFin hrep_fin dFin
    (fun j r ↦ (hd j (e.symm r)).le) qFin
  let t : ι → ℝ := fun r ↦ tFin (e r)
  let x : Fin (m + 2) → ι → ℝ := fun i r ↦ ehlcpChain (fun j ↦ d j r) (t r) i
  have hdet0 : IsUnit (C 0).det := ((C 0).isUnit_iff_isUnit_det).mp hunit
  have hinv_lin : -x 0 + ∑ i : Fin (m + 1), M i *ᵥ x i.succ = -((C 0)⁻¹ *ᵥ q) := by
    ext r
    have hev := congr_fun htFin (e r)
    have h0 : x 0 r = ehlcpChain (fun j ↦ dFin j (e r)) (tFin (e r)) 0 := by
      have hd_eq : (fun j ↦ d j r) = (fun j ↦ dFin j (e r)) := funext fun j ↦ by simp [dFin]
      simp [x, t, hd_eq]
    have hsum : (∑ i : Fin (m + 1), (M i *ᵥ x i.succ) r) =
        ∑ i : Fin (m + 1), (MFin i *ᵥ fun c ↦
          ehlcpChain (fun j ↦ dFin j c) (tFin c) i.succ) (e r) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, MFin, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hd_eq : (fun j ↦ d j (e.symm c)) = (fun j ↦ dFin j c) := rfl
      simp [x, t, hd_eq, e.apply_symm_apply]
    have hq : qFin (e r) = -((C 0)⁻¹ *ᵥ q) r := by simp [qFin]
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, evalChain] at hev ⊢
    linarith
  have hlin : C 0 *ᵥ x 0 = q + ∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ := by
    have heq0 : x 0 = (C 0)⁻¹ *ᵥ q + ∑ i : Fin (m + 1), M i *ᵥ x i.succ := by
      ext r
      have hr := congr_fun hinv_lin r
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply] at hr ⊢
      linarith
    have hmul0 := congrArg (C 0 *ᵥ ·) heq0
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (C 0) hdet0,
      Matrix.one_mulVec] at hmul0
    have hsumC : C 0 *ᵥ (∑ i : Fin (m + 1), M i *ᵥ x i.succ) =
        ∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ := by
      have hmv_sum : ∀ (A : Matrix ι ι ℝ) (v : Fin (m + 1) → ι → ℝ),
          A *ᵥ (∑ i : Fin (m + 1), v i) = ∑ i : Fin (m + 1), A *ᵥ v i := fun A v ↦ by
        ext r; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hmv_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [M]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (C 0) hdet0,
        Matrix.one_mul]
    rwa [hsumC] at hmul0
  refine ⟨x, ?_⟩
  rw [isEHLCPSolution_iff]
  refine ⟨hlin, funext fun r ↦ ?_, fun j ↦ funext fun r ↦ ?_⟩
  · exact ehlcpChain_comp_zero_one (fun j ↦ (hd j r).le) (t r)
  · exact ehlcpChain_comp_step (fun j' ↦ (hd j' r).le) (t r) j

/-- **Unique solvability of EHLCP under column `W`**: if `HasColumnW C` and `d > 0`, then
`EHLCP(C, d, q)` has a unique solution for every `q`. -/
theorem HasColumnW.existsUnique_isEHLCPSolution {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hW : HasColumnW C) (q : ι → ℝ)
    {d : Fin m → ι → ℝ} (hd : ∀ j r, 0 < d j r) :
    ∃! x : Fin (m + 2) → ι → ℝ, IsEHLCPSolution C d q x := by
  obtain ⟨x, hx⟩ := hW.exists_isEHLCPSolution hd q
  exact ⟨x, hx, fun y hy ↦ hW.eq_of_isEHLCPSolution hd hy hx⟩

/-! ### Converse and Four-Way Equivalence (`HasColumnW` ↔ Unique EHLCP Solvability) -/

private lemma hasColumnW_of_forall_existsUnique_isEHLCPSolution {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Fin (m + 2) → Matrix ι ι ℝ}
    (huniq : ∀ (q : ι → ℝ) (d : Fin m → ι → ℝ),
      (∀ j r, 0 < d j r) → ∃! x : Fin (m + 2) → ι → ℝ, IsEHLCPSolution C d q x) :
    HasColumnW C := by
  have hNDW : HasColumnNDW C := hasColumnNDW_of_forall_finite_ehlcpSolSet fun d q hd ↦ by
    obtain ⟨x, _, hx_uniq⟩ := huniq q d hd
    exact (Set.finite_singleton x).subset fun y hy ↦ Set.mem_singleton_iff.mpr (hx_uniq y hy)
  have hdet_ne : ∀ σ : ι → Fin (m + 2), (columnRepresentative C σ).det ≠ 0 := fun σ ↦
    (hasColumnNDW_iff_forall_det_ne_zero.mp hNDW) _
      (isColumnRepresentative_columnRepresentative C σ)
  by_contra hnotW
  rw [hasColumnW_iff] at hnotW
  push Not at hnotW
  obtain ⟨⟨R₁, hR₁, hR₁_le⟩, ⟨R₂, hR₂, hR₂_ge⟩⟩ := hnotW
  obtain ⟨σ₁, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR₁
  obtain ⟨σ₂, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR₂
  have hR₁_lt : (columnRepresentative C σ₁).det < 0 := lt_of_le_of_ne hR₁_le (hdet_ne σ₁)
  have hR₂_gt : 0 < (columnRepresentative C σ₂).det := lt_of_le_of_ne hR₂_ge (hdet_ne σ₂).symm
  have hadj_step : ∀ (N : ℕ) (ρ₁ ρ₂ : ι → Fin (m + 2)),
      (∑ r : ι, if (ρ₁ r).val ≤ (ρ₂ r).val then (ρ₂ r).val - (ρ₁ r).val
        else (ρ₁ r).val - (ρ₂ r).val) = N →
      (columnRepresentative C ρ₁).det * (columnRepresentative C ρ₂).det < 0 →
      ∃ (σ : ι → Fin (m + 2)) (j₀ : ι) (a : Fin (m + 1)),
        σ j₀ = a.castSucc ∧
        (columnRepresentative C σ).det *
          (columnRepresentative C (Function.update σ j₀ a.succ)).det < 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro ρ₁ ρ₂ hdist hprod
      have hne_ρ : ρ₁ ≠ ρ₂ := by
        intro h; subst h; linarith [mul_self_nonneg (columnRepresentative C ρ₁).det]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne_ρ
      have h1lt : (ρ₁ j₀).val < m + 2 := (ρ₁ j₀).isLt
      have h2lt : (ρ₂ j₀).val < m + 2 := (ρ₂ j₀).isLt
      let mid : Fin (m + 2) :=
        if h : (ρ₁ j₀).val < (ρ₂ j₀).val then ⟨(ρ₁ j₀).val + 1, by omega⟩
        else ⟨(ρ₁ j₀).val - 1, by omega⟩
      have hmid_val : mid.val =
          if (ρ₁ j₀).val < (ρ₂ j₀).val then (ρ₁ j₀).val + 1 else (ρ₁ j₀).val - 1 := by
        dsimp [mid]; split_ifs <;> rfl
      let ρ' : ι → Fin (m + 2) := Function.update ρ₁ j₀ mid
      have hdist_lt : (∑ r : ι, if (ρ' r).val ≤ (ρ₂ r).val then (ρ₂ r).val - (ρ' r).val
          else (ρ' r).val - (ρ₂ r).val) < N := by
        rw [← hdist]
        refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
        · by_cases hr : r = j₀
          · subst hr; simp only [ρ', Function.update_self, hmid_val]; split_ifs <;> omega
          · simp [ρ', Function.update_of_ne hr]
        · simp only [ρ', Function.update_self, hmid_val]
          have hj_val : (ρ₁ j₀).val ≠ (ρ₂ j₀).val := fun h ↦ hj₀ (Fin.ext h)
          split_ifs <;> omega
      have hstep_adj : ∃ (a : Fin (m + 1)),
          (ρ₁ j₀ = a.castSucc ∧ ρ' = Function.update ρ₁ j₀ a.succ) ∨
          (ρ' j₀ = a.castSucc ∧ ρ₁ = Function.update ρ' j₀ a.succ) := by
        by_cases hlt : (ρ₁ j₀).val < (ρ₂ j₀).val
        · let a : Fin (m + 1) := ⟨(ρ₁ j₀).val, by omega⟩
          have ha_succ : mid = a.succ := Fin.ext (by simp [mid, hlt, a])
          exact ⟨a, Or.inl ⟨Fin.ext rfl, by rw [← ha_succ]⟩⟩
        · have hgt : (ρ₂ j₀).val < (ρ₁ j₀).val :=
            Nat.lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hj₀ (Fin.ext h.symm))
          let a : Fin (m + 1) := ⟨(ρ₁ j₀).val - 1, by omega⟩
          have ha_succ : ρ₁ j₀ = a.succ := Fin.ext (by simp [a]; omega)
          have hupd : ρ₁ = Function.update ρ' j₀ a.succ := by
            ext r; by_cases hr : r = j₀
            · subst hr; simp [ha_succ]
            · simp [ρ', Function.update_of_ne hr]
          have hmid_eq : mid = a.castSucc := Fin.ext (by simp [mid, hlt, a])
          exact ⟨a, Or.inr ⟨by simp [ρ', hmid_eq], hupd⟩⟩
      have hρ'_ne : (columnRepresentative C ρ').det ≠ 0 := hdet_ne ρ'
      have hsign : (columnRepresentative C ρ₁).det * (columnRepresentative C ρ').det < 0 ∨
          (columnRepresentative C ρ').det * (columnRepresentative C ρ₂).det < 0 := by
        by_contra hno; push Not at hno
        have hsq : 0 ≤ (columnRepresentative C ρ').det ^ 2 *
            ((columnRepresentative C ρ₁).det * (columnRepresentative C ρ₂).det) := by
          nlinarith [mul_nonneg hno.1 hno.2]
        have hsq_pos : 0 < (columnRepresentative C ρ').det ^ 2 := sq_pos_of_ne_zero hρ'_ne
        nlinarith
      rcases hsign with h1 | h2
      · obtain ⟨a, ⟨ha_cast, hρ'eq⟩ | ⟨ha_cast, hρ₁eq⟩⟩ := hstep_adj
        · exact ⟨ρ₁, j₀, a, ha_cast, hρ'eq ▸ h1⟩
        · exact ⟨ρ', j₀, a, ha_cast, by rw [← hρ₁eq, mul_comm]; exact h1⟩
      · exact ih _ hdist_lt ρ' ρ₂ rfl h2
  obtain ⟨σ, j₀, a, hσ_j0, hflip⟩ := hadj_step _ σ₁ σ₂ rfl (mul_neg_of_neg_of_pos hR₁_lt hR₂_gt)
  let τ : ι → Fin (m + 2) := Function.update σ j₀ a.succ
  let dσ : ℝ := (columnRepresentative C σ).det
  let dτ : ℝ := (columnRepresentative C τ).det
  have hflip' : dσ * dτ < 0 := hflip
  have hden_ne : dσ - dτ ≠ 0 := fun h0 ↦ by
    have heq : dσ = dτ := sub_eq_zero.mp h0
    rw [heq] at hflip'; nlinarith [mul_self_nonneg dτ]
  let t₀ : ℝ := dσ / (dσ - dτ)
  have ht0_pos : 0 < t₀ := by
    rcases lt_or_gt_of_ne (hdet_ne σ) with hneg | hpos
    · exact div_pos_of_neg_of_neg hneg (by nlinarith)
    · exact div_pos hpos (by nlinarith)
  have h1mt0_pos : 0 < 1 - t₀ := by
    have h1m : 1 - t₀ = (-dτ) / (dσ - dτ) := by
      dsimp [t₀]; rw [one_sub_div hden_ne]; ring
    rw [h1m]
    rcases lt_or_gt_of_ne (hdet_ne σ) with hneg | hpos
    · exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
    · exact div_pos (by nlinarith) (by nlinarith)
  have ht0_lin : (1 - t₀) * dσ + t₀ * dτ = 0 := by
    dsimp [t₀]; rw [one_sub_div hden_ne]; field_simp; ring
  let D : Fin (m + 2) → ι → ℝ :=
    fun i r ↦ (1 - t₀) * (if i = σ r then 1 else 0) + t₀ * (if i = τ r then 1 else 0)
  have hdet_D : (∑ i : Fin (m + 2), C i * Matrix.diagonal (D i)).det = 0 := by
    rw [det_sum_mul_diagonal_eq_sum_columnRepresentative]
    have hterm_zero : ∀ ρ : ι → Fin (m + 2), ρ ≠ σ → ρ ≠ τ → (∏ j : ι, D (ρ j) j) = 0 := by
      intro ρ hneσ hneτ
      by_cases hρ_j0 : ρ j₀ = a.castSucc
      · obtain ⟨r, hr⟩ := Function.ne_iff.mp hneσ
        have hr_ne : r ≠ j₀ := fun h ↦ hr (h ▸ hσ_j0 ▸ hρ_j0)
        exact Finset.prod_eq_zero (Finset.mem_univ r)
          (by simp [D, τ, Function.update_of_ne hr_ne, hr])
      · by_cases hρ_j0' : ρ j₀ = a.succ
        · obtain ⟨r, hr⟩ := Function.ne_iff.mp hneτ
          have hr_ne : r ≠ j₀ := fun h ↦ hr (h ▸ by simp [τ, hρ_j0'])
          have hrσ : ρ r ≠ σ r := by simpa [τ, Function.update_of_ne hr_ne] using hr
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [D, hrσ, hr])
        · exact Finset.prod_eq_zero (Finset.mem_univ j₀)
            (by simp [D, τ, hσ_j0, hρ_j0, hρ_j0'])
    have hprod_σ : (∏ j : ι, D (σ j) j) = 1 - t₀ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj0 : D (σ j₀) j₀ = 1 - t₀ := by simp [D, τ, hσ_j0, Fin.castSucc_lt_succ.ne]
      have hrest : ∏ j ∈ Finset.univ.erase j₀, D (σ j) j = 1 := Finset.prod_eq_one fun j hj ↦ by
        simp [D, τ, Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hj0, hrest, mul_one]
    have hprod_τ : (∏ j : ι, D (τ j) j) = t₀ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj0 : D (τ j₀) j₀ = t₀ := by simp [D, τ, hσ_j0, Fin.castSucc_lt_succ.ne']
      have hrest : ∏ j ∈ Finset.univ.erase j₀, D (τ j) j = 1 := Finset.prod_eq_one fun j hj ↦ by
        simp [D, τ, Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hj0, hrest, mul_one]
    have hστ : σ ≠ τ := fun h ↦ by
      have h0 := congr_fun h j₀; simp [τ, hσ_j0, Fin.castSucc_lt_succ.ne] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hστ.symm, Finset.mem_univ τ⟩)]
    have hrest0 : ∑ ρ ∈ (Finset.univ.erase σ).erase τ,
        (∏ j : ι, D (ρ j) j) * (columnRepresentative C ρ).det = 0 := by
      refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
      rw [hterm_zero ρ (Finset.mem_erase.mp (Finset.mem_erase.mp hρ).2).1
        (Finset.mem_erase.mp hρ).1, zero_mul]
    rw [hrest0, add_zero, hprod_σ, hprod_τ]
    exact ht0_lin
  obtain ⟨v₀, hv₀_ne, hMv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_D
  have hv₀_j0 : v₀ j₀ ≠ 0 := by
    intro h0
    have hRv : columnRepresentative C σ *ᵥ v₀ = 0 := by
      have hDv : ∀ i : Fin (m + 2), D i * v₀ = fun r ↦ if i = σ r then v₀ r else 0 := fun i ↦ by
        ext r; by_cases hr : r = j₀
        · subst hr; simp [h0]
        · by_cases hi : i = σ r <;> simp [D, τ, Function.update_of_ne hr, hi]
      have hsum : (∑ i : Fin (m + 2), C i * Matrix.diagonal (D i)) *ᵥ v₀ =
          columnRepresentative C σ *ᵥ v₀ := by
        rw [mulVec_finset_sum_col]; simp_rw [mul_diagonal_mulVec, hDv]
        ext p; simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, columnRepresentative_apply]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single (σ r)] <;> simp_all
      rwa [← hsum]
    exact hv₀_ne (Matrix.mulVec_injective_of_det_ne_zero (hdet_ne σ) (by simpa using hRv))
  let sgn : ℝ := if 0 < v₀ j₀ then 1 else -1
  let v : ι → ℝ := sgn • v₀
  have hv_j0_pos : 0 < v j₀ := by
    rcases lt_or_gt_of_ne hv₀_j0 with hneg | hpos
    · simp [v, sgn, not_lt.mpr hneg.le]; linarith
    · simp [v, sgn, hpos]
  have hMv : (∑ i : Fin (m + 2), C i * Matrix.diagonal (D i)) *ᵥ v = 0 := by
    rw [Matrix.mulVec_smul, hMv₀, smul_zero]
  let d : Fin m → ι → ℝ := fun _ r ↦ 2 * |v r| + 1
  have hd_pos : ∀ j r, 0 < d j r := fun j r ↦ by dsimp [d]; positivity
  let ax : Fin (m + 2) → ι → ℝ := fun i r ↦
    if r = j₀ then (if a = 0 then (1 - t₀) * v j₀ else (2 * v j₀ + 1) - (1 - t₀) * v j₀)
    else if i = 0 then |v r| + v r else |v r| - v r
  let ay : Fin (m + 2) → ι → ℝ := fun i r ↦ if r = j₀ then t₀ * v j₀ else |v r|
  let x : Fin (m + 2) → ι → ℝ := fun i r ↦
    ehlcpCellOffset d σ i r + if i = σ r then ax i r else 0
  let y : Fin (m + 2) → ι → ℝ := fun i r ↦
    ehlcpCellOffset d τ i r + if i = τ r then ay i r else 0
  let q : ι → ℝ := C 0 *ᵥ y 0 - ∑ i : Fin (m + 1), C i.succ *ᵥ y i.succ
  have hax_nn : ∀ r, 0 ≤ ax (σ r) r := fun r ↦ by
    by_cases hr : r = j₀
    · subst hr; simp only [ax, ↓reduceIte]; split_ifs
      · exact (mul_pos h1mt0_pos hv_j0_pos).le
      · linarith [mul_pos ht0_pos hv_j0_pos, mul_pos h1mt0_pos hv_j0_pos]
    · simp only [ax, hr, ↓reduceIte]; split_ifs <;> linarith [abs_le.mp (le_refl |v r|)]
  have hax_le : ∀ (j : Fin m) (r : ι), σ r = j.castSucc.succ → ax (σ r) r ≤ d j r := by
    intro j r hσr
    have hne0 : σ r ≠ 0 := hσr ▸ Fin.succ_ne_zero j.castSucc
    by_cases hr : r = j₀
    · subst hr
      have ha_ne0 : a ≠ 0 := fun h0 ↦ by rw [h0, Fin.castSucc_zero] at hσ_j0; exact hne0 hσ_j0
      simp only [ax, d, ha_ne0, ↓reduceIte, abs_of_pos hv_j0_pos]
      linarith [mul_pos h1mt0_pos hv_j0_pos]
    · simp only [ax, d, hr, hne0, ↓reduceIte]
      linarith [abs_le.mp (le_refl |v r|), abs_nonneg (v r)]
  have hay_nn : ∀ r, 0 ≤ ay (τ r) r := fun r ↦ by
    by_cases hr : r = j₀
    · subst hr; simp only [ay, ↓reduceIte]; exact (mul_pos ht0_pos hv_j0_pos).le
    · simp [ay, hr]
  have hay_le : ∀ (j : Fin m) (r : ι), τ r = j.castSucc.succ → ay (τ r) r ≤ d j r := by
    intro j r _
    by_cases hr : r = j₀
    · subst hr; simp only [ay, d, ↓reduceIte, abs_of_pos hv_j0_pos]; nlinarith
    · simp only [ay, d, hr, ↓reduceIte]; linarith [abs_nonneg (v r)]
  have hy_lin : C 0 *ᵥ y 0 = q + ∑ i : Fin (m + 1), C i.succ *ᵥ y i.succ := by
    dsimp only [q]; abel
  have hσ_ne_τ : σ j₀ ≠ τ j₀ := by simp [τ, hσ_j0, Fin.castSucc_lt_succ.ne]
  have hdiff_lin : C 0 *ᵥ (x 0 - y 0) - ∑ i : Fin (m + 1), C i.succ *ᵥ (x i.succ - y i.succ) =
      (∑ i : Fin (m + 2), C i * Matrix.diagonal (D i)) *ᵥ v := by
    have hdiff0 : x 0 - y 0 = D 0 * v := by
      ext r
      rcases eq_or_ne j₀ r with rfl | hr_ne
      · have hτ_ne0 : τ j₀ ≠ 0 := by simp [τ]
        have h0_ne_τ : (0 : Fin (m + 2)) ≠ τ j₀ := hτ_ne0.symm
        by_cases ha0 : a = 0
        · have hσ0 : σ j₀ = 0 := by rw [hσ_j0, ha0]; rfl
          simp [x, y, ax, hσ0, h0_ne_τ, ha0, D, ehlcpCellOffset_zero]
        · have hσ_ne0 : σ j₀ ≠ 0 := fun h ↦ ha0 (Fin.ext (by
            have hv := congrArg Fin.val hσ_j0; rw [h] at hv; simpa using hv.symm))
          have h0_ne_σ : (0 : Fin (m + 2)) ≠ σ j₀ := hσ_ne0.symm
          simp [x, y, ax, h0_ne_σ, h0_ne_τ, D, ehlcpCellOffset_zero]
      · have hτr : τ r = σ r := Function.update_of_ne hr_ne.symm _ σ
        by_cases hσ0 : σ r = 0
        · simp [x, y, ax, ay, hr_ne.symm, hσ0, hτr, D, ehlcpCellOffset_zero]
        · simp [x, y, ax, ay, Ne.symm hσ0, hτr, D, ehlcpCellOffset_zero]
    have hdiffs : ∀ i : Fin (m + 1), x i.succ - y i.succ = -(D i.succ * v) := by
      intro i; ext r
      rcases eq_or_ne j₀ r with rfl | hr_ne
      · have hτj : τ j₀ = a.succ := by simp [τ]
        by_cases hi_σ : i.succ = σ j₀
        · have hi_ne_τ : i.succ ≠ τ j₀ := by rw [hi_σ, hσ_j0, hτj]; exact Fin.castSucc_lt_succ.ne
          have ha_ne0 : a ≠ 0 := fun h0 ↦ by
            rw [h0, Fin.castSucc_zero] at hσ_j0; exact Fin.succ_ne_zero i (hi_σ.trans hσ_j0)
          have hcel_σ : ehlcpCellOffset d σ i.succ j₀ = 0 :=
            ehlcpCellOffset_eq_zero_of_ge d σ (by rw [hi_σ])
          have hcel_τ : ehlcpCellOffset d τ i.succ j₀ = 2 * v j₀ + 1 := by
            have hlt_τ : i.succ < τ j₀ := by rw [hi_σ, hσ_j0, hτj]; exact Fin.castSucc_lt_succ
            simp only [ehlcpCellOffset, Fin.val_succ, Nat.zero_lt_succ, true_and]
            split_ifs with h
            · simp [d, abs_of_pos hv_j0_pos]
            · exact absurd hlt_τ h
          have hD_eq : D i.succ j₀ = 1 - t₀ := by simp [D, hi_σ, hσ_ne_τ]
          change (ehlcpCellOffset d σ i.succ j₀ + if i.succ = σ j₀ then ax i.succ j₀ else 0) -
            (ehlcpCellOffset d τ i.succ j₀ + if i.succ = τ j₀ then ay i.succ j₀ else 0) =
            -(D i.succ j₀ * v j₀)
          rw [hcel_σ, hcel_τ, hD_eq]
          simp only [ax, hi_σ, hσ_ne_τ, ha_ne0, ↓reduceIte]
          ring
        · by_cases hi_τ : i.succ = τ j₀
          · have hcel_σ : ehlcpCellOffset d σ i.succ j₀ = 0 :=
              ehlcpCellOffset_eq_zero_of_ge d σ (by rw [hσ_j0, hi_τ, hτj]; simp)
            have hcel_τ : ehlcpCellOffset d τ i.succ j₀ = 0 :=
              ehlcpCellOffset_eq_zero_of_ge d τ (by rw [hi_τ])
            have hD_eq : D i.succ j₀ = t₀ := by simp [D, hi_τ, hσ_ne_τ.symm]
            change (ehlcpCellOffset d σ i.succ j₀ + if i.succ = σ j₀ then ax i.succ j₀ else 0) -
              (ehlcpCellOffset d τ i.succ j₀ + if i.succ = τ j₀ then ay i.succ j₀ else 0) =
              -(D i.succ j₀ * v j₀)
            rw [hcel_σ, hcel_τ, hD_eq]
            simp [ay, hi_τ, hσ_ne_τ.symm]
          · have hlt_iff : i.succ.val < (σ j₀).val ↔ i.succ.val < (τ j₀).val := by
              rw [hσ_j0, hτj]
              constructor
              · intro h; exact lt_trans h Fin.castSucc_lt_succ
              · intro h
                have hle : i.succ.val ≤ a.castSucc.val := by simp at h ⊢; omega
                exact lt_of_le_of_ne hle fun he ↦ hi_σ (Fin.ext (by rw [hσ_j0]; exact he))
            have hcel_eq : ehlcpCellOffset d σ i.succ j₀ = ehlcpCellOffset d τ i.succ j₀ := by
              simp only [ehlcpCellOffset, hlt_iff]
            have hD_eq : D i.succ j₀ = 0 := by simp [D, hi_σ, hi_τ]
            change (ehlcpCellOffset d σ i.succ j₀ + if i.succ = σ j₀ then ax i.succ j₀ else 0) -
              (ehlcpCellOffset d τ i.succ j₀ + if i.succ = τ j₀ then ay i.succ j₀ else 0) =
              -(D i.succ j₀ * v j₀)
            rw [hcel_eq, hD_eq]
            simp [hi_σ, hi_τ]
      · have hτr : τ r = σ r := Function.update_of_ne hr_ne.symm _ σ
        have hcel_eq : ehlcpCellOffset d σ i.succ r = ehlcpCellOffset d τ i.succ r := by
          simp only [ehlcpCellOffset, hτr]
        by_cases hi : i.succ = σ r
        · have hD_eq : D i.succ r = 1 := by simp [D, hτr, hi]
          have hcel0 : ehlcpCellOffset d σ i.succ r = 0 :=
            ehlcpCellOffset_eq_zero_of_ge d σ (by rw [hi])
          have hσr_ne0 : σ r ≠ 0 := hi ▸ Fin.succ_ne_zero i
          change (ehlcpCellOffset d σ i.succ r + if i.succ = σ r then ax i.succ r else 0) -
            (ehlcpCellOffset d τ i.succ r + if i.succ = τ r then ay i.succ r else 0) =
            -(D i.succ r * v r)
          rw [← hcel_eq, hcel0, hD_eq]
          simp [ax, ay, hr_ne.symm, hi, hτr, hσr_ne0]
        · have hD_eq : D i.succ r = 0 := by simp [D, hτr, hi]
          change (ehlcpCellOffset d σ i.succ r + if i.succ = σ r then ax i.succ r else 0) -
            (ehlcpCellOffset d τ i.succ r + if i.succ = τ r then ay i.succ r else 0) =
            -(D i.succ r * v r)
          rw [hcel_eq, hD_eq]
          simp [hi, hτr]
    have hsum : (∑ i : Fin (m + 1), C i.succ *ᵥ (x i.succ - y i.succ)) =
        -(∑ i : Fin (m + 1), C i.succ *ᵥ (D i.succ * v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdiffs i, Matrix.mulVec_neg]
    calc C 0 *ᵥ (x 0 - y 0) - ∑ i : Fin (m + 1), C i.succ *ᵥ (x i.succ - y i.succ)
        = C 0 *ᵥ (D 0 * v) + ∑ i : Fin (m + 1), C i.succ *ᵥ (D i.succ * v) := by
            rw [hdiff0, hsum, sub_neg_eq_add]
      _ = ∑ i : Fin (m + 2), C i *ᵥ (D i * v) :=
            (Fin.sum_univ_succ fun i : Fin (m + 2) ↦ C i *ᵥ (D i * v)).symm
      _ = (∑ i : Fin (m + 2), C i * Matrix.diagonal (D i)) *ᵥ v := by
            rw [mulVec_finset_sum_col]
            exact Finset.sum_congr rfl fun i _ ↦ (mul_diagonal_mulVec (C i) (D i) v).symm
  have hx_lin : C 0 *ᵥ x 0 = q + ∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ := by
    have hsub0 : C 0 *ᵥ (x 0 - y 0) - ∑ i : Fin (m + 1), C i.succ *ᵥ (x i.succ - y i.succ) = 0 :=
      hdiff_lin.trans hMv
    have hlin' : C 0 *ᵥ x 0 - ∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ = q := by
      rw [Matrix.mulVec_sub] at hsub0
      simp_rw [Matrix.mulVec_sub, Finset.sum_sub_distrib] at hsub0
      ext r
      have hr := congr_fun hsub0 r
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at hr ⊢
      have hqr : q r = (C 0 *ᵥ y 0) r - ∑ i : Fin (m + 1), (C i.succ *ᵥ y i.succ) r := by
        dsimp [q]; simp
      rw [hqr]; linarith
    exact sub_eq_iff_eq_add.mp hlin'
  have hx_sol : IsEHLCPSolution C d q x :=
    ehlcp_cell_isSolution σ hd_pos hax_nn hax_le x (fun _ _ ↦ rfl) hx_lin
  have hy_sol : IsEHLCPSolution C d q y :=
    ehlcp_cell_isSolution τ hd_pos hay_nn hay_le y (fun _ _ ↦ rfl) hy_lin
  have hxy_eq : x = y := (huniq q d hd_pos).unique hx_sol hy_sol
  have hcomp := congr_fun (congr_fun hxy_eq (σ j₀)) j₀
  have hcel_τ : ehlcpCellOffset d τ (σ j₀) j₀ =
      if a = 0 then 0 else 2 * v j₀ + 1 := by
    by_cases ha0 : a = 0
    · have hσ0 : σ j₀ = 0 := by rw [hσ_j0, ha0]; rfl
      simp [ha0, hσ0, ehlcpCellOffset_zero]
    · have hpos : 0 < (σ j₀).val := by
        rw [hσ_j0]; exact Fin.pos_of_ne_zero fun h ↦ ha0 (Fin.ext (by simpa using h))
      have hlt : (σ j₀).val < (τ j₀).val := by simp [τ, hσ_j0]
      simp [ehlcpCellOffset, ha0, hpos, hlt, d, abs_of_pos hv_j0_pos]
  simp only [x, y, ax, hσ_ne_τ, ↓reduceIte, ehlcpCellOffset_eq_zero_of_ge d σ le_rfl, zero_add,
    add_zero, hcel_τ] at hcomp
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte] at hcomp; linarith [mul_pos h1mt0_pos hv_j0_pos]
  · simp only [ha0, ↓reduceIte] at hcomp; linarith [mul_pos h1mt0_pos hv_j0_pos]

/-- **Unique solvability characterization of column `W` (Sznajder–Gowda 1995)**: a tuple
`C : Fin (m + 2) → Matrix ι ι ℝ` has the column `W`-property if and only if `EHLCP(C, d, q)` has a
unique solution for every `q : ι → ℝ` and every positive threshold tuple `d > 0`. -/
theorem hasColumnW_iff_forall_existsUnique_isEHLCPSolution {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Fin (m + 2) → Matrix ι ι ℝ} :
    HasColumnW C ↔
      ∀ (q : ι → ℝ) (d : Fin m → ι → ℝ), (∀ j r, 0 < d j r) →
        ∃! x : Fin (m + 2) → ι → ℝ, IsEHLCPSolution C d q x :=
  ⟨fun hW q _ hd ↦ hW.existsUnique_isEHLCPSolution q hd,
    hasColumnW_of_forall_existsUnique_isEHLCPSolution⟩

/-- **Four-way equivalence (`List.TFAE`) for the column `W`-property (Sznajder–Gowda 1995)**: for
any tuple `C : Fin (m + 2) → Matrix ι ι ℝ`, the following are equivalent:
1. `HasColumnW C`;
2. `∀ D, (∀ i r, 0 ≤ D i r) → (∀ r, 0 < ∑ i, D i r) → (∑ i, C i * Matrix.diagonal (D i)).det ≠ 0`;
3. `IsUnit (C 0) ∧ HasColumnW (Fin.cons 1 fun i : Fin (m + 1) ↦ (C 0)⁻¹ * C i.succ)`;
4. `∀ q d, (∀ j r, 0 < d j r) → ∃! x, IsEHLCPSolution C d q x`. -/
theorem hasColumnW_tfae {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Fin (m + 2) → Matrix ι ι ℝ) :
    List.TFAE
      [ HasColumnW C,
        ∀ D : Fin (m + 2) → ι → ℝ, (∀ i r, 0 ≤ D i r) → (∀ r, 0 < ∑ i, D i r) →
          (∑ i, C i * Matrix.diagonal (D i)).det ≠ 0,
        IsUnit (C 0) ∧ HasColumnW (Fin.cons 1 fun i : Fin (m + 1) ↦ (C 0)⁻¹ * C i.succ),
        ∀ (q : ι → ℝ) (d : Fin m → ι → ℝ), (∀ j r, 0 < d j r) →
          ∃! x : Fin (m + 2) → ι → ℝ, IsEHLCPSolution C d q x ] := by
  tfae_have 1 ↔ 2 := hasColumnW_iff_forall_det_sum_mul_diagonal_ne_zero
  tfae_have 1 ↔ 3 := hasColumnW_iff_isUnit_and_inv_mul
  tfae_have 1 ↔ 4 := hasColumnW_iff_forall_existsUnique_isEHLCPSolution
  tfae_finish

end Complementarity
