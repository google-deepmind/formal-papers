module

public import PaperLib.Optimization.Complementarity.ColumnRepresentative

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finiteness Characterization of EHLCP via the Column `ND`-`W` Property

This module proves the Sznajder–Gowda (1995) finiteness characterization for the extended
horizontal linear complementarity problem (`EHLCP`): a matrix tuple
`C : Fin (m + 2) → Matrix ι ι ℝ` has the column `ND`-`W` property (`Complementarity.HasColumnNDW C`)
if and only if `Complementarity.ehlcpSolSet C d q` is finite for every positive threshold tuple
`d > 0` and every right-hand side `q`.

## Main declarations

- `Complementarity.HasColumnNDW.finite_ehlcpSolSet`: if `HasColumnNDW C` and `∀ j r, 0 < d j r`,
  then `(ehlcpSolSet C d q).Finite`.
- `Complementarity.hasColumnNDW_of_forall_finite_ehlcpSolSet`: conversely, uniform finiteness of
  `ehlcpSolSet C d q` across all `d > 0` and `q` implies `HasColumnNDW C`.
- `Complementarity.hasColumnNDW_iff_forall_finite_ehlcpSolSet`: logical equivalence combining both
  directions.

## References

* Punit Kumar Yadav, K. Palpandi, *On Column sufficiency and Extended Horizontal Linear
  Complementarity Problem*, arXiv:2504.20377 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Complementarity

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

private lemma sub_sum_mulVec_eq_rep_mulVec {k : ℕ} {ι : Type*} [Fintype ι]
    (C : Fin (k + 1) → Matrix ι ι ℝ) {x : Fin (k + 1) → ι → ℝ} {σ : ι → Fin (k + 1)}
    (hvanish : ∀ (i : Fin (k + 1)) (b : ι), i ≠ σ b → x i b = 0) :
    C 0 *ᵥ x 0 - ∑ i : Fin k, C i.succ *ᵥ x i.succ =
      columnRepresentative C σ *ᵥ fun b ↦ x 0 b - ∑ i : Fin k, x i.succ b := by
  ext a
  simp only [Pi.sub_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  cases hσ : σ b using Fin.cases with
  | zero =>
    have hs : ∀ i : Fin k, x i.succ b = 0 := fun i ↦ hvanish i.succ b (hσ ▸ Fin.succ_ne_zero i)
    simp [hσ, hs]
  | succ m =>
    have hx0 : x 0 b = 0 := hvanish 0 b (hσ ▸ (Fin.succ_ne_zero m).symm)
    have ho : ∀ i : Fin k, i ≠ m → x i.succ b = 0 := fun i him ↦
      hvanish i.succ b (hσ ▸ fun h ↦ him (Fin.succ_inj.mp h))
    have hsv : ∑ i : Fin k, x i.succ b = x m.succ b :=
      Finset.sum_eq_single m (fun i _ him ↦ ho i him) (fun hm ↦ absurd (Finset.mem_univ m) hm)
    have hsC : ∑ i : Fin k, C i.succ a b * x i.succ b = C m.succ a b * x m.succ b :=
      Finset.sum_eq_single m (fun i _ him ↦ by simp [ho i him])
        (fun hm ↦ absurd (Finset.mem_univ m) hm)
    simp only [hσ, hx0, hsv, hsC, columnRepresentative_apply]
    ring

private lemma ehlcp_cell_decomp {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    (hd : ∀ j r, 0 < d j r) {x : Fin (m + 2) → ι → ℝ} (hx : IsEHLCPSolution C d q x) :
    ∃ σ : ι → Fin (m + 2),
      ∀ (i : Fin (m + 2)) (r : ι), i ≠ σ r → x i r - ehlcpCellOffset d σ i r = 0 := by
  classical
  let filt : ι → Finset (Fin m) := fun r ↦
    Finset.univ.filter fun j : Fin m ↦ x j.castSucc.succ r < d j r
  let σ : ι → Fin (m + 2) := fun r ↦
    if x 0 r ≠ 0 then 0
    else if h : (filt r).Nonempty then ((filt r).min' h).castSucc.succ
    else Fin.last (m + 1)
  refine ⟨σ, fun i r hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases eq_or_ne i 0 with rfl | hi0
    · have hσ0 : σ r ≠ 0 := hlt.ne'
      have hx0 : x 0 r = 0 := by
        by_contra hnz
        exact hσ0 (by simp [σ, hnz])
      rw [hx0, ehlcpCellOffset_zero, sub_zero]
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      have hi_lt : i.val < m + 1 := lt_of_lt_of_le hlt (Fin.is_le (σ r))
      let j : Fin m := ⟨i.val - 1, by omega⟩
      have hj_eq : j.castSucc.succ = i := Fin.ext (by simp [j]; omega)
      have hx_le : x i r ≤ d j r := by simpa [hj_eq] using ehlcp_apply_succ_le_d hx j r
      have hge_d : d j r ≤ x i r := by
        by_contra hlt_d
        push Not at hlt_d
        have hj_mem : j ∈ filt r := by simpa [filt, hj_eq] using hlt_d
        have hne_0 : σ r ≠ 0 := fun h0 ↦ by simp [h0] at hlt
        have hx0 : x 0 r = 0 := by
          by_contra hnz
          exact hne_0 (by simp [σ, hnz])
        have hne_emp : (filt r).Nonempty := ⟨j, hj_mem⟩
        have hmin_le : (filt r).min' hne_emp ≤ j := Finset.min'_le (filt r) j hj_mem
        have hσ_eq : σ r = ((filt r).min' hne_emp).castSucc.succ := by
          simp [σ, hx0, hne_emp]
        have hj_lt : j < (filt r).min' hne_emp := by
          rw [← hj_eq, hσ_eq, Fin.lt_def] at hlt
          exact Fin.lt_def.mpr (by simpa [Fin.val_succ, Fin.val_castSucc] using hlt)
        exact absurd hmin_le (not_le.mpr hj_lt)
      have hxeq : x i r = d j r := le_antisymm hx_le hge_d
      have hcel : ehlcpCellOffset d σ i r = d j r := by
        rw [← hj_eq]
        exact ehlcpCellOffset_succ_lt d σ (hj_eq.symm ▸ hlt)
      rw [hxeq, hcel, sub_self]
  · rw [ehlcpCellOffset_eq_zero_of_ge d σ hgt.le, sub_zero]
    have hi_isLt : i.val < m + 2 := i.isLt
    by_cases hx0 : x 0 r = 0
    · by_cases hf : (filt r).Nonempty
      · have hσ_eq : σ r = ((filt r).min' hf).castSucc.succ := by simp [σ, hx0, hf]
        have hlt_min : x ((filt r).min' hf).castSucc.succ r < d ((filt r).min' hf) r :=
          (Finset.mem_filter.mp (Finset.min'_mem (filt r) hf)).2
        have hi_pos : 0 < i.val := by rw [hσ_eq] at hgt; exact lt_trans (by simp) hgt
        let s : Fin (m + 1) := ⟨i.val - 1, by omega⟩
        have hs_eq : s.succ = i := Fin.ext (by simp [s]; omega)
        have hs_gt : ((filt r).min' hf).castSucc < s := by
          have hgt' : ((filt r).min' hf).val + 1 < i.val := by simpa [hσ_eq, Fin.lt_def] using hgt
          exact Fin.lt_def.mpr (by simp [s]; omega)
        simpa [hs_eq] using ehlcp_apply_succ_eq_zero_of_lt hd hx hlt_min s hs_gt
      · have hσ_eq : σ r = Fin.last (m + 1) := by simp [σ, hx0, hf]
        rw [hσ_eq] at hgt
        exact absurd hgt (not_lt.mpr (Fin.is_le i))
    · have hσ0 : σ r = 0 := by simp [σ, hx0]
      rw [hσ0] at hgt
      let s : Fin (m + 1) := ⟨i.val - 1, by omega⟩
      have hs_eq : s.succ = i := Fin.ext (by simp [s]; omega)
      have hmul0 : x 0 r * x s.succ r = 0 :=
        congr_fun (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ((hx.inf_eq_zero_forall hd).2 s)).2.2
          r
      simpa [hs_eq] using (mul_eq_zero.mp hmul0).resolve_left hx0

/-- **Column `ND`-`W` implies finite EHLCP solution sets**: for every positive threshold tuple
`d > 0` and every `q`, `ehlcpSolSet C d q` is finite whenever `HasColumnNDW C` holds. -/
theorem HasColumnNDW.finite_ehlcpSolSet {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} (hNDW : HasColumnNDW C)
    (d : Fin m → ι → ℝ) (q : ι → ℝ) (hd : ∀ j r, 0 < d j r) :
    (ehlcpSolSet C d q).Finite := by
  classical
  have hdet := hasColumnNDW_iff_forall_det_ne_zero.mp hNDW
  let sel : ehlcpSolSet C d q → (ι → Fin (m + 2)) :=
    fun x ↦ Classical.choose (ehlcp_cell_decomp hd (mem_ehlcpSolSet.mp x.property))
  have hsel_spec : ∀ x : ehlcpSolSet C d q, ∀ (i : Fin (m + 2)) (r : ι),
      i ≠ sel x r → x.val i r - ehlcpCellOffset d (sel x) i r = 0 :=
    fun x ↦ Classical.choose_spec (ehlcp_cell_decomp hd (mem_ehlcpSolSet.mp x.property))
  have hinj : Function.Injective sel := by
    intro x₁ x₂ hσ
    let σ := sel x₁
    have hvan₁ : ∀ (i : Fin (m + 2)) (r : ι), i ≠ σ r → x₁.val i r - ehlcpCellOffset d σ i r = 0 :=
      hsel_spec x₁
    have hvan₂ : ∀ (i : Fin (m + 2)) (r : ι), i ≠ σ r → x₂.val i r - ehlcpCellOffset d σ i r = 0 :=
      fun i r hne ↦ by simpa [σ, hσ] using hsel_spec x₂ i r (by simpa [σ, hσ] using hne)
    let y₁ : Fin (m + 2) → ι → ℝ := fun i r ↦ x₁.val i r - ehlcpCellOffset d σ i r
    let y₂ : Fin (m + 2) → ι → ℝ := fun i r ↦ x₂.val i r - ehlcpCellOffset d σ i r
    let v₁ : ι → ℝ := fun b ↦ y₁ 0 b - ∑ i : Fin (m + 1), y₁ i.succ b
    let v₂ : ι → ℝ := fun b ↦ y₂ 0 b - ∑ i : Fin (m + 1), y₂ i.succ b
    have hx1_lin : C 0 *ᵥ x₁.val 0 = q + ∑ i : Fin (m + 1), C i.succ *ᵥ x₁.val i.succ :=
      (isEHLCPSolution_iff.mp (mem_ehlcpSolSet.mp x₁.property)).1
    have hx2_lin : C 0 *ᵥ x₂.val 0 = q + ∑ i : Fin (m + 1), C i.succ *ᵥ x₂.val i.succ :=
      (isEHLCPSolution_iff.mp (mem_ehlcpSolSet.mp x₂.property)).1
    have hlin_sub :
        C 0 *ᵥ (y₁ 0 - y₂ 0) = ∑ i : Fin (m + 1), C i.succ *ᵥ (y₁ i.succ - y₂ i.succ) := by
      have h0 : y₁ 0 - y₂ 0 = x₁.val 0 - x₂.val 0 := by ext r; simp [y₁, y₂]
      have hs : ∀ i : Fin (m + 1), y₁ i.succ - y₂ i.succ = x₁.val i.succ - x₂.val i.succ :=
        fun i ↦ by ext r; simp [y₁, y₂]
      rw [h0, Matrix.mulVec_sub, hx1_lin, hx2_lin, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i, Matrix.mulVec_sub]
    have hdiff_van : ∀ (i : Fin (m + 2)) (r : ι), i ≠ σ r → (y₁ - y₂) i r = 0 := by
      intro i r hne
      change y₁ i r - y₂ i r = 0
      dsimp [y₁, y₂]
      rw [hvan₁ i r hne, hvan₂ i r hne, sub_zero]
    have hRv : columnRepresentative C σ *ᵥ (v₁ - v₂) = 0 := by
      have hv_eq : (fun b ↦ (y₁ - y₂) 0 b - ∑ i : Fin (m + 1), (y₁ - y₂) i.succ b) = v₁ - v₂ := by
        ext b
        simp only [v₁, v₂, Pi.sub_apply, Finset.sum_sub_distrib]
        ring
      rw [← hv_eq, ← sub_sum_mulVec_eq_rep_mulVec C hdiff_van]
      simpa [Pi.sub_apply] using sub_eq_zero.mpr hlin_sub
    have hv_eq : v₁ = v₂ := sub_eq_zero.mp (Matrix.mulVec_injective_of_det_ne_zero
      (hdet _ (isColumnRepresentative_columnRepresentative C σ)) (by simpa using hRv))
    ext i r
    by_cases hi : i = σ r
    · subst hi
      have hvb := congr_fun hv_eq r
      cases hσr : σ r using Fin.cases with
      | zero =>
        have hs1 : ∑ j : Fin (m + 1), y₁ j.succ r = 0 := Finset.sum_eq_zero fun j _ ↦
          hvan₁ j.succ r (hσr ▸ Fin.succ_ne_zero j)
        have hs2 : ∑ j : Fin (m + 1), y₂ j.succ r = 0 := Finset.sum_eq_zero fun j _ ↦
          hvan₂ j.succ r (hσr ▸ Fin.succ_ne_zero j)
        simp only [v₁, v₂, hs1, hs2, sub_zero] at hvb
        have hxy : y₁ 0 r = y₂ 0 r := by simpa [hσr] using hvb
        simpa [y₁, y₂, hσr] using hxy
      | succ s =>
        have h01 : y₁ 0 r = 0 := hvan₁ 0 r (hσr ▸ (Fin.succ_ne_zero s).symm)
        have h02 : y₂ 0 r = 0 := hvan₂ 0 r (hσr ▸ (Fin.succ_ne_zero s).symm)
        have hs1 : ∑ j : Fin (m + 1), y₁ j.succ r = y₁ s.succ r := Finset.sum_eq_single s
          (fun j _ hjs ↦ hvan₁ j.succ r (hσr ▸ fun h ↦ hjs (Fin.succ_inj.mp h)))
          (fun hs ↦ absurd (Finset.mem_univ s) hs)
        have hs2 : ∑ j : Fin (m + 1), y₂ j.succ r = y₂ s.succ r := Finset.sum_eq_single s
          (fun j _ hjs ↦ hvan₂ j.succ r (hσr ▸ fun h ↦ hjs (Fin.succ_inj.mp h)))
          (fun hs ↦ absurd (Finset.mem_univ s) hs)
        simp only [v₁, v₂, h01, h02, hs1, hs2, zero_sub, neg_inj] at hvb
        have hxy : y₁ s.succ r = y₂ s.succ r := by simpa [hσr] using hvb
        simpa [y₁, y₂, hσr] using hxy
    · have h1 := hvan₁ i r hi
      have h2 := hvan₂ i r hi
      change x₁.val i r - ehlcpCellOffset d σ i r = 0 at h1
      change x₂.val i r - ehlcpCellOffset d σ i r = 0 at h2
      linarith
  exact @Set.toFinite _ _ (Finite.of_injective sel hinj)

private lemma ehlcp_cell_point_comp {m : ℕ} {ι : Type*}
    (σ : ι → Fin (m + 2)) {d : Fin m → ι → ℝ} {a : Fin (m + 2) → ι → ℝ}
    (hd_pos : ∀ j r, 0 < d j r)
    (ha_nn : ∀ r, 0 ≤ a (σ r) r)
    (ha_le : ∀ (j : Fin m) (r : ι), σ r = j.castSucc.succ → a (σ r) r ≤ d j r)
    (r : ι) :
    let x : Fin (m + 2) → ℝ := fun i ↦ ehlcpCellOffset d σ i r + if i = σ r then a i r else 0
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 * x 1 = 0 ∧
      ∀ j : Fin m, 0 ≤ d j r - x j.castSucc.succ ∧ 0 ≤ x j.succ.succ ∧
        (d j r - x j.castSucc.succ) * x j.succ.succ = 0 := by
  intro x
  have h01 : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 * x 1 = 0 := by
    by_cases hσ0 : σ r = 0
    · have hcel : ehlcpCellOffset d σ 1 r = 0 := by
        refine ehlcpCellOffset_eq_zero_of_ge d σ ?_
        rw [hσ0]; exact Fin.zero_le _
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
              rw [← h1_eq]
              exact ehlcpCellOffset_succ_lt d σ h1_lt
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
    have hcel1 : ehlcpCellOffset d σ j.castSucc.succ r = 0 :=
      ehlcpCellOffset_eq_zero_of_ge d σ (by change (σ r).val ≤ j.val + 1; omega)
    have hxa : x j.castSucc.succ = 0 := by simp [x, hne1, hcel1]
    have hne2 : j.succ.succ ≠ σ r := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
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
        have hlt' : j'.castSucc.succ < σ r := by change j.val + 2 < (σ r).val; exact hlt2
        have hcel2 : ehlcpCellOffset d σ j.succ.succ r = d j' r := by
          rw [← hj'_eq]
          exact ehlcpCellOffset_succ_lt d σ hlt'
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
    (hd_pos : ∀ j r, 0 < d j r)
    (ha_nn : ∀ r, 0 ≤ a (σ r) r)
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

/-- If `EHLCP(C, d, q)` has finitely many solutions for all positive `d` and all `q`, then `C` has
the column `ND`-`W` property. -/
theorem hasColumnNDW_of_forall_finite_ehlcpSolSet {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ}
    (hfin : ∀ (d : Fin m → ι → ℝ) (q : ι → ℝ), (∀ j r, 0 < d j r) →
      (ehlcpSolSet C d q).Finite) :
    HasColumnNDW C := by
  classical
  by_contra hNDW
  rw [hasColumnNDW_iff_forall_det_ne_zero] at hNDW
  push Not at hNDW
  obtain ⟨R, hR, hdet⟩ := hNDW
  obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR
  obtain ⟨v, hv_ne, hRv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let d : Fin m → ι → ℝ := fun _ r ↦ 2 * |v r| + 1
  have hd_pos : ∀ j r, 0 < d j r := fun j r ↦ by dsimp [d]; positivity
  let a : ℝ → Fin (m + 2) → ι → ℝ :=
    fun t i r ↦ if i = 0 then |v r| + t * v r else |v r| - t * v r
  let x : ℝ → Fin (m + 2) → ι → ℝ :=
    fun t i r ↦ ehlcpCellOffset d σ i r + if i = σ r then a t i r else 0
  let q : ι → ℝ := C 0 *ᵥ x 0 0 - ∑ i : Fin (m + 1), C i.succ *ᵥ x 0 i.succ
  let Δ : Fin (m + 2) → ι → ℝ :=
    Fin.cons (fun r ↦ if σ r = 0 then v r else 0)
      (fun i r ↦ if σ r = i.succ then -v r else 0)
  have hΔ_vanish : ∀ (i : Fin (m + 2)) (r : ι), i ≠ σ r → Δ i r = 0 := fun i r hne ↦ by
    cases i using Fin.cases with
    | zero => simp [Δ, hne.symm]
    | succ s => simp [Δ, hne.symm]
  have hΔ_vec : (fun r ↦ Δ 0 r - ∑ i : Fin (m + 1), Δ i.succ r) = v := by
    ext r
    cases hσ : σ r using Fin.cases with
    | zero =>
      have h0 : Δ 0 r = v r := by simp [Δ, hσ]
      have hs : ∑ i : Fin (m + 1), Δ i.succ r = 0 := Finset.sum_eq_zero fun i _ ↦
        hΔ_vanish i.succ r (hσ ▸ Fin.succ_ne_zero i)
      rw [h0, hs, sub_zero]
    | succ s =>
      have h0 : Δ 0 r = 0 := hΔ_vanish 0 r (hσ ▸ (Fin.succ_ne_zero s).symm)
      have hs : ∑ i : Fin (m + 1), Δ i.succ r = Δ s.succ r := Finset.sum_eq_single s
        (fun i _ his ↦ hΔ_vanish i.succ r (hσ ▸ fun h ↦ his (Fin.succ_inj.mp h)))
        (fun hs ↦ absurd (Finset.mem_univ s) hs)
      have hss : Δ s.succ r = -v r := by simp [Δ, hσ]
      rw [h0, hs, hss, zero_sub, neg_neg]
  have hΔ_lin : C 0 *ᵥ Δ 0 - ∑ i : Fin (m + 1), C i.succ *ᵥ Δ i.succ = 0 := by
    rw [sub_sum_mulVec_eq_rep_mulVec C hΔ_vanish, hΔ_vec, hRv]
  have hx_step : ∀ t : ℝ, x t = x 0 + t • Δ := by
    intro t
    ext i r
    simp only [x, a, Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases i using Fin.cases with
    | zero =>
      by_cases hσ : σ r = 0
      · simp [hσ]; ring
      · simp [hσ, Ne.symm hσ]
    | succ s =>
      by_cases hσ : σ r = s.succ
      · simp [hσ]; ring
      · simp [hσ, Ne.symm hσ]
  have hsub_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ ehlcpSolSet C d q := by
    intro t ht
    rw [mem_ehlcpSolSet]
    have ha_nn : ∀ r, 0 ≤ a t (σ r) r := fun r ↦ by
      have htv : |t * v r| ≤ |v r| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have hb := abs_le.mp htv
      by_cases hσ : σ r = 0
      · simp only [a, hσ, ↓reduceIte]; linarith
      · simp only [a, hσ, ↓reduceIte]; linarith
    have ha_le : ∀ (j : Fin m) (r : ι), σ r = j.castSucc.succ → a t (σ r) r ≤ d j r := by
      intro j r hσ
      have htv : |t * v r| ≤ |v r| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have hb := abs_le.mp htv
      have hne0 : σ r ≠ 0 := hσ ▸ Fin.succ_ne_zero j.castSucc
      simp only [a, d, hne0, ↓reduceIte]
      linarith [abs_nonneg (v r)]
    have hlin : C 0 *ᵥ x t 0 = q + ∑ i : Fin (m + 1), C i.succ *ᵥ x t i.succ := by
      have hsub : C 0 *ᵥ x t 0 - ∑ i : Fin (m + 1), C i.succ *ᵥ x t i.succ = q := by
        have hx0 : x t 0 = x 0 0 + t • Δ 0 := congr_fun (hx_step t) 0
        have hxs : ∀ i : Fin (m + 1), x t i.succ = x 0 i.succ + t • Δ i.succ :=
          fun i ↦ congr_fun (hx_step t) i.succ
        rw [hx0, Matrix.mulVec_add, Matrix.mulVec_smul]
        have hsum : (∑ i : Fin (m + 1), C i.succ *ᵥ x t i.succ) =
            (∑ i : Fin (m + 1), C i.succ *ᵥ x 0 i.succ) +
              t • ∑ i : Fin (m + 1), C i.succ *ᵥ Δ i.succ := by
          simp_rw [hxs, Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib,
            ← Finset.smul_sum]
        rw [hsum]
        calc (C 0 *ᵥ x 0 0 + t • (C 0 *ᵥ Δ 0)) -
              ((∑ i : Fin (m + 1), C i.succ *ᵥ x 0 i.succ) +
                t • ∑ i : Fin (m + 1), C i.succ *ᵥ Δ i.succ)
            = (C 0 *ᵥ x 0 0 - ∑ i : Fin (m + 1), C i.succ *ᵥ x 0 i.succ) +
                t • (C 0 *ᵥ Δ 0 - ∑ i : Fin (m + 1), C i.succ *ᵥ Δ i.succ) := by
                ext r; simp; ring
          _ = q := by rw [hΔ_lin, smul_zero, add_zero]
      exact sub_eq_iff_eq_add.mp hsub
    exact ehlcp_cell_isSolution σ hd_pos ha_nn ha_le (x t) (fun _ _ ↦ rfl) hlin
  have hinj : Set.InjOn x (Set.Icc (0 : ℝ) 1) := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv_ne
    intro t₁ _ t₂ _ heq
    have hcomp := congr_fun (congr_fun heq (σ r₀)) r₀
    simp only [x, a, ↓reduceIte, add_right_inj] at hcomp
    by_cases hσ : σ r₀ = 0
    · simp only [hσ, ↓reduceIte] at hcomp
      exact mul_right_cancel₀ hr₀ (by linarith)
    · simp only [hσ, ↓reduceIte] at hcomp
      exact mul_right_cancel₀ hr₀ (by linarith)
  have hinf_Icc : (Set.Icc (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite zero_lt_one).mono Set.Ioo_subset_Icc_self
  exact absurd ((hfin d q hd_pos).subset (Set.image_subset_iff.mpr hsub_mem))
    (hinf_Icc.image hinj)

/-- **Finiteness characterization of column `ND`-`W`**: a tuple `C : Fin (m + 2) → Matrix ι ι ℝ`
has the column `ND`-`W` property if and only if `EHLCP(C, d, q)` has finitely many solutions for
every positive threshold tuple `d > 0` and every `q`. -/
theorem hasColumnNDW_iff_forall_finite_ehlcpSolSet {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} :
    HasColumnNDW C ↔
      ∀ (d : Fin m → ι → ℝ) (q : ι → ℝ),
        (∀ j r, 0 < d j r) → (ehlcpSolSet C d q).Finite :=
  ⟨fun hNDW d q hd ↦ hNDW.finite_ehlcpSolSet d q hd, hasColumnNDW_of_forall_finite_ehlcpSolSet⟩

end Complementarity
