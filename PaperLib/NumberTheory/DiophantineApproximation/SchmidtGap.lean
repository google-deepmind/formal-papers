/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproximationDomain
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SuccessiveMinima

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.NumberTheory.NumberField.Global.Approximation.Evertse
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtHyperplane
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtMinima

/-!
# Hyperplane finiteness under a last-minimum gap for Schmidt's Subspace Theorem

This module proves **Theorem (P2)** (`NumberField.SchmidtGap.exists_finset_hyperplanes_of_gap`)
from **Theorem (P1)** (`SchmidtHyperplane.exists_finset_hyperplanes_of_weight_zero`): for arbitrary
exponents `c` and `δ > 0`, whenever `μ_{n-1}(Q) / μ_n(Q) ≤ Q ^ (-δ)`, the hyperplane spanned by the
first `n - 1` vectors of any realizing basis lies in a fixed finite set of proper subspaces.

It also exports shared helper lemmas for unitriangular basis changes, strict-gap span
identification, and finite grid approximation used in exterior-power descent.
-/

public section

open Finset Module NumberField NumberField.mixedEmbedding
open TauCeti.NumberField NumberField.SchmidtMinima NumberField.SchmidtHyperplane
open scoped Matrix Pointwise

namespace NumberField.SchmidtGap

variable {K : Type*} [Field K] [NumberField K]

/-! ### Shared helpers: unitriangular bases, strict-gap span identification, and finite grids -/

section Helpers

omit [NumberField K] in
/-- A unitriangular adjustment `y j = x j + ∑ l < j, ξ j l • x l` preserves linear independence. -/
theorem linearIndependent_unitriangular {n : ℕ} {x : Fin n → Fin n → K}
    (hx : LinearIndependent K x) (ξ : Fin n → Fin n → K) :
    LinearIndependent K fun j : Fin n ↦ x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l := by
  classical
  let y : Fin n → Fin n → K := fun j ↦ x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l
  rw [Fintype.linearIndependent_iff]
  intro a ha
  -- Express `∑ j, a j • y j` in the basis `x`.
  have hsum : ∑ l : Fin n, (a l + ∑ j ∈ univ.filter (l < ·), a j * ξ j l) • x l = 0 := by
    have h1 : ∑ j : Fin n, a j • y j =
        (∑ l : Fin n, a l • x l) +
          ∑ l : Fin n, (∑ j ∈ univ.filter (l < ·), a j * ξ j l) • x l := by
      simp only [y, smul_add, sum_add_distrib, smul_sum, smul_smul]
      congr 1
      calc ∑ j : Fin n, ∑ l ∈ univ.filter (· < j), (a j * ξ j l) • x l
          = ∑ j : Fin n, ∑ l : Fin n, if l < j then (a j * ξ j l) • x l else 0 :=
            sum_congr rfl fun j _ ↦ sum_filter _ _
        _ = ∑ l : Fin n, ∑ j : Fin n, if l < j then (a j * ξ j l) • x l else 0 := sum_comm
        _ = ∑ l : Fin n, ∑ j ∈ univ.filter (l < ·), (a j * ξ j l) • x l :=
            sum_congr rfl fun l _ ↦ (sum_filter _ _).symm
        _ = ∑ l : Fin n, (∑ j ∈ univ.filter (l < ·), a j * ξ j l) • x l :=
            sum_congr rfl fun l _ ↦ sum_smul.symm
    have h2 : ∑ j : Fin n, a j • y j =
        ∑ l : Fin n, (a l + ∑ j ∈ univ.filter (l < ·), a j * ξ j l) • x l := by
      rw [h1, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ (add_smul _ _ _).symm
    rwa [h2] at ha
  have hcoeff : ∀ l : Fin n, a l + ∑ j ∈ univ.filter (l < ·), a j * ξ j l = 0 :=
    Fintype.linearIndependent_iff.mp hx _ hsum
  -- Prove `a j = 0` by downward induction on `j.1`.
  have hdown : ∀ m : ℕ, ∀ j : Fin n, n - m ≤ j.val → a j = 0 := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      have hrest : ∑ r ∈ univ.filter (j < ·), a r * ξ r j = 0 :=
        sum_eq_zero fun r hr ↦ by
          have hlt : j < r := (mem_filter.mp hr).2
          rw [ih r (by omega), zero_mul]
      have h0 := hcoeff j
      rw [hrest, add_zero] at h0
      exact h0
  intro j
  exact hdown n j (by omega)

/-- A unitriangular adjustment preserves every initial span `span {x 0, …, x (k - 1)}`. -/
theorem span_init_unitriangular_eq {n : ℕ} {x : Fin n → Fin n → K}
    (hx : LinearIndependent K x) (ξ : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K ((fun j : Fin n ↦ x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l) ''
        {l : Fin n | l.val < k}) =
      Submodule.span K (x '' {l : Fin n | l.val < k}) := by
  classical
  let y : Fin n → Fin n → K := fun j ↦ x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l
  have hy : LinearIndependent K y := linearIndependent_unitriangular hx ξ
  have hle : Submodule.span K (y '' {l : Fin n | l.val < k}) ≤
      Submodule.span K (x '' {l : Fin n | l.val < k}) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    refine Submodule.add_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩) ?_
    refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
    have hlt : l < j := (mem_filter.mp hl).2
    exact Submodule.subset_span ⟨l, show l.val < k from lt_trans (Fin.lt_def.mp hlt) hj, rfl⟩
  have hdim_y : finrank K (Submodule.span K (y '' {l : Fin n | l.val < k})) = k := by
    rw [Set.image_eq_range]
    refine (finrank_span_eq_card (hy.comp _ Subtype.val_injective)).trans ?_
    simpa [Fintype.card_fin] using Fintype.card_fin_lt_of_le (n := n) hk
  have hdim_x : finrank K (Submodule.span K (x '' {l : Fin n | l.val < k})) = k := by
    rw [Set.image_eq_range]
    refine (finrank_span_eq_card (hx.comp _ Subtype.val_injective)).trans ?_
    simpa [Fintype.card_fin] using Fintype.card_fin_lt_of_le (n := n) hk
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim_y.trans hdim_x.symm)

/-- If `n - 1` linearly independent vectors `y` lie in `Λ ∩ (t • B)` with `t < μ_{n-1}`, then
`span (range y)` equals the `(n - 1)`-hyperplane of every realizing basis `x`. -/
theorem span_range_eq_span_init_of_lt_last {n : ℕ} (hn : 2 ≤ n)
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    {c : AbsoluteValue K ℝ → Fin n → ℝ} {Q t : ℝ} (hQ : 0 < Q) (ht : 0 < t)
    {y : Fin (n - 1) → Fin n → K} (hy_li : LinearIndependent K y)
    (hy_mod : ∀ a, y a ∈ approxModule S₀ L c Q)
    (hy_body : ∀ a, (fun j ↦ mixedEmbedding K (y a j)) ∈ t • approxBody L c Q)
    (ht_lt : t < (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (n - 1))
    {x : Fin n → Fin n → K} (hx_li : LinearIndependent K x)
    (hx_mod : ∀ l, x l ∈ approxModule S₀ L c Q)
    (hx_body : ∀ l : Fin n, (fun j ↦ mixedEmbedding K (x l j)) ∈
      (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q) :
    Submodule.span K (Set.range y) = Submodule.span K (x '' {l : Fin n | l.val < n - 1}) := by
  classical
  let Λ := approxModule S₀ L c Q
  let _ := discreteTopology_mixedImage_approxModule hLfin c Q
  let _ := isZLattice_mixedImage_approxModule hLfin c hQ.ne'
  let B : ConvexBody (Fin n → mixedSpace K) :=
    ⟨approxBody L c Q, convex_approxBody L c Q, isCompact_approxBody hLinf c Q,
      ⟨0, mem_of_mem_nhds (approxBody_mem_nhds_zero L c hQ)⟩⟩
  have hcoe : (B : Set (Fin n → mixedSpace K)) = approxBody L c Q := ConvexBody.coe_mk _ _ _ _
  have hB0 : (0 : Fin n → mixedSpace K) ∈ interior (B : Set (Fin n → mixedSpace K)) := by
    rw [hcoe]; exact mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)
  let U : Submodule K (Fin n → K) := Submodule.span K {a | a ∈ Λ ∧
    (fun j ↦ mixedEmbedding K (a j)) ∈ t • (B : Set (Fin n → mixedSpace K))}
  have hyU : Submodule.span K (Set.range y) ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨hy_mod a, hcoe.symm ▸ hy_body a⟩
  have hge : n - 1 ≤ finrank K U := by
    have hdy : finrank K (Submodule.span K (Set.range y)) = n - 1 := by
      rw [finrank_span_eq_card hy_li, Fintype.card_fin]
    exact hdy ▸ Submodule.finrank_mono hyU
  have hle : finrank K U ≤ n - 1 := by
    by_contra hgt
    push Not at hgt
    have h1 := (Submodule.successiveMinimum_le_iff_lt_finrank_span (Λ := Λ) hB0
      (by simp; omega : n - 1 < Fintype.card (Fin n)) ht).mpr hgt
    rw [hcoe] at h1
    exact (not_le_of_gt ht_lt) h1
  have hdimU : finrank K U = n - 1 := le_antisymm hle hge
  have hy_eq_U : Submodule.span K (Set.range y) = U :=
    Submodule.eq_of_le_of_finrank_eq hyU
      (by rw [finrank_span_eq_card hy_li, Fintype.card_fin, hdimU])
  have hU_eq_x := Submodule.span_setOf_mem_eq_span_image (Λ := Λ) hB0 ht
    (x := x ∘ Fin.cast (Fintype.card_fin n))
    (hx_li.comp _ (Fin.cast_injective _)) (fun l ↦ hx_mod _) (fun l ↦ by
      rw [hcoe]; simpa using hx_body (Fin.cast (Fintype.card_fin n) l))
  have hdim_eq : finrank K (Submodule.span K {a | a ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (a j)) ∈ t • (B : Set (Fin n → mixedSpace K))}) = n - 1 := hdimU
  rw [hy_eq_U]
  refine hU_eq_x.trans ?_
  rw [hdim_eq]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨Fin.cast (Fintype.card_fin n) l, by simpa using hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Fin.cast (Fintype.card_fin n).symm l, by simpa using hl, by simp⟩

/-- No infinite place of a number field is nonarchimedean. -/
theorem infinitePlace_not_isNonarchimedean (v : InfinitePlace K) :
    ¬IsNonarchimedean (v.val : K → ℝ) := by
  intro hna
  have h1 : v.val (1 + 1 : K) ≤ max (v.val 1) (v.val 1) := hna 1 1
  have h2 : v.val (1 + 1 : K) = (2 : ℝ) := by
    change v (1 + 1 : K) = 2
    rw [← InfinitePlace.norm_embedding_eq, map_add, map_one, one_add_one_eq_two,
      Complex.norm_ofNat]
  rw [map_one, max_self, h2] at h1
  norm_num at h1

/-- Every finite place of a number field is nonarchimedean. -/
theorem finitePlace_isNonarchimedean (v : FinitePlace K) :
    IsNonarchimedean (v.val : K → ℝ) := v.add_le

/-- Bounding `|log μ / log Q|` from polynomial bounds `c_lo * Q^(-A) ≤ μ ≤ c_hi * Q^(n * A)`
when `1 ≤ log Q`. -/
theorem abs_log_div_log_le {c_lo c_hi μ Q A : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (hμ : 0 < μ) (hQ : 0 < Q) (hlogQ : 1 ≤ Real.log Q)
    (hA : 0 ≤ A) (hlo : c_lo * Q ^ (-A) ≤ μ) (hhi : μ ≤ c_hi * Q ^ ((n : ℝ) * A)) :
    |Real.log μ / Real.log Q| ≤ max |Real.log c_lo| |Real.log c_hi| + (n : ℝ) * A + 1 := by
  have hlogQ_pos : 0 < Real.log Q := zero_lt_one.trans_le hlogQ
  have hM_nn : 0 ≤ max |Real.log c_lo| |Real.log c_hi| :=
    (abs_nonneg _).trans (le_max_left _ _)
  have hlog_lo : Real.log c_lo - A * Real.log Q ≤ Real.log μ := by
    have h1 := Real.log_le_log (mul_pos hc_lo (Real.rpow_pos_of_pos hQ _)) hlo
    rw [Real.log_mul hc_lo.ne' (Real.rpow_pos_of_pos hQ _).ne', Real.log_rpow hQ] at h1
    linarith
  have hlog_hi : Real.log μ ≤ Real.log c_hi + (n : ℝ) * A * Real.log Q := by
    have h1 := Real.log_le_log hμ hhi
    rw [Real.log_mul hc_hi.ne' (Real.rpow_pos_of_pos hQ _).ne', Real.log_rpow hQ] at h1
    linarith
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hlogQ_pos]
    have h1 : -(max |Real.log c_lo| |Real.log c_hi| * Real.log Q) ≤ Real.log c_lo := by
      have ha : -max |Real.log c_lo| |Real.log c_hi| ≤ Real.log c_lo :=
        neg_le_of_abs_le (le_max_left _ _)
      have hb : max |Real.log c_lo| |Real.log c_hi| ≤
          max |Real.log c_lo| |Real.log c_hi| * Real.log Q :=
        le_mul_of_one_le_right hM_nn hlogQ
      linarith
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have h2 : A * Real.log Q ≤ (n : ℝ) * A * Real.log Q := by
      calc A * Real.log Q = 1 * (A * Real.log Q) := (one_mul _).symm
        _ ≤ (n : ℝ) * (A * Real.log Q) :=
            mul_le_mul_of_nonneg_right hn1 (mul_nonneg hA hlogQ_pos.le)
        _ = (n : ℝ) * A * Real.log Q := by ring
    linarith
  · rw [div_le_iff₀ hlogQ_pos]
    have h1 : Real.log c_hi ≤ max |Real.log c_lo| |Real.log c_hi| * Real.log Q :=
      ((le_abs_self _).trans (le_max_right _ _)).trans (le_mul_of_one_le_right hM_nn hlogQ)
    linarith

/-- Covering a compact interval `[-M₀, M₀]` by a finite grid of mesh `ε > 0`. -/
theorem exists_grid_approx {M₀ ε : ℝ} (_hM₀ : 0 ≤ M₀) (hε : 0 < ε) :
    let N_g : ℕ := ⌈M₀ / ε⌉₊ + 1
    ∀ t : ℝ, |t| ≤ M₀ →
      ∃ g ∈ Finset.Icc (-(N_g : ℤ)) (N_g : ℤ), (g : ℝ) * ε ≤ t ∧ t ≤ (g : ℝ) * ε + ε := by
  intro N_g t ht
  let g : ℤ := ⌊t / ε⌋
  have hfl1 : (g : ℝ) ≤ t / ε := Int.floor_le (t / ε)
  have hfl2 : t / ε < (g : ℝ) + 1 := Int.lt_floor_add_one (t / ε)
  have hlo : (g : ℝ) * ε ≤ t := (le_div_iff₀ hε).mp hfl1
  have hhi : t ≤ (g : ℝ) * ε + ε := by
    have := (div_lt_iff₀ hε).mp hfl2
    linarith
  have habs_div : |t / ε| ≤ M₀ / ε := by
    rw [abs_div, abs_of_pos hε]
    exact div_le_div_of_nonneg_right ht hε.le
  have hceil : M₀ / ε ≤ (⌈M₀ / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hg_hi : g ≤ (N_g : ℤ) := by
    have : (g : ℝ) ≤ (N_g : ℝ) := by
      have ht1 : t / ε ≤ M₀ / ε := (le_abs_self _).trans habs_div
      have : (⌈M₀ / ε⌉₊ : ℝ) + 1 = (N_g : ℝ) := by simp [N_g]
      linarith
    exact_mod_cast this
  have hg_lo : -(N_g : ℤ) ≤ g := by
    have : -(N_g : ℝ) ≤ (g : ℝ) := by
      have ht2 : -(M₀ / ε) ≤ t / ε := neg_le_of_abs_le habs_div
      have : (⌈M₀ / ε⌉₊ : ℝ) + 1 = (N_g : ℝ) := by simp [N_g]
      linarith
    exact_mod_cast this
  exact ⟨g, Finset.mem_Icc.mpr ⟨hg_lo, hg_hi⟩, hlo, hhi⟩


end Helpers

/-! ### Section 1: (P1) ⟹ (P2) — Hyperplane finiteness under a last-minimum gap -/

section TheoremP2

/-- **Theorem (P2)** (Bombieri–Gubler §7.5, hyperplane finiteness under a last-minimum gap):
for `n ≥ 2`, arbitrary exponents `c`, and `δ > 0`, there exist `Q₀ ≥ 1` and a finite set `T` of
proper subspaces of `K^n` such that whenever `Q ≥ Q₀` and `μ_{n-1}(Q) / μ_n(Q) ≤ Q ^ (-δ)`, every
realizing basis `x` has its hyperplane `span {x 0, …, x (n - 2)}` in `T`. -/
theorem exists_finset_hyperplanes_of_gap {n : ℕ} (hn : 2 ≤ n)
    (S₀ : Finset (FinitePlace K))
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q₀ : ℝ) (T : Finset (Submodule K (Fin n → K))),
      1 ≤ Q₀ ∧
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ {Q : ℝ}, Q₀ ≤ Q →
        (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (n - 2) /
          (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (n - 1) ≤ Q ^ (-δ) →
        ∀ {x : Fin n → Fin n → K},
          LinearIndependent K x →
          (∀ l, x l ∈ approxModule S₀ L c Q) →
          (∀ l : Fin n, (fun j ↦ mixedEmbedding K (x l j)) ∈
            (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q) →
          Submodule.span K (x '' {l : Fin n | l.val < n - 1}) ∈ T := by
  classical
  let D : ℕ := finrank ℚ K
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Evertse constant and Minkowski / polynomial successive-minimum bounds.
  obtain ⟨C_ev, hEv⟩ := NumberField.exists_evertse (K := K) n
  let C : ℝ := max 1 C_ev
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  obtain ⟨c_lo, c_hi, hc_lo_pos, hc_hi_pos, hpoly⟩ :=
    successiveMinimum_poly_bounds (by omega : 1 ≤ n) S₀ hLinf hLfin
  obtain ⟨A₁, A₂, hA₁_pos, hA₂_pos, hMink⟩ :=
    minkowski_prod_successiveMinimum_bounds S₀ hLinf hLfin
  -- Uniform bounds on `log μ_l / log Q` and `∑ log μ_l / log Q + approxWeight / D` for `Q ≥ exp 1`.
  let M_sum : ℝ := max |Real.log A₁| |Real.log A₂| / D
  have hM_sum_nn : 0 ≤ M_sum := div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hD_pos.le
  let M₀ : ℝ := max |Real.log c_lo| |Real.log c_hi| + (n : ℝ) * approxAbsWeight S₀ c / D + 1
  have habs_nn : 0 ≤ approxAbsWeight S₀ c := by
    rw [approxAbsWeight_def]
    exact add_nonneg
      (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _))
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM₀_nn : 0 ≤ M₀ := by
    have : 0 ≤ max |Real.log c_lo| |Real.log c_hi| := le_trans (abs_nonneg _) (le_max_left _ _)
    positivity
  -- Finite grid of mesh `ε = δ / (16 * n)` and finite family of zero-weight shifted exponents `c'`.
  let ε : ℝ := δ / (16 * n)
  have hε_pos : 0 < ε := by positivity
  let δ' : ℝ := δ / (8 * n)
  have hδ'_pos : 0 < δ' := by positivity
  let N_g : ℕ := ⌈M₀ / ε⌉₊ + 1
  let Idx := (InfinitePlace K → Equiv.Perm (Fin n)) ×
    (Fin n → {z : ℤ // z ∈ Finset.Icc (-(N_g : ℤ)) (N_g : ℤ)})
  let s_shift : Idx → Fin n → ℝ := fun p j ↦
    (p.2 j : ℝ) * ε + if j.val = n - 1 then -(δ / 2) else δ / (2 * ((n - 1 : ℕ) : ℝ))
  let Δ : Idx → ℝ := fun p ↦
    (approxWeight S₀ c + (D : ℝ) * ∑ j : Fin n, (p.2 j : ℝ) * ε) / ((D : ℝ) * n)
  let c' : Idx → AbsoluteValue K ℝ → Fin n → ℝ := fun p abv i ↦
    if h : ∃ v : InfinitePlace K, v.val = abv then
      c abv i + s_shift p ((p.1 h.choose).symm i) - Δ p
    else c abv i
  have hc'_inf (p : Idx) (v : InfinitePlace K) (i : Fin n) :
      c' p v.val i = c v.val i + s_shift p ((p.1 v).symm i) - Δ p := by
    have h : ∃ w : InfinitePlace K, w.val = v.val := ⟨v, rfl⟩
    have hch : h.choose = v := Subtype.ext h.choose_spec
    simp only [c', h, ↓reduceDIte, hch]
  have hc'_fin (p : Idx) (v : FinitePlace K) (i : Fin n) : c' p v.val i = c v.val i := by
    have h : ¬∃ w : InfinitePlace K, w.val = v.val := by
      rintro ⟨w, hw⟩
      exact infinitePlace_not_isNonarchimedean w (hw ▸ finitePlace_isNonarchimedean v)
    simp only [c', h, ↓reduceDIte]
  have hc'_weight0 (p : Idx) : approxWeight S₀ (c' p) = 0 := by
    rw [approxWeight_def]
    have hsum_ite :
        ∑ j : Fin n, (if j.val = n - 1 then -(δ / 2) else δ / (2 * ((n - 1 : ℕ) : ℝ))) = 0 := by
      let jlast : Fin n := ⟨n - 1, by omega⟩
      rw [← add_sum_erase univ _ (mem_univ jlast)]
      have h1 : (if jlast.val = n - 1 then -(δ / 2) else δ / (2 * ((n - 1 : ℕ) : ℝ))) = -(δ / 2) :=
        by simp [jlast]
      have h2 : ∑ j ∈ univ.erase jlast,
            (if j.val = n - 1 then -(δ / 2) else δ / (2 * ((n - 1 : ℕ) : ℝ))) = δ / 2 := by
        have hcon : ∑ j ∈ univ.erase jlast,
              (if j.val = n - 1 then -(δ / 2) else δ / (2 * ((n - 1 : ℕ) : ℝ))) =
            ∑ _ ∈ univ.erase jlast, (δ / (2 * ((n - 1 : ℕ) : ℝ))) :=
          sum_congr rfl fun j hj ↦ by
            have hne : j.val ≠ n - 1 := fun heq ↦ (mem_erase.mp hj).1 (Fin.ext heq)
            simp only [hne, ↓reduceIte]
        rw [hcon, sum_const, card_erase_of_mem (mem_univ jlast), card_fin, nsmul_eq_mul]
        field_simp [hn1_pos.ne']
      linarith
    have hsum_s (v : InfinitePlace K) :
        ∑ i : Fin n, s_shift p ((p.1 v).symm i) = ∑ j : Fin n, (p.2 j : ℝ) * ε := by
      rw [Equiv.sum_comp (p.1 v).symm (s_shift p)]
      simp only [s_shift, sum_add_distrib, hsum_ite, add_zero]
    have hinf_sum : ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, c' p v.val i =
        (∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, c v.val i) +
          (D : ℝ) * (∑ j : Fin n, (p.2 j : ℝ) * ε) - (D : ℝ) * n * Δ p := by
      have hstep (v : InfinitePlace K) :
          ∑ i : Fin n, c' p v.val i =
            (∑ i : Fin n, c v.val i) + (∑ j : Fin n, (p.2 j : ℝ) * ε) - n * Δ p := by
        simp_rw [hc'_inf p v, sum_sub_distrib, sum_add_distrib, hsum_s v, sum_const, card_fin,
          nsmul_eq_mul]
      simp_rw [hstep, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul]
      have hDsum : (∑ v : InfinitePlace K, (v.mult : ℝ)) = (D : ℝ) := by
        rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      rw [hDsum]
      ring
    have hfin_sum : ∑ v ∈ S₀, ∑ i : Fin n, c' p v.val i = ∑ v ∈ S₀, ∑ i : Fin n, c v.val i :=
      sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ hc'_fin p v i
    rw [hinf_sum, hfin_sum]
    have hcancel : (D : ℝ) * n * Δ p =
        approxWeight S₀ c + (D : ℝ) * ∑ j : Fin n, (p.2 j : ℝ) * ε := by
      dsimp only [Δ]; rw [mul_div_cancel₀ _ (mul_pos hD_pos hn_pos).ne']
    rw [hcancel, approxWeight_def]
    ring
  -- Apply Theorem (P1) to each `p : Idx`.
  have hP1 (p : Idx) := exists_finset_hyperplanes_of_weight_zero hn S₀ hLinf hLfin
    (hc'_weight0 p) hδ'_pos
  choose Q_p T_p hQp1 hTp_prop hTp_cov using hP1
  let M_big : ℝ := max 1 (max (16 * n * Real.log C / δ)
    (max (16 * M_sum / δ) (max (2 * |Real.log A₁| / (D * n * δ')) 1)))
  have hMbig1 : 1 ≤ M_big := le_max_left _ _
  let Q₀ : ℝ := max (Real.exp M_big) (∑ p : Idx, Q_p p)
  have hQ₀_exp : Real.exp M_big ≤ Q₀ := le_max_left _ _
  have hQ₀1 : 1 ≤ Q₀ := (Real.one_le_exp (zero_le_one.trans hMbig1)).trans hQ₀_exp
  refine ⟨Q₀, Finset.univ.biUnion T_p, hQ₀1, ?_, ?_⟩
  · intro W hW
    obtain ⟨p, -, hWp⟩ := mem_biUnion.mp hW
    exact hTp_prop p W hWp
  · intro Q hQ_ge hgap x hx_li hx_mod hx_body
    have hQ_exp : Real.exp M_big ≤ Q := hQ₀_exp.trans hQ_ge
    have hQ_gt1 : 1 < Q := (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le hMbig1)).trans_le hQ_exp
    have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt1
    have hlogQ_ge : M_big ≤ Real.log Q := (Real.le_log_iff_exp_le hQ_pos).mpr hQ_exp
    have hlogQ_ge1 : 1 ≤ Real.log Q := hMbig1.trans hlogQ_ge
    have hlogQ_pos : 0 < Real.log Q := zero_lt_one.trans_le hlogQ_ge1
    set μ : Fin n → ℝ := fun l ↦
      (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l
    have hμ_pos (l : Fin n) : 0 < μ l := successiveMinimum_approx_pos hLinf hLfin c hQ_pos l.isLt
    have hμ_mono : Monotone μ := fun i j hij ↦
      successiveMinimum_approx_mono hLinf hLfin c hQ_pos hij j.isLt
    -- Step 1: Apply Evertse's lemma to `(L, x, ν = Q^c, μ_ev = if NA then 1 else μ)`.
    let B_x : Basis (Fin n) K (Fin n → K) :=
      basisOfLinearIndependentOfCardEqFinrank' x hx_li (by simp)
    have hBx : ∀ j, B_x j = x j := fun j ↦
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' x hx_li _) j
    let ν : AbsoluteValue K ℝ → Fin n → ℝ := fun v k ↦ Q ^ c v k
    let μ_ev : AbsoluteValue K ℝ → Fin n → ℝ := fun v j ↦ if IsNonarchimedean v then 1 else μ j
    obtain ⟨ξ, π_all, hξ_out, hEv_inf, hEv_fin⟩ := hEv (Fin n → K) S₀ L B_x ν μ_ev hLinf hLfin
      (fun _ _ ↦ Real.rpow_pos_of_pos hQ_pos _) (fun _ _ _ ↦ Real.rpow_pos_of_pos hQ_pos _)
      (fun v ↦ by
        intro i j hij
        simp only [μ_ev, infinitePlace_not_isNonarchimedean v, ↓reduceIte]
        exact hμ_mono hij)
      (fun v _ ↦ by
        intro i j _
        simp only [μ_ev, finitePlace_isNonarchimedean v, ↓reduceIte]; exact le_rfl)
      (fun v k j ↦ by
        rw [hBx j]
        simp only [ν, μ_ev, infinitePlace_not_isNonarchimedean v, ↓reduceIte]
        rw [mul_comm]
        exact (SchmidtMinima.mixedEmbedding_mem_smul_approxBody_iff (hμ_pos j)).mp (hx_body j) v k)
      (fun v hv k j ↦ by
        rw [hBx j]
        simp only [ν, μ_ev, finitePlace_isNonarchimedean v, ↓reduceIte, mul_one]
        have h := (mem_approxModule.mp (hx_mod j)).1 v hv k
        rwa [abs_of_pos hQ_pos] at h)
    let y : Fin n → Fin n → K := fun j ↦ x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l
    have hy_li : LinearIndependent K y := linearIndependent_unitriangular hx_li ξ
    have hy_span : Submodule.span K (y '' {l : Fin n | l.val < n - 1}) =
        Submodule.span K (x '' {l : Fin n | l.val < n - 1}) :=
      span_init_unitriangular_eq hx_li ξ (Nat.sub_le n 1)
    -- Step 2: Approximate `t j := log (μ j) / log Q` on the finite grid.
    let t : Fin n → ℝ := fun j ↦ Real.log (μ j) / Real.log Q
    have ht_abs (j : Fin n) : |t j| ≤ M₀ := by
      have ⟨hlo, hhi⟩ := hpoly c hQ_gt1.le j
      have hres := abs_log_div_log_le (by omega : 1 ≤ n) hc_lo_pos hc_hi_pos (hμ_pos j) hQ_pos
        hlogQ_ge1 (div_nonneg habs_nn hD_pos.le)
        (by rwa [neg_div] at hlo) (by rwa [mul_div_assoc] at hhi)
      simpa only [t, M₀, mul_div_assoc] using hres
    choose g hg_mem hg_lo hg_hi using fun j : Fin n ↦
      exists_grid_approx hM₀_nn hε_pos (t j) (ht_abs j)
    let p : Idx := (fun v ↦ π_all v.val, fun j ↦ ⟨g j, hg_mem j⟩)
    -- Step 3: Bound `|Δ p|` using Minkowski's product bounds.
    have hΔ_abs : |Δ p| ≤ ε + M_sum / (n * Real.log Q) := by
      have ⟨hM1, hM2⟩ := hMink c hQ_pos
      have hprod_pos : 0 < ∏ l : Fin n, μ l := prod_pos fun l _ ↦ hμ_pos l
      have hlog_prod :
          Real.log ((∏ l : Fin n, μ l) ^ D) = (D : ℝ) * ∑ l : Fin n, Real.log (μ l) := by
        rw [Real.log_pow, Real.log_prod fun l _ ↦ (hμ_pos l).ne']
      have h1 : Real.log A₁ - approxWeight S₀ c * Real.log Q ≤
          (D : ℝ) * ∑ l : Fin n, Real.log (μ l) := by
        have h := Real.log_le_log (mul_pos hA₁_pos (Real.rpow_pos_of_pos hQ_pos _)) hM1
        rw [Real.log_mul hA₁_pos.ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
          Real.log_rpow hQ_pos, hlog_prod] at h
        linarith
      have h2 : (D : ℝ) * ∑ l : Fin n, Real.log (μ l) ≤
          Real.log A₂ - approxWeight S₀ c * Real.log Q := by
        have h := Real.log_le_log (pow_pos hprod_pos D) hM2
        rw [Real.log_mul hA₂_pos.ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
          Real.log_rpow hQ_pos, hlog_prod] at h
        linarith
      have hsum_t : |approxWeight S₀ c + (D : ℝ) * ∑ l : Fin n, t l| ≤
          (D : ℝ) * M_sum / Real.log Q := by
        have hDt : (D : ℝ) * ∑ l : Fin n, t l =
            ((D : ℝ) * ∑ l : Fin n, Real.log (μ l)) / Real.log Q := by
          simp only [t, ← sum_div, mul_div_assoc]
        rw [hDt, abs_le]
        have hA1 : -((D : ℝ) * M_sum) ≤ Real.log A₁ := by
          have : (D : ℝ) * M_sum = max |Real.log A₁| |Real.log A₂| := by
            dsimp only [M_sum]; field_simp [hD_pos.ne']
          rw [this]; exact neg_le_of_abs_le (le_max_left _ _)
        have hA2 : Real.log A₂ ≤ (D : ℝ) * M_sum := by
          have : (D : ℝ) * M_sum = max |Real.log A₁| |Real.log A₂| := by
            dsimp only [M_sum]; field_simp [hD_pos.ne']
          rw [this]; exact (le_abs_self _).trans (le_max_right _ _)
        constructor
        · rw [← sub_nonneg]
          have h3 : -((D : ℝ) * M_sum) ≤ approxWeight S₀ c * Real.log Q +
              (D : ℝ) * ∑ l : Fin n, Real.log (μ l) := by linarith
          have h4 := div_le_div_of_nonneg_right h3 hlogQ_pos.le
          rw [add_div, mul_div_cancel_right₀ _ hlogQ_pos.ne', neg_div] at h4
          linarith
        · have h3 : approxWeight S₀ c * Real.log Q + (D : ℝ) * ∑ l : Fin n, Real.log (μ l) ≤
              (D : ℝ) * M_sum := by linarith
          have h4 := div_le_div_of_nonneg_right h3 hlogQ_pos.le
          rw [add_div, mul_div_cancel_right₀ _ hlogQ_pos.ne'] at h4
          linarith
      have hsum_diff : |(∑ l : Fin n, (p.2 l : ℝ) * ε) - ∑ l : Fin n, t l| ≤ (n : ℝ) * ε := by
        rw [← sum_sub_distrib, abs_le]
        constructor
        · calc -((n : ℝ) * ε) = ∑ _ : Fin n, (-ε) := by simp
            _ ≤ ∑ l : Fin n, ((p.2 l : ℝ) * ε - t l) := sum_le_sum fun l _ ↦ by
                dsimp only [p]; linarith [hg_hi l]
        · calc ∑ l : Fin n, ((p.2 l : ℝ) * ε - t l)
              ≤ ∑ _ : Fin n, (0 : ℝ) := sum_le_sum fun l _ ↦ by
                dsimp only [p]; linarith [hg_lo l]
            _ ≤ (n : ℝ) * ε := by simp only [sum_const_zero]; positivity
      have hnum : |approxWeight S₀ c + (D : ℝ) * ∑ l : Fin n, (p.2 l : ℝ) * ε| ≤
          (D : ℝ) * (n : ℝ) * ε + (D : ℝ) * M_sum / Real.log Q := by
        have htr := abs_add_le (approxWeight S₀ c + (D : ℝ) * ∑ l : Fin n, t l)
          ((D : ℝ) * ((∑ l : Fin n, (p.2 l : ℝ) * ε) - ∑ l : Fin n, t l))
        have heq : (approxWeight S₀ c + (D : ℝ) * ∑ l : Fin n, t l) +
            (D : ℝ) * ((∑ l : Fin n, (p.2 l : ℝ) * ε) - ∑ l : Fin n, t l) =
            approxWeight S₀ c + (D : ℝ) * ∑ l : Fin n, (p.2 l : ℝ) * ε := by ring
        rw [heq, abs_mul, abs_of_pos hD_pos] at htr
        have hDdiff : (D : ℝ) * |(∑ l : Fin n, (p.2 l : ℝ) * ε) - ∑ l : Fin n, t l| ≤
            (D : ℝ) * ((n : ℝ) * ε) := mul_le_mul_of_nonneg_left hsum_diff hD_pos.le
        linarith
      dsimp only [Δ]
      rw [abs_div, abs_of_pos (mul_pos hD_pos hn_pos), div_le_iff₀ (mul_pos hD_pos hn_pos)]
      calc |approxWeight S₀ c + (D : ℝ) * ∑ l : Fin n, (p.2 l : ℝ) * ε|
          ≤ (D : ℝ) * (n : ℝ) * ε + (D : ℝ) * M_sum / Real.log Q := hnum
        _ = (ε + M_sum / (n * Real.log Q)) * ((D : ℝ) * n) := by
            field_simp [hn_pos.ne', hlogQ_pos.ne']
    -- Step 4: Check every `y j` lies in `approxModule S₀ L (c' p) Q`, and for `j.1 < n - 1`
    -- its mixed embedding lies in `Q ^ (-δ') • approxBody L (c' p) Q`.
    have hy_mod (j : Fin n) : y j ∈ approxModule S₀ L (c' p) Q := by
      rw [mem_approxModule]
      refine ⟨fun v hv k ↦ ?_, fun v hv a ↦ ?_⟩
      · rw [hc'_fin p v k, abs_of_pos hQ_pos]
        let i := (π_all v.val).symm k
        have h1 := hEv_fin v hv i j
        have heq_y : B_x j + ∑ l ∈ univ.filter (· < j), ξ j l • B_x l = y j := by
          simp only [y, hBx]
        rw [heq_y, Equiv.apply_symm_apply] at h1
        simpa only [ν, μ_ev, finitePlace_isNonarchimedean v, ↓reduceIte, min_self, mul_one] using h1
      · have hya : y j a = x j a + ∑ l ∈ univ.filter (· < j), ξ j l * x l a := by
          simp [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hya]
        refine (v.add_le _ _).trans (max_le ((mem_approxModule.mp (hx_mod j)).2 v hv a) ?_)
        by_cases hne : (univ.filter (· < j)).Nonempty
        · obtain ⟨l, _, hl⟩ := IsNonarchimedean.finset_image_add_of_nonempty
            (fun l : Fin n ↦ ξ j l * x l a) v.add_le hne
          refine hl.trans ?_
          rw [map_mul]
          exact (mul_le_mul (hξ_out j l v hv) ((mem_approxModule.mp (hx_mod l)).2 v hv a)
            (apply_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]; exact zero_le_one
    have hlogC_le : Real.log C / Real.log Q ≤ δ / (16 * n) := by
      have h1 : 16 * n * Real.log C / δ ≤ Real.log Q :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogQ_ge
      have h2 : 16 * n * Real.log C ≤ Real.log Q * δ := (div_le_iff₀ hδ).mp h1
      rw [div_le_div_iff₀ hlogQ_pos (by positivity)]
      linarith
    have hMsum_le : M_sum / (n * Real.log Q) ≤ δ / (16 * n) := by
      have h1 : 16 * M_sum / δ ≤ Real.log Q :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hlogQ_ge
      have h2 : 16 * M_sum ≤ Real.log Q * δ := (div_le_iff₀ hδ).mp h1
      rw [div_le_div_iff₀ (mul_pos hn_pos hlogQ_pos) (by positivity)]
      exact (mul_le_mul_of_nonneg_right h2 hn_pos.le).trans_eq' (by ring) |>.trans_eq (by ring)
    have hy_body (a : Fin (n - 1)) :
        (fun j ↦ mixedEmbedding K (y (Fin.castLE (Nat.sub_le n 1) a) j)) ∈
          Q ^ (-δ') • approxBody L (c' p) Q := by
      let al : Fin n := Fin.castLE (Nat.sub_le n 1) a
      rw [SchmidtMinima.mixedEmbedding_mem_smul_approxBody_iff (Real.rpow_pos_of_pos hQ_pos _)]
      intro v i
      let i' : Fin n := (p.1 v).symm i
      have hi_eq : p.1 v i' = i := (p.1 v).apply_symm_apply i
      have h1 := hEv_inf v i' al
      have heq_y : B_x al + ∑ l ∈ univ.filter (· < al), ξ al l • B_x l = y al := by
        simp only [y, hBx]
      rw [heq_y] at h1
      have h1' : v (L v.val i (y al)) ≤ C * Q ^ c v.val i * min (μ i') (μ al) := by
        have hpi : π_all v.val i' = i := hi_eq
        rw [hpi] at h1
        simp only [ν, μ_ev, infinitePlace_not_isNonarchimedean v, ↓reduceIte] at h1
        refine h1.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (le_min (hμ_pos _).le (hμ_pos _).le))
      have hC_rpow : C = Q ^ (Real.log C / Real.log Q) := by
        rw [Real.rpow_def_of_pos hQ_pos, mul_div_cancel₀ _ hlogQ_pos.ne', Real.exp_log hC_pos]
      have hμ_rpow (l : Fin n) : μ l = Q ^ t l := by
        rw [Real.rpow_def_of_pos hQ_pos, mul_div_cancel₀ _ hlogQ_pos.ne', Real.exp_log (hμ_pos l)]
      have hΔ_le : Δ p ≤ ε + δ / (16 * n) := ((le_abs_self _).trans hΔ_abs).trans (by linarith)
      refine h1'.trans ?_
      rw [hc'_inf p v i, ← Real.rpow_add hQ_pos]
      by_cases hi'_last : i'.val = n - 1
      · -- Case `i' = n - 1`: use `min (μ i') (μ a) ≤ μ (n - 2) ≤ Q^(-δ) * μ (n - 1)`.
        have hmin : min (μ i') (μ al) ≤ Q ^ (-δ) * μ i' := by
          have ha_le : μ al ≤ μ ⟨n - 2, by omega⟩ :=
            hμ_mono (show al ≤ ⟨n - 2, by omega⟩ from by simp [Fin.le_def, al]; omega)
          have hi'_eq : i' = ⟨n - 1, by omega⟩ := Fin.ext hi'_last
          have hgap' : μ ⟨n - 2, by omega⟩ ≤ Q ^ (-δ) * μ i' := by
            rw [hi'_eq]
            exact (div_le_iff₀ (hμ_pos ⟨n - 1, by omega⟩)).mp hgap
          exact (min_le_right _ _).trans (ha_le.trans hgap')
        calc C * Q ^ c v.val i * min (μ i') (μ al)
            ≤ C * Q ^ c v.val i * (Q ^ (-δ) * μ i') :=
              mul_le_mul_of_nonneg_left hmin (by positivity)
          _ = Q ^ (Real.log C / Real.log Q + c v.val i - δ + t i') := by
              conv_lhs => rw [hC_rpow, hμ_rpow i']
              rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
              congr 1; ring
          _ ≤ Q ^ (-δ' + (c v.val i + s_shift p i' - Δ p)) := by
              refine Real.rpow_le_rpow_of_exponent_le hQ_gt1.le ?_
              have hs_eq : s_shift p i' = (p.2 i' : ℝ) * ε - δ / 2 := by
                simp only [s_shift, hi'_last, ↓reduceIte]; ring
              rw [hs_eq]
              have hti : t i' ≤ (p.2 i' : ℝ) * ε + ε := hg_hi i'
              have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
              have h4 : δ / (16 * n) + δ / (16 * n) + δ / (16 * n) + δ / (16 * n) + δ' ≤
                  δ / 2 := by
                dsimp only [δ']
                have h38 : (3 / 8 : ℝ) * δ / n ≤ δ / 2 := by
                  rw [div_le_div_iff₀ hn_pos (by norm_num)]
                  have hmul := mul_le_mul_of_nonneg_left hn2 hδ.le
                  linarith
                have hsum : δ / (16 * n) + δ / (16 * n) + δ / (16 * n) + δ / (16 * n) +
                    δ / (8 * n) = (3 / 8 : ℝ) * δ / n := by field_simp [hn_pos.ne']; ring
                linarith
              dsimp only [ε] at hΔ_le hti ⊢
              linarith
      · -- Case `i' < n - 1`: use `min (μ i') (μ a) ≤ μ i'`.
        calc C * Q ^ c v.val i * min (μ i') (μ al)
            ≤ C * Q ^ c v.val i * μ i' :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = Q ^ (Real.log C / Real.log Q + c v.val i + t i') := by
              conv_lhs => rw [hC_rpow, hμ_rpow i']
              rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
          _ ≤ Q ^ (-δ' + (c v.val i + s_shift p i' - Δ p)) := by
              refine Real.rpow_le_rpow_of_exponent_le hQ_gt1.le ?_
              have hs_eq : s_shift p i' = (p.2 i' : ℝ) * ε + δ / (2 * ((n - 1 : ℕ) : ℝ)) := by
                simp only [s_shift, hi'_last, ↓reduceIte]
              rw [hs_eq]
              have hti : t i' ≤ (p.2 i' : ℝ) * ε + ε := hg_hi i'
              have hstep : δ / (2 * (n : ℝ)) ≤ δ / (2 * ((n - 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_left hδ.le (by positivity)
                  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n 1)) (by norm_num))
              have hbal : δ / (16 * n) + δ / (16 * n) + δ / (16 * n) + δ / (16 * n) + δ' ≤
                  δ / (2 * (n : ℝ)) := by
                dsimp only [δ']
                have h1 : δ / (16 * n) + δ / (16 * n) + δ / (16 * n) + δ / (16 * n) +
                    δ / (8 * n) = (3 / 8 : ℝ) * (δ / n) := by field_simp [hn_pos.ne']; ring
                have h2 : δ / (2 * (n : ℝ)) = (1 / 2 : ℝ) * (δ / n) := by
                  field_simp [hn_pos.ne']
                have hpos : 0 ≤ δ / n := div_nonneg hδ.le hn_pos.le
                linarith
              dsimp only [ε] at hΔ_le hti ⊢
              linarith
    -- Step 5: Conclude `μ'(n - 2) ≤ Q^(-δ') < μ'(n - 1)` and apply Theorem (P1).
    let y_init : Fin (n - 1) → Fin n → K := fun a ↦ y (Fin.castLE (Nat.sub_le n 1) a)
    have hy_init_li : LinearIndependent K y_init :=
      hy_li.comp (Fin.castLE (Nat.sub_le n 1)) (Fin.castLE_injective (Nat.sub_le n 1))
    have hμ'_le : (approxModule S₀ L (c' p) Q).successiveMinimum (approxBody L (c' p) Q) (n - 2) ≤
        Q ^ (-δ') := by
      have hcast : n - 2 + 1 = n - 1 := by omega
      exact Submodule.successiveMinimum_le (Real.rpow_pos_of_pos hQ_pos _)
        (hy_init_li.comp _ (Fin.cast_injective hcast))
        (fun a ↦ hy_mod _) (fun a ↦ hy_body _)
    have hμ'_last_gt : Q ^ (-δ') <
        (approxModule S₀ L (c' p) Q).successiveMinimum (approxBody L (c' p) Q) (n - 1) := by
      set μ' : Fin n → ℝ := fun l ↦
        (approxModule S₀ L (c' p) Q).successiveMinimum (approxBody L (c' p) Q) l
      have hμ'_pos (l : Fin n) : 0 < μ' l :=
        successiveMinimum_approx_pos hLinf hLfin (c' p) hQ_pos l.isLt
      have hμ'_mono : Monotone μ' := fun i j hij ↦
        successiveMinimum_approx_mono hLinf hLfin (c' p) hQ_pos hij j.isLt
      have ⟨hM1, _⟩ := hMink (c' p) hQ_pos
      rw [hc'_weight0 p, neg_zero, Real.rpow_zero, mul_one] at hM1
      -- Bound `∏ l < n - 1, μ' l ≤ Q ^ (-(n - 1) * δ')`.
      let jlast : Fin n := ⟨n - 1, by omega⟩
      have hprod_split : ∏ l : Fin n, μ' l = μ' jlast * ∏ l ∈ univ.erase jlast, μ' l :=
        (mul_prod_erase univ μ' (mem_univ jlast)).symm
      have hrest_le : ∏ l ∈ univ.erase jlast, μ' l ≤ Q ^ (-(((n - 1 : ℕ) : ℝ) * δ')) := by
        calc ∏ l ∈ univ.erase jlast, μ' l
            ≤ ∏ _ ∈ univ.erase jlast, Q ^ (-δ') :=
              prod_le_prod₀ (fun l _ ↦ (hμ'_pos l).le) fun l hl ↦ by
                have hne : l.val ≠ n - 1 := fun h ↦ (mem_erase.mp hl).1 (Fin.ext h)
                have hle_idx : l ≤ ⟨n - 2, by omega⟩ := by simp [Fin.le_def]; omega
                exact (hμ'_mono hle_idx).trans hμ'_le
          _ = (Q ^ (-δ')) ^ (n - 1) := by
              rw [prod_const, card_erase_of_mem (mem_univ jlast), card_fin]
          _ = Q ^ (-(((n - 1 : ℕ) : ℝ) * δ')) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; ring
      by_contra hle_last
      push Not at hle_last
      have hprod_le : (∏ l : Fin n, μ' l) ^ D ≤ Q ^ (-((D : ℝ) * n * δ')) := by
        have h1 : ∏ l : Fin n, μ' l ≤ Q ^ (-((n : ℝ) * δ')) := by
          rw [hprod_split]
          calc μ' jlast * ∏ l ∈ univ.erase jlast, μ' l
              ≤ Q ^ (-δ') * Q ^ (-(((n - 1 : ℕ) : ℝ) * δ')) :=
                mul_le_mul hle_last hrest_le (prod_nonneg fun l _ ↦ (hμ'_pos l).le)
                  (Real.rpow_pos_of_pos hQ_pos _).le
            _ = Q ^ (-((n : ℝ) * δ')) := by
                rw [← Real.rpow_add hQ_pos]
                congr 1
                have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
                rw [hsub]; ring
        calc (∏ l : Fin n, μ' l) ^ D
            ≤ (Q ^ (-((n : ℝ) * δ'))) ^ D :=
              pow_le_pow_left₀ (prod_nonneg fun l _ ↦ (hμ'_pos l).le) h1 D
          _ = Q ^ (-((D : ℝ) * n * δ')) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; ring
      have hcontra := hM1.trans hprod_le
      have hlog := Real.log_le_log hA₁_pos hcontra
      rw [Real.log_rpow hQ_pos] at hlog
      have hA1_bd : 2 * |Real.log A₁| / (D * n * δ') ≤ Real.log Q :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans hlogQ_ge
      have hA1_mul : 2 * |Real.log A₁| ≤ Real.log Q * ((D : ℝ) * n * δ') :=
        (div_le_iff₀ (by positivity)).mp hA1_bd
      have habs := neg_le_of_abs_le (le_rfl : |Real.log A₁| ≤ |Real.log A₁|)
      have hpos_prod : 0 < Real.log Q * ((D : ℝ) * n * δ') := by positivity
      linarith
    -- Pick a realizing basis `x'` for `c' p` and match its hyperplane with `span (x '' {l < n-1})`.
    obtain ⟨x', hx'_li, hx'_mod, hx'_body⟩ := exists_realizing_basis hLinf hLfin (c' p) hQ_pos
    have hspan_eq : Submodule.span K (Set.range y_init) =
        Submodule.span K (x' '' {l : Fin n | l.val < n - 1}) :=
      span_range_eq_span_init_of_lt_last hn hLinf hLfin hQ_pos (Real.rpow_pos_of_pos hQ_pos _)
        hy_init_li (fun a ↦ hy_mod _) hy_body hμ'_last_gt hx'_li hx'_mod hx'_body
    have hrange_eq : Submodule.span K (Set.range y_init) =
        Submodule.span K (y '' {l : Fin n | l.val < n - 1}) := by
      congr 1
      ext v
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, y_init]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨⟨a.val, by omega⟩, a.isLt, rfl⟩
      · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.val, hl⟩, rfl⟩
    have hQp_le : Q_p p ≤ Q :=
      ((single_le_sum (f := Q_p) (fun q _ ↦ zero_le_one.trans (hQp1 q)) (mem_univ p)).trans
        (le_max_right _ _)).trans hQ_ge
    have hmem_Tp := hTp_cov p hQp_le hμ'_le hx'_li hx'_mod hx'_body
    rw [← hy_span, ← hrange_eq, hspan_eq]
    exact mem_biUnion.mpr ⟨p, mem_univ p, hmem_Tp⟩

end TheoremP2


end NumberField.SchmidtGap
