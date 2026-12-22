/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Permanent.Polystochastic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum

/-!
# Structural Theory of `Hypermatrix.permanent`: Laplace Expansion, Slice Linearity, and Minors

This module extends the canonical multidimensional permanent `Hypermatrix.permanent`
(`PaperLib.LinearAlgebra.Permanent.Polystochastic`) on `Hypermatrix d (Fin n) R` with:

* full-permutation clearing identity (`Hypermatrix.sum_perm_prod_eq_factorial_mul_permanent`) for
  `0 < d`, low-order/all-ones/constant evaluations, functoriality (`Hypermatrix.permanent_map`),
  entrywise monotonicity (`Hypermatrix.permanent_mono`), and single-axis coordinate-permutation
  invariance (`Hypermatrix.permanent_comp_update_perm`);
* the slice-agreement predicate `Hypermatrix.AgreeOffSlice` and slice multilinearity of
  `Hypermatrix.permanent` (`Hypermatrix.permanent_eq_zero_of_slice_zero`,
  `Hypermatrix.permanent_slice_smul`, `Hypermatrix.permanent_slice_add`,
  `Hypermatrix.permanent_sub_of_agreeOffSlice`);
* order-`d` minor hypermatrices `Hypermatrix.tensorMinor` of side `m` and generalized Laplace
  expansion along axis `0` and arbitrary axes `k₀ : Fin d`
  (`Hypermatrix.permanent_eq_sum_tensorMinor_at`,
  `Hypermatrix.permanent_succ_eq_sum_cons_tensorMinor`,
  `Hypermatrix.permanent_eq_sum_tensorMinor_axis`);
* single-slice minor replacement up to an axis permutation (`Hypermatrix.OneSliceStep`,
  `Hypermatrix.exists_axisPerm_agreeOffSlice_tensorMinor`) and explicit minor-replacement chains of
  length at most `d - 1` (`Hypermatrix.exists_chain_tensorMinor`,
  `Hypermatrix.exists_chain_tensorMinor_of_eq`);
* non-vacuity and sharpness witnesses, including `d = 0, n = 2` where `diagonals 0 2 = ∅`.

## Main declarations

* `Hypermatrix.sum_perm_prod_eq_factorial_mul_permanent`, `Hypermatrix.permanent_fin_zero`,
  `Hypermatrix.permanent_fin_one`, `Hypermatrix.permanent_subsingleton`,
  `Hypermatrix.permanent_zero_succ`, `Hypermatrix.permanent_zero`,
  `Hypermatrix.permanent_const_one`, `Hypermatrix.permanent_allOnesTensor`,
  `Hypermatrix.permanent_const`, `Hypermatrix.permanent_const_mul`,
  `Hypermatrix.permanent_map`, `Hypermatrix.permanent_mono`, `Hypermatrix.permanent_fin_two`,
  `Hypermatrix.permanent_comp_update_perm`, `Hypermatrix.permanent_dim_zero_of_two_le`.
* `Hypermatrix.AgreeOffSlice`, `Hypermatrix.agreeOffSlice_def`, `Hypermatrix.agreeOffSlice_iff`,
  `Hypermatrix.AgreeOffSlice.refl`, `Hypermatrix.AgreeOffSlice.symm`,
  `Hypermatrix.AgreeOffSlice.trans`, `Hypermatrix.AgreeOffSlice.comp_axisPerm`,
  `Hypermatrix.AgreeOffSlice.comp_perm`, `Hypermatrix.permanent_eq_zero_of_slice_zero`,
  `Hypermatrix.permanent_slice_smul`, `Hypermatrix.permanent_slice_add`,
  `Hypermatrix.permanent_sub_of_agreeOffSlice`.
* `Hypermatrix.tensorMinor`, `Hypermatrix.tensorMinor_def`, `Hypermatrix.tensorMinor_apply`,
  `Hypermatrix.tensorMinor_smul`, `Hypermatrix.tensorMinor_add`,
  `Hypermatrix.tensorMinor_comp_perm`, `Hypermatrix.permanent_eq_sum_tensorMinor_at`,
  `Hypermatrix.permanent_eq_sum_tensorMinor_zero`,
  `Hypermatrix.permanent_succ_eq_sum_cons_tensorMinor`,
  `Hypermatrix.permanent_succ_eq_sum_cons_zero_tensorMinor`,
  `Hypermatrix.permanent_eq_sum_tensorMinor_axis`.
* `Hypermatrix.exists_axisPerm_agreeOffSlice_tensorMinor`,
  `Hypermatrix.exists_axisPerm_agreeOffSlice_tensorMinor_of_pos`, `Hypermatrix.OneSliceStep`,
  `Hypermatrix.oneSliceStep_def`, `Hypermatrix.oneSliceStep_iff`, `Hypermatrix.OneSliceStep.refl`,
  `Hypermatrix.OneSliceStep.symm`, `Hypermatrix.oneSliceStep_tensorMinor_update`,
  `Hypermatrix.exists_chain_tensorMinor`, `Hypermatrix.exists_chain_tensorMinor_of_eq`.
* `Hypermatrix.permanent_fin_two_rat_witness`, `Hypermatrix.permanent_fin_three_two_rat_witness`,
  `Hypermatrix.permanent_fin_zero_zero_sharpness`, `Hypermatrix.permanent_dim_zero_two_sharpness`,
  `Hypermatrix.minor_slice_chain_witness`.

## References

* Alexander Barvinok, *Approximating permanents and hafnians*, arXiv:1601.07518 (2017) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hypermatrix

/-! ### 1. Full-permutation clearing, low-order evaluations, and algebraic API -/

/-- For `d ≥ 1`, summing $\prod_i A(\sigma_0(i), \ldots, \sigma_{d-1}(i))$ over all $d$-tuples of
permutations equals `n! * A.permanent`. -/
theorem sum_perm_prod_eq_factorial_mul_permanent {d n : ℕ} (hd : 0 < d) {R : Type*}
    [CommSemiring R] (A : Hypermatrix d (Fin n) R) :
    (∑ σ : Fin d → Equiv.Perm (Fin n), ∏ i : Fin n, A fun k ↦ σ k i) =
      (n.factorial : R) * A.permanent := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hbij :
      (∑ σ : Fin (m + 1) → Equiv.Perm (Fin n), ∏ i : Fin n, A fun k ↦ σ k i) =
        ∑ p : Equiv.Perm (Fin n) × (Fin m → Equiv.Perm (Fin n)),
          ∏ i : Fin n, A (Fin.cons i fun k ↦ p.2 k i) := by
    refine Fintype.sum_equiv
      ({ toFun := fun σ ↦ (σ 0, fun k ↦ σ k.succ * (σ 0)⁻¹)
         invFun := fun p ↦ Fin.cons p.1 fun k ↦ p.2 k * p.1
         left_inv := fun σ ↦ funext fun k ↦ by
           refine Fin.cases ?_ (fun j ↦ by simp) k
           rfl
         right_inv := fun p ↦ Prod.ext rfl (funext fun k ↦ by simp) } :
        (Fin (m + 1) → Equiv.Perm (Fin n)) ≃
          Equiv.Perm (Fin n) × (Fin m → Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
    refine (Equiv.prod_comp (σ 0)⁻¹ fun i ↦ A fun k ↦ σ k i).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ ↦ congrArg A ?_
    funext l
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · change σ 0 ((σ 0)⁻¹ i) = i; simp
    · change σ j.succ ((σ 0)⁻¹ i) = (σ j.succ * (σ 0)⁻¹) i; rfl
  rw [hbij, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    permanent_succ_eq_sum_perm]

/-- For `d = 0` and `2 ≤ n`, there are no diagonals (`Fin 0 → Fin n` is a singleton), so
`A.permanent = 0`. -/
theorem permanent_dim_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommSemiring R]
    (A : Hypermatrix 0 (Fin n) R) : A.permanent = 0 := by
  rw [permanent_def]
  have hempty : diagonals 0 n = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro D hD
    have hsub : D.card ≤ (Finset.univ : Finset (Fin 0 → Fin n)).card :=
      Finset.card_le_univ D
    have hcard : D.card = n := ((isDiagonal_iff D).mp (mem_diagonals_iff.mp hD)).1
    have huniv : (Finset.univ : Finset (Fin 0 → Fin n)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
    omega
  rw [hempty, Finset.sum_empty]

/-- For side length `n = 0`, `A.permanent = 1` for every order `d`. -/
@[simp]
theorem permanent_fin_zero {d : ℕ} {R : Type*} [CommSemiring R] (A : Hypermatrix d (Fin 0) R) :
    A.permanent = 1 := by
  rw [permanent_def]
  have huniq : diagonals d 0 = {∅} := by
    ext D
    rw [mem_diagonals_iff, isDiagonal_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.card_eq_zero.mp h.1, fun h ↦ h ▸ ⟨rfl, fun _ ha ↦ by simp at ha⟩⟩
  rw [huniq, Finset.sum_singleton, Finset.prod_empty]

/-- For side length `n = 1`, `A.permanent` equals the unique entry `A (fun _ ↦ 0)`. -/
@[simp]
theorem permanent_fin_one {d : ℕ} {R : Type*} [CommSemiring R] (A : Hypermatrix d (Fin 1) R) :
    A.permanent = A fun _ ↦ 0 :=
  permanent_order_one A

/-- When `n ≤ 1`, `A.permanent` equals `∏ i : Fin n, A (fun _ ↦ i)` for every order `d`. -/
theorem permanent_subsingleton {d n : ℕ} (hn : n ≤ 1) {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin n) R) :
    A.permanent = ∏ i : Fin n, A fun _ ↦ i := by
  have hle : n = 0 ∨ n = 1 := by omega
  rcases hle with rfl | rfl
  · simp
  · simp

/-- The permanent of the zero hypermatrix of positive side `m + 1` is `0`. -/
@[simp]
theorem permanent_zero_succ {d m : ℕ} {R : Type*} [CommSemiring R] :
    (0 : Hypermatrix d (Fin (m + 1)) R).permanent = 0 := by
  rw [permanent_def]
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  have hcard : D.card = m + 1 := ((isDiagonal_iff D).mp (mem_diagonals_iff.mp hD)).1
  obtain ⟨α, hα⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  exact Finset.prod_eq_zero hα rfl

/-- The permanent of the zero hypermatrix of positive side `0 < n` is `0`. -/
theorem permanent_zero {d n : ℕ} (hn : 0 < n) {R : Type*} [CommSemiring R] :
    (0 : Hypermatrix d (Fin n) R).permanent = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact permanent_zero_succ

/-- For positive order `1 ≤ d`, the permanent of the all-ones hypermatrix is `(n!) ^ (d - 1)`. -/
@[simp]
theorem permanent_const_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (R : Type*) [CommSemiring R] :
    permanent (fun _ : Fin d → Fin n ↦ (1 : R)) = (n.factorial : R) ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [permanent_succ_eq_sum_perm]
  simp [Fintype.card_perm]

/-- For positive order `1 ≤ d`, `(allOnesTensor d (Fin n) : Hypermatrix d (Fin n) R).permanent`
equals `(n!) ^ (d - 1)`. -/
@[simp]
theorem permanent_allOnesTensor {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (R : Type*) [CommSemiring R] :
    (allOnesTensor d (Fin n) : Hypermatrix d (Fin n) R).permanent = (n.factorial : R) ^ (d - 1) :=
  permanent_const_one hd n R

/-- For positive order `1 ≤ d`, the permanent of a constant hypermatrix `fun _ ↦ c` is
`(n!) ^ (d - 1) * c ^ n`. -/
theorem permanent_const {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {R : Type*} [CommSemiring R] (c : R) :
    permanent (fun _ : Fin d → Fin n ↦ c) = (n.factorial : R) ^ (d - 1) * c ^ n := by
  have hsmul : (fun _ : Fin d → Fin n ↦ c) = c • (fun _ : Fin d → Fin n ↦ (1 : R)) := by
    funext _; simp
  rw [hsmul, permanent_smul, permanent_const_one hd n R, mul_comm]

/-- Multiplying every entry of a hypermatrix by `c` scales `Hypermatrix.permanent` by `c ^ n`. -/
theorem permanent_const_mul {d n : ℕ} {R : Type*} [CommSemiring R] (c : R)
    (A : Hypermatrix d (Fin n) R) :
    permanent (fun idx ↦ c * A idx) = c ^ n * A.permanent :=
  permanent_smul c A

/-- `Hypermatrix.permanent` commutes with semiring homomorphisms. -/
theorem permanent_map {d n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (A : Hypermatrix d (Fin n) R) :
    permanent (fun idx ↦ f (A idx)) = f A.permanent := by
  rw [permanent_def, permanent_def, map_sum]
  exact Finset.sum_congr rfl fun D _ ↦ (map_prod f _ _).symm

/-- Entrywise monotonicity of `Hypermatrix.permanent` on nonnegative hypermatrices. -/
theorem permanent_mono {d n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A B : Hypermatrix d (Fin n) R} (hA : ∀ idx, 0 ≤ A idx) (hAB : ∀ idx, A idx ≤ B idx) :
    A.permanent ≤ B.permanent := by
  rw [permanent_def, permanent_def]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ hA _) fun _ _ ↦ hAB _

/-- At dimension `d = 2`, the permanent of a matrix-indexed hypermatrix `(idx ↦ A (idx 0) (idx 1))`
equals `A.permanent`. -/
theorem permanent_fin_two {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    permanent (fun idx : Fin 2 → Fin n ↦ A (idx 0) (idx 1)) = A.permanent := by
  rw [permanent_two_eq_matrix_permanent]; rfl

/-- `Hypermatrix.permanent` is invariant under permuting indices along a single axis `k₀`. -/
theorem permanent_comp_update_perm {d n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin n) R) (k₀ : Fin d) (e : Equiv.Perm (Fin n)) :
    permanent (fun idx ↦ A (Function.update idx k₀ (e (idx k₀)))) = A.permanent := by
  classical
  have h := permanent_eq_of_perm_hyperplanes A (Function.update 1 k₀ e)
  refine Eq.trans ?_ h
  congr 1; funext idx; congr 1; funext k
  by_cases hk : k = k₀ <;> simp [hk]

/-! ### 2. Slice agreement and slice multilinearity -/

/-- Two hypermatrices `A` and `B` agree off slice `(k₀, c)` if `A idx = B idx` whenever
`idx k₀ ≠ c`. -/
def AgreeOffSlice {d n : ℕ} {R : Type*} (A B : Hypermatrix d (Fin n) R) (k₀ : Fin d)
    (c : Fin n) : Prop :=
  ∀ idx : Fin d → Fin n, idx k₀ ≠ c → A idx = B idx

/-- Definitional expansion of `Hypermatrix.AgreeOffSlice`. -/
theorem agreeOffSlice_def {d n : ℕ} {R : Type*} (A B : Hypermatrix d (Fin n) R) (k₀ : Fin d)
    (c : Fin n) :
    AgreeOffSlice A B k₀ c = ∀ idx : Fin d → Fin n, idx k₀ ≠ c → A idx = B idx :=
  rfl

@[simp, grind =]
theorem agreeOffSlice_iff {d n : ℕ} {R : Type*} (A B : Hypermatrix d (Fin n) R) (k₀ : Fin d)
    (c : Fin n) :
    AgreeOffSlice A B k₀ c ↔ ∀ idx : Fin d → Fin n, idx k₀ ≠ c → A idx = B idx :=
  Iff.rfl

/-- `Hypermatrix.AgreeOffSlice` is reflexive. -/
theorem AgreeOffSlice.refl {d n : ℕ} {R : Type*} (A : Hypermatrix d (Fin n) R) (k₀ : Fin d)
    (c : Fin n) :
    AgreeOffSlice A A k₀ c :=
  fun _ _ ↦ rfl

/-- `Hypermatrix.AgreeOffSlice` is symmetric. -/
theorem AgreeOffSlice.symm {d n : ℕ} {R : Type*} {A B : Hypermatrix d (Fin n) R} {k₀ : Fin d}
    {c : Fin n} (h : AgreeOffSlice A B k₀ c) :
    AgreeOffSlice B A k₀ c :=
  fun idx hidx ↦ (h idx hidx).symm

/-- `Hypermatrix.AgreeOffSlice` is transitive along the same slice `(k₀, c)`. -/
theorem AgreeOffSlice.trans {d n : ℕ} {R : Type*} {A B C : Hypermatrix d (Fin n) R} {k₀ : Fin d}
    {c : Fin n} (hAB : AgreeOffSlice A B k₀ c) (hBC : AgreeOffSlice B C k₀ c) :
    AgreeOffSlice A C k₀ c :=
  fun idx hidx ↦ (hAB idx hidx).trans (hBC idx hidx)

/-- `Hypermatrix.AgreeOffSlice` is preserved by per-axis permutations, transforming `c` to
`(σs k₀)⁻¹ c`. -/
theorem AgreeOffSlice.comp_axisPerm {d n : ℕ} {R : Type*} {A B : Hypermatrix d (Fin n) R}
    {k₀ : Fin d} {c : Fin n} (h : AgreeOffSlice A B k₀ c) (σs : Fin d → Equiv.Perm (Fin n)) :
    AgreeOffSlice (fun idx ↦ A fun k ↦ σs k (idx k))
      (fun idx ↦ B fun k ↦ σs k (idx k)) k₀ ((σs k₀)⁻¹ c) := by
  intro idx hidx
  refine h _ fun heq ↦ hidx ?_
  simpa using congrArg (⇑(σs k₀)⁻¹) heq

/-- `Hypermatrix.AgreeOffSlice` is preserved by axis permutations, moving axis `k₀` to `π k₀`. -/
theorem AgreeOffSlice.comp_perm {d n : ℕ} {R : Type*} {A B : Hypermatrix d (Fin n) R}
    {k₀ : Fin d} {c : Fin n} (h : AgreeOffSlice A B k₀ c) (π : Equiv.Perm (Fin d)) :
    AgreeOffSlice (fun idx ↦ A (idx ∘ π)) (fun idx ↦ B (idx ∘ π)) (π k₀) c :=
  fun idx hidx ↦ h (idx ∘ π) hidx

private lemma exists_unique_slice_mem_of_mem_diagonals {d n : ℕ}
    {D : Finset (Fin d → Fin n)} (hD : D ∈ diagonals d n) (k₀ : Fin d) (c : Fin n) :
    ∃! α : Fin d → Fin n, α ∈ D ∧ α k₀ = c := by
  rcases (isDiagonal_iff D).mp (mem_diagonals_iff.mp hD) with ⟨hcard, hdiff⟩
  have hinj : Set.InjOn (fun α : Fin d → Fin n ↦ α k₀) D := fun α hα β hβ heq ↦ by
    by_contra hne
    exact hdiff α hα β hβ hne k₀ heq
  have himg : D.image (fun α ↦ α k₀) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin])
  have hc : c ∈ D.image (fun α ↦ α k₀) := himg ▸ Finset.mem_univ c
  obtain ⟨α₀, hα₀D, hα₀c⟩ := Finset.mem_image.mp hc
  exact ⟨α₀, ⟨hα₀D, hα₀c⟩, fun β ⟨hβD, hβc⟩ ↦ hinj hβD hα₀D (hβc.trans hα₀c.symm)⟩

/-- If an entire slice `idx k₀ = c` of `A` vanishes, then `A.permanent = 0`. -/
theorem permanent_eq_zero_of_slice_zero {d n : ℕ} {R : Type*} [CommSemiring R]
    {A : Hypermatrix d (Fin n) R} (k₀ : Fin d) (c : Fin n)
    (hzero : ∀ idx : Fin d → Fin n, idx k₀ = c → A idx = 0) :
    A.permanent = 0 := by
  rw [permanent_def]
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  obtain ⟨α₀, ⟨hα₀D, hα₀c⟩, -⟩ := exists_unique_slice_mem_of_mem_diagonals hD k₀ c
  exact Finset.prod_eq_zero hα₀D (hzero α₀ hα₀c)

/-- Scaling the slice `idx k₀ = c` of `A` by `s` scales `A.permanent` by `s`. -/
theorem permanent_slice_smul {d n : ℕ} {R : Type*} [CommSemiring R]
    {A B : Hypermatrix d (Fin n) R} (k₀ : Fin d) (c : Fin n) (s : R)
    (hB : ∀ idx : Fin d → Fin n, B idx = if idx k₀ = c then s * A idx else A idx) :
    B.permanent = s * A.permanent := by
  classical
  rw [permanent_def, permanent_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  obtain ⟨α₀, ⟨hα₀D, hα₀c⟩, huniq⟩ := exists_unique_slice_mem_of_mem_diagonals hD k₀ c
  rw [← Finset.mul_prod_erase D _ hα₀D, ← Finset.mul_prod_erase D _ hα₀D]
  have hα₀ : B α₀ = s * A α₀ := by rw [hB, ite_eq_left hα₀c]
  have hrest : ∏ α ∈ D.erase α₀, B α = ∏ α ∈ D.erase α₀, A α :=
    Finset.prod_congr rfl fun α hα ↦ by
      have hne : α k₀ ≠ c := fun hc ↦
        (Finset.ne_of_mem_erase hα) (huniq α ⟨Finset.mem_of_mem_erase hα, hc⟩)
      rw [hB, ite_eq_right hne]
  rw [hα₀, hrest, mul_assoc]

/-- Additivity of `Hypermatrix.permanent` along a fixed slice `(k₀, c)` when the remaining entries
agree. -/
theorem permanent_slice_add {d n : ℕ} {R : Type*} [CommSemiring R]
    {A A₁ A₂ : Hypermatrix d (Fin n) R} (k₀ : Fin d) (c : Fin n)
    (h12 : AgreeOffSlice A₁ A₂ k₀ c) (hA1 : AgreeOffSlice A A₁ k₀ c)
    (hadd : ∀ idx : Fin d → Fin n, idx k₀ = c → A idx = A₁ idx + A₂ idx) :
    A.permanent = A₁.permanent + A₂.permanent := by
  classical
  rw [permanent_def, permanent_def, permanent_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  obtain ⟨α₀, ⟨hα₀D, hα₀c⟩, huniq⟩ := exists_unique_slice_mem_of_mem_diagonals hD k₀ c
  rw [← Finset.mul_prod_erase D _ hα₀D, ← Finset.mul_prod_erase D _ hα₀D,
    ← Finset.mul_prod_erase D _ hα₀D]
  have hα₀ : A α₀ = A₁ α₀ + A₂ α₀ := hadd α₀ hα₀c
  have hrest₁ : ∏ α ∈ D.erase α₀, A α = ∏ α ∈ D.erase α₀, A₁ α :=
    Finset.prod_congr rfl fun α hα ↦ hA1 α fun hc ↦
      (Finset.ne_of_mem_erase hα) (huniq α ⟨Finset.mem_of_mem_erase hα, hc⟩)
  have hrest₂ : ∏ α ∈ D.erase α₀, A α = ∏ α ∈ D.erase α₀, A₂ α :=
    Finset.prod_congr rfl fun α hα ↦
      have hne : α k₀ ≠ c := fun hc ↦
        (Finset.ne_of_mem_erase hα) (huniq α ⟨Finset.mem_of_mem_erase hα, hc⟩)
      (hA1 α hne).trans (h12 α hne)
  rw [hα₀, add_mul]
  congr 1 <;> [rw [hrest₁]; rw [hrest₂]]

/-- Difference formula over a commutative ring for two hypermatrices agreeing off a single slice
`(k₀, c)`. -/
theorem permanent_sub_of_agreeOffSlice {d n : ℕ} {R : Type*} [CommRing R]
    {A B : Hypermatrix d (Fin n) R} {k₀ : Fin d} {c : Fin n} (hAB : AgreeOffSlice A B k₀ c) :
    A.permanent - B.permanent =
      permanent (fun idx ↦ if idx k₀ = c then A idx - B idx else A idx) := by
  classical
  let D : Hypermatrix d (Fin n) R := fun idx ↦ if idx k₀ = c then A idx - B idx else A idx
  have hsum : A.permanent = B.permanent + D.permanent := by
    refine permanent_slice_add k₀ c ?_ hAB ?_
    · intro idx hidx; simp [D, hidx, hAB idx hidx]
    · intro idx hidx; simp [D, hidx]
  exact (eq_sub_of_add_eq (by rw [add_comm, ← hsum])).symm

/-! ### 3. Minor hypermatrices and generalized Laplace expansion -/

/-- The `(m × ⋯ × m)` minor hypermatrix obtained from `A : Hypermatrix d (Fin (m + 1)) R` by
omitting slice `(k, p k)` along each axis `k : Fin d`. -/
def tensorMinor {d m : ℕ} {R : Type*} (A : Hypermatrix d (Fin (m + 1)) R)
    (p : Fin d → Fin (m + 1)) : Hypermatrix d (Fin m) R :=
  fun v ↦ A fun k ↦ (p k).succAbove (v k)

/-- Definitional expansion of `Hypermatrix.tensorMinor`. -/
theorem tensorMinor_def {d m : ℕ} {R : Type*} (A : Hypermatrix d (Fin (m + 1)) R)
    (p : Fin d → Fin (m + 1)) :
    tensorMinor A p = fun v ↦ A fun k ↦ (p k).succAbove (v k) :=
  rfl

@[simp, grind =]
theorem tensorMinor_apply {d m : ℕ} {R : Type*} (A : Hypermatrix d (Fin (m + 1)) R)
    (p : Fin d → Fin (m + 1)) (v : Fin d → Fin m) :
    tensorMinor A p v = A fun k ↦ (p k).succAbove (v k) :=
  rfl

/-- Scalar multiplication commutes with `Hypermatrix.tensorMinor`. -/
@[simp]
theorem tensorMinor_smul {d m : ℕ} {R S : Type*} [SMul R S] (c : R)
    (A : Hypermatrix d (Fin (m + 1)) S) (p : Fin d → Fin (m + 1)) :
    tensorMinor (c • A) p = c • tensorMinor A p :=
  rfl

/-- Addition commutes with `Hypermatrix.tensorMinor`. -/
@[simp]
theorem tensorMinor_add {d m : ℕ} {R : Type*} [Add R] (A B : Hypermatrix d (Fin (m + 1)) R)
    (p : Fin d → Fin (m + 1)) :
    tensorMinor (A + B) p = tensorMinor A p + tensorMinor B p :=
  rfl

/-- `Hypermatrix.tensorMinor` intertwines axis permutations. -/
theorem tensorMinor_comp_perm {d m : ℕ} {R : Type*} (A : Hypermatrix d (Fin (m + 1)) R)
    (p : Fin d → Fin (m + 1)) (π : Equiv.Perm (Fin d)) (v : Fin d → Fin m) :
    tensorMinor (fun idx ↦ A (idx ∘ π)) p v = tensorMinor A (p ∘ π) (v ∘ π) :=
  rfl

private noncomputable def decompose0Symm {m : ℕ} (a : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases a (Fin.succAbove a ∘ σ)) <|
    (Finite.injective_iff_bijective).mp fun j k h ↦ by
      induction j using Fin.cases with
      | zero =>
        induction k using Fin.cases with
        | zero => rfl
        | succ k => exact absurd h.symm (Fin.succAbove_ne a (σ k))
      | succ j =>
        induction k using Fin.cases with
        | zero => exact absurd h (Fin.succAbove_ne a (σ j))
        | succ k => exact congrArg Fin.succ (σ.injective (Fin.succAbove_right_injective h))

private noncomputable def decompose0Equiv (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) :=
  (Equiv.ofBijective (fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦ decompose0Symm p.1 p.2) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨a, σ⟩ ⟨a', σ'⟩ h ↦ ?_, ?_⟩
    · have ha : a = a' := congrArg (fun ρ : Equiv.Perm (Fin (m + 1)) ↦ ρ 0) h
      subst ha
      have hσ : σ = σ' := by
        ext j
        have hj : a.succAbove (σ j) = a.succAbove (σ' j) :=
          congrArg (fun ρ : Equiv.Perm (Fin (m + 1)) ↦ ρ j.succ) h
        exact congrArg Fin.val (Fin.succAbove_right_injective hj)
      rw [hσ]
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]).symm

private noncomputable def decomposeAtEquiv {m : ℕ} (r : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) :=
  (Equiv.mulRight r.cycleRange.symm).trans (decompose0Equiv m)

private lemma decomposeAtEquiv_symm_at {m : ℕ} (r a : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    (decomposeAtEquiv r).symm (a, σ) r = a := by
  change decompose0Symm a σ (r.cycleRange r) = a
  simp [decompose0Symm]

private lemma decomposeAtEquiv_symm_succAbove {m : ℕ} (r a : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    (decomposeAtEquiv r).symm (a, σ) (r.succAbove j) = a.succAbove (σ j) := by
  change decompose0Symm a σ (r.cycleRange (r.succAbove j)) = a.succAbove (σ j)
  simp [decompose0Symm]

private lemma decomposeAtEquiv_fst {m : ℕ} (r : Fin (m + 1)) (τ : Equiv.Perm (Fin (m + 1))) :
    (decomposeAtEquiv r τ).1 = τ r := by
  have h := decomposeAtEquiv_symm_at r (decomposeAtEquiv r τ).1 (decomposeAtEquiv r τ).2
  rw [Prod.mk.eta, (decomposeAtEquiv r).symm_apply_apply] at h
  exact h.symm

private lemma decomposeAtEquiv_succAbove {m : ℕ} (r : Fin (m + 1)) (τ : Equiv.Perm (Fin (m + 1)))
    (j : Fin m) :
    (τ r).succAbove ((decomposeAtEquiv r τ).2 j) = τ (r.succAbove j) := by
  have h := decomposeAtEquiv_symm_succAbove r (decomposeAtEquiv r τ).1 (decomposeAtEquiv r τ).2 j
  rw [Prod.mk.eta, (decomposeAtEquiv r).symm_apply_apply, decomposeAtEquiv_fst] at h
  exact h.symm

/-- Laplace expansion of `Hypermatrix.permanent` in dimension `d' + 1` along axis `0` at slice
`r`, summed over `tail : Fin d' → Fin (m + 1)`. -/
theorem permanent_succ_eq_sum_cons_tensorMinor {d' m : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (d' + 1) (Fin (m + 1)) R) (r : Fin (m + 1)) :
    A.permanent =
      ∑ tail : Fin d' → Fin (m + 1),
        A (Fin.cons r tail) * (tensorMinor A (Fin.cons r tail)).permanent := by
  classical
  rw [permanent_succ_eq_sum_perm]
  have hrhs :
      (∑ tail : Fin d' → Fin (m + 1),
          A (Fin.cons r tail) * (tensorMinor A (Fin.cons r tail)).permanent) =
        ∑ q : (Fin d' → Fin (m + 1)) × (Fin d' → Equiv.Perm (Fin m)),
          A (Fin.cons r q.1) *
            ∏ j : Fin m, A (Fin.cons (r.succAbove j) fun k ↦ (q.1 k).succAbove (q.2 k j)) := by
    have hterm : ∀ tail : Fin d' → Fin (m + 1),
        A (Fin.cons r tail) * (tensorMinor A (Fin.cons r tail)).permanent =
          ∑ τ : Fin d' → Equiv.Perm (Fin m),
            A (Fin.cons r tail) *
              ∏ j : Fin m, A (Fin.cons (r.succAbove j) fun k ↦ (tail k).succAbove (τ k j)) := by
      intro tail
      rw [permanent_succ_eq_sum_perm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [tensorMinor_apply]
      refine congrArg A ?_
      funext l
      refine Fin.cases rfl (fun _ ↦ rfl) l
    simp_rw [hterm, Fintype.sum_prod_type]
  rw [hrhs]
  refine Fintype.sum_equiv
    ({ toFun := fun σ ↦ (fun k ↦ σ k r, fun k ↦ (decomposeAtEquiv r (σ k)).2)
       invFun := fun q k ↦ (decomposeAtEquiv r).symm (q.1 k, q.2 k)
       left_inv := fun σ ↦ funext fun k ↦ by
         have hpair : (σ k r, (decomposeAtEquiv r (σ k)).2) = decomposeAtEquiv r (σ k) :=
           Prod.ext (decomposeAtEquiv_fst r (σ k)).symm rfl
         change (decomposeAtEquiv r).symm (σ k r, (decomposeAtEquiv r (σ k)).2) = σ k
         rw [hpair, (decomposeAtEquiv r).symm_apply_apply]
       right_inv := fun ⟨t, τ⟩ ↦ Prod.ext
         (funext fun k ↦ decomposeAtEquiv_symm_at r (t k) (τ k))
         (funext fun k ↦ by simp) } :
      (Fin d' → Equiv.Perm (Fin (m + 1))) ≃
        (Fin d' → Fin (m + 1)) × (Fin d' → Equiv.Perm (Fin m))) _ _ fun σ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  congr 1
  refine (Finset.prod_bij (fun i _ ↦ r.succAbove i)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun j hj ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
      ⟨i, Finset.mem_univ _, hi⟩) ?_).symm
  intro j _
  refine congrArg A ?_
  funext l
  refine Fin.cases rfl (fun k ↦ ?_) l
  exact decomposeAtEquiv_succAbove r (σ k) j

/-- Laplace expansion of `Hypermatrix.permanent` in dimension `d' + 1` along axis `0` at `0`. -/
theorem permanent_succ_eq_sum_cons_zero_tensorMinor {d' m : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (d' + 1) (Fin (m + 1)) R) :
    A.permanent =
      ∑ tail : Fin d' → Fin (m + 1),
        A (Fin.cons 0 tail) * (tensorMinor A (Fin.cons 0 tail)).permanent :=
  permanent_succ_eq_sum_cons_tensorMinor A 0

/-- Generalized Laplace expansion of `Hypermatrix.permanent` along axis `0` at fixed slice index
`r : Fin (m + 1)` when `0 < d`. -/
theorem permanent_eq_sum_tensorMinor_at {d m : ℕ} (hd : 0 < d) {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin (m + 1)) R) (r : Fin (m + 1)) :
    A.permanent =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d → Fin (m + 1) ↦ p ⟨0, hd⟩ = r),
        A p * (tensorMinor A p).permanent := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [permanent_succ_eq_sum_cons_tensorMinor A r]
  refine Finset.sum_bij (fun tail _ ↦ Fin.cons r tail)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) ?_ ?_ (fun _ _ ↦ rfl)
  · intro t₁ _ t₂ _ heq
    exact funext fun j ↦ by simpa using congrFun heq j.succ
  · intro p hp
    have hp0 : p 0 = r := (Finset.mem_filter.mp hp).2
    exact ⟨Fin.tail p, Finset.mem_univ _, by rw [← hp0, Fin.cons_self_tail]⟩

/-- Generalized Laplace expansion of `Hypermatrix.permanent` along axis `0` at index `0` when
`0 < d`. -/
theorem permanent_eq_sum_tensorMinor_zero {d m : ℕ} (hd : 0 < d) {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin (m + 1)) R) :
    A.permanent =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d → Fin (m + 1) ↦ p ⟨0, hd⟩ = 0),
        A p * (tensorMinor A p).permanent :=
  permanent_eq_sum_tensorMinor_at hd A 0

/-- Generalized Laplace expansion of `Hypermatrix.permanent` along an arbitrary axis `k₀ : Fin d` at
slice index `r : Fin (m + 1)`. -/
theorem permanent_eq_sum_tensorMinor_axis {d m : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin (m + 1)) R) (k₀ : Fin d) (r : Fin (m + 1)) :
    A.permanent =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d → Fin (m + 1) ↦ p k₀ = r),
        A p * (tensorMinor A p).permanent := by
  have hd : 0 < d := k₀.pos
  let π : Equiv.Perm (Fin d) := Equiv.swap ⟨0, hd⟩ k₀
  rw [← permanent_eq_of_perm_coords A π,
    permanent_eq_sum_tensorMinor_at hd (fun idx ↦ A (idx ∘ π)) r]
  refine Finset.sum_bij (fun p _ ↦ p ∘ π) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [π] using (Finset.mem_filter.mp hp).2⟩
  · intro p₁ _ p₂ _ heq
    exact funext fun k ↦ by simpa [π] using congrFun heq (π k)
  · intro q hq
    refine ⟨q ∘ π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun k ↦ by simp [π]⟩
    simpa [π] using (Finset.mem_filter.mp hq).2
  · intro p _
    congr 1
    rw [← permanent_eq_of_perm_coords (tensorMinor (fun idx ↦ A (idx ∘ π)) p) π]
    congr 1; funext v; simp only [tensorMinor_apply, Function.comp_apply]
    congr 1; funext k
    have hinv : π (π k) = k := by
      by_cases h1 : k = ⟨0, hd⟩ <;> by_cases h2 : k = k₀ <;> simp [π, h1, h2]
    change (p (π k)).succAbove (v (π (π k))) = (p (π k)).succAbove (v k)
    rw [hinv]

/-! ### 4. Single-slice replacement and minor chains -/

/-- Replacing the `k`-th omitted coordinate `p k` of `p` by a distinct index `b` alters
`Hypermatrix.tensorMinor A p` on at most one slice along axis `k`, up to an axis-`k`
permutation. -/
theorem exists_axisPerm_agreeOffSlice_tensorMinor {d m : ℕ} {R : Type*}
    (A : Hypermatrix d (Fin (m + 1)) R) (p : Fin d → Fin (m + 1)) (k : Fin d)
    {b : Fin (m + 1)} (hpb : p k ≠ b) :
    ∃ e : Equiv.Perm (Fin m), ∃ c : Fin m,
      AgreeOffSlice (tensorMinor A p)
        (fun idx ↦ tensorMinor A (Function.update p k b) (Function.update idx k (e (idx k))))
        k c := by
  classical
  obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hpb.symm
  have hex : ∀ x : Fin m, ∃ y : Fin m, b.succAbove y = Equiv.swap (p k) b ((p k).succAbove x) :=
    fun x ↦ Fin.exists_succAbove_eq fun heq ↦
      Fin.succAbove_ne (p k) x
        ((Equiv.swap (p k) b).injective (heq.trans (Equiv.swap_apply_left (p k) b).symm))
  let g : Fin m → Fin m := fun x ↦ Classical.choose (hex x)
  have hg : ∀ x : Fin m, b.succAbove (g x) = Equiv.swap (p k) b ((p k).succAbove x) :=
    fun x ↦ Classical.choose_spec (hex x)
  have hginj : Function.Injective g := fun x y hxy ↦ Fin.succAbove_right_injective <|
    (Equiv.swap (p k) b).injective <| by rw [← hg x, ← hg y, hxy]
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨e, c, fun idx hidx ↦ ?_⟩
  simp only [tensorMinor_apply]
  congr 1; funext j
  by_cases hjk : j = k
  · subst hjk
    simp only [Function.update_self]
    have hneb : (p j).succAbove (idx j) ≠ b := hc ▸ Fin.succAbove_right_injective.ne hidx
    change (p j).succAbove (idx j) = b.succAbove (g (idx j))
    rw [hg (idx j), Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne (p j) (idx j)) hneb]
  · simp [hjk]

/-- Positive-size variant of `Hypermatrix.exists_axisPerm_agreeOffSlice_tensorMinor` without
requiring `p k ≠ b`. -/
theorem exists_axisPerm_agreeOffSlice_tensorMinor_of_pos {d m : ℕ} (hm : 0 < m) {R : Type*}
    (A : Hypermatrix d (Fin (m + 1)) R) (p : Fin d → Fin (m + 1)) (k : Fin d)
    (b : Fin (m + 1)) :
    ∃ e : Equiv.Perm (Fin m), ∃ c : Fin m,
      AgreeOffSlice (tensorMinor A p)
        (fun idx ↦ tensorMinor A (Function.update p k b) (Function.update idx k (e (idx k))))
        k c := by
  by_cases hpb : p k = b
  · refine ⟨1, ⟨0, hm⟩, fun idx _ ↦ ?_⟩
    simp only [tensorMinor_apply]; congr 1; funext j
    by_cases hjk : j = k <;> simp [hjk, hpb]
  · exact exists_axisPerm_agreeOffSlice_tensorMinor A p k hpb

/-- Two hypermatrices `B` and `C` are related by `OneSliceStep B C` if either `B = C` or `B`
agrees with an axis-`k`-permuted copy of `C` off a single slice along axis `k`. -/
def OneSliceStep {d m : ℕ} {R : Type*} (B C : Hypermatrix d (Fin m) R) : Prop :=
  B = C ∨ ∃ (k : Fin d) (e : Equiv.Perm (Fin m)) (c : Fin m),
    AgreeOffSlice B (fun idx ↦ C (Function.update idx k (e (idx k)))) k c

/-- Definitional expansion of `Hypermatrix.OneSliceStep`. -/
theorem oneSliceStep_def {d m : ℕ} {R : Type*} (B C : Hypermatrix d (Fin m) R) :
    OneSliceStep B C =
      (B = C ∨ ∃ (k : Fin d) (e : Equiv.Perm (Fin m)) (c : Fin m),
        AgreeOffSlice B (fun idx ↦ C (Function.update idx k (e (idx k)))) k c) :=
  rfl

@[simp, grind =]
theorem oneSliceStep_iff {d m : ℕ} {R : Type*} (B C : Hypermatrix d (Fin m) R) :
    OneSliceStep B C ↔
      B = C ∨ ∃ (k : Fin d) (e : Equiv.Perm (Fin m)) (c : Fin m),
        AgreeOffSlice B (fun idx ↦ C (Function.update idx k (e (idx k)))) k c :=
  Iff.rfl

/-- `Hypermatrix.OneSliceStep` is reflexive. -/
theorem OneSliceStep.refl {d m : ℕ} {R : Type*} (B : Hypermatrix d (Fin m) R) :
    OneSliceStep B B :=
  Or.inl rfl

/-- `Hypermatrix.OneSliceStep` is symmetric. -/
theorem OneSliceStep.symm {d m : ℕ} {R : Type*} {B C : Hypermatrix d (Fin m) R}
    (h : OneSliceStep B C) :
    OneSliceStep C B := by
  rcases h with rfl | ⟨k, e, c, hagree⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨k, e⁻¹, e c, fun idx hidx ↦ ?_⟩
    let idx' : Fin d → Fin m := Function.update idx k (e⁻¹ (idx k))
    have hidx' : idx' k ≠ c := fun heq ↦ hidx <| by
      have : e (idx' k) = e c := congrArg (⇑e) heq
      simpa [idx'] using this
    have heq : B idx' = C (Function.update idx' k (e (idx' k))) := hagree idx' hidx'
    have hupd : Function.update idx' k (e (idx' k)) = idx := by
      funext j
      by_cases hjk : j = k <;> simp [idx', hjk]
    rw [hupd] at heq
    exact heq.symm

/-- Updating one omitted coordinate of `tensorMinor A p` always yields a `OneSliceStep`. -/
theorem oneSliceStep_tensorMinor_update {d m : ℕ} {R : Type*}
    (A : Hypermatrix d (Fin (m + 1)) R) (p : Fin d → Fin (m + 1)) (k : Fin d)
    (b : Fin (m + 1)) :
    OneSliceStep (tensorMinor A p) (tensorMinor A (Function.update p k b)) := by
  by_cases hpb : p k = b
  · left; funext idx; simp only [tensorMinor_apply]; congr 1; funext j
    by_cases hjk : j = k <;> simp [hjk, hpb]
  · obtain ⟨e, c, hc⟩ := exists_axisPerm_agreeOffSlice_tensorMinor A p k hpb
    exact Or.inr ⟨k, e, c, hc⟩

/-- Any two minor coordinates `p, q : Fin d → Fin (m + 1)` are joined by a chain of length
`r = #{k | p k ≠ q k} ≤ d` updating one differing coordinate at each step, so consecutive minor
hypermatrices agree off a single slice up to an axis permutation. -/
theorem exists_chain_tensorMinor {d m : ℕ} {R : Type*} (A : Hypermatrix d (Fin (m + 1)) R)
    (p q : Fin d → Fin (m + 1)) :
    let r := (Finset.univ.filter fun k : Fin d ↦ p k ≠ q k).card
    r ≤ d ∧ ∃ ps : Fin (r + 1) → (Fin d → Fin (m + 1)),
      ps 0 = p ∧
      ps (Fin.last r) = q ∧
      (∀ i : Fin r, ∃ k : Fin d,
        p k ≠ q k ∧
        ps i.castSucc k ≠ q k ∧
        ps i.succ = Function.update (ps i.castSucc) k (q k) ∧
        ∃ e : Equiv.Perm (Fin m), ∃ c : Fin m,
          AgreeOffSlice (tensorMinor A (ps i.castSucc))
            (fun idx ↦ tensorMinor A (ps i.succ) (Function.update idx k (e (idx k)))) k c) := by
  classical
  let diff : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ p k ≠ q k
  let r : ℕ := diff.card
  have hr : r ≤ d := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d)
  let eDiff : Fin r ≃ diff := diff.equivFin.symm
  let ps : Fin (r + 1) → (Fin d → Fin (m + 1)) := fun i k ↦
    if ∃ j : Fin r, j.castSucc < i ∧ (eDiff j : Fin d) = k then q k else p k
  refine ⟨hr, ps, funext fun k ↦ by simp [ps], funext fun k ↦ ?_, fun i ↦ ?_⟩
  · by_cases hk : p k = q k
    · dsimp only [ps]; split_ifs <;> [rfl; exact hk]
    · have hkmem : k ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      exact ite_eq_left ⟨eDiff.symm ⟨k, hkmem⟩, Fin.castSucc_lt_last _, by simp⟩
  · let k : Fin d := (eDiff i : Fin d)
    have hkdiff : p k ≠ q k := (Finset.mem_filter.mp (eDiff i).property).2
    have hnotbefore : ¬ ∃ j : Fin r, j.castSucc < i.castSucc ∧ (eDiff j : Fin d) = k := by
      rintro ⟨j, hj, hjk⟩
      have hji : j = i := eDiff.injective (Subtype.ext hjk)
      subst hji
      exact (lt_irrefl _) hj
    have hcastk : ps i.castSucc k = p k := ite_eq_right hnotbefore
    have hupdate : ps i.succ = Function.update (ps i.castSucc) k (q k) := by
      funext k'
      by_cases hk' : k' = k
      · subst hk'
        rw [Function.update_self]
        exact ite_eq_left ⟨i, Fin.castSucc_lt_succ, rfl⟩
      · simp only [ps, Function.update_of_ne hk']
        refine if_congr ⟨?_, ?_⟩ rfl rfl
        · rintro ⟨j, hj, hjk'⟩
          have hjne : j ≠ i := fun hji ↦ hk' (by subst hji; exact hjk'.symm)
          exact ⟨j, Fin.lt_def.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj)
            fun hval ↦ hjne (Fin.ext hval)), hjk'⟩
        · rintro ⟨j, hj, hjk'⟩
          exact ⟨j, lt_trans hj Fin.castSucc_lt_succ, hjk'⟩
    have hne : ps i.castSucc k ≠ q k := hcastk ▸ hkdiff
    obtain ⟨e, c, hc⟩ := exists_axisPerm_agreeOffSlice_tensorMinor A (ps i.castSucc) k hne
    exact ⟨k, hkdiff, hne, hupdate, e, c, by simpa [hupdate] using hc⟩

/-- Minor-replacement chain of length at most `d - 1` when `p` and `q` agree on a coordinate `k₀`,
preserving `ps i k₀ = p k₀` at every intermediate minor. -/
theorem exists_chain_tensorMinor_of_eq {d m : ℕ} {R : Type*} (A : Hypermatrix d (Fin (m + 1)) R)
    {p q : Fin d → Fin (m + 1)} {k₀ : Fin d} (hk₀ : p k₀ = q k₀) :
    ∃ r ≤ d - 1, ∃ ps : Fin (r + 1) → (Fin d → Fin (m + 1)),
      ps 0 = p ∧
      ps (Fin.last r) = q ∧
      (∀ i : Fin (r + 1), ps i k₀ = p k₀) ∧
      (∀ i : Fin r, ∃ k : Fin d,
        k ≠ k₀ ∧
        ps i.castSucc k ≠ q k ∧
        ps i.succ = Function.update (ps i.castSucc) k (q k) ∧
        ∃ e : Equiv.Perm (Fin m), ∃ c : Fin m,
          AgreeOffSlice (tensorMinor A (ps i.castSucc))
            (fun idx ↦ tensorMinor A (ps i.succ) (Function.update idx k (e (idx k)))) k c) := by
  classical
  obtain ⟨_, ps, h0, hlast, hstep⟩ := exists_chain_tensorMinor A p q
  let diff : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ p k ≠ q k
  have hrle : diff.card ≤ d - 1 := by
    calc
      diff.card ≤ (Finset.univ.erase k₀).card :=
        Finset.card_le_card fun k hk ↦
          Finset.mem_erase.mpr ⟨fun hkk₀ ↦ (Finset.mem_filter.mp hk).2 (by rw [hkk₀, hk₀]),
            Finset.mem_univ k⟩
      _ = d - 1 := by simp [Finset.card_erase_of_mem]
  have hfix : ∀ i : Fin (diff.card + 1), ps i k₀ = p k₀ := fun i ↦ by
    induction i using Fin.induction with
    | zero => exact congrFun h0 k₀
    | succ j ih =>
      obtain ⟨k, hpk, _, hupd, _⟩ := hstep j
      rw [hupd, Function.update_of_ne (Ne.symm fun hkk₀ ↦ hpk (by rw [hkk₀, hk₀])), ih]
  refine ⟨diff.card, hrle, ps, h0, hlast, hfix, fun i ↦ ?_⟩
  obtain ⟨k, hpk, hne, hupd, e, c, hc⟩ := hstep i
  exact ⟨k, fun hkk₀ ↦ hpk (by rw [hkk₀, hk₀]), hne, hupd, e, c, hc⟩

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness at `d = 2, n = 2` over `ℚ`: `Hypermatrix.permanent` of the $2 \times 2$
matrix with rows `(1, 2)` and `(3, 4)` equals `Matrix.permanent` and evaluates to `10`. -/
theorem permanent_fin_two_rat_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | _, _ => 4
    permanent (fun idx : Fin 2 → Fin 2 ↦ M (idx 0) (idx 1)) = 10 ∧ M.permanent = 10 := by
  intro M
  have hperm : M.permanent = 10 := by
    rw [Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [M, Fin.prod_univ_two, Matrix.of_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.val_zero, Fin.val_one]
    norm_num
  exact ⟨(permanent_fin_two M).trans hperm, hperm⟩

/-- Explicit $2 \times 2 \times 2$ (`d = 3, n = 2`) hypermatrix calculation over `ℚ`: for
`T idx = (idx 0).1 + 2 * (idx 1).1 + 4 * (idx 2).1 + 1`,
`T.permanent = 1 * 8 + 5 * 4 + 3 * 6 + 7 * 2 = 60` and the full-permutation sum is `2! * 60 = 120`.
-/
theorem permanent_fin_three_two_rat_witness :
    let T : Hypermatrix 3 (Fin 2) ℚ := fun idx ↦
      ((idx 0).val : ℚ) + 2 * ((idx 1).val : ℚ) + 4 * ((idx 2).val : ℚ) + 1
    T.permanent = 60 ∧
      (∑ σ : Fin 3 → Equiv.Perm (Fin 2), ∏ i : Fin 2, T fun k ↦ σ k i) = 120 := by
  intro T
  have hperm : T.permanent = 60 := by
    rw [permanent_succ_eq_sum_cons_zero_tensorMinor]
    have hterm :
        (∑ tail : Fin 2 → Fin 2,
            T (Fin.cons 0 tail) * (tensorMinor T (Fin.cons 0 tail)).permanent) =
          ∑ a : Fin 2, ∑ b : Fin 2, T ![0, a, b] * T ![1, a.succAbove 0, b.succAbove 0] := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun tail _ ↦ (tail 0, tail 1))
        (fun _ _ ↦ Finset.mem_univ _) ?_ (fun ⟨a, b⟩ _ ↦ ⟨![a, b], Finset.mem_univ _, rfl⟩) ?_
      · intro t₁ _ t₂ _ heq
        funext j; fin_cases j <;> [exact congrArg Prod.fst heq; exact congrArg Prod.snd heq]
      · intro tail _
        rw [permanent_fin_one]
        have h0 : Fin.cons (0 : Fin 2) tail = ![0, tail 0, tail 1] :=
          funext fun k ↦ by fin_cases k <;> rfl
        have h1 : (fun k : Fin 3 ↦ (![0, tail 0, tail 1] k).succAbove 0) =
            ![1, (tail 0).succAbove 0, (tail 1).succAbove 0] :=
          funext fun k ↦ by fin_cases k <;> rfl
        rw [tensorMinor_apply, h0, h1]
    rw [hterm, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [T, Fin.succAbove_zero, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
  refine ⟨hperm, ?_⟩
  rw [sum_perm_prod_eq_factorial_mul_permanent (by decide : 0 < 3) T, hperm]
  norm_num

/-- Sharpness witness for `Hypermatrix.permanent_zero`: at `n = 0`, the zero hypermatrix has
`permanent = 1 ≠ 0`, demonstrating that `0 < n` is necessary for `permanent 0 = 0`. -/
theorem permanent_fin_zero_zero_sharpness :
    (0 : Hypermatrix 3 (Fin 0) ℚ).permanent = 1 ∧
      (0 : Hypermatrix 3 (Fin 0) ℚ).permanent ≠ 0 := by
  rw [permanent_fin_zero]
  exact ⟨rfl, one_ne_zero⟩

/-- Sharpness witness for `d = 0, n = 2`: `diagonals 0 2 = ∅`, so even the all-ones order-`0`
hypermatrix of side `2` has `permanent = 0 ≠ (2!)^(0 - 1) = 1`, showing `1 ≤ d` is necessary in
`Hypermatrix.permanent_const_one`. -/
theorem permanent_dim_zero_two_sharpness :
    (allOnesTensor 0 (Fin 2) : Hypermatrix 0 (Fin 2) ℚ).permanent = 0 ∧
      (allOnesTensor 0 (Fin 2) : Hypermatrix 0 (Fin 2) ℚ).permanent ≠
        ((2 : ℕ).factorial : ℚ) ^ (0 - 1) := by
  rw [allOnesTensor_def, permanent_dim_zero_of_two_le le_rfl]
  norm_num

/-- Minor-chain non-vacuity witness at `d = 3, m = 2` (`n = 3`): for `p = ![0, 0, 0]` and
`q = ![0, 1, 2]` (agreeing at coordinate `0`), `Hypermatrix.exists_chain_tensorMinor_of_eq`
produces a chain of length `r ≤ 2 = 3 - 1` linking `tensorMinor A p` to `tensorMinor A q` by
single-slice steps. -/
theorem minor_slice_chain_witness (A : Hypermatrix 3 (Fin 3) ℚ) :
    ∃ r ≤ 2, ∃ ps : Fin (r + 1) → (Fin 3 → Fin 3),
      ps 0 = ![0, 0, 0] ∧
      ps (Fin.last r) = ![0, 1, 2] ∧
      (∀ i : Fin (r + 1), ps i 0 = 0) ∧
      (∀ i : Fin r, OneSliceStep (tensorMinor A (ps i.castSucc)) (tensorMinor A (ps i.succ))) := by
  obtain ⟨r, hr, ps, h0, hlast, hfix, hstep⟩ :=
    exists_chain_tensorMinor_of_eq A (p := ![0, 0, 0]) (q := ![0, 1, 2]) (k₀ := 0) rfl
  refine ⟨r, hr, ps, h0, hlast, hfix, fun i ↦ ?_⟩
  obtain ⟨k, _, _, _, e, c, hc⟩ := hstep i
  exact Or.inr ⟨k, e, c, hc⟩

end Hypermatrix
