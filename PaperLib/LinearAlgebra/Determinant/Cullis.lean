/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard

import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Order.Hom.PowersetCard

/-!
# Cullis's Rectangular Determinant

Over an arbitrary commutative ring `R`, this module develops the theory of **Cullis's rectangular
determinant** (also known as the Cullis–Radić determinant or determinoid) for `n × k` matrices
`A : Matrix (Fin n) (Fin k) R`, defined as the alternating sum of maximal `k × k` row minors
weighted by `Set.powersetCard.sign`:
`∑ c : Set.powersetCard (Fin n) k, (Set.powersetCard.sign c : ℤ) •`
`(A.submatrix (c.val.orderEmbOfFin c.prop) id).det`.

When `n = k`, `cullisDet` agrees with `Matrix.det`; when `k = 0`, it evaluates to `1`; when
`n < k`, the empty subset sum gives `0`; and when `k = 1`, it reduces to the alternating column
sum `∑ i : Fin n, (-1 : R) ^ (i : ℕ) * A i 0`.

## Main declarations

* `Matrix.cullisDet`, `Matrix.cullisDet_def`, `Matrix.cullisDet_self_eq_det`,
  `Matrix.cullisDet_zero_cols`, `Matrix.cullisDet_of_lt`, `Matrix.cullisDet_one_col`,
  `Matrix.map_cullisDet`, `Matrix.cullisDet_smul`, `Matrix.cullisDet_neg`.
* `Matrix.cullisInjPerm`, `Matrix.cullisInjPerm_apply`, `Matrix.cullisInjSign`,
  `Matrix.cullisInjSign_def`, `Matrix.cullisDet_eq_sum_inj`.
* `Matrix.cullisDet_updateCol_add`, `Matrix.cullisDet_updateCol_smul`,
  `Matrix.cullisDet_updateCol_sum`, `Matrix.cullisDet_zero_of_col_eq`,
  `Matrix.cullisDet_zero_of_col_eq_sum`, `Matrix.cullisDet_zero_of_not_linearIndependent_cols`,
  `Matrix.cullisDet_submatrix_id_perm`, `Matrix.cullisDet_swap_cols`,
  `Matrix.cullisDet_updateCol_add_smul_of_ne`, `Matrix.cullisDet_updateCol_add_sum_of_ne`.
* `Matrix.cullisDet_add_X_smul_eq_sum_powerset`, `Matrix.cullisDet_add_X_smul_eq`,
  `Matrix.natDegree_cullisDet_add_X_smul_le`.
* `Matrix.rowSelectProj`, `Matrix.rowSelectProj_def`, `Matrix.rowSelectProj_apply`,
  `Matrix.rowSelectProj_transpose`, `Matrix.map_rowSelectProj`, `Matrix.rowSelectProj_mul_apply`,
  `Matrix.cullisDet_rowSelectProj_mul`, `Matrix.cullisDet_rowSelectProj_mul_eq`,
  `Matrix.cullisDet_eq_sum_rowSelectProj`.
* `Matrix.cullisDet_snocOnes`, `Matrix.cullisDet_eq_laplace_col`.
* `Matrix.cyclicShiftRows`, `Matrix.cullisDet_cyclicShiftRows`,
  `Matrix.semiCyclicShiftRows`, `Matrix.cullisDet_semiCyclicShiftRows` (and `_def`, `_apply`,
  `_zero`, `_add`, `map_` lemmas).
* `Matrix.stdInjectiveMatrix`, `Matrix.stdInjectiveMatrix_def`,
  `Matrix.stdInjectiveMatrix_apply`, `Matrix.cullisDet_stdInjective_eq_one`,
  `Matrix.cullisDet_stdInjective_fin_three_two_ne_zero`,
  `Matrix.cullisDet_snocOnes_stdInjective_odd_witness`,
  `Matrix.cullisDet_snocOnes_stdInjective_even_witness`.

## References

* Alexander Guterman, Andrey Yurkov, *Linear varieties and matroids with applications to the
  Cullis' determinant*, arXiv:2512.21098 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Finset

/-! ### Private shared combinatorial helpers -/

private lemma mem_range_orderEmbOfFin {α : Type*} [LinearOrder α] {m : ℕ}
    (s : Set.powersetCard α m) (x : α) :
    x ∈ Set.range (s.val.orderEmbOfFin s.prop) ↔ x ∈ s.val :=
  Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x

private lemma orderEmbOfFin_eq_of_eq {α : Type*} [LinearOrder α] {m : ℕ}
    {u v : Set.powersetCard α m} (h : u = v) (a : Fin m) :
    u.val.orderEmbOfFin u.prop a = v.val.orderEmbOfFin v.prop a := by
  subst h; rfl

private lemma unit_neg_one_pow_zsmul {R : Type*} [Ring R] (m : ℕ) (x : R) :
    (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) • x = (-1 : R) ^ m * x := by
  rw [zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]; push_cast; rfl

private lemma units_zsmul_eq_neg_one_pow_mul {R : Type*} [CommRing R]
    (u : ℤˣ) (m : ℕ) (x : R) :
    ((u * (-1 : ℤˣ) ^ m : ℤˣ) : ℤ) • x = (u : ℤ) • ((-1 : R) ^ m * x) := by
  rw [Units.val_mul, mul_zsmul, zsmul_eq_mul, zsmul_eq_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]
  push_cast
  ring

private lemma neg_one_pow_units_zsmul_eq {R : Type*} [Ring R] (u : ℤˣ) (m : ℕ) (x : R) :
    (((-1 : ℤˣ) ^ m * u : ℤˣ) : ℤ) • x = (-1 : R) ^ m * ((u : ℤ) • x) := by
  rw [Units.val_mul, mul_zsmul, unit_neg_one_pow_zsmul]

private lemma orderEmbOfFin_insert_symm_apply {n k : ℕ} (s : Set.powersetCard (Fin n) k)
    {i : Fin n} (hi : i ∈ s.val) :
    s.val.orderEmbOfFin s.prop ((s.val.orderIsoOfFin s.prop).symm ⟨i, hi⟩) = i :=
  (Finset.coe_orderIsoOfFin_apply s.val s.prop _).symm.trans
    (congrArg Subtype.val ((s.val.orderIsoOfFin s.prop).apply_symm_apply ⟨i, hi⟩))

private lemma card_filter_lt_orderEmbOfFin {m p : ℕ} (U : Set.powersetCard (Fin m) p)
    (q : Fin p) :
    (U.val.filter (· < U.val.orderEmbOfFin U.prop q)).card = (q : ℕ) := by
  have himg : U.val.filter (· < U.val.orderEmbOfFin U.prop q) =
      (Finset.univ.filter fun a : Fin p ↦ (a : ℕ) < (q : ℕ)).image
        (U.val.orderEmbOfFin U.prop) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨hx, hxlt⟩ ↦ let ⟨a, ha⟩ := (mem_range_orderEmbOfFin U x).mpr hx
        ⟨a, (U.val.orderEmbOfFin U.prop).strictMono.lt_iff_lt.mp (ha ▸ hxlt), ha⟩,
      fun ⟨a, ha, hx⟩ ↦ hx ▸ ⟨Finset.orderEmbOfFin_mem U.val U.prop a,
        (U.val.orderEmbOfFin U.prop).strictMono ha⟩⟩
  rw [himg, Finset.card_image_of_injective _ (U.val.orderEmbOfFin U.prop).injective,
    Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt q.isLt)]

private lemma sign_fin_eq_neg_one_pow_sum {n k : ℕ} (s : Set.powersetCard (Fin n) k) :
    Set.powersetCard.sign s = (-1 : ℤˣ) ^ (∑ x ∈ s.val, (x : ℕ) + ∑ a : Fin k, (a : ℕ)) := by
  rw [Set.powersetCard.sign_fin_eq_neg_one_pow_add, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i),
    Finset.sum_range_id]

private lemma sign_fin_eq_one_of_forall_mem_iff_lt {n k : ℕ} (s : Set.powersetCard (Fin n) k)
    (hs : ∀ i : Fin n, i ∈ s.val ↔ (i : ℕ) < k) :
    Set.powersetCard.sign s = 1 := by
  have hkn : k ≤ n := by simpa [s.prop] using Finset.card_le_univ s.val
  have hsum : ∑ x ∈ s.val, (x : ℕ) = k * (k - 1) / 2 := by
    rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i)]
    refine Finset.sum_bij (fun x hx ↦ ⟨x.val, (hs x).mp hx⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h)) ?_ (fun _ _ ↦ rfl)
    intro a _
    exact ⟨⟨a.val, lt_of_lt_of_le a.isLt hkn⟩, (hs _).mpr a.isLt, Fin.ext rfl⟩
  rw [Set.powersetCard.sign_fin, hsum, Nat.sub_self, pow_zero]

/-! ### 1. Definition and basic properties -/

section Defs

variable {R : Type*} [CommRing R]

/-- **Cullis's rectangular determinant** of `A : Matrix (Fin n) (Fin k) R`, defined as the
signed sum of all maximal `k × k` row minors of `A` weighted by `Set.powersetCard.sign`. -/
noncomputable def cullisDet {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) : R :=
  ∑ c : Set.powersetCard (Fin n) k,
    (Set.powersetCard.sign c : ℤ) • (A.submatrix (c.val.orderEmbOfFin c.prop) id).det

/-- Defining formula for `Matrix.cullisDet`. -/
theorem cullisDet_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) :
    A.cullisDet =
      ∑ c : Set.powersetCard (Fin n) k,
        (Set.powersetCard.sign c : ℤ) • (A.submatrix (c.val.orderEmbOfFin c.prop) id).det :=
  rfl

/-- For a square `n × n` matrix, Cullis's determinant coincides with `Matrix.det`. -/
@[simp]
theorem cullisDet_self_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.cullisDet = A.det := by
  let u : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
  have hu : ∀ c : Set.powersetCard (Fin n) n, c = u := fun c ↦
    Subtype.ext (Finset.eq_univ_of_card c.val (by simp))
  rw [cullisDet_def, Finset.sum_eq_single u (fun c _ hc ↦ absurd (hu c) hc) (by simp)]
  have hsign : Set.powersetCard.sign u = 1 :=
    sign_fin_eq_one_of_forall_mem_iff_lt u fun i ↦ by simp [u, i.isLt]
  have hemb : ⇑(u.val.orderEmbOfFin u.prop) = id :=
    (Finset.orderEmbOfFin_unique u.prop (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
  rw [hsign, Units.val_one, one_zsmul]
  congr 1; ext i j; simp [Matrix.submatrix_apply, hemb]

/-- For an `n × 0` matrix, Cullis's determinant equals `1`. -/
@[simp]
theorem cullisDet_zero_cols {n : ℕ} (A : Matrix (Fin n) (Fin 0) R) :
    A.cullisDet = 1 := by
  let e0 : Set.powersetCard (Fin n) 0 := ⟨∅, Finset.card_empty⟩
  have he0 : ∀ c : Set.powersetCard (Fin n) 0, c = e0 := fun c ↦
    Subtype.ext (Finset.card_eq_zero.mp c.prop)
  rw [cullisDet_def, Finset.sum_eq_single e0 (fun c _ hc ↦ absurd (he0 c) hc)
    (fun h ↦ absurd (Finset.mem_univ e0) h)]
  have hsign : Set.powersetCard.sign e0 = 1 := by
    rw [Set.powersetCard.sign_fin]; simp [e0]
  rw [hsign, Units.val_one, one_zsmul, Matrix.det_isEmpty]

/-- When `n < k`, there are no `k`-element row subsets of `Fin n`, so Cullis's determinant
vanishes. -/
theorem cullisDet_of_lt {n k : ℕ} (h : n < k) (A : Matrix (Fin n) (Fin k) R) :
    A.cullisDet = 0 := by
  have hempty : IsEmpty (Set.powersetCard (Fin n) k) := by
    rw [← not_nonempty_iff, Set.powersetCard.nonempty_iff, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_le]
    omega
  rw [cullisDet_def, Fintype.sum_empty]

/-- For an `n × 1` column matrix, Cullis's determinant is the alternating row sum
`∑ i : Fin n, (-1 : R) ^ (i : ℕ) * A i 0`. -/
theorem cullisDet_one_col {n : ℕ} (A : Matrix (Fin n) (Fin 1) R) :
    A.cullisDet = ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * A i 0 := by
  rw [cullisDet_def, ← Equiv.sum_comp (Set.powersetCard.ofSingleton (α := Fin n))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsign : Set.powersetCard.sign (Set.powersetCard.ofSingleton i) = (-1 : ℤˣ) ^ (i : ℕ) := by
    rw [Set.powersetCard.sign_fin]; simp
  change (Set.powersetCard.sign (Set.powersetCard.ofSingleton i) : ℤ) •
      (A.submatrix (({i} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton i)) id).det = _
  rw [hsign, Matrix.det_fin_one, Matrix.submatrix_apply, id_eq,
    Finset.orderEmbOfFin_singleton, unit_neg_one_pow_zsmul]

/-- Applying a ring homomorphism entrywise commutes with `Matrix.cullisDet`. -/
@[simp]
theorem map_cullisDet {S : Type*} [CommRing S] (f : R →+* S) {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) R) :
    f A.cullisDet = (A.map f).cullisDet := by
  simp only [cullisDet_def, map_sum, map_zsmul, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.submatrix_map]

/-- Scaling an `n × k` matrix by `c : R` scales `cullisDet` by `c ^ k`. -/
theorem cullisDet_smul {n k : ℕ} (c : R) (A : Matrix (Fin n) (Fin k) R) :
    (c • A).cullisDet = c ^ k * A.cullisDet := by
  simp only [cullisDet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsub : (c • A).submatrix (s.val.orderEmbOfFin s.prop) id =
      c • A.submatrix (s.val.orderEmbOfFin s.prop) id := rfl
  rw [hsub, Matrix.det_smul, Fintype.card_fin, zsmul_eq_mul, zsmul_eq_mul]; ring

/-- Negating an `n × k` matrix multiplies `cullisDet` by `(-1 : R) ^ k`. -/
theorem cullisDet_neg {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) :
    (-A).cullisDet = (-1 : R) ^ k * A.cullisDet := by
  rw [← neg_one_smul R A, cullisDet_smul]

end Defs

/-! ### 2. Injection-sum formula -/

section InjectionSum

/-- Given an injection `σ : Fin k ↪ Fin n`, the permutation of `Fin k` sending `j` to the
position of `σ j` inside the sorted image `σ(Fin k)`. -/
noncomputable def cullisInjPerm {n k : ℕ} (σ : Fin k ↪ Fin n) : Equiv.Perm (Fin k) :=
  let c : Set.powersetCard (Fin n) k := Set.powersetCard.ofFinEmb k (Fin n) σ
  let e_range : Set.range σ ≃ c.val :=
    { toFun := fun x ↦
        ⟨x.val, (Set.powersetCard.mem_ofFinEmb_iff_mem_range k (Fin n) σ x.val).mpr x.property⟩
      invFun := fun x ↦
        ⟨x.val, (Set.powersetCard.mem_ofFinEmb_iff_mem_range k (Fin n) σ x.val).mp x.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  (σ.toEquivRange.trans e_range).trans (c.val.orderIsoOfFin c.prop).symm.toEquiv

/-- Increasing enumeration at `cullisInjPerm σ j` recovers `σ j`. -/
theorem cullisInjPerm_apply {n k : ℕ} (σ : Fin k ↪ Fin n) (j : Fin k) :
    (Set.powersetCard.ofFinEmb k (Fin n) σ).val.orderEmbOfFin
      (Set.powersetCard.ofFinEmb k (Fin n) σ).prop (cullisInjPerm σ j) = σ j := by
  let c := Set.powersetCard.ofFinEmb k (Fin n) σ
  have hc : cullisInjPerm σ j = (c.val.orderIsoOfFin c.prop).symm
      ⟨σ j, (Set.powersetCard.mem_ofFinEmb_iff_mem_range k (Fin n) σ (σ j)).mpr ⟨j, rfl⟩⟩ := by
    dsimp only [cullisInjPerm]
    rw [Equiv.trans_apply, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
    congr 1
  rw [hc]
  exact orderEmbOfFin_insert_symm_apply c _

/-- The Cullis sign `sgn_{n, k}(σ)` of an injection `σ : Fin k ↪ Fin n`, equal to the product
of the permutation sign of `cullisInjPerm σ` and the subset shuffle sign of the image of `σ`. -/
noncomputable def cullisInjSign {n k : ℕ} (σ : Fin k ↪ Fin n) : ℤˣ :=
  Equiv.Perm.sign (cullisInjPerm σ) *
    Set.powersetCard.sign (Set.powersetCard.ofFinEmb k (Fin n) σ)

/-- Defining formula for `Matrix.cullisInjSign`. -/
theorem cullisInjSign_def {n k : ℕ} (σ : Fin k ↪ Fin n) :
    cullisInjSign σ =
      Equiv.Perm.sign (cullisInjPerm σ) *
        Set.powersetCard.sign (Set.powersetCard.ofFinEmb k (Fin n) σ) := rfl

private noncomputable def cullisEmbEquiv (n k : ℕ) :
    Set.powersetCard (Fin n) k × Equiv.Perm (Fin k) ≃ (Fin k ↪ Fin n) where
  toFun p := p.2.toEmbedding.trans (p.1.val.orderEmbOfFin p.1.prop).toEmbedding
  invFun σ := (Set.powersetCard.ofFinEmb k (Fin n) σ, cullisInjPerm σ)
  left_inv p := by
    rcases p with ⟨c, τ⟩
    let σ := τ.toEmbedding.trans (c.val.orderEmbOfFin c.prop).toEmbedding
    have hc : Set.powersetCard.ofFinEmb k (Fin n) σ = c := by
      ext x
      simp only [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_ofFinEmb_iff_mem_range,
        Set.mem_range, σ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem c.val c.prop (τ j),
        fun hx ↦ let ⟨a, ha⟩ := (mem_range_orderEmbOfFin c x).mpr hx; ⟨τ.symm a, by simp [ha]⟩⟩
    refine Prod.ext hc (Equiv.ext fun j ↦ ?_)
    have hval := cullisInjPerm_apply σ j
    rw [orderEmbOfFin_eq_of_eq hc] at hval
    exact (c.val.orderEmbOfFin c.prop).injective hval
  right_inv σ := Function.Embedding.ext fun j ↦ cullisInjPerm_apply σ j

/-- **Injection-sum formula for Cullis's determinant**: `A.cullisDet` equals the sum over all
injections `σ : Fin k ↪ Fin n` of `cullisInjSign σ • ∏ j : Fin k, A (σ j) j`. -/
theorem cullisDet_eq_sum_inj {R : Type*} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) :
    A.cullisDet = ∑ σ : (Fin k ↪ Fin n), cullisInjSign σ • ∏ j : Fin k, A (σ j) j := by
  rw [cullisDet_def]
  have h1 :
      (∑ c : Set.powersetCard (Fin n) k,
        (Set.powersetCard.sign c : ℤ) • (A.submatrix (c.val.orderEmbOfFin c.prop) id).det) =
      ∑ p : Set.powersetCard (Fin n) k × Equiv.Perm (Fin k),
        (Equiv.Perm.sign p.2 * Set.powersetCard.sign p.1) •
          ∏ j : Fin k, A (p.1.val.orderEmbOfFin p.1.prop (p.2 j)) j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.det_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, smul_smul, mul_comm (Set.powersetCard.sign c : ℤ),
      ← Units.val_mul, ← Units.smul_def]; rfl
  rw [h1, ← Equiv.sum_comp (cullisEmbEquiv n k).symm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change (Equiv.Perm.sign (cullisInjPerm σ) *
      Set.powersetCard.sign (Set.powersetCard.ofFinEmb k (Fin n) σ)) •
      ∏ j : Fin k, A ((Set.powersetCard.ofFinEmb k (Fin n) σ).val.orderEmbOfFin
        (Set.powersetCard.ofFinEmb k (Fin n) σ).prop (cullisInjPerm σ j)) j = _
  simp_rw [cullisInjPerm_apply, cullisInjSign_def]

end InjectionSum

/-! ### 3. Column multilinearity and alternating properties -/

section ColumnMultilinear

private lemma submatrix_updateCol {R : Type*} {n k : ℕ} (A : Matrix (Fin n) (Fin k) R)
    (e : Fin k → Fin n) (j : Fin k) (u : Fin n → R) :
    (A.updateCol j u).submatrix e id = (A.submatrix e id).updateCol j (u ∘ e) := by
  ext r c; by_cases hc : c = j <;> simp [Matrix.submatrix_apply, hc]

variable {R : Type*} [CommRing R]

/-- `cullisDet` is additive in each column. -/
theorem cullisDet_updateCol_add {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (j : Fin k)
    (u v : Fin n → R) :
    (A.updateCol j (u + v)).cullisDet =
      (A.updateCol j u).cullisDet + (A.updateCol j v).cullisDet := by
  simp only [cullisDet_def, submatrix_updateCol, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcomp : (u + v) ∘ (c.val.orderEmbOfFin c.prop) =
      u ∘ (c.val.orderEmbOfFin c.prop) + v ∘ (c.val.orderEmbOfFin c.prop) := rfl
  rw [hcomp, Matrix.det_updateCol_add, smul_add]

/-- `cullisDet` is homogeneous in each column. -/
theorem cullisDet_updateCol_smul {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (j : Fin k)
    (s : R) (u : Fin n → R) :
    (A.updateCol j (s • u)).cullisDet = s * (A.updateCol j u).cullisDet := by
  simp only [cullisDet_def, submatrix_updateCol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcomp : (s • u) ∘ (c.val.orderEmbOfFin c.prop) =
      s • (u ∘ (c.val.orderEmbOfFin c.prop)) := rfl
  rw [hcomp, Matrix.det_updateCol_smul, zsmul_eq_mul, zsmul_eq_mul]; ring

/-- Replacing column `j₀` by a linear combination `∑ j, w j • col j` scales `cullisDet` by
`w j₀`. -/
theorem cullisDet_updateCol_sum {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (j₀ : Fin k)
    (w : Fin k → R) :
    (A.updateCol j₀ (fun i ↦ ∑ j, w j • A i j)).cullisDet = w j₀ • A.cullisDet := by
  simp only [cullisDet_def, submatrix_updateCol, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hupd : (A.submatrix (c.val.orderEmbOfFin c.prop) id).updateCol j₀
      ((fun i ↦ ∑ j, w j • A i j) ∘ (c.val.orderEmbOfFin c.prop)) =
      (A.submatrix (c.val.orderEmbOfFin c.prop) id).updateCol j₀
        (fun r ↦ ∑ j, w j • (A.submatrix (c.val.orderEmbOfFin c.prop) id) r j) := rfl
  rw [hupd, Matrix.det_updateCol_sum, smul_comm]

/-- If `A` has two equal columns, then `A.cullisDet = 0`. -/
theorem cullisDet_zero_of_col_eq {n k : ℕ} {A : Matrix (Fin n) (Fin k) R}
    {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) (heq : Aᵀ j₁ = Aᵀ j₂) :
    A.cullisDet = 0 := by
  rw [cullisDet_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hdet : (A.submatrix (c.val.orderEmbOfFin c.prop) id).det = 0 :=
    Matrix.det_zero_of_column_eq hne fun r ↦ by
      simpa [Matrix.submatrix_apply, Matrix.transpose_apply] using
        congrFun heq (c.val.orderEmbOfFin c.prop r)
  rw [hdet, smul_zero]

/-- If one column of `A` is a linear combination of the remaining columns, then
`A.cullisDet = 0`. -/
theorem cullisDet_zero_of_col_eq_sum {n k : ℕ} (A : Matrix (Fin n) (Fin k) R)
    (j₀ : Fin k) (w : Fin k → R) (hcol : Aᵀ j₀ = ∑ j ∈ Finset.univ.erase j₀, w j • Aᵀ j) :
    A.cullisDet = 0 := by
  let w' : Fin k → R := fun j ↦ if j = j₀ then 0 else w j
  have hupd : A.updateCol j₀ (fun i ↦ ∑ j, w' j • A i j) = A := by
    ext i j; by_cases hj : j = j₀
    · subst hj; rw [Matrix.updateCol_self]
      have hrow := congrFun hcol i
      simp only [Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
      rw [hrow, ← Finset.add_sum_erase Finset.univ (fun a ↦ w' a • A i a) (Finset.mem_univ j)]
      simp only [w', ite_true, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp ha).1, smul_eq_mul]
    · rw [Matrix.updateCol_ne hj]
  have h := cullisDet_updateCol_sum A j₀ w'
  rw [hupd] at h
  simpa [w'] using h

/-- Over an integral domain (in particular over any field), if the columns of `A` are linearly
dependent, then `A.cullisDet = 0`. -/
theorem cullisDet_zero_of_not_linearIndependent_cols [IsDomain R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) R) (hli : ¬ LinearIndependent R (fun j : Fin k ↦ Aᵀ j)) :
    A.cullisDet = 0 := by
  obtain ⟨g, hg, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hli
  rw [cullisDet_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hdep : ¬ LinearIndependent R
      (fun j : Fin k ↦ (A.submatrix (c.val.orderEmbOfFin c.prop) id)ᵀ j) := by
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨g, ?_, j₀, hj₀⟩; ext a
    simpa [Matrix.submatrix_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply] using
      congrFun hg (c.val.orderEmbOfFin c.prop a)
  rw [Matrix.det_eq_zero_of_not_linearIndependent_cols hdep, smul_zero]

/-- Permuting the columns of `A` scales `cullisDet` by `Equiv.Perm.sign π`. -/
theorem cullisDet_submatrix_id_perm {n k : ℕ} (π : Equiv.Perm (Fin k))
    (A : Matrix (Fin n) (Fin k) R) :
    (A.submatrix id π).cullisDet = Equiv.Perm.sign π • A.cullisDet := by
  simp only [cullisDet_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsub : (A.submatrix id π).submatrix (c.val.orderEmbOfFin c.prop) id =
      (A.submatrix (c.val.orderEmbOfFin c.prop) id).submatrix id π := rfl
  rw [hsub, Matrix.det_permute', Units.smul_def]
  simp only [zsmul_eq_mul]
  ring

/-- Interchanging two distinct columns negates `cullisDet`. -/
theorem cullisDet_swap_cols {n k : ℕ} {j₁ j₂ : Fin k} (h : j₁ ≠ j₂)
    (A : Matrix (Fin n) (Fin k) R) :
    (A.submatrix id (Equiv.swap j₁ j₂)).cullisDet = -A.cullisDet := by
  rw [cullisDet_submatrix_id_perm, Equiv.Perm.sign_swap h, Units.neg_smul, one_smul]

/-- Adding a scalar multiple of one column to a different column preserves `cullisDet`. -/
theorem cullisDet_updateCol_add_smul_of_ne {n k : ℕ} {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) (c : R)
    (A : Matrix (Fin n) (Fin k) R) :
    (A.updateCol j₂ (Aᵀ j₂ + c • Aᵀ j₁)).cullisDet = A.cullisDet := by
  simp only [cullisDet_def, submatrix_updateCol]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcol : ((Aᵀ j₂ + c • Aᵀ j₁) ∘ (s.val.orderEmbOfFin s.prop)) =
      fun r ↦ (A.submatrix (s.val.orderEmbOfFin s.prop) id) r j₂ +
        c • (A.submatrix (s.val.orderEmbOfFin s.prop) id) r j₁ := by
    ext r; simp [Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [hcol, Matrix.det_updateCol_add_smul_self _ h.symm c]

/-- Adding a linear combination of the remaining columns to column `j₀` preserves `cullisDet`. -/
theorem cullisDet_updateCol_add_sum_of_ne {n k : ℕ} (j₀ : Fin k) (w : Fin k → R)
    (A : Matrix (Fin n) (Fin k) R) :
    (A.updateCol j₀ (Aᵀ j₀ + ∑ j ∈ Finset.univ.erase j₀, w j • Aᵀ j)).cullisDet = A.cullisDet := by
  let w' : Fin k → R := fun j ↦ if j = j₀ then 1 else w j
  have hcol : Aᵀ j₀ + ∑ j ∈ Finset.univ.erase j₀, w j • Aᵀ j = fun i ↦ ∑ j, w' j • A i j := by
    ext i
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w' j • A i j) (Finset.mem_univ j₀)]
    simp only [w', ite_true, Pi.add_apply, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, one_mul]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [hcol, cullisDet_updateCol_sum]; simp [w']

end ColumnMultilinear

/-! ### 4. Polynomial binomial expansion and degree bound -/

section PolynomialExpansion

open Polynomial

variable {R : Type*} [CommRing R]

/-- Subset-indexed polynomial expansion of
`(A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).cullisDet` over all
column-replacement subsets `S : Finset (Fin k)`. -/
theorem cullisDet_add_X_smul_eq_sum_powerset {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) :
    (A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).cullisDet =
      ∑ S : Finset (Fin k), Polynomial.X ^ S.card *
        Polynomial.C (Matrix.of fun i j ↦ if j ∈ S then B i j else A i j).cullisDet := by
  classical
  let M : Matrix (Fin n) (Fin k) R[X] :=
    A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C
  have hdet (c : Set.powersetCard (Fin n) k) :
      (M.submatrix (c.val.orderEmbOfFin c.prop) id).det =
        ∑ S : Finset (Fin k), Polynomial.X ^ S.card *
          Polynomial.C (((Matrix.of fun i j ↦ if j ∈ S then B i j else A i j).submatrix
            (c.val.orderEmbOfFin c.prop) id).det) := by
    rw [Matrix.det_apply]
    have hterm (τ : Equiv.Perm (Fin k)) :
        (∏ j : Fin k, M (c.val.orderEmbOfFin c.prop (τ j)) j) =
          ∑ S : Finset (Fin k), Polynomial.X ^ S.card *
            Polynomial.C (∏ j : Fin k,
              if j ∈ S then B (c.val.orderEmbOfFin c.prop (τ j)) j
              else A (c.val.orderEmbOfFin c.prop (τ j)) j) := by
      have hM : ∀ j : Fin k, M (c.val.orderEmbOfFin c.prop (τ j)) j =
          Polynomial.X * Polynomial.C (B (c.val.orderEmbOfFin c.prop (τ j)) j) +
            Polynomial.C (A (c.val.orderEmbOfFin c.prop (τ j)) j) := fun j ↦ by
        simp [M, add_comm]
      simp_rw [hM]; rw [Finset.prod_add (s := Finset.univ),
        show (Finset.univ : Finset (Fin k)).powerset = Finset.univ from Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have h1 : (∏ j ∈ S, Polynomial.X * Polynomial.C (B (c.val.orderEmbOfFin c.prop (τ j)) j)) =
          Polynomial.X ^ S.card *
            Polynomial.C (∏ j ∈ S, B (c.val.orderEmbOfFin c.prop (τ j)) j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
      have h2 : (∏ j ∈ Finset.univ \ S, Polynomial.C (A (c.val.orderEmbOfFin c.prop (τ j)) j)) =
          Polynomial.C (∏ j ∈ Sᶜ, A (c.val.orderEmbOfFin c.prop (τ j)) j) := by
        rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, map_prod]
      have h3 : (∏ j ∈ S, B (c.val.orderEmbOfFin c.prop (τ j)) j) *
            (∏ j ∈ Sᶜ, A (c.val.orderEmbOfFin c.prop (τ j)) j) =
          ∏ j : Fin k, if j ∈ S then B (c.val.orderEmbOfFin c.prop (τ j)) j
            else A (c.val.orderEmbOfFin c.prop (τ j)) j := by
        have hf1 : Finset.univ.filter (· ∈ S) = S := by ext x; simp
        have hf2 : Finset.univ.filter (· ∉ S) = Sᶜ := by ext x; simp
        rw [Finset.prod_ite, hf1, hf2]
      rw [h1, h2, mul_assoc, ← map_mul, h3]
    simp only [Matrix.submatrix_apply, id_eq, hterm, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Matrix.det_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]; ring
  change M.cullisDet = _; rw [cullisDet_def]; simp_rw [hdet, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [cullisDet_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]; ring

/-- **Binomial expansion of `cullisDet (A + X • B)`** grouped by powers `X ^ d` for
`d ∈ Finset.range (k + 1)`. -/
theorem cullisDet_add_X_smul_eq {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) :
    (A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).cullisDet =
      ∑ d ∈ Finset.range (k + 1), Polynomial.X ^ d *
        Polynomial.C (∑ S ∈ Finset.univ.powersetCard d,
          (Matrix.of fun i j ↦ if j ∈ S then B i j else A i j).cullisDet) := by
  classical
  rw [cullisDet_add_X_smul_eq_sum_powerset]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))),
      S.card ∈ Finset.range (k + 1) := fun S _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.powersetCard_eq_filter, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]

/-- The polynomial `(A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).cullisDet`
has `natDegree` at most `k`. -/
theorem natDegree_cullisDet_add_X_smul_le {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) :
    (A.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).cullisDet.natDegree ≤ k := by
  rw [cullisDet_add_X_smul_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, add_zero]
  exact (Polynomial.natDegree_X_pow_le d).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))

end PolynomialExpansion

/-! ### 5. Row-selection projection formula -/

section RowSelectProj

/-- Diagonal row-selection projection matrix `P_c` with `1` at diagonal positions `i ∈ c` and
`0` elsewhere. -/
def rowSelectProj (R : Type*) [Zero R] [One R] {n : ℕ} (c : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  diagonal fun i ↦ if i ∈ c then 1 else 0

/-- Defining formula for `Matrix.rowSelectProj`. -/
theorem rowSelectProj_def (R : Type*) [Zero R] [One R] {n : ℕ} (c : Finset (Fin n)) :
    rowSelectProj R c = diagonal fun i ↦ if i ∈ c then 1 else 0 := rfl

@[simp, grind =]
theorem rowSelectProj_apply (R : Type*) [Zero R] [One R] {n : ℕ} (c : Finset (Fin n))
    (i j : Fin n) :
    rowSelectProj R c i j = if i = j then (if i ∈ c then 1 else 0) else 0 := by
  simp [rowSelectProj_def, Matrix.diagonal_apply]

@[simp]
theorem rowSelectProj_transpose (R : Type*) [Zero R] [One R] {n : ℕ} (c : Finset (Fin n)) :
    (rowSelectProj R c)ᵀ = rowSelectProj R c := by
  rw [rowSelectProj_def, Matrix.diagonal_transpose]

@[simp]
theorem map_rowSelectProj {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    {n : ℕ} (c : Finset (Fin n)) :
    (rowSelectProj R c).map f = rowSelectProj S c := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ c <;> simp [rowSelectProj_apply, hi]
  · simp [rowSelectProj_apply, hij]

variable {R : Type*} [CommRing R]

/-- Left multiplication by `rowSelectProj R c` keeps rows in `c` and zeroes remaining rows. -/
theorem rowSelectProj_mul_apply {n k : ℕ} (c : Finset (Fin n)) (A : Matrix (Fin n) (Fin k) R)
    (i : Fin n) (j : Fin k) :
    (rowSelectProj R c * A) i j = if i ∈ c then A i j else 0 := by
  rw [rowSelectProj_def, Matrix.diagonal_mul]; split_ifs <;> simp

/-- Multiplying `(rowSelectProj R c.val * A).cullisDet` by `Set.powersetCard.sign c` extracts the
single `k × k` minor of `A` on row subset `c`. -/
theorem cullisDet_rowSelectProj_mul {n k : ℕ} (c : Set.powersetCard (Fin n) k)
    (A : Matrix (Fin n) (Fin k) R) :
    (Set.powersetCard.sign c : ℤ) • (rowSelectProj R c.val * A).cullisDet =
      (A.submatrix (c.val.orderEmbOfFin c.prop) id).det := by
  rw [cullisDet_def, Finset.sum_eq_single c]
  · rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
    congr 1; ext r j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, rowSelectProj_mul_apply,
      ite_eq_left (Finset.orderEmbOfFin_mem c.val c.prop r)]
  · intro c' _ hc'
    have hnot : ¬ (c'.val ⊆ c.val) := fun hsub ↦
      hc' (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [c.prop, c'.prop])))
    obtain ⟨i, hic', hic⟩ := Finset.not_subset.mp hnot
    obtain ⟨r, hr⟩ := (mem_range_orderEmbOfFin c' i).mpr hic'
    have hrow : ∀ j : Fin k,
        ((rowSelectProj R c.val * A).submatrix (c'.val.orderEmbOfFin c'.prop) id) r j = 0 :=
      fun j ↦ by
        rw [Matrix.submatrix_apply, id_eq, show c'.val.orderEmbOfFin c'.prop r = i from hr,
          rowSelectProj_mul_apply, ite_eq_right hic]
    rw [Matrix.det_eq_zero_of_row_eq_zero r hrow, smul_zero]
  · simp

/-- Evaluation of `(rowSelectProj R c.val * A).cullisDet` as the signed `c`-minor of `A`. -/
theorem cullisDet_rowSelectProj_mul_eq {n k : ℕ} (c : Set.powersetCard (Fin n) k)
    (A : Matrix (Fin n) (Fin k) R) :
    (rowSelectProj R c.val * A).cullisDet =
      (Set.powersetCard.sign c : ℤ) • (A.submatrix (c.val.orderEmbOfFin c.prop) id).det := by
  rw [← cullisDet_rowSelectProj_mul c A, smul_smul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_zsmul]

/-- **Row-selection projection decomposition**: `A.cullisDet` is the sum of
`(rowSelectProj R c.val * A).cullisDet` over all `k`-element row subsets `c`. -/
theorem cullisDet_eq_sum_rowSelectProj {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) :
    A.cullisDet = ∑ c : Set.powersetCard (Fin n) k, (rowSelectProj R c.val * A).cullisDet := by
  rw [cullisDet_def]
  exact Finset.sum_congr rfl fun c _ ↦ (cullisDet_rowSelectProj_mul_eq c A).symm

end RowSelectProj

/-! ### 6–7. Nakagami–Yanai Lemma 20 and column Laplace expansion -/

section LaplaceAndSnocOnes

variable {R : Type*} [CommRing R]

private lemma sum_neg_one_pow_fin (m : ℕ) :
    (∑ p : Fin m, (-1 : R) ^ (p : ℕ)) = if Odd m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    by_cases hm : Odd m
    · have hm1 : ¬ Odd (m + 1) := by
        obtain ⟨t, rfl⟩ := hm; rw [Nat.not_odd_iff_even]; exact ⟨t + 1, by ring⟩
      rw [ite_eq_left hm, ite_eq_right hm1, hm.neg_one_pow, add_neg_cancel]
    · have hev : Even m := Nat.not_odd_iff_even.mp hm
      rw [ite_eq_right hm, ite_eq_left hev.add_one, hev.neg_one_pow, zero_add]

private lemma map_succAboveEmb_filter {n : ℕ} (i : Fin (n + 1)) (s : Finset (Fin (n + 1))) :
    (Finset.univ.filter fun y : Fin n ↦ i.succAbove y ∈ s).map (Fin.succAboveEmb i) =
      s.erase i := by
  ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.succAboveEmb_apply, Finset.mem_erase]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨i.succAbove_ne y, hy⟩,
    fun ⟨hne, hx⟩ ↦ let ⟨y, hy⟩ := Fin.exists_succAbove_eq hne; ⟨y, hy ▸ hx, hy⟩⟩

private noncomputable def eraseValEquiv (n k : ℕ) :
    Set.powersetCard (Fin n) (k + 1) × Fin (k + 1) ≃
      Σ t : Set.powersetCard (Fin n) k, {i : Fin n // i ∉ t.val} where
  toFun p :=
    let i := p.1.val.orderEmbOfFin p.1.prop p.2
    ⟨⟨p.1.val.erase i, by
        rw [Set.powersetCard.mem_iff,
          Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem p.1.val p.1.prop p.2), p.1.prop]; rfl⟩,
      ⟨i, Finset.notMem_erase i p.1.val⟩⟩
  invFun q :=
    let s : Set.powersetCard (Fin n) (k + 1) :=
      ⟨insert q.2.val q.1.val, by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem q.2.property, q.1.prop]⟩
    (s, (s.val.orderIsoOfFin s.prop).symm ⟨q.2.val, Finset.mem_insert_self _ _⟩)
  left_inv p := by
    rcases p with ⟨s, r⟩
    set i := s.val.orderEmbOfFin s.prop r
    have hst : (⟨insert i (s.val.erase i), by
        rw [Set.powersetCard.mem_iff,
          Finset.insert_erase (Finset.orderEmbOfFin_mem s.val s.prop r), s.prop]⟩ :
        Set.powersetCard (Fin n) (k + 1)) = s :=
      Subtype.ext (Finset.insert_erase (Finset.orderEmbOfFin_mem s.val s.prop r))
    refine Prod.ext hst ?_
    apply (s.val.orderEmbOfFin s.prop).injective
    rw [← orderEmbOfFin_eq_of_eq hst]
    exact orderEmbOfFin_insert_symm_apply _ (Finset.mem_insert_self i _)
  right_inv q := by
    rcases q with ⟨t, ⟨i, hi⟩⟩
    let s' : Set.powersetCard (Fin n) (k + 1) :=
      ⟨insert i t.val, by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hi, t.prop]⟩
    have hi' := orderEmbOfFin_insert_symm_apply s' (Finset.mem_insert_self _ _)
    have ht' : (⟨s'.val.erase (s'.val.orderEmbOfFin s'.prop _), by
        rw [Set.powersetCard.mem_iff, hi', Finset.erase_insert hi, t.prop]⟩ :
        Set.powersetCard (Fin n) k) = t :=
      Subtype.ext (by dsimp only; rw [hi', Finset.erase_insert hi])
    have hheq : ∀ (t₁ t₂ : Set.powersetCard (Fin n) k) (_ : t₁ = t₂) (a b : Fin n)
        (ha : a ∉ t₁.val) (hb : b ∉ t₂.val), a = b →
        HEq (⟨a, ha⟩ : {x : Fin n // x ∉ t₁.val}) (⟨b, hb⟩ : {x : Fin n // x ∉ t₂.val}) := by
      rintro t₁ _ rfl a _ ha hb rfl; rfl
    exact Sigma.ext ht' (hheq _ _ ht' _ _ _ _ hi')

private lemma orderEmbOfFin_comp_succAbove_eq_erase {n k : ℕ}
    (s : Set.powersetCard (Fin n) (k + 1)) (r : Fin (k + 1)) (t : Set.powersetCard (Fin n) k)
    (ht : t.val = s.val.erase (s.val.orderEmbOfFin s.prop r)) :
    ⇑(s.val.orderEmbOfFin s.prop) ∘ r.succAbove = ⇑(t.val.orderEmbOfFin t.prop) := by
  refine Finset.orderEmbOfFin_unique t.prop (fun a ↦ ?_)
    ((s.val.orderEmbOfFin s.prop).strictMono.comp (Fin.strictMono_succAbove r))
  rw [ht, Finset.mem_erase]
  exact ⟨(s.val.orderEmbOfFin s.prop).injective.ne (r.succAbove_ne a),
    Finset.orderEmbOfFin_mem s.val s.prop _⟩

private lemma sign_eraseVal {n k : ℕ} (s : Set.powersetCard (Fin n) (k + 1)) (r : Fin (k + 1)) :
    let q := eraseValEquiv n k (s, r)
    Set.powersetCard.sign s * (-1 : ℤˣ) ^ ((r : ℕ) + k) =
      (-1 : ℤˣ) ^ ((q.2.val : ℕ) + (q.1.val.filter (· < q.2.val)).card) *
        Set.powersetCard.sign q.1 := by
  intro q; set i := s.val.orderEmbOfFin s.prop r
  have hsum_s : ∑ x ∈ s.val, (x : ℕ) = (i : ℕ) + ∑ x ∈ q.1.val, (x : ℕ) := by
    change ∑ x ∈ s.val, (x : ℕ) = (i : ℕ) + ∑ x ∈ s.val.erase i, (x : ℕ)
    rw [← Finset.sum_erase_add s.val (fun x : Fin n ↦ (x : ℕ))
      (Finset.orderEmbOfFin_mem s.val s.prop r), add_comm]
  have hsum_k : ∑ a : Fin (k + 1), (a : ℕ) = k + ∑ a : Fin k, (a : ℕ) := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, add_comm]; rfl
  have hr : (q.1.val.filter (· < q.2.val)).card = (r : ℕ) := by
    have hflt : q.1.val.filter (· < q.2.val) = s.val.filter (· < i) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨Finset.mem_of_mem_erase hx, hlt⟩,
        fun ⟨hx, hlt⟩ ↦ ⟨Finset.mem_erase.mpr ⟨ne_of_lt hlt, hx⟩, hlt⟩⟩
    rw [hflt]
    exact card_filter_lt_orderEmbOfFin s r
  rw [sign_fin_eq_neg_one_pow_sum s, sign_fin_eq_neg_one_pow_sum q.1,
    hsum_s, hsum_k, ← pow_add, ← pow_add]
  have heq : (i : ℕ) + ∑ x ∈ q.1.val, (x : ℕ) + (k + ∑ a : Fin k, (a : ℕ)) + ((r : ℕ) + k) =
      (q.2.val : ℕ) + (q.1.val.filter (· < q.2.val)).card +
        (∑ x ∈ q.1.val, (x : ℕ) + ∑ a : Fin k, (a : ℕ)) + 2 * k := by
    change (i : ℕ) + ∑ x ∈ q.1.val, (x : ℕ) + (k + ∑ a : Fin k, (a : ℕ)) + ((r : ℕ) + k) =
      (i : ℕ) + (q.1.val.filter (· < q.2.val)).card +
        (∑ x ∈ q.1.val, (x : ℕ) + ∑ a : Fin k, (a : ℕ)) + 2 * k
    rw [hr]; ring
  rw [heq, pow_add, pow_mul]; simp

private lemma sum_compl_alt_sign {n k : ℕ} (t : Set.powersetCard (Fin n) k) :
    (∑ i : {i : Fin n // i ∉ t.val},
      (-1 : R) ^ ((i.val : ℕ) + (t.val.filter (· < i.val)).card)) =
      if Odd (n + k) then 1 else 0 := by
  have hkn : k ≤ n := by simpa [t.prop] using Finset.card_le_univ t.val
  have hcompl_card : t.valᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, t.prop]
  have hterm : ∀ i : {i : Fin n // i ∉ t.val},
      (-1 : R) ^ ((i.val : ℕ) + (t.val.filter (· < i.val)).card) =
        (-1 : R) ^ (t.valᶜ.filter (· < i.val)).card := by
    intro ⟨i, _⟩
    have hsplit : (Finset.univ.filter (· < i)).card =
        (t.val.filter (· < i)).card + (t.valᶜ.filter (· < i)).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· < i)) (· ∈ t.val)]
      simp only [Finset.filter_filter]
      congr 2 <;> ext x <;> simp [Finset.mem_compl, and_comm]
    have hlt : (Finset.univ.filter (· < i)).card = (i : ℕ) := by
      rw [show Finset.univ.filter (· < i) =
        Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < (i : ℕ) from rfl,
        Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt i.isLt)]
    rw [← hlt, hsplit, show (t.val.filter (· < i)).card + (t.valᶜ.filter (· < i)).card +
      (t.val.filter (· < i)).card = (t.valᶜ.filter (· < i)).card +
      2 * (t.val.filter (· < i)).card by ring, pow_add, pow_mul]; simp
  simp_rw [hterm]
  let tc : Set.powersetCard (Fin n) (n - k) := ⟨t.valᶜ, hcompl_card⟩
  let e : Fin (n - k) ≃ {i : Fin n // i ∉ t.val} :=
    (t.valᶜ.orderIsoOfFin hcompl_card).toEquiv.trans
      ⟨fun x ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩,
       fun x ↦ ⟨x.val, Finset.mem_compl.mpr x.property⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp e]
  have hpos : ∀ p : Fin (n - k), (t.valᶜ.filter (· < (e p).val)).card = (p : ℕ) := fun p ↦ by
    rw [show (e p).val = tc.val.orderEmbOfFin tc.prop p from
      (Finset.coe_orderIsoOfFin_apply t.valᶜ hcompl_card p).symm]
    exact card_filter_lt_orderEmbOfFin tc p
  simp_rw [hpos]
  rw [sum_neg_one_pow_fin (n - k)]
  have hodd : Odd (n - k) ↔ Odd (n + k) := by
    have h2 : n - k + 2 * k = n + k := by omega
    rw [← h2, Nat.odd_add]; simp
  simp [hodd]

/-- **Nakagami–Yanai appended-ones formula**: appending a column of ones on the right of an
`n × k` matrix `A` equals `A.cullisDet` when `n + k` is odd and `0` when `n + k` is even. -/
theorem cullisDet_snocOnes {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) :
    (Matrix.of fun i j ↦ Fin.lastCases 1 (fun j' ↦ A i j') j).cullisDet =
      if Odd (n + k) then A.cullisDet else 0 := by
  let Y : Matrix (Fin n) (Fin (k + 1)) R :=
    Matrix.of fun i j ↦ Fin.lastCases 1 (fun j' ↦ A i j') j
  have hcol : ∀ s : Set.powersetCard (Fin n) (k + 1),
      (Y.submatrix (s.val.orderEmbOfFin s.prop) id).det =
        ∑ r : Fin (k + 1), (-1 : R) ^ ((r : ℕ) + k) *
          (A.submatrix (⇑(s.val.orderEmbOfFin s.prop) ∘ r.succAbove) id).det := fun s ↦ by
    rw [Matrix.det_succ_column _ (Fin.last k)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hy : (Y.submatrix (s.val.orderEmbOfFin s.prop) id) r (Fin.last k) = 1 := by
      simp [Y, Matrix.submatrix_apply]
    have hsub : ((Y.submatrix (s.val.orderEmbOfFin s.prop) id).submatrix r.succAbove
        (Fin.last k).succAbove) = A.submatrix (⇑(s.val.orderEmbOfFin s.prop) ∘ r.succAbove) id := by
      ext a b; simp [Y, Matrix.submatrix_apply, Fin.succAbove_last]
    rw [Fin.val_last, hy, mul_one, hsub]
  change Y.cullisDet = _; rw [cullisDet_def]; simp_rw [hcol, Finset.smul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (eraseValEquiv n k).symm, Fintype.sum_sigma]
  have hterm : ∀ (t : Set.powersetCard (Fin n) k) (i : {i : Fin n // i ∉ t.val}),
      ((Set.powersetCard.sign ((eraseValEquiv n k).symm ⟨t, i⟩).1 : ℤ) •
        ((-1 : R) ^ ((((eraseValEquiv n k).symm ⟨t, i⟩).2 : ℕ) + k) *
          (A.submatrix (⇑(((eraseValEquiv n k).symm ⟨t, i⟩).1.val.orderEmbOfFin
            ((eraseValEquiv n k).symm ⟨t, i⟩).1.prop) ∘
            ((eraseValEquiv n k).symm ⟨t, i⟩).2.succAbove) id).det)) =
        ((-1 : R) ^ ((i.val : ℕ) + (t.val.filter (· < i.val)).card)) *
          ((Set.powersetCard.sign t : ℤ) • (A.submatrix (t.val.orderEmbOfFin t.prop) id).det) := by
    intro t i; set p := (eraseValEquiv n k).symm ⟨t, i⟩
    have hq : eraseValEquiv n k p = ⟨t, i⟩ := (eraseValEquiv n k).apply_symm_apply ⟨t, i⟩
    have hsign := sign_eraseVal p.1 p.2; rw [hq] at hsign
    have htval : t.val = p.1.val.erase (p.1.val.orderEmbOfFin p.1.prop p.2) :=
      (congrArg (fun z : Σ u : Set.powersetCard (Fin n) k, {x : Fin n // x ∉ u.val} ↦
        z.1.val) hq).symm
    rw [orderEmbOfFin_comp_succAbove_eq_erase p.1 p.2 t htval]
    have h1 : (Set.powersetCard.sign p.1 : ℤ) • ((-1 : R) ^ ((p.2 : ℕ) + k) *
        (A.submatrix (t.val.orderEmbOfFin t.prop) id).det) =
        ((Set.powersetCard.sign p.1 * (-1 : ℤˣ) ^ ((p.2 : ℕ) + k) : ℤˣ) : ℤ) •
          (A.submatrix (t.val.orderEmbOfFin t.prop) id).det := by
      rw [units_zsmul_eq_neg_one_pow_mul]
    rw [h1, hsign, neg_one_pow_units_zsmul_eq]
  simp_rw [hterm, ← Finset.sum_mul, sum_compl_alt_sign]
  by_cases hodd : Odd (n + k) <;> simp [hodd, cullisDet_def]

private lemma notMem_map_succAboveEmb {n : ℕ} (i : Fin (n + 1)) (t : Finset (Fin n)) :
    i ∉ t.map (Fin.succAboveEmb i) := by
  simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
  intro y _; exact i.succAbove_ne y

private noncomputable def eraseEmbEquiv (n k : ℕ) :
    Set.powersetCard (Fin (n + 1)) (k + 1) × Fin (k + 1) ≃
      Fin (n + 1) × Set.powersetCard (Fin n) k where
  toFun p :=
    let i := p.1.val.orderEmbOfFin p.1.prop p.2
    let tSet : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ i.succAbove y ∈ p.1.val
    have htCard : tSet.card = k := by
      rw [← Finset.card_map (Fin.succAboveEmb i), map_succAboveEmb_filter,
        Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem p.1.val p.1.prop p.2), p.1.prop]; rfl
    (i, ⟨tSet, htCard⟩)
  invFun q :=
    let s : Set.powersetCard (Fin (n + 1)) (k + 1) :=
      ⟨insert q.1 (q.2.val.map (Fin.succAboveEmb q.1)), by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem (notMem_map_succAboveEmb _ _),
          Finset.card_map, q.2.prop]⟩
    (s, (s.val.orderIsoOfFin s.prop).symm ⟨q.1, Finset.mem_insert_self _ _⟩)
  left_inv p := by
    rcases p with ⟨s, r⟩; set i := s.val.orderEmbOfFin s.prop r
    let tSet := Finset.univ.filter fun y : Fin n ↦ i.succAbove y ∈ s.val
    have hsval : insert i (tSet.map (Fin.succAboveEmb i)) = s.val := by
      rw [map_succAboveEmb_filter, Finset.insert_erase (Finset.orderEmbOfFin_mem s.val s.prop r)]
    have hs : (⟨insert i (tSet.map (Fin.succAboveEmb i)), by
        rw [Set.powersetCard.mem_iff, hsval, s.prop]⟩ :
        Set.powersetCard (Fin (n + 1)) (k + 1)) = s := Subtype.ext hsval
    refine Prod.ext hs ?_; apply (s.val.orderEmbOfFin s.prop).injective
    rw [← orderEmbOfFin_eq_of_eq hs]
    exact orderEmbOfFin_insert_symm_apply _ (Finset.mem_insert_self i _)
  right_inv q := by
    rcases q with ⟨i, t⟩
    let s' : Set.powersetCard (Fin (n + 1)) (k + 1) :=
      ⟨insert i (t.val.map (Fin.succAboveEmb i)), by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem (notMem_map_succAboveEmb _ _),
          Finset.card_map, t.prop]⟩
    have hi' := orderEmbOfFin_insert_symm_apply s' (Finset.mem_insert_self _ _)
    refine Prod.ext hi' ?_; ext y; simp only [Set.powersetCard.mem_coe_iff]
    change y ∈ Finset.univ.filter (fun x : Fin n ↦
      (s'.val.orderEmbOfFin s'.prop _).succAbove x ∈ s'.val) ↔ y ∈ t.val
    rw [hi']; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s', Finset.mem_insert,
      Finset.mem_map, Fin.succAboveEmb_apply]
    exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h' (i.succAbove_ne y))
      (fun ⟨z, hz, hzy⟩ ↦ by rwa [← Fin.succAbove_right_injective hzy]),
      fun hy ↦ Or.inr ⟨y, hy, rfl⟩⟩

private lemma succAbove_comp_orderEmbOfFin_eraseEmb {n k : ℕ}
    (s : Set.powersetCard (Fin (n + 1)) (k + 1)) (r : Fin (k + 1)) :
    let q := eraseEmbEquiv n k (s, r)
    q.1.succAbove ∘ ⇑(q.2.val.orderEmbOfFin q.2.prop) =
      ⇑(s.val.orderEmbOfFin s.prop) ∘ r.succAbove := by
  intro q; set i := s.val.orderEmbOfFin s.prop r
  have ht_erase : q.2.val.map (Fin.succAboveEmb i) = s.val.erase i :=
    map_succAboveEmb_filter i s.val
  have hcard : (s.val.erase i).card = k := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.val s.prop r), s.prop]; rfl
  have lhs_eq : q.1.succAbove ∘ ⇑(q.2.val.orderEmbOfFin q.2.prop) =
      ⇑((s.val.erase i).orderEmbOfFin hcard) := by
    refine Finset.orderEmbOfFin_unique hcard (fun a ↦ ?_)
      ((Fin.strictMono_succAbove q.1).comp (q.2.val.orderEmbOfFin q.2.prop).strictMono)
    rw [← ht_erase, Finset.mem_map]
    exact ⟨q.2.val.orderEmbOfFin q.2.prop a, Finset.orderEmbOfFin_mem q.2.val q.2.prop a, rfl⟩
  have rhs_eq : ⇑(s.val.orderEmbOfFin s.prop) ∘ r.succAbove =
      ⇑((s.val.erase i).orderEmbOfFin hcard) := by
    refine Finset.orderEmbOfFin_unique hcard (fun a ↦ ?_)
      ((s.val.orderEmbOfFin s.prop).strictMono.comp (Fin.strictMono_succAbove r))
    rw [Finset.mem_erase]
    exact ⟨(s.val.orderEmbOfFin s.prop).injective.ne (r.succAbove_ne a),
      Finset.orderEmbOfFin_mem s.val s.prop _⟩
  exact lhs_eq.trans rhs_eq.symm

private lemma sign_eraseEmb {n k : ℕ} (s : Set.powersetCard (Fin (n + 1)) (k + 1))
    (r j : Fin (k + 1)) :
    let q := eraseEmbEquiv n k (s, r)
    Set.powersetCard.sign s * (-1 : ℤˣ) ^ ((r : ℕ) + (j : ℕ)) =
      (-1 : ℤˣ) ^ ((q.1 : ℕ) + (j : ℕ)) * Set.powersetCard.sign q.2 := by
  intro q; set i := s.val.orderEmbOfFin s.prop r
  have hsum_s : ∑ x ∈ s.val, (x : ℕ) = (i : ℕ) + ∑ y ∈ q.2.val, (i.succAbove y : ℕ) := by
    rw [← Finset.sum_erase_add s.val (fun x : Fin (n + 1) ↦ (x : ℕ))
      (Finset.orderEmbOfFin_mem s.val s.prop r), add_comm, ← map_succAboveEmb_filter i s.val,
      Finset.sum_map]
    rfl
  have hsucc_val : ∀ y : Fin n,
      (i.succAbove y : ℕ) = (y : ℕ) + if i ≤ y.castSucc then 1 else 0 := fun y ↦ by
    by_cases h : y.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt i y h, ite_eq_right (not_le.mpr h),
        Fin.val_castSucc, add_zero]
    · rw [Fin.succAbove_of_le_castSucc i y (not_lt.mp h), ite_eq_left (not_lt.mp h),
        Fin.val_succ]
  have hsum_succ : ∑ y ∈ q.2.val, (i.succAbove y : ℕ) =
      (∑ y ∈ q.2.val, (y : ℕ)) + (q.2.val.filter fun y : Fin n ↦ i ≤ y.castSucc).card := by
    simp_rw [hsucc_val, Finset.sum_add_distrib, Finset.sum_boole]; simp
  have hcard_lt : (q.2.val.filter fun y : Fin n ↦ y.castSucc < i).card = (r : ℕ) := by
    have hq2 : q.2.val.map (Fin.succAboveEmb i) = s.val.erase i :=
      map_succAboveEmb_filter i s.val
    have himg : (q.2.val.filter fun y : Fin n ↦ y.castSucc < i).map (Fin.succAboveEmb i) =
        s.val.filter (· < i) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hxmem : x ∈ q.2.val.map (Fin.succAboveEmb i) :=
          Finset.mem_map.mpr ⟨y, hy.1, hxy⟩
        rw [hq2, Finset.mem_erase] at hxmem
        exact ⟨hxmem.2, hxy ▸ (Fin.succAbove_lt_iff i y).mpr hy.2⟩
      · rintro ⟨hx, hxi⟩
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (ne_of_lt hxi)
        have hxi' : i.succAbove y < i := hy ▸ hxi
        have hym : i.succAbove y ∈ s.val.erase i :=
          Finset.mem_erase.mpr ⟨ne_of_lt hxi', hy ▸ hx⟩
        rw [← hq2, Finset.mem_map] at hym
        obtain ⟨y', hy', hyy'⟩ := hym
        have heq : y' = y := Fin.succAbove_right_injective hyy'
        rw [heq] at hy'
        exact ⟨y, ⟨hy', (Fin.succAbove_lt_iff i y).mp hxi'⟩, hy⟩
    rw [← Finset.card_map (Fin.succAboveEmb i), himg]
    exact card_filter_lt_orderEmbOfFin s r
  have hcard_ge : (q.2.val.filter fun y : Fin n ↦ i ≤ y.castSucc).card = k - (r : ℕ) := by
    have hadd : (q.2.val.filter fun y : Fin n ↦ y.castSucc < i).card +
        (q.2.val.filter fun y : Fin n ↦ i ≤ y.castSucc).card = q.2.val.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := q.2.val)
        (fun y : Fin n ↦ y.castSucc < i)]
      congr 2; ext x; simp only [Finset.mem_filter, not_lt]
    rw [hcard_lt, q.2.prop] at hadd; omega
  have hsum_k : ∑ a : Fin (k + 1), (a : ℕ) = k + ∑ a : Fin k, (a : ℕ) := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, add_comm]; rfl
  rw [sign_fin_eq_neg_one_pow_sum s, sign_fin_eq_neg_one_pow_sum q.2,
    hsum_s, hsum_succ, hcard_ge, hsum_k, ← pow_add, ← pow_add]
  have hrk : (r : ℕ) ≤ k := Nat.le_of_lt_succ r.isLt
  have heq : (i : ℕ) + (∑ y ∈ q.2.val, (y : ℕ) + (k - (r : ℕ))) + (k + ∑ a : Fin k, (a : ℕ)) +
      ((r : ℕ) + (j : ℕ)) =
      (q.1 : ℕ) + (j : ℕ) + (∑ y ∈ q.2.val, (y : ℕ) + ∑ a : Fin k, (a : ℕ)) + 2 * k := by
    change (i : ℕ) + (∑ y ∈ q.2.val, (y : ℕ) + (k - (r : ℕ))) + (k + ∑ a : Fin k, (a : ℕ)) +
      ((r : ℕ) + (j : ℕ)) =
      (i : ℕ) + (j : ℕ) + (∑ y ∈ q.2.val, (y : ℕ) + ∑ a : Fin k, (a : ℕ)) + 2 * k
    omega
  rw [heq, pow_add, pow_mul]; simp

/-- **Column Laplace expansion for Cullis's determinant**: for any `(n + 1) × (k + 1)` matrix `A`
and any column index `j : Fin (k + 1)`, expanding along column `j` gives
`∑ i : Fin (n + 1), (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * A i j *`
`(A.submatrix i.succAbove j.succAbove).cullisDet`. -/
theorem cullisDet_eq_laplace_col {n k : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (k + 1)) R) (j : Fin (k + 1)) :
    A.cullisDet =
      ∑ i : Fin (n + 1), (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * A i j *
        (A.submatrix i.succAbove j.succAbove).cullisDet := by
  have hcol : ∀ s : Set.powersetCard (Fin (n + 1)) (k + 1),
      (A.submatrix (s.val.orderEmbOfFin s.prop) id).det =
        ∑ r : Fin (k + 1), (-1 : R) ^ ((r : ℕ) + (j : ℕ)) * A (s.val.orderEmbOfFin s.prop r) j *
          ((A.submatrix (s.val.orderEmbOfFin s.prop) id).submatrix r.succAbove j.succAbove).det :=
    fun s ↦ Matrix.det_succ_column (A.submatrix (s.val.orderEmbOfFin s.prop) id) j
  rw [cullisDet_def]; simp_rw [hcol, Finset.smul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (eraseEmbEquiv n k).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cullisDet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set p := (eraseEmbEquiv n k).symm (i, t)
  have hq : eraseEmbEquiv n k p = (i, t) := (eraseEmbEquiv n k).apply_symm_apply (i, t)
  have hsign := sign_eraseEmb p.1 p.2 j; rw [hq] at hsign
  have hfst : p.1.val.orderEmbOfFin p.1.prop p.2 = i := congrArg Prod.fst hq
  have hemb := succAbove_comp_orderEmbOfFin_eraseEmb p.1 p.2; rw [hq] at hemb
  have hsub : ((A.submatrix (p.1.val.orderEmbOfFin p.1.prop) id).submatrix p.2.succAbove
      j.succAbove) = (A.submatrix i.succAbove j.succAbove).submatrix
      (t.val.orderEmbOfFin t.prop) id := by
    ext a b; have ha := congrFun hemb a; dsimp only [Function.comp_apply] at ha
    simp only [Matrix.submatrix_apply, id_eq, ha]
  rw [hfst, hsub]
  have h1 : (Set.powersetCard.sign p.1 : ℤ) • ((-1 : R) ^ ((p.2 : ℕ) + (j : ℕ)) * A i j *
      ((A.submatrix i.succAbove j.succAbove).submatrix (t.val.orderEmbOfFin t.prop) id).det) =
      ((Set.powersetCard.sign p.1 * (-1 : ℤˣ) ^ ((p.2 : ℕ) + (j : ℕ)) : ℤˣ) : ℤ) •
        (A i j * ((A.submatrix i.succAbove j.succAbove).submatrix
          (t.val.orderEmbOfFin t.prop) id).det) := by
    rw [units_zsmul_eq_neg_one_pow_mul]; simp only [zsmul_eq_mul]; ring
  rw [h1, hsign, neg_one_pow_units_zsmul_eq]; simp only [zsmul_eq_mul]; ring

end LaplaceAndSnocOnes

/-! ### 8. Cyclic and semi-cyclic row shifts -/

section RowShifts

/-- Cyclic row shift sending row `r` to row `i₀ + r` (modulo `n`). -/
def cyclicShiftRows {R : Type*} {n k : ℕ} (i₀ : Fin n) (A : Matrix (Fin n) (Fin k) R) :
    Matrix (Fin n) (Fin k) R :=
  Matrix.of fun r c ↦ A (i₀ + r) c

/-- Defining formula for `Matrix.cyclicShiftRows`. -/
theorem cyclicShiftRows_def {R : Type*} {n k : ℕ} (i₀ : Fin n) (A : Matrix (Fin n) (Fin k) R) :
    A.cyclicShiftRows i₀ = Matrix.of fun r c ↦ A (i₀ + r) c := rfl

@[simp, grind =]
theorem cyclicShiftRows_apply {R : Type*} {n k : ℕ} (i₀ : Fin n) (A : Matrix (Fin n) (Fin k) R)
    (r : Fin n) (c : Fin k) :
    A.cyclicShiftRows i₀ r c = A (i₀ + r) c := rfl

@[simp]
theorem cyclicShiftRows_zero {R : Type*} {n k : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin k) R) :
    A.cyclicShiftRows 0 = A := by ext r c; simp

/-- Successive cyclic row shifts add modulo `n`. -/
theorem cyclicShiftRows_add {R : Type*} {n k : ℕ} (i₁ i₂ : Fin n)
    (A : Matrix (Fin n) (Fin k) R) :
    (A.cyclicShiftRows i₁).cyclicShiftRows i₂ = A.cyclicShiftRows (i₁ + i₂) := by
  ext r c; simp [cyclicShiftRows_apply, add_assoc]

@[simp]
theorem map_cyclicShiftRows {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    {n k : ℕ} (i₀ : Fin n) (A : Matrix (Fin n) (Fin k) R) :
    (A.cyclicShiftRows i₀).map f = (A.map f).cyclicShiftRows i₀ := by ext r c; simp

/-- Semi-cyclic row shift sending row `r` to `A (i₀ + r)` when `i₀.1 + r.1 < n` and to
`-A (i₀ + r - n)` when `n ≤ i₀.1 + r.1`. -/
def semiCyclicShiftRows {R : Type*} [Neg R] {n k : ℕ} (i₀ : Fin n)
    (A : Matrix (Fin n) (Fin k) R) : Matrix (Fin n) (Fin k) R :=
  Matrix.of fun r c ↦
    if h : i₀.val + r.val < n then A ⟨i₀.val + r.val, h⟩ c else -A ⟨i₀.val + r.val - n, by omega⟩ c

/-- Defining formula for `Matrix.semiCyclicShiftRows`. -/
theorem semiCyclicShiftRows_def {R : Type*} [Neg R] {n k : ℕ} (i₀ : Fin n)
    (A : Matrix (Fin n) (Fin k) R) :
    A.semiCyclicShiftRows i₀ = Matrix.of fun r c ↦
      if h : i₀.val + r.val < n then A ⟨i₀.val + r.val, h⟩ c
      else -A ⟨i₀.val + r.val - n, by omega⟩ c := rfl

/-- Evaluation of `Matrix.semiCyclicShiftRows` on non-wrapping rows `i₀.1 + r.1 < n`. -/
theorem semiCyclicShiftRows_apply_lt {R : Type*} [Neg R] {n k : ℕ} {i₀ r : Fin n}
    (h : i₀.val + r.val < n) (A : Matrix (Fin n) (Fin k) R) (c : Fin k) :
    A.semiCyclicShiftRows i₀ r c = A ⟨i₀.val + r.val, h⟩ c :=
  dite_eq_left h

/-- Evaluation of `Matrix.semiCyclicShiftRows` on wrapped rows `n ≤ i₀.1 + r.1`. -/
theorem semiCyclicShiftRows_apply_ge {R : Type*} [Neg R] {n k : ℕ} {i₀ r : Fin n}
    (h : n ≤ i₀.val + r.val) (A : Matrix (Fin n) (Fin k) R) (c : Fin k) :
    A.semiCyclicShiftRows i₀ r c = -A ⟨i₀.val + r.val - n, by omega⟩ c :=
  dite_eq_right (not_lt.mpr h)

@[simp]
theorem semiCyclicShiftRows_zero {R : Type*} [Neg R] {n k : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin k) R) :
    A.semiCyclicShiftRows 0 = A := by
  ext r c; rw [semiCyclicShiftRows_apply_lt (by simp)]; simp

@[simp]
theorem map_semiCyclicShiftRows {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n k : ℕ}
    (i₀ : Fin n) (A : Matrix (Fin n) (Fin k) R) :
    (A.semiCyclicShiftRows i₀).map f = (A.map f).semiCyclicShiftRows i₀ := by
  ext r c; rw [Matrix.map_apply]
  by_cases h : i₀.val + r.val < n
  · rw [semiCyclicShiftRows_apply_lt h, semiCyclicShiftRows_apply_lt h]; rfl
  · have hge : n ≤ i₀.val + r.val := not_lt.mp h
    rw [semiCyclicShiftRows_apply_ge hge, semiCyclicShiftRows_apply_ge hge, map_neg]; rfl

variable {R : Type*} [CommRing R]

private def stepRows {m k : ℕ} (ε : R) (A : Matrix (Fin (m + 1)) (Fin k) R) :
    Matrix (Fin (m + 1)) (Fin k) R :=
  Matrix.of fun r c ↦ if r = Fin.last m then ε * A 0 c else A (finRotate (m + 1) r) c

private lemma stepRows_one_iterate_eq {m k : ℕ} (i₀ : Fin (m + 1))
    (A : Matrix (Fin (m + 1)) (Fin k) R) :
    ((stepRows (1 : R))^[i₀.val]) A = A.cyclicShiftRows i₀ := by
  have h1 : ∀ M : Matrix (Fin (m + 1)) (Fin k) R,
      stepRows (1 : R) M = M.submatrix (finRotate (m + 1)) id := fun M ↦ by
    ext r c; by_cases hr : r = Fin.last m
    · subst hr; simp [stepRows]
    · simp [stepRows, hr]
  have him : ∀ t : ℕ, ((stepRows (1 : R))^[t]) A = A.submatrix ((finRotate (m + 1))^[t]) id := by
    intro t; induction t with
    | zero => ext r c; simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', h1, ih, Function.iterate_succ]
      ext r c; simp [Matrix.submatrix_apply]
  rw [him, ← finCycle_eq_finRotate_iterate]
  ext r c; simp [cyclicShiftRows_apply, finCycle_apply, add_comm]

private lemma stepRows_neg_one_iterate_eq {m k : ℕ} (i₀ : Fin (m + 1))
    (A : Matrix (Fin (m + 1)) (Fin k) R) :
    ((stepRows (-1 : R))^[i₀.val]) A = A.semiCyclicShiftRows i₀ := by
  have him : ∀ (t : ℕ), t ≤ m → ((stepRows (-1 : R))^[t]) A = Matrix.of fun r c ↦
      if h : t + r.val < m + 1 then A ⟨t + r.val, h⟩ c
      else -A ⟨(t + r.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ c := by
    intro t ht; induction t with
    | zero =>
      ext r c
      have h0 : 0 + r.val < m + 1 := by simpa using r.isLt
      rw [Function.iterate_zero_apply, Matrix.of_apply, dite_eq_left h0]
      simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
      ext r c; simp only [stepRows, Matrix.of_apply, neg_mul, one_mul]
      by_cases hlast : r = Fin.last m
      · subst hlast
        have h0 : t + (0 : Fin (m + 1)).val < m + 1 := by simp; omega
        have hm : ¬ (t + 1 + (Fin.last m).val < m + 1) := by simp
        rw [ite_eq_left rfl, dite_eq_left h0, dite_eq_right hm]
        congr 2; ext
        have hmod : (t + 1 + m) % (m + 1) = t := by
          rw [show t + 1 + m = t + (m + 1) by ring, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        simp [hmod]
      · have hrlt : r.val < m := Fin.val_lt_last hlast
        have hrot : (finRotate (m + 1) r).val = r.val + 1 := coe_finRotate_of_ne_last hlast
        rw [ite_eq_right hlast]
        by_cases hlt : t + 1 + r.val < m + 1
        · rw [dite_eq_left (by rw [hrot]; omega), dite_eq_left hlt]
          congr 2; rw [hrot]; omega
        · rw [dite_eq_right (by rw [hrot]; omega), dite_eq_right hlt]
          congr 3; rw [hrot, show t + (r.val + 1) = t + 1 + r.val by ring]
  rw [him i₀.val (Nat.lt_succ_iff.mp i₀.isLt)]
  ext r c; by_cases h : i₀.val + r.val < m + 1
  · rw [Matrix.of_apply, dite_eq_left h, semiCyclicShiftRows_apply_lt h]
  · have hge : m + 1 ≤ i₀.val + r.val := not_lt.mp h
    rw [Matrix.of_apply, dite_eq_right h, semiCyclicShiftRows_apply_ge hge]
    congr 2
    apply Fin.ext
    have hlt2 : i₀.val + r.val - (m + 1) < m + 1 := by
      have := i₀.isLt; have := r.isLt; omega
    change (i₀.val + r.val) % (m + 1) = i₀.val + r.val - (m + 1)
    conv_lhs => rw [show i₀.val + r.val = (i₀.val + r.val - (m + 1)) + (m + 1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]

private lemma finRotate_comp_orderEmbOfFin_of_not_mem {m k : ℕ}
    (c : Set.powersetCard (Fin (m + 1)) k) (hlast : Fin.last m ∉ c.val) :
    let c' := Set.powersetCard.map k (finRotate (m + 1)).toEmbedding c
    ⇑(finRotate (m + 1)) ∘ ⇑(c.val.orderEmbOfFin c.prop) = ⇑(c'.val.orderEmbOfFin c'.prop) := by
  intro c'
  refine Finset.orderEmbOfFin_unique c'.prop (fun a ↦ ?_) ?_
  · rw [Set.powersetCard.val_map, Finset.mem_map]
    exact ⟨c.val.orderEmbOfFin c.prop a, Finset.orderEmbOfFin_mem c.val c.prop a, rfl⟩
  · intro a b hab
    have hne : ∀ x, c.val.orderEmbOfFin c.prop x ≠ Fin.last m := fun x h ↦
      hlast (h ▸ Finset.orderEmbOfFin_mem c.val c.prop x)
    rw [Fin.lt_def, Function.comp_apply, Function.comp_apply,
      coe_finRotate_of_ne_last (hne a), coe_finRotate_of_ne_last (hne b)]
    exact Nat.add_lt_add_right ((c.val.orderEmbOfFin c.prop).strictMono hab) 1

private lemma sign_map_finRotate_of_not_mem {m k : ℕ}
    (c : Set.powersetCard (Fin (m + 1)) k) (hlast : Fin.last m ∉ c.val) :
    let c' := Set.powersetCard.map k (finRotate (m + 1)).toEmbedding c
    Set.powersetCard.sign c' = (-1 : ℤˣ) ^ k * Set.powersetCard.sign c := by
  intro c'
  rw [sign_fin_eq_neg_one_pow_sum c', sign_fin_eq_neg_one_pow_sum c]
  have hsum : ∑ y ∈ c'.val, (y : ℕ) = (∑ x ∈ c.val, (x : ℕ)) + k := by
    rw [Set.powersetCard.val_map, Finset.sum_map]
    have hterm : ∀ x ∈ c.val,
        (((finRotate (m + 1)).toEmbedding x : Fin (m + 1)) : ℕ) = (x : ℕ) + 1 := fun x hx ↦
      coe_finRotate_of_ne_last fun h ↦ hlast (h ▸ hx)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, c.prop, smul_eq_mul,
      mul_one]
  rw [hsum, show (∑ x ∈ c.val, (x : ℕ)) + k + ∑ a : Fin k, (a : ℕ) =
    k + (∑ x ∈ c.val, (x : ℕ) + ∑ a : Fin k, (a : ℕ)) by ring, pow_add]

private lemma finRotate_comp_orderEmbOfFin_of_mem {m k' : ℕ}
    (c : Set.powersetCard (Fin (m + 1)) (k' + 1)) (hlast : Fin.last m ∈ c.val) :
    let c' := Set.powersetCard.map (k' + 1) (finRotate (m + 1)).toEmbedding c
    ⇑(finRotate (m + 1)) ∘ ⇑(c.val.orderEmbOfFin c.prop) =
      ⇑(c'.val.orderEmbOfFin c'.prop) ∘ ⇑(finRotate (k' + 1)) := by
  intro c'
  have hlast_eq : c.val.orderEmbOfFin c.prop (Fin.last k') = Fin.last m := by
    have hmax : c.val.max' (Finset.card_pos.mp (by rw [c.prop]; omega)) = Fin.last m :=
      le_antisymm (Finset.max'_le _ _ _ fun x _ ↦ Fin.le_last x) (Finset.le_max' _ _ hlast)
    rw [show Fin.last k' = ⟨k' + 1 - 1, Nat.sub_lt (Nat.succ_pos k') Nat.zero_lt_one⟩ from rfl,
      Finset.orderEmbOfFin_last c.prop (Nat.succ_pos k')]
    exact hmax
  have hrot : ⇑(finRotate (m + 1)) ∘ ⇑(c.val.orderEmbOfFin c.prop) ∘
      ⇑(finRotate (k' + 1)).symm = ⇑(c'.val.orderEmbOfFin c'.prop) := by
    refine Finset.orderEmbOfFin_unique c'.prop (fun a ↦ ?_) ?_
    · rw [Set.powersetCard.val_map, Finset.mem_map]
      exact ⟨c.val.orderEmbOfFin c.prop ((finRotate (k' + 1)).symm a),
        Finset.orderEmbOfFin_mem c.val c.prop _, rfl⟩
    · intro a b hab
      have hsymm_succ : ∀ x : Fin k', (finRotate (k' + 1)).symm x.succ = x.castSucc := fun x ↦
        (finRotate (k' + 1)).injective
          (by rw [Equiv.apply_symm_apply, finRotate_apply, Fin.coeSucc_eq_succ])
      have hne_cast : ∀ x : Fin k', c.val.orderEmbOfFin c.prop x.castSucc ≠ Fin.last m :=
        fun x ↦ by
          rw [← hlast_eq]
          exact (c.val.orderEmbOfFin c.prop).injective.ne (Fin.castSucc_lt_last x).ne
      cases a using Fin.cases with
      | zero =>
        have hsymm0 : (finRotate (k' + 1)).symm 0 = Fin.last k' :=
          (finRotate (k' + 1)).injective (by rw [Equiv.apply_symm_apply, finRotate_last])
        obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hab)
        rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
          hsymm0, hlast_eq, finRotate_last, hsymm_succ, Fin.lt_def,
          coe_finRotate_of_ne_last (hne_cast b'), Fin.val_zero]; omega
      | succ a' =>
        obtain ⟨b', rfl⟩ :=
          Fin.exists_succ_eq.mpr (ne_of_gt (lt_trans (Nat.zero_lt_succ a'.val) hab))
        rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
          hsymm_succ, hsymm_succ, Fin.lt_def, coe_finRotate_of_ne_last (hne_cast a'),
          coe_finRotate_of_ne_last (hne_cast b')]
        exact Nat.add_lt_add_right
          ((c.val.orderEmbOfFin c.prop).strictMono (Fin.succ_lt_succ_iff.mp hab)) 1
  ext x
  have hx := congrFun hrot (finRotate (k' + 1) x)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hx
  exact congrArg Fin.val hx

private lemma sign_map_finRotate_of_mem {m k' : ℕ}
    (c : Set.powersetCard (Fin (m + 1)) (k' + 1)) (hlast : Fin.last m ∈ c.val) :
    let c' := Set.powersetCard.map (k' + 1) (finRotate (m + 1)).toEmbedding c
    Set.powersetCard.sign c' = (-1 : ℤˣ) ^ (m + k') * Set.powersetCard.sign c := by
  intro c'
  rw [sign_fin_eq_neg_one_pow_sum c', sign_fin_eq_neg_one_pow_sum c]
  have hsum : ∑ y ∈ c'.val, (y : ℕ) + m = (∑ x ∈ c.val, (x : ℕ)) + k' := by
    rw [Set.powersetCard.val_map, Finset.sum_map,
      ← Finset.sum_erase_add c.val (fun x ↦ (((finRotate (m + 1)).toEmbedding x :
        Fin (m + 1)) : ℕ)) hlast,
      ← Finset.sum_erase_add c.val (fun x : Fin (m + 1) ↦ (x : ℕ)) hlast]
    have hterm : ∀ x ∈ c.val.erase (Fin.last m),
        (((finRotate (m + 1)).toEmbedding x : Fin (m + 1)) : ℕ) = (x : ℕ) + 1 := fun x hx ↦
      coe_finRotate_of_ne_last (Finset.ne_of_mem_erase hx)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem hlast, c.prop, smul_eq_mul, mul_one]
    have hlastv : (((finRotate (m + 1)).toEmbedding (Fin.last m) : Fin (m + 1)) : ℕ) = 0 := by
      simp
    rw [hlastv, Fin.val_last]; omega
  have heq : (∑ y ∈ c'.val, (y : ℕ) + ∑ a : Fin (k' + 1), (a : ℕ)) + 2 * m =
      (m + k') + (∑ x ∈ c.val, (x : ℕ) + ∑ a : Fin (k' + 1), (a : ℕ)) := by omega
  have h2m : (-1 : ℤˣ) ^ (2 * m) = 1 := by rw [pow_mul]; simp
  conv_lhs =>
    rw [← mul_one ((-1 : ℤˣ) ^ (∑ y ∈ c'.val, (y : ℕ) + ∑ a : Fin (k' + 1), (a : ℕ)))]
    rhs
    rw [← h2m]
  rw [← pow_add, heq, pow_add]

private lemma cullisDet_stepRows {m k : ℕ} (ε : R) (hε : ε = (-1 : R) ^ (k + m))
    (A : Matrix (Fin (m + 1)) (Fin k) R) :
    (stepRows ε A).cullisDet = (-1 : R) ^ k * A.cullisDet := by
  let rotEquiv : Set.powersetCard (Fin (m + 1)) k ≃ Set.powersetCard (Fin (m + 1)) k :=
    { toFun := Set.powersetCard.map k (finRotate (m + 1)).toEmbedding
      invFun := Set.powersetCard.map k (finRotate (m + 1)).symm.toEmbedding
      left_inv := fun c ↦ by ext x; simp [Set.powersetCard.mem_coe_iff]
      right_inv := fun c ↦ by ext x; simp [Set.powersetCard.mem_coe_iff] }
  rw [cullisDet_def, cullisDet_def, Finset.mul_sum]; conv_rhs => rw [← Equiv.sum_comp rotEquiv]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hlast : Fin.last m ∈ c.val
  · have hkne : k ≠ 0 := by intro hk0; subst hk0; simp at hlast
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    have hlast_eq : c.val.orderEmbOfFin c.prop (Fin.last k') = Fin.last m := by
      have hmax : c.val.max' (Finset.card_pos.mp (by rw [c.prop]; omega)) = Fin.last m :=
        le_antisymm (Finset.max'_le _ _ _ fun x _ ↦ Fin.le_last x) (Finset.le_max' _ _ hlast)
      rw [show Fin.last k' = ⟨k' + 1 - 1, Nat.sub_lt (Nat.succ_pos k') Nat.zero_lt_one⟩ from rfl,
        Finset.orderEmbOfFin_last c.prop (Nat.succ_pos k')]; exact hmax
    have hemb := finRotate_comp_orderEmbOfFin_of_mem c hlast
    let M : Matrix (Fin (k' + 1)) (Fin (k' + 1)) R :=
      (A.submatrix ((rotEquiv c).val.orderEmbOfFin (rotEquiv c).prop) id).submatrix
        (finRotate (k' + 1)) id
    have hupd : (stepRows ε A).submatrix (c.val.orderEmbOfFin c.prop) id =
        M.updateRow (Fin.last k') (ε • M (Fin.last k')) := by
      ext r j; have hr := congrFun hemb r; dsimp only [Function.comp_apply] at hr
      by_cases hrl : r = Fin.last k'
      · subst hrl
        have hrot0 : (rotEquiv c).val.orderEmbOfFin (rotEquiv c).prop
            (finRotate (k' + 1) (Fin.last k')) = 0 := by
          change (Set.powersetCard.map (k' + 1) (finRotate (m + 1)).toEmbedding c).val.orderEmbOfFin
            _ (finRotate (k' + 1) (Fin.last k')) = 0
          rw [← hr, hlast_eq, finRotate_last]
        simp only [M, stepRows, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hlast_eq,
          ite_true, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, hrot0]
      · have hne : c.val.orderEmbOfFin c.prop r ≠ Fin.last m := by
          rw [← hlast_eq]; exact (c.val.orderEmbOfFin c.prop).injective.ne hrl
        simp only [M, stepRows, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
          ite_eq_right hne, Matrix.updateRow_ne hrl]
        change A (finRotate (m + 1) (c.val.orderEmbOfFin c.prop r)) j = _
        rw [hr]; rfl
    rw [hupd]
    have hdet_smul : (M.updateRow (Fin.last k') (ε • M (Fin.last k'))).det = ε * M.det := by
      have := Matrix.det_updateRow_smul M (Fin.last k') ε (M (Fin.last k'))
      simpa [Matrix.updateRow_eq_self] using this
    have hsign := sign_map_finRotate_of_mem c hlast
    change Set.powersetCard.sign (rotEquiv c) =
      (-1 : ℤˣ) ^ (m + k') * Set.powersetCard.sign c at hsign
    rw [hdet_smul, Matrix.det_permute, sign_finRotate, show k' + 1 - 1 = k' by omega, hε, hsign,
      neg_one_pow_units_zsmul_eq]
    simp only [zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    have hsq : (-1 : R) ^ k' * (-1 : R) ^ k' = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [pow_add (a := (-1 : R)) (k' + 1) m, pow_add (a := (-1 : R)) m k', pow_succ (-1 : R) k']
    calc
      ((Set.powersetCard.sign c : ℤ) : R) *
          ((-1 : R) ^ k' * (-1 : R) * (-1 : R) ^ m *
            ((-1 : R) ^ k' * (A.submatrix ((rotEquiv c).val.orderEmbOfFin
              (rotEquiv c).prop) id).det)) =
        -((Set.powersetCard.sign c : ℤ) : R) *
          (A.submatrix ((rotEquiv c).val.orderEmbOfFin (rotEquiv c).prop) id).det *
          ((-1 : R) ^ k' * (-1 : R) ^ k') * (-1 : R) ^ m := by ring
      _ = ((Set.powersetCard.sign c : ℤ) : R) *
          (A.submatrix ((rotEquiv c).val.orderEmbOfFin (rotEquiv c).prop) id).det *
          ((-1 : R) ^ k' * (-1 : R) ^ k') * (-1 : R) ^ m * (-1 : R) := by
        rw [hsq]; ring
      _ = _ := by ring
  · have hemb := finRotate_comp_orderEmbOfFin_of_not_mem c hlast
    have hsub : (stepRows ε A).submatrix (c.val.orderEmbOfFin c.prop) id =
        A.submatrix ((rotEquiv c).val.orderEmbOfFin (rotEquiv c).prop) id := by
      ext r j; have hr := congrFun hemb r; dsimp only [Function.comp_apply] at hr
      have hne : c.val.orderEmbOfFin c.prop r ≠ Fin.last m := fun h ↦
        hlast (h ▸ Finset.orderEmbOfFin_mem c.val c.prop r)
      simp only [stepRows, Matrix.submatrix_apply, Matrix.of_apply, id_eq, ite_eq_right hne]
      change A (finRotate (m + 1) (c.val.orderEmbOfFin c.prop r)) j = _; rw [hr]; rfl
    have hsign := sign_map_finRotate_of_not_mem c hlast
    change Set.powersetCard.sign (rotEquiv c) = (-1 : ℤˣ) ^ k * Set.powersetCard.sign c at hsign
    rw [hsub, hsign, neg_one_pow_units_zsmul_eq, zsmul_eq_mul]
    have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [← mul_assoc ((-1 : R) ^ k), hsq, one_mul]

private lemma iterate_stepRows_cullisDet {m k : ℕ} (ε : R) (hε : ε = (-1 : R) ^ (k + m))
    (t : ℕ) (A : Matrix (Fin (m + 1)) (Fin k) R) :
    (-1 : R) ^ (t * k) * (((stepRows ε)^[t]) A).cullisDet = A.cullisDet := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', cullisDet_stepRows ε hε, Nat.succ_mul, pow_add]
    have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [← mul_assoc, mul_assoc ((-1 : R) ^ (t * k)), hsq, mul_one, ih]

/-- **Cyclic row-shift invariance of `cullisDet`**: when `k + n` is odd, cyclically shifting rows
by `i₀` multiplies `cullisDet` by `(-1 : R) ^ ((i₀ : ℕ) * k)`. -/
theorem cullisDet_cyclicShiftRows {n k : ℕ} (i₀ : Fin n) (hodd : Odd (k + n))
    (A : Matrix (Fin n) (Fin k) R) :
    (-1 : R) ^ ((i₀ : ℕ) * k) * (A.cyclicShiftRows i₀).cullisDet = A.cullisDet := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have hev : Even (k + m) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
    rw [← stepRows_one_iterate_eq]
    exact iterate_stepRows_cullisDet (1 : R) hev.neg_one_pow.symm i₀.val A

/-- **Semi-cyclic row-shift invariance of `cullisDet`**: when `k + n` is even, semi-cyclically
shifting rows by `i₀` satisfies
`(-1 : R) ^ ((n - 1 - i₀.1) * k) * (A.semiCyclicShiftRows i₀).cullisDet = A.cullisDet`. -/
theorem cullisDet_semiCyclicShiftRows {n k : ℕ} (i₀ : Fin n) (heven : Even (k + n))
    (A : Matrix (Fin n) (Fin k) R) :
    (-1 : R) ^ ((n - 1 - i₀.val) * k) * (A.semiCyclicShiftRows i₀).cullisDet = A.cullisDet := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have hodd : Odd (k + m) := by
      rw [← Nat.not_even_iff_odd]; rintro ⟨s, hs⟩; obtain ⟨t, ht⟩ := heven; omega
    rw [← stepRows_neg_one_iterate_eq]
    have hpow_eq : (-1 : R) ^ ((m + 1 - 1 - i₀.val) * k) = (-1 : R) ^ (i₀.val * k) := by
      have hsum : (m + 1 - 1 - i₀.val) * k + i₀.val * k = m * k := by
        have hle : i₀.val ≤ m := Nat.lt_succ_iff.mp i₀.isLt
        rw [Nat.add_sub_cancel, ← Nat.add_mul, Nat.sub_add_cancel hle]
      have hev_mk : Even (m * k) := by
        rcases Nat.even_or_odd k with hk | hk
        · exact hk.mul_left m
        · obtain ⟨t, ht⟩ := heven; obtain ⟨s, hs⟩ := hk
          exact (show Even m from ⟨t - s - 1, by omega⟩).mul_right k
      have hsq : (-1 : R) ^ ((m + 1 - 1 - i₀.val) * k) * (-1 : R) ^ (i₀.val * k) = 1 := by
        rw [← pow_add, hsum]; exact hev_mk.neg_one_pow
      have hsq2 : (-1 : R) ^ (i₀.val * k) * (-1 : R) ^ (i₀.val * k) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      conv_lhs =>
        rw [← mul_one ((-1 : R) ^ ((m + 1 - 1 - i₀.val) * k))]
        rhs
        rw [← hsq2]
      rw [← mul_assoc, hsq, one_mul]
    rw [hpow_eq]
    exact iterate_stepRows_cullisDet (-1 : R) hodd.neg_one_pow.symm i₀.val A

end RowShifts

/-! ### 9. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The standard `n × k` rectangular identity injection matrix `[I_k; 0]` with `1` on the main
diagonal `(i : ℕ) = (j : ℕ)` and `0` elsewhere. -/
def stdInjectiveMatrix (R : Type*) [Zero R] [One R] (n k : ℕ) : Matrix (Fin n) (Fin k) R :=
  Matrix.of fun (i : Fin n) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then (1 : R) else 0

/-- Defining formula for `Matrix.stdInjectiveMatrix`. -/
theorem stdInjectiveMatrix_def (R : Type*) [Zero R] [One R] (n k : ℕ) :
    stdInjectiveMatrix R n k =
      Matrix.of fun (i : Fin n) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then (1 : R) else 0 := rfl

@[simp, grind =]
theorem stdInjectiveMatrix_apply (R : Type*) [Zero R] [One R] {n k : ℕ} (i : Fin n) (j : Fin k) :
    stdInjectiveMatrix R n k i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

variable {R : Type*} [CommRing R]

/-- For any `k ≤ n`, the standard `n × k` injection matrix `[I_k; 0]` has `cullisDet = 1`. -/
theorem cullisDet_stdInjective_eq_one {n k : ℕ} (hkn : k ≤ n) :
    (stdInjectiveMatrix R n k).cullisDet = 1 := by
  let c₀ : Set.powersetCard (Fin n) k :=
    ⟨Finset.univ.filter fun i : Fin n ↦ i.val < k, by
      rw [Set.powersetCard.mem_iff, Fin.card_filter_val_lt, Nat.min_eq_right hkn]⟩
  rw [cullisDet_def, Finset.sum_eq_single c₀]
  · have hsign : Set.powersetCard.sign c₀ = 1 :=
      sign_fin_eq_one_of_forall_mem_iff_lt c₀ fun i ↦ by
        change i ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < k) ↔ i.val < k; simp
    have hemb : ∀ a : Fin k, (c₀.val.orderEmbOfFin c₀.prop a : ℕ) = (a : ℕ) := by
      have huniq : Fin.castLEOrderEmb hkn = c₀.val.orderEmbOfFin c₀.prop :=
        Finset.orderEmbOfFin_unique' c₀.prop fun a ↦ by
          change Fin.castLE hkn a ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < k); simp [a.isLt]
      intro a; exact (congrArg (fun f : Fin k ↪o Fin n ↦ (f a : ℕ)) huniq).symm
    have hsub : (stdInjectiveMatrix R n k).submatrix (c₀.val.orderEmbOfFin c₀.prop) id = 1 := by
      ext r c; simp [Matrix.submatrix_apply, stdInjectiveMatrix_apply, hemb, Matrix.one_apply,
        Fin.ext_iff]
    rw [hsign, Units.val_one, one_zsmul, hsub, Matrix.det_one]
  · intro c _ hc
    have hnot : ¬ (c.val ⊆ c₀.val) := fun hsub ↦
      hc (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [c.prop, c₀.prop])))
    obtain ⟨i, hic, hic₀⟩ := Finset.not_subset.mp hnot
    have hik : k ≤ i.val := by simpa [c₀] using hic₀
    obtain ⟨r, hr⟩ := (mem_range_orderEmbOfFin c i).mpr hic
    have hrow : ∀ j : Fin k,
        ((stdInjectiveMatrix R n k).submatrix (c.val.orderEmbOfFin c.prop) id) r j = 0 := fun j ↦ by
      rw [Matrix.submatrix_apply, id_eq, show c.val.orderEmbOfFin c.prop r = i from hr,
        stdInjectiveMatrix_apply, ite_eq_right (by omega)]
    rw [Matrix.det_eq_zero_of_row_eq_zero r hrow, smul_zero]
  · simp

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, the `3 × 2` standard injection
matrix `[I_2; 0]` has `cullisDet = 1 ≠ 0`. -/
theorem cullisDet_stdInjective_fin_three_two_ne_zero [Nontrivial R] :
    (stdInjectiveMatrix R 3 2).cullisDet ≠ 0 := by
  rw [cullisDet_stdInjective_eq_one (by decide)]; exact one_ne_zero

/-- Nakagami–Yanai odd-parity witness: appending an all-ones column to the `3 × 2` matrix
`stdInjectiveMatrix R 3 2` (`3 + 2 = 5`, odd) yields `cullisDet = 1 ≠ 0` over any nontrivial
commutative ring `R`. -/
theorem cullisDet_snocOnes_stdInjective_odd_witness [Nontrivial R] :
    (Matrix.of fun (i : Fin 3) (j : Fin 3) ↦
        Fin.lastCases (1 : R) (fun j' ↦ stdInjectiveMatrix R 3 2 i j') j).cullisDet = (1 : R) ∧
      (Matrix.of fun (i : Fin 3) (j : Fin 3) ↦
        Fin.lastCases (1 : R) (fun j' ↦ stdInjectiveMatrix R 3 2 i j') j).cullisDet ≠
        (0 : R) := by
  have h := cullisDet_snocOnes (stdInjectiveMatrix R 3 2)
  have hodd : Odd (3 + 2) := ⟨2, rfl⟩
  rw [ite_eq_left hodd, cullisDet_stdInjective_eq_one (by decide)] at h
  exact ⟨h, by rw [h]; exact one_ne_zero⟩

/-- Nakagami–Yanai even-parity sharpness witness: appending an all-ones column to the `4 × 2`
matrix `stdInjectiveMatrix R 4 2` (`4 + 2 = 6`, even) annihilates `cullisDet`, giving `0 ≠ 1`. -/
theorem cullisDet_snocOnes_stdInjective_even_witness [Nontrivial R] :
    (Matrix.of fun (i : Fin 4) (j : Fin 3) ↦
        Fin.lastCases (1 : R) (fun j' ↦ stdInjectiveMatrix R 4 2 i j') j).cullisDet = (0 : R) ∧
      (Matrix.of fun (i : Fin 4) (j : Fin 3) ↦
        Fin.lastCases (1 : R) (fun j' ↦ stdInjectiveMatrix R 4 2 i j') j).cullisDet ≠
        (stdInjectiveMatrix R 4 2).cullisDet := by
  have h := cullisDet_snocOnes (stdInjectiveMatrix R 4 2)
  have heven : ¬ Odd (4 + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨3, rfl⟩
  rw [ite_eq_right heven] at h
  rw [h, cullisDet_stdInjective_eq_one (by decide)]
  exact ⟨rfl, zero_ne_one⟩

end Witnesses

end Matrix
