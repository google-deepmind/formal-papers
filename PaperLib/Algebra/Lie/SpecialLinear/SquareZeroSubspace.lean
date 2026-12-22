module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-One Subspaces and Square-Zero Preservers on `sl (Fin n) K`

This module defines column-line and row-line rank-one subspaces of the special linear Lie algebra
`LieAlgebra.SpecialLinear.sl (Fin n) K`, computes their dimensions and pairwise intersections,
classifies bounded-rank-one subspaces of `sl (Fin n) K`, and proves Šemrl's classification of
linear automorphisms of `sl (Fin n) K` (`3 ≤ n`) preserving rank-one square-zero matrices under
standard Lean axioms.

## Main declarations

* `LieAlgebra.SpecialLinear.colSlSubmodule`, `LieAlgebra.SpecialLinear.colSlSubmodule_def`,
  `LieAlgebra.SpecialLinear.mem_colSlSubmodule_iff`: column-line rank-one subspaces of
  `sl (Fin n) K`.
* `LieAlgebra.SpecialLinear.rowSlSubmodule`, `LieAlgebra.SpecialLinear.rowSlSubmodule_def`,
  `LieAlgebra.SpecialLinear.mem_rowSlSubmodule_iff`: row-line rank-one subspaces of `sl (Fin n) K`.
* `LieAlgebra.SpecialLinear.finrank_colSlSubmodule`,
  `LieAlgebra.SpecialLinear.finrank_rowSlSubmodule`: dimension `n - 1` of nontrivial column-line
  and row-line subspaces.
* `LieAlgebra.SpecialLinear.finrank_colSlSubmodule_inf_colSlSubmodule`,
  `LieAlgebra.SpecialLinear.finrank_rowSlSubmodule_inf_rowSlSubmodule`,
  `LieAlgebra.SpecialLinear.finrank_colSlSubmodule_inf_rowSlSubmodule`: pairwise intersection
  dimensions.
* `LieAlgebra.SpecialLinear.rank_le_one_sl_submodule_dichotomy`: dichotomy classifying subspaces
  of rank-at-most-one matrices in `sl (Fin n) K`.
* `LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl_of_three_le`: classification of
  rank-one square-zero preserving linear automorphisms of `sl (Fin n) K` for `3 ≤ n`.

## References

* Shavkat Ayupov, Karimbergen Kudaybergenov, *Local automorphisms on finite-dimensional Lie and
  Leibniz algebras*, arXiv:1803.03142 (2018) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra.SpecialLinear

open scoped Matrix

/-! ### 1. Column-Line and Row-Line Subspaces of `sl (Fin n) K` -/

section Subspaces

private lemma zero_vecMulVec_left {K m n : Type*} [MulZeroClass K] (w : n → K) :
    Matrix.vecMulVec (0 : m → K) w = 0 := by ext i j; simp [Matrix.vecMulVec_apply]

private lemma vecMulVec_zero_right {K m n : Type*} [MulZeroClass K] (u : m → K) :
    Matrix.vecMulVec u (0 : n → K) = 0 := by ext i j; simp [Matrix.vecMulVec_apply]

/-- The `K`-subspace of `sl (Fin n) K` consisting of traceless matrices of the form
`Matrix.vecMulVec u w` for `w : Fin n → K` (all columns lie in the line spanned by `u`). -/
def colSlSubmodule (K : Type*) [Field K] {n : ℕ} (u : Fin n → K) :
    Submodule K (sl (Fin n) K) where
  carrier := {x : sl (Fin n) K | ∃ w : Fin n → K, x.val = Matrix.vecMulVec u w}
  add_mem' := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
    ⟨w₁ + w₂, by change _ + _ = _; rw [hw₁, hw₂, Matrix.vecMulVec_add]⟩
  zero_mem' := ⟨0, by change (0 : Matrix (Fin n) (Fin n) K) = _; rw [vecMulVec_zero_right]⟩
  smul_mem' := fun c _ ⟨w, hw⟩ ↦
    ⟨c • w, by change c • _ = _; rw [hw, Matrix.vecMulVec_smul]⟩

/-- Definitional carrier equation for `LieAlgebra.SpecialLinear.colSlSubmodule`. -/
theorem colSlSubmodule_def (K : Type*) [Field K] {n : ℕ} (u : Fin n → K) :
    (colSlSubmodule K u : Set (sl (Fin n) K)) =
      {x : sl (Fin n) K | ∃ w : Fin n → K, x.val = Matrix.vecMulVec u w} := by
  rw [colSlSubmodule]; rfl

/-- Membership characterization for `LieAlgebra.SpecialLinear.colSlSubmodule`. -/
@[simp]
theorem mem_colSlSubmodule_iff {K : Type*} [Field K] {n : ℕ} {u : Fin n → K}
    {x : sl (Fin n) K} :
    x ∈ colSlSubmodule K u ↔ ∃ w : Fin n → K, x.val = Matrix.vecMulVec u w := by
  rw [← SetLike.mem_coe, colSlSubmodule_def]; rfl

/-- The `K`-subspace of `sl (Fin n) K` consisting of traceless matrices of the form
`Matrix.vecMulVec w v` for `w : Fin n → K` (all rows lie in the line spanned by `v`). -/
def rowSlSubmodule (K : Type*) [Field K] {n : ℕ} (v : Fin n → K) :
    Submodule K (sl (Fin n) K) where
  carrier := {x : sl (Fin n) K | ∃ w : Fin n → K, x.val = Matrix.vecMulVec w v}
  add_mem' := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
    ⟨w₁ + w₂, by change _ + _ = _; rw [hw₁, hw₂, Matrix.add_vecMulVec]⟩
  zero_mem' := ⟨0, by change (0 : Matrix (Fin n) (Fin n) K) = _; rw [zero_vecMulVec_left]⟩
  smul_mem' := fun c _ ⟨w, hw⟩ ↦
    ⟨c • w, by change c • _ = _; rw [hw, Matrix.smul_vecMulVec]⟩

/-- Definitional carrier equation for `LieAlgebra.SpecialLinear.rowSlSubmodule`. -/
theorem rowSlSubmodule_def (K : Type*) [Field K] {n : ℕ} (v : Fin n → K) :
    (rowSlSubmodule K v : Set (sl (Fin n) K)) =
      {x : sl (Fin n) K | ∃ w : Fin n → K, x.val = Matrix.vecMulVec w v} := by
  rw [rowSlSubmodule]; rfl

/-- Membership characterization for `LieAlgebra.SpecialLinear.rowSlSubmodule`. -/
@[simp]
theorem mem_rowSlSubmodule_iff {K : Type*} [Field K] {n : ℕ} {v : Fin n → K}
    {x : sl (Fin n) K} :
    x ∈ rowSlSubmodule K v ↔ ∃ w : Fin n → K, x.val = Matrix.vecMulVec w v := by
  rw [← SetLike.mem_coe, rowSlSubmodule_def]; rfl

private lemma colSlSubmodule_zero (K : Type*) [Field K] {n : ℕ} :
    colSlSubmodule K (0 : Fin n → K) = ⊥ := by ext x; simp

private lemma rowSlSubmodule_zero (K : Type*) [Field K] {n : ℕ} :
    rowSlSubmodule K (0 : Fin n → K) = ⊥ := by ext x; simp

private def transposeSlEquiv (K : Type*) [Field K] {n : ℕ} :
    sl (Fin n) K ≃ₗ[K] sl (Fin n) K where
  toFun x := ⟨x.valᵀ, by
    change Matrix.trace x.valᵀ = 0; rw [Matrix.trace_transpose]; exact x.property⟩
  invFun x := ⟨x.valᵀ, by
    change Matrix.trace x.valᵀ = 0; rw [Matrix.trace_transpose]; exact x.property⟩
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  left_inv _ := by ext i j; simp
  right_inv _ := by ext i j; simp

private lemma val_transposeSlEquiv {K : Type*} [Field K] {n : ℕ} (x : sl (Fin n) K) :
    (transposeSlEquiv K x).val = x.valᵀ := rfl

private lemma map_colSlSubmodule_transpose (K : Type*) [Field K] {n : ℕ} (u : Fin n → K) :
    (colSlSubmodule K u).map (transposeSlEquiv K).toLinearMap = rowSlSubmodule K u := by
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_colSlSubmodule_iff,
    mem_rowSlSubmodule_iff]
  constructor
  · rintro ⟨y, ⟨w, hw⟩, rfl⟩; exact ⟨w, by rw [val_transposeSlEquiv, hw,
    Matrix.transpose_vecMulVec]⟩
  · rintro ⟨w, hw⟩
    exact ⟨transposeSlEquiv K x, ⟨w, by rw [val_transposeSlEquiv, hw, Matrix.transpose_vecMulVec]⟩,
      Subtype.ext (Matrix.transpose_transpose x.val)⟩

private lemma map_rowSlSubmodule_transpose (K : Type*) [Field K] {n : ℕ} (v : Fin n → K) :
    (rowSlSubmodule K v).map (transposeSlEquiv K).toLinearMap = colSlSubmodule K v := by
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_rowSlSubmodule_iff,
    mem_colSlSubmodule_iff]
  constructor
  · rintro ⟨y, ⟨w, hw⟩, rfl⟩; exact ⟨w, by rw [val_transposeSlEquiv, hw,
    Matrix.transpose_vecMulVec]⟩
  · rintro ⟨w, hw⟩
    exact ⟨transposeSlEquiv K x, ⟨w, by rw [val_transposeSlEquiv, hw, Matrix.transpose_vecMulVec]⟩,
      Subtype.ext (Matrix.transpose_transpose x.val)⟩

end Subspaces

/-! ### 2. Dimensions of Line Subspaces and Their Intersections -/

section Dimensions

/-- For `u ≠ 0`, the column-line subspace `colSlSubmodule K u` has dimension `n - 1`. -/
theorem finrank_colSlSubmodule {K : Type*} [Field K] {n : ℕ}
    {u : Fin n → K} (hu : u ≠ 0) :
    Module.finrank K (colSlSubmodule K u) = n - 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  let f : (Fin n → K) →ₗ[K] K :=
    { toFun := fun w ↦ u ⬝ᵥ w
      map_add' := dotProduct_add u
      map_smul' := fun c w ↦ dotProduct_smul c u w }
  have hrange : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    refine ⟨(c * (u i₀)⁻¹) • Pi.single i₀ 1, ?_⟩
    change u ⬝ᵥ ((c * (u i₀)⁻¹) • Pi.single i₀ 1) = c
    rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    calc
      (c * (u i₀)⁻¹) * u i₀ = c * ((u i₀)⁻¹ * u i₀) := by ring
      _ = c := by rw [inv_mul_cancel₀ hi₀, mul_one]
  have hker_dim : Module.finrank K (LinearMap.ker f) = n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hrk
    omega
  let ψ : LinearMap.ker f →ₗ[K] colSlSubmodule K u :=
    { toFun := fun w ↦ ⟨⟨Matrix.vecMulVec u w.val, by
        change Matrix.trace (Matrix.vecMulVec u w.val) = 0
        rw [Matrix.trace_vecMulVec]
        exact w.property⟩, ⟨w.val, rfl⟩⟩
      map_add' := fun w₁ w₂ ↦ by
        ext i j
        change Matrix.vecMulVec u (w₁.val + w₂.val) i j =
          Matrix.vecMulVec u w₁.val i j + Matrix.vecMulVec u w₂.val i j
        rw [Matrix.vecMulVec_add, Matrix.add_apply]
      map_smul' := fun c w ↦ by
        ext i j
        change Matrix.vecMulVec u (c • w.val) i j = c * Matrix.vecMulVec u w.val i j
        rw [Matrix.vecMulVec_smul, Matrix.smul_apply, smul_eq_mul] }
  have hψ_inj : Function.Injective ψ := by
    intro w₁ w₂ h
    ext j
    have hj := congrArg (fun z : colSlSubmodule K u ↦ z.val.val i₀ j) h
    simp only [ψ] at hj
    exact mul_left_cancel₀ hi₀ hj
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := mem_colSlSubmodule_iff.mp hx
    have htr : u ⬝ᵥ w = 0 := by
      have htx : Matrix.trace x.val = 0 := x.property
      rwa [hw, Matrix.trace_vecMulVec] at htx
    refine ⟨⟨w, htr⟩, ?_⟩
    ext i j
    change Matrix.vecMulVec u w i j = x.val i j
    rw [hw]
  rw [← (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq, hker_dim]

/-- For `v ≠ 0`, the row-line subspace `rowSlSubmodule K v` has dimension `n - 1`. -/
theorem finrank_rowSlSubmodule {K : Type*} [Field K] {n : ℕ}
    {v : Fin n → K} (hv : v ≠ 0) :
    Module.finrank K (rowSlSubmodule K v) = n - 1 := by
  rw [← (transposeSlEquiv K).finrank_map_eq (rowSlSubmodule K v), map_rowSlSubmodule_transpose]
  exact finrank_colSlSubmodule hv

private lemma colSlSubmodule_eq_of_smul {K : Type*} [Field K] {n : ℕ} {u₁ u₂ : Fin n → K}
    {c : K} (hc : c ≠ 0) (hu : u₁ = c • u₂) :
    colSlSubmodule K u₁ = colSlSubmodule K u₂ := by
  ext x
  simp only [mem_colSlSubmodule_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨c • w, ?_⟩
    rw [hw, hu, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
  · rintro ⟨w, hw⟩
    refine ⟨c⁻¹ • w, ?_⟩
    rw [hw, hu, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]

/-- For nonzero `u₁, u₂ : Fin n → K`, the intersection
`colSlSubmodule K u₁ ⊓ colSlSubmodule K u₂` has dimension `0` if `u₁, u₂` are linearly
independent and `n - 1` if they are linearly dependent (proportional). -/
theorem finrank_colSlSubmodule_inf_colSlSubmodule {K : Type*} [Field K] {n : ℕ}
    {u₁ u₂ : Fin n → K} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    (LinearIndependent K ![u₁, u₂] →
      Module.finrank K ↥(colSlSubmodule K u₁ ⊓ colSlSubmodule K u₂) = 0) ∧
    (¬ LinearIndependent K ![u₁, u₂] →
      Module.finrank K ↥(colSlSubmodule K u₁ ⊓ colSlSubmodule K u₂) = n - 1) := by
  constructor
  · intro hli
    have hbot : colSlSubmodule K u₁ ⊓ colSlSubmodule K u₂ = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx₁, hx₂⟩
      simp only [SetLike.mem_coe, mem_colSlSubmodule_iff] at hx₁ hx₂
      obtain ⟨w₁, hw₁⟩ := hx₁
      obtain ⟨w₂, hw₂⟩ := hx₂
      by_contra hne
      have hw₁_ne : w₁ ≠ 0 := fun h ↦
        hne (Subtype.ext (by rw [hw₁, h, vecMulVec_zero_right]; rfl))
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw₁_ne
      have hu_eq : ((w₁ j)⁻¹ * w₂ j) • u₂ = u₁ := by
        ext i
        have hij : u₁ i * w₁ j = u₂ i * w₂ j := by
          have heq := congrFun (congrFun (hw₁.symm.trans hw₂) i) j
          simpa [Matrix.vecMulVec_apply] using heq
        simp only [Pi.smul_apply, smul_eq_mul]
        calc
          ((w₁ j)⁻¹ * w₂ j) * u₂ i = (w₁ j)⁻¹ * (u₂ i * w₂ j) := by ring
          _ = (w₁ j)⁻¹ * (u₁ i * w₁ j) := by rw [← hij]
          _ = u₁ i := by rw [← mul_assoc, mul_comm (w₁ j)⁻¹ (u₁ i), mul_assoc,
            inv_mul_cancel₀ hj, mul_one]
      exact (linearIndependent_fin2.mp hli).2 _ hu_eq
    rw [hbot, finrank_bot]
  · intro hdep
    rw [linearIndependent_fin2] at hdep
    push Not at hdep
    obtain ⟨c, hc⟩ := hdep hu₂
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc0 : c ≠ 0 := fun h ↦ hu₁ (by simpa [h] using hc.symm)
    rw [colSlSubmodule_eq_of_smul hc0 hc.symm, inf_idem]
    exact finrank_colSlSubmodule hu₂

/-- For nonzero `v₁, v₂ : Fin n → K`, the intersection
`rowSlSubmodule K v₁ ⊓ rowSlSubmodule K v₂` has dimension `0` if `v₁, v₂` are linearly
independent and `n - 1` if they are linearly dependent (proportional). -/
theorem finrank_rowSlSubmodule_inf_rowSlSubmodule {K : Type*} [Field K] {n : ℕ}
    {v₁ v₂ : Fin n → K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (LinearIndependent K ![v₁, v₂] →
      Module.finrank K ↥(rowSlSubmodule K v₁ ⊓ rowSlSubmodule K v₂) = 0) ∧
    (¬ LinearIndependent K ![v₁, v₂] →
      Module.finrank K ↥(rowSlSubmodule K v₁ ⊓ rowSlSubmodule K v₂) = n - 1) := by
  have hcol := finrank_colSlSubmodule_inf_colSlSubmodule hv₁ hv₂
  have hmap_inf :
      (rowSlSubmodule K v₁ ⊓ rowSlSubmodule K v₂).map (transposeSlEquiv K).toLinearMap =
        colSlSubmodule K v₁ ⊓ colSlSubmodule K v₂ := by
    rw [Submodule.map_inf _ (transposeSlEquiv K).injective,
      map_rowSlSubmodule_transpose, map_rowSlSubmodule_transpose]
  have hfin : Module.finrank K ↥(rowSlSubmodule K v₁ ⊓ rowSlSubmodule K v₂) =
      Module.finrank K ↥(colSlSubmodule K v₁ ⊓ colSlSubmodule K v₂) := by
    rw [← (transposeSlEquiv K).finrank_map_eq (rowSlSubmodule K v₁ ⊓ rowSlSubmodule K v₂),
      hmap_inf]
  simpa [hfin] using hcol

private lemma mem_colSlSubmodule_inf_rowSlSubmodule {K : Type*} [Field K] {n : ℕ}
    {u v : Fin n → K} (hu : u ≠ 0) {x : sl (Fin n) K}
    (hx : x ∈ colSlSubmodule K u ⊓ rowSlSubmodule K v) :
    ∃ c : K, x.val = c • Matrix.vecMulVec u v := by
  rw [Submodule.mem_inf, mem_colSlSubmodule_iff, mem_rowSlSubmodule_iff] at hx
  rcases hx with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
  by_cases hw₁0 : w₁ = 0
  · refine ⟨0, ?_⟩
    rw [hw₁, hw₁0, vecMulVec_zero_right, zero_smul]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw₁0
    have hvj : v j ≠ 0 := by
      intro hv0
      apply hu
      ext i
      have hij : u i * w₁ j = w₂ i * v j := by
        have heq := congrFun (congrFun (hw₁.symm.trans hw₂) i) j
        simpa [Matrix.vecMulVec_apply] using heq
      rw [hv0, mul_zero] at hij
      exact (mul_eq_zero.mp hij).resolve_right hj
    refine ⟨w₁ j * (v j)⁻¹, ?_⟩
    rw [hw₂, ← Matrix.smul_vecMulVec]
    congr 1
    ext i
    have hij : u i * w₁ j = w₂ i * v j := by
      have heq := congrFun (congrFun (hw₁.symm.trans hw₂) i) j
      simpa [Matrix.vecMulVec_apply] using heq
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      w₂ i = (w₂ i * v j) * (v j)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hvj, mul_one]
      _ = (u i * w₁ j) * (v j)⁻¹ := by rw [← hij]
      _ = (w₁ j * (v j)⁻¹) * u i := by ring

/-- For nonzero `u, v : Fin n → K`, the intersection `colSlSubmodule K u ⊓ rowSlSubmodule K v`
has dimension `1` if `v ⬝ᵥ u = 0` and `0` if `v ⬝ᵥ u ≠ 0`. -/
theorem finrank_colSlSubmodule_inf_rowSlSubmodule {K : Type*} [Field K] {n : ℕ}
    {u v : Fin n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (v ⬝ᵥ u = 0 →
      Module.finrank K ↥(colSlSubmodule K u ⊓ rowSlSubmodule K v) = 1) ∧
    (v ⬝ᵥ u ≠ 0 →
      Module.finrank K ↥(colSlSubmodule K u ⊓ rowSlSubmodule K v) = 0) := by
  constructor
  · intro hdot
    have htr : Matrix.trace (Matrix.vecMulVec u v) = 0 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hdot]
    let x₀ : sl (Fin n) K := ⟨Matrix.vecMulVec u v, htr⟩
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hmat : Matrix.vecMulVec u v = 0 := congrArg Subtype.val h0
      rcases Matrix.vecMulVec_eq_zero.mp hmat with h | h
      · exact hu h
      · exact hv h
    have hx₀_mem : x₀ ∈ colSlSubmodule K u ⊓ rowSlSubmodule K v :=
      ⟨⟨v, rfl⟩, ⟨u, rfl⟩⟩
    have heq : colSlSubmodule K u ⊓ rowSlSubmodule K v = Submodule.span K {x₀} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨c, hc⟩ := mem_colSlSubmodule_inf_rowSlSubmodule hu hx
        rw [Submodule.mem_span_singleton]
        exact ⟨c, Subtype.ext hc.symm⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hx₀_mem
    rw [heq, finrank_span_singleton hx₀_ne]
  · intro hdot
    have hbot : colSlSubmodule K u ⊓ rowSlSubmodule K v = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨c, hc⟩ := mem_colSlSubmodule_inf_rowSlSubmodule hu hx
      have htr : c * (v ⬝ᵥ u) = 0 := by
        have htx : Matrix.trace x.val = 0 := x.property
        rw [hc, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul, dotProduct_comm] at htx
        exact htx
      have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hdot
      rw [Submodule.mem_bot]
      exact Subtype.ext (by rw [hc, hc0, zero_smul]; rfl)
    rw [hbot, finrank_bot]

end Dimensions

/-! ### 3. Dichotomy for Bounded-Rank-One Subspaces of `sl (Fin n) K` -/

section Dichotomy

private lemma rank_le_one_iff_exists_vecMulVec {K m n : Type*} [Field K] [Finite n]
    (A : Matrix m n K) :
    A.rank ≤ 1 ↔ ∃ (u : m → K) (v : n → K), A = Matrix.vecMulVec u v := by
  let _ := Fintype.ofFinite n
  refine ⟨fun h ↦ ?_, fun ⟨u, v, hA⟩ ↦ hA ▸ Matrix.rank_vecMulVec_le u v⟩
  obtain ⟨L, R, rfl⟩ := (Matrix.rank_le_iff_exists_eq_mul A 1).mp h
  refine ⟨fun i ↦ L i 0, fun j ↦ R 0 j, ?_⟩
  ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma rank_vecMulVec_eq_one_iff {K m n : Type*} [Field K] [Finite n]
    (u : m → K) (v : n → K) :
    (Matrix.vecMulVec u v).rank = 1 ↔ u ≠ 0 ∧ v ≠ 0 := by
  let _ := Fintype.ofFinite n
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · have hne : Matrix.vecMulVec u v ≠ 0 := fun h0 ↦ by simp [h0] at h
    simpa [not_or] using Matrix.vecMulVec_eq_zero.not.mp hne
  · have hle : (Matrix.vecMulVec u v).rank ≤ 1 := Matrix.rank_vecMulVec_le u v
    have hpos : 0 < (Matrix.vecMulVec u v).rank := by
      by_contra! hr0
      obtain ⟨L, R, hLR⟩ := (Matrix.rank_le_iff_exists_eq_mul (Matrix.vecMulVec u v) 0).mp hr0
      have h0 : Matrix.vecMulVec u v = 0 := by rw [hLR]; ext i j; simp [Matrix.mul_apply]
      exact Matrix.vecMulVec_ne_zero hu hv h0
    omega

private lemma rank_vecMulVec_add_le_one_iff {K m n : Type*} [Field K] [Finite n]
    {u₁ u₂ : m → K} {v₁ v₂ : n → K}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).rank ≤ 1 ↔
      ¬ LinearIndependent K ![u₁, u₂] ∨ ¬ LinearIndependent K ![v₁, v₂] := by
  let _ := Fintype.ofFinite n
  constructor
  · intro hr
    by_cases h0 : Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂ = 0
    · left
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu₁; obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₁
      have hij : u₁ i * v₁ j + u₂ i * v₂ j = 0 := by
        simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun h0 i) j
      have hv₂j : v₂ j ≠ 0 := fun hv0 ↦ by
        rw [hv0, mul_zero, add_zero] at hij; exact mul_ne_zero hi hj hij
      rw [linearIndependent_fin2]; push Not; intro _; refine ⟨-(v₂ j * (v₁ j)⁻¹), ?_⟩; ext k
      have hk : u₁ k * v₁ j + u₂ k * v₂ j = 0 := by
        simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun h0 k) j
      simp only [Pi.smul_apply, smul_eq_mul]
      calc -(v₂ j * (v₁ j)⁻¹) * u₂ k = -(u₂ k * v₂ j) * (v₁ j)⁻¹ := by ring
      _ = (u₁ k * v₁ j) * (v₁ j)⁻¹ := by rw [← eq_neg_of_add_eq_zero_left hk]
      _ = u₁ k := mul_inv_cancel_right₀ hj _
    · by_contra hboth; push Not at hboth; rcases hboth with ⟨hu_li, hv_li⟩
      let M : Matrix (Fin 2) n K := Matrix.of ![v₁, v₂]
      have hM_surj : Function.Surjective M.mulVec :=
        (hv_li : LinearIndependent K M.row).mulVec_surjective
      obtain ⟨x₀, hx₀⟩ := hM_surj ![1, 0]; obtain ⟨x₁, hx₁⟩ := hM_surj ![0, 1]
      have hx₀_v₁ : v₁ ⬝ᵥ x₀ = 1 := by simpa [M, Matrix.mulVec] using congrFun hx₀ 0
      have hx₀_v₂ : v₂ ⬝ᵥ x₀ = 0 := by simpa [M, Matrix.mulVec] using congrFun hx₀ 1
      have hx₁_v₁ : v₁ ⬝ᵥ x₁ = 0 := by simpa [M, Matrix.mulVec] using congrFun hx₁ 0
      have hx₁_v₂ : v₂ ⬝ᵥ x₁ = 1 := by simpa [M, Matrix.mulVec] using congrFun hx₁ 1
      have hu₁_mem : u₁ ∈ LinearMap.range
          (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).mulVecLin :=
        ⟨x₀, by rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
          Matrix.vecMulVec_mulVec, hx₀_v₁, hx₀_v₂]; simp⟩
      have hu₂_mem : u₂ ∈ LinearMap.range
          (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).mulVecLin :=
        ⟨x₁, by rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
          Matrix.vecMulVec_mulVec, hx₁_v₁, hx₁_v₂]; simp⟩
      have hspan_le : Submodule.span K (Set.range ![u₁, u₂]) ≤
          Submodule.span K (Set.range (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).col) := by
        rw [← Matrix.range_mulVecLin]
        refine Submodule.span_le.mpr ?_; rintro y ⟨k, rfl⟩; fin_cases k
        · exact hu₁_mem
        · exact hu₂_mem
      have hfin_span : Module.finrank K (Submodule.span K (Set.range ![u₁, u₂])) = 2 := by
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hu_li).symm
      have : Module.Finite K
          (Submodule.span K (Set.range (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).col)) :=
        Module.Finite.span_of_finite K (Set.finite_range _)
      have hle_rank : 2 ≤ (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).rank := by
        rw [← hfin_span, ← Matrix.finrank_span_range_col]
        exact Submodule.finrank_mono hspan_le
      omega
  · rintro (hu_dep | hv_dep)
    · rw [linearIndependent_fin2] at hu_dep; push Not at hu_dep; obtain ⟨c, hc⟩ := hu_dep hu₂
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      rw [← hc, Matrix.smul_vecMulVec, ← Matrix.vecMulVec_smul, ← Matrix.vecMulVec_add]
      exact Matrix.rank_vecMulVec_le u₂ (c • v₁ + v₂)
    · rw [linearIndependent_fin2] at hv_dep; push Not at hv_dep; obtain ⟨c, hc⟩ := hv_dep hv₂
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      rw [← hc, Matrix.vecMulVec_smul, ← Matrix.smul_vecMulVec, ← Matrix.add_vecMulVec]
      exact Matrix.rank_vecMulVec_le (c • u₁ + u₂) v₂

private theorem rank_le_one_matrix_subspace_dichotomy {K m n : Type*} [Field K] [Finite n]
    (S : Submodule K (Matrix m n K)) (hS : ∀ M ∈ S, M.rank ≤ 1) :
    (∃ u : m → K, ∀ M ∈ S, ∃ v : n → K, M = Matrix.vecMulVec u v) ∨
      (∃ v : n → K, ∀ M ∈ S, ∃ u : m → K, M = Matrix.vecMulVec u v) := by
  classical
  by_cases hbot : S = ⊥
  · exact Or.inl ⟨0, fun M hM ↦ ⟨0, by rw [hbot] at hM; simp [(Submodule.mem_bot K).mp hM]⟩⟩
  obtain ⟨M₀, hM₀_mem, hM₀_ne⟩ : ∃ M₀ ∈ S, M₀ ≠ 0 := by
    by_contra! hzero; exact hbot ((Submodule.eq_bot_iff S).mpr hzero)
  obtain ⟨u₀, v₀, rfl⟩ := (rank_le_one_iff_exists_vecMulVec M₀).mp (hS M₀ hM₀_mem)
  have hu₀ : u₀ ≠ 0 := fun h ↦ hM₀_ne (by rw [h, zero_vecMulVec_left])
  have hv₀ : v₀ ≠ 0 := fun h ↦ hM₀_ne (by rw [h, vecMulVec_zero_right])
  by_cases hsub : ∀ M ∈ S, ∃ v : n → K, M = Matrix.vecMulVec u₀ v
  · exact Or.inl ⟨u₀, hsub⟩
  · right; push Not at hsub; obtain ⟨M₁, hM₁_mem, hM₁_not⟩ := hsub
    have hM₁_ne : M₁ ≠ 0 := fun h ↦ hM₁_not 0 (by rw [h, vecMulVec_zero_right])
    obtain ⟨u₁, v₁, rfl⟩ := (rank_le_one_iff_exists_vecMulVec M₁).mp (hS M₁ hM₁_mem)
    have hu₁ : u₁ ≠ 0 := fun h ↦ hM₁_ne (by rw [h, zero_vecMulVec_left])
    have hv₁ : v₁ ≠ 0 := fun h ↦ hM₁_ne (by rw [h, vecMulVec_zero_right])
    have hu₀₁_li : LinearIndependent K ![u₀, u₁] := by
      rw [linearIndependent_fin2]; refine ⟨hu₁, fun a ha ↦ ?_⟩
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      by_cases ha0 : a = 0
      · exact absurd (by simpa [ha0] using ha.symm) hu₀
      · refine hM₁_not (a⁻¹ • v₁) ?_
        rw [← ha, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul,
          inv_mul_cancel₀ ha0, one_smul]
    have hv₀₁_dep : ¬ LinearIndependent K ![v₀, v₁] := by
      have hr01 : (Matrix.vecMulVec u₀ v₀ + Matrix.vecMulVec u₁ v₁).rank ≤ 1 :=
        hS _ (S.add_mem hM₀_mem hM₁_mem)
      exact ((rank_vecMulVec_add_le_one_iff hu₀ hu₁ hv₀ hv₁).mp hr01).resolve_left
        (not_not_intro hu₀₁_li)
    rw [linearIndependent_fin2] at hv₀₁_dep; push Not at hv₀₁_dep; obtain ⟨c, hc⟩ := hv₀₁_dep hv₁
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc_ne : c ≠ 0 := fun h ↦ hv₀ (by simpa [h] using hc.symm)
    refine ⟨v₀, fun M hM_mem ↦ ?_⟩
    by_cases hM_zero : M = 0
    · exact ⟨0, by rw [hM_zero, zero_vecMulVec_left]⟩
    obtain ⟨u, v, rfl⟩ := (rank_le_one_iff_exists_vecMulVec M).mp (hS M hM_mem)
    have hu : u ≠ 0 := fun h ↦ hM_zero (by rw [h, zero_vecMulVec_left])
    have hv : v ≠ 0 := fun h ↦ hM_zero (by rw [h, vecMulVec_zero_right])
    have hv_dep : ¬ LinearIndependent K ![v₀, v] := by
      by_cases hu₀u : LinearIndependent K ![u₀, u]
      · have hr : (Matrix.vecMulVec u₀ v₀ + Matrix.vecMulVec u v).rank ≤ 1 :=
          hS _ (S.add_mem hM₀_mem hM_mem)
        exact ((rank_vecMulVec_add_le_one_iff hu₀ hu hv₀ hv).mp hr).resolve_left
          (not_not_intro hu₀u)
      · rw [linearIndependent_fin2] at hu₀u; push Not at hu₀u; obtain ⟨d, hd⟩ := hu₀u hu
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
        have hd_ne : d ≠ 0 := fun h ↦ hu₀ (by simpa [h] using hd.symm)
        have hu_eq : u = d⁻¹ • u₀ := by rw [← hd, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
        have hM₁_eq : Matrix.vecMulVec u₁ v₁ = Matrix.vecMulVec (c⁻¹ • u₁) v₀ := by
          rw [← hc, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul,
            mul_inv_cancel₀ hc_ne, one_smul]
        have hu' : d⁻¹ • u₀ ≠ 0 := smul_ne_zero (inv_ne_zero hd_ne) hu₀
        have hu₁' : c⁻¹ • u₁ ≠ 0 := smul_ne_zero (inv_ne_zero hc_ne) hu₁
        have hu_li' : LinearIndependent K ![d⁻¹ • u₀, c⁻¹ • u₁] := by
          rw [linearIndependent_fin2]; refine ⟨hu₁', fun a ha ↦ ?_⟩
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
          have ha' : (d * (a * c⁻¹)) • u₁ = u₀ := by
            rw [smul_smul] at ha; rw [mul_smul, ha, smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
          exact (linearIndependent_fin2.mp hu₀₁_li).2 _ ha'
        have hr : (Matrix.vecMulVec (d⁻¹ • u₀) v +
            Matrix.vecMulVec (c⁻¹ • u₁) v₀).rank ≤ 1 := by
          rw [← hu_eq, ← hM₁_eq]; exact hS _ (S.add_mem hM_mem hM₁_mem)
        have hdep' := ((rank_vecMulVec_add_le_one_iff hu' hu₁' hv hv₀).mp hr).resolve_left
          (not_not_intro hu_li')
        intro hli; apply hdep'; rw [linearIndependent_fin2] at hli ⊢
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hli ⊢; refine ⟨hv₀, fun a ha ↦ ?_⟩
        by_cases ha0 : a = 0
        · rw [ha0, zero_smul] at ha; exact hv (Eq.symm ha)
        · exact hli.2 a⁻¹ (by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul])
    rw [linearIndependent_fin2] at hv_dep; push Not at hv_dep; obtain ⟨a, ha⟩ := hv_dep hv
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    by_cases ha0 : a = 0
    · exact absurd (by simpa [ha0] using ha.symm) hv₀
    · exact ⟨a⁻¹ • u, by rw [← ha, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul,
        mul_inv_cancel₀ ha0, one_smul]⟩

/-- **Classification of bounded-rank-one subspaces of `sl (Fin n) K`**: any subspace `S` of
`sl (Fin n) K` whose elements all have rank at most `1` is contained either in some column-line
subspace `colSlSubmodule K u` or in some row-line subspace `rowSlSubmodule K v`. -/
theorem rank_le_one_sl_submodule_dichotomy {K : Type*} [Field K] {n : ℕ}
    (S : Submodule K (sl (Fin n) K)) (hS : ∀ x ∈ S, x.val.rank ≤ 1) :
    (∃ u : Fin n → K, S ≤ colSlSubmodule K u) ∨ (∃ v : Fin n → K, S ≤ rowSlSubmodule K v) := by
  let S' : Submodule K (Matrix (Fin n) (Fin n) K) := S.map (sl (Fin n) K).subtype
  have hS' : ∀ M ∈ S', M.rank ≤ 1 := by rintro M ⟨x, hx, rfl⟩; exact hS x hx
  rcases rank_le_one_matrix_subspace_dichotomy S' hS' with ⟨u, hu⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨u, fun x hx ↦ mem_colSlSubmodule_iff.mpr (hu x.val ⟨x, hx, rfl⟩)⟩
  · exact Or.inr ⟨v, fun x hx ↦ mem_rowSlSubmodule_iff.mpr (hv x.val ⟨x, hx, rfl⟩)⟩

end Dichotomy

/-! ### 4. Classification of Rank-One Square-Zero Preservers (`3 ≤ n`) -/

section Classification

private lemma sq_eq_zero_of_mem_colSlSubmodule {K : Type*} [Field K] {n : ℕ}
    {u : Fin n → K} {x : sl (Fin n) K} (hx : x ∈ colSlSubmodule K u) :
    x.val ^ 2 = 0 := by
  obtain ⟨w, hw⟩ := mem_colSlSubmodule_iff.mp hx
  have hdot : w ⬝ᵥ u = 0 := by
    have htx : Matrix.trace x.val = 0 := x.property
    rw [hw, Matrix.trace_vecMulVec, dotProduct_comm] at htx
    exact htx
  rw [sq, hw, Matrix.vecMulVec_mul_vecMulVec, hdot, zero_smul, vecMulVec_zero_right]

private lemma rank_le_one_map_of_mem_colSlSubmodule {K : Type*} [Field K] {n : ℕ}
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hrank1 : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Φ x).val.rank = 1)
    {u : Fin n → K} {x : sl (Fin n) K} (hx : x ∈ colSlSubmodule K u) :
    (Φ x).val.rank ≤ 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · obtain ⟨w, hw⟩ := mem_colSlSubmodule_iff.mp hx
    have hu : u ≠ 0 := fun h ↦ hx0 (Subtype.ext (by rw [hw, h, zero_vecMulVec_left]; rfl))
    have hw0 : w ≠ 0 := fun h ↦ hx0 (Subtype.ext (by rw [hw, h, vecMulVec_zero_right]; rfl))
    have hr : x.val.rank = 1 := by
      rw [hw]
      exact (rank_vecMulVec_eq_one_iff u w).mpr ⟨hu, hw0⟩
    exact (hrank1 x (sq_eq_zero_of_mem_colSlSubmodule hx) hr).le

private lemma colSlSubmodule_map_dichotomy {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hrank1 : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Φ x).val.rank = 1)
    {u : Fin n → K} (hu : u ≠ 0) :
    (∃ u' : Fin n → K, u' ≠ 0 ∧
      (colSlSubmodule K u).map Φ.toLinearMap = colSlSubmodule K u') ∨
    (∃ v' : Fin n → K, v' ≠ 0 ∧
      (colSlSubmodule K u).map Φ.toLinearMap = rowSlSubmodule K v') := by
  have hS_rank : ∀ y ∈ (colSlSubmodule K u).map Φ.toLinearMap, y.val.rank ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact rank_le_one_map_of_mem_colSlSubmodule Φ hrank1 hx
  have hdim : Module.finrank K ↥((colSlSubmodule K u).map Φ.toLinearMap) = n - 1 := by
    rw [Φ.finrank_map_eq (colSlSubmodule K u)]
    exact finrank_colSlSubmodule hu
  rcases rank_le_one_sl_submodule_dichotomy _ hS_rank with ⟨u', hu'⟩ | ⟨v', hv'⟩
  · have hu'_ne : u' ≠ 0 := by
      intro h0
      have hbot : (colSlSubmodule K u).map Φ.toLinearMap = ⊥ :=
        le_bot_iff.mp (hu'.trans (by rw [h0, colSlSubmodule_zero]))
      rw [hbot, finrank_bot] at hdim
      omega
    left
    refine ⟨u', hu'_ne, Submodule.eq_of_le_of_finrank_eq hu' ?_⟩
    rw [hdim, finrank_colSlSubmodule hu'_ne]
  · have hv'_ne : v' ≠ 0 := by
      intro h0
      have hbot : (colSlSubmodule K u).map Φ.toLinearMap = ⊥ :=
        le_bot_iff.mp (hv'.trans (by rw [h0, rowSlSubmodule_zero]))
      rw [hbot, finrank_bot] at hdim
      omega
    right
    refine ⟨v', hv'_ne, Submodule.eq_of_le_of_finrank_eq hv' ?_⟩
    rw [hdim, finrank_rowSlSubmodule hv'_ne]

private lemma rowSlSubmodule_map_dichotomy {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hrank1 : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Φ x).val.rank = 1)
    {v : Fin n → K} (hv : v ≠ 0) :
    (∃ u' : Fin n → K, u' ≠ 0 ∧
      (rowSlSubmodule K v).map Φ.toLinearMap = colSlSubmodule K u') ∨
    (∃ v' : Fin n → K, v' ≠ 0 ∧
      (rowSlSubmodule K v).map Φ.toLinearMap = rowSlSubmodule K v') := by
  let Φ' : sl (Fin n) K ≃ₗ[K] sl (Fin n) K := (transposeSlEquiv K).trans Φ
  have hrank1' : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Φ' x).val.rank = 1 := by
    intro x hx_sq hx_rk
    apply hrank1 (transposeSlEquiv K x)
    · rw [val_transposeSlEquiv, sq, ← Matrix.transpose_mul, ← sq, hx_sq, Matrix.transpose_zero]
    · rw [val_transposeSlEquiv, Matrix.rank_transpose, hx_rk]
  have hmap : (rowSlSubmodule K v).map Φ.toLinearMap =
      (colSlSubmodule K v).map Φ'.toLinearMap := by
    rw [← map_colSlSubmodule_transpose K v, ← Submodule.map_comp]
    rfl
  rw [hmap]
  exact colSlSubmodule_map_dichotomy hn Φ' hrank1' hv

private lemma exists_nonzero_ker_two_dotProduct {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (a b : Fin n → K) :
    ∃ w : Fin n → K, w ≠ 0 ∧ a ⬝ᵥ w = 0 ∧ b ⬝ᵥ w = 0 := by
  let f : (Fin n → K) →ₗ[K] K × K :=
    { toFun := fun w ↦ (a ⬝ᵥ w, b ⬝ᵥ w)
      map_add' := fun w₁ w₂ ↦ by simp [dotProduct_add]
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }
  have hrange_le : Module.finrank K (LinearMap.range f) ≤ 2 := by
    have hle := Submodule.finrank_le (LinearMap.range f)
    have hprod : Module.finrank K (K × K) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    omega
  have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker f) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    omega
  have hne_bot : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ LinearMap.ker f, w ≠ 0 := by
    by_contra! hzero
    exact hne_bot ((Submodule.eq_bot_iff _).mpr hzero)
  have hfw : f w = 0 := hw_mem
  exact ⟨w, hw_ne, congrArg Prod.fst hfw, congrArg Prod.snd hfw⟩

private lemma preserves_col_row_of_row_single {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hrank1 : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Φ x).val.rank = 1)
    {v₀ u₀ : Fin n → K} (hv₀ : v₀ ≠ 0) (hu₀ : u₀ ≠ 0)
    (hrow₀ : (rowSlSubmodule K v₀).map Φ.toLinearMap = rowSlSubmodule K u₀) :
    (∀ u : Fin n → K, u ≠ 0 → ∃ u' : Fin n → K, u' ≠ 0 ∧
      (colSlSubmodule K u).map Φ.toLinearMap = colSlSubmodule K u') ∧
    (∀ v : Fin n → K, v ≠ 0 → ∃ v' : Fin n → K, v' ≠ 0 ∧
      (rowSlSubmodule K v).map Φ.toLinearMap = rowSlSubmodule K v') := by
  have hRow : ∀ v : Fin n → K, v ≠ 0 → ∃ v' : Fin n → K, v' ≠ 0 ∧
      (rowSlSubmodule K v).map Φ.toLinearMap = rowSlSubmodule K v' := by
    intro v hv
    rcases rowSlSubmodule_map_dichotomy hn Φ hrank1 hv with ⟨z, hz_ne, hz_eq⟩ | ⟨v', hv'_ne, hv'_eq⟩
    · exfalso
      obtain ⟨w, hw_ne, hw_v₀, hw_v⟩ := exists_nonzero_ker_two_dotProduct hn v₀ v
      have hdim_v₀ : Module.finrank K ↥((colSlSubmodule K w).map Φ.toLinearMap ⊓
          rowSlSubmodule K u₀) = 1 := by
        rw [← hrow₀, ← Submodule.map_inf _ Φ.injective, Φ.finrank_map_eq]
        exact (finrank_colSlSubmodule_inf_rowSlSubmodule hw_ne hv₀).1 hw_v₀
      have hdim_v : Module.finrank K ↥((colSlSubmodule K w).map Φ.toLinearMap ⊓
          colSlSubmodule K z) = 1 := by
        rw [← hz_eq, ← Submodule.map_inf _ Φ.injective, Φ.finrank_map_eq]
        exact (finrank_colSlSubmodule_inf_rowSlSubmodule hw_ne hv).1 hw_v
      rcases colSlSubmodule_map_dichotomy hn Φ hrank1 hw_ne with
        ⟨w', hw'_ne, hw'_eq⟩ | ⟨w', hw'_ne, hw'_eq⟩
      · rw [hw'_eq] at hdim_v
        have hinf := finrank_colSlSubmodule_inf_colSlSubmodule hw'_ne hz_ne
        by_cases hli : LinearIndependent K ![w', z]
        · have := hinf.1 hli; omega
        · have := hinf.2 hli; omega
      · rw [hw'_eq] at hdim_v₀
        have hinf := finrank_rowSlSubmodule_inf_rowSlSubmodule hw'_ne hu₀
        by_cases hli : LinearIndependent K ![w', u₀]
        · have := hinf.1 hli; omega
        · have := hinf.2 hli; omega
    · exact ⟨v', hv'_ne, hv'_eq⟩
  refine ⟨fun u hu ↦ ?_, hRow⟩
  rcases colSlSubmodule_map_dichotomy hn Φ hrank1 hu with ⟨u', hu'_ne, hu'_eq⟩ | ⟨z, hz_ne, hz_eq⟩
  · exact ⟨u', hu'_ne, hu'_eq⟩
  · exfalso
    obtain ⟨v, hv_ne, hv_dot, _⟩ := exists_nonzero_ker_two_dotProduct hn u u
    obtain ⟨v', hv'_ne, hv'_eq⟩ := hRow v hv_ne
    have hdim : Module.finrank K ↥(rowSlSubmodule K z ⊓ rowSlSubmodule K v') = 1 := by
      rw [← hz_eq, ← hv'_eq, ← Submodule.map_inf _ Φ.injective, Φ.finrank_map_eq]
      rw [dotProduct_comm] at hv_dot
      exact (finrank_colSlSubmodule_inf_rowSlSubmodule hu hv_ne).1 hv_dot
    have hinf := finrank_rowSlSubmodule_inf_rowSlSubmodule hz_ne hv'_ne
    by_cases hli : LinearIndependent K ![z, v']
    · have := hinf.1 hli; omega
    · have := hinf.2 hli; omega

private lemma dichotomy_map_col_row {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hrank1 : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Φ x).val.rank = 1) :
    ((∀ u : Fin n → K, u ≠ 0 → ∃ u' : Fin n → K, u' ≠ 0 ∧
        (colSlSubmodule K u).map Φ.toLinearMap = colSlSubmodule K u') ∧
      (∀ v : Fin n → K, v ≠ 0 → ∃ v' : Fin n → K, v' ≠ 0 ∧
        (rowSlSubmodule K v).map Φ.toLinearMap = rowSlSubmodule K v')) ∨
    ((∀ u : Fin n → K, u ≠ 0 → ∃ u' : Fin n → K, u' ≠ 0 ∧
        (colSlSubmodule K u).map ((transposeSlEquiv K).trans Φ).toLinearMap =
          colSlSubmodule K u') ∧
      (∀ v : Fin n → K, v ≠ 0 → ∃ v' : Fin n → K, v' ≠ 0 ∧
        (rowSlSubmodule K v).map ((transposeSlEquiv K).trans Φ).toLinearMap =
          rowSlSubmodule K v')) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : Fin n → K := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h i₀
    simp [e₀] at h0
  rcases rowSlSubmodule_map_dichotomy hn Φ hrank1 he₀ with
    ⟨u₀, hu₀_ne, hu₀_eq⟩ | ⟨u₀, hu₀_ne, hu₀_eq⟩
  · right
    let Φ' : sl (Fin n) K ≃ₗ[K] sl (Fin n) K := (transposeSlEquiv K).trans Φ
    let Φ'' : sl (Fin n) K ≃ₗ[K] sl (Fin n) K := Φ.trans (transposeSlEquiv K)
    have hrow₀ : (rowSlSubmodule K e₀).map Φ''.toLinearMap = rowSlSubmodule K u₀ := by
      change (rowSlSubmodule K e₀).map
        ((transposeSlEquiv K).toLinearMap.comp Φ.toLinearMap) = _
      rw [Submodule.map_comp, hu₀_eq, map_colSlSubmodule_transpose]
    have hrank1'' : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Φ'' x).val.rank = 1 := by
      intro x hx_sq hx_rk
      change ((Φ x).valᵀ).rank = 1
      rw [Matrix.rank_transpose]
      exact hrank1 x hx_sq hx_rk
    obtain ⟨hCol'', hRow''⟩ :=
      preserves_col_row_of_row_single hn Φ'' hrank1'' he₀ hu₀_ne hrow₀
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨v', hv'_ne, hv'_eq⟩ := hRow'' u hu
      refine ⟨v', hv'_ne, ?_⟩
      have hcomp : ((transposeSlEquiv K).toLinearMap.comp Φ''.toLinearMap).comp
          (transposeSlEquiv K).toLinearMap = Φ'.toLinearMap := by
        ext x i j
        simp [Φ', Φ'', val_transposeSlEquiv]
      rw [← hcomp, Submodule.map_comp, Submodule.map_comp, map_colSlSubmodule_transpose, hv'_eq,
        map_rowSlSubmodule_transpose]
    · obtain ⟨u', hu'_ne, hu'_eq⟩ := hCol'' v hv
      refine ⟨u', hu'_ne, ?_⟩
      have hcomp : ((transposeSlEquiv K).toLinearMap.comp Φ''.toLinearMap).comp
          (transposeSlEquiv K).toLinearMap = Φ'.toLinearMap := by
        ext x i j
        simp [Φ', Φ'', val_transposeSlEquiv]
      rw [← hcomp, Submodule.map_comp, Submodule.map_comp, map_rowSlSubmodule_transpose, hu'_eq,
        map_colSlSubmodule_transpose]
  · left
    exact preserves_col_row_of_row_single hn Φ hrank1 he₀ hu₀_ne hu₀_eq

private def conjSlEquivUnit {K : Type*} [Field K] {n : ℕ}
    (a : Matrix.GeneralLinearGroup (Fin n) K) :
    sl (Fin n) K ≃ₗ[K] sl (Fin n) K where
  toFun x := ⟨a.val * x.val * (a⁻¹).val, by
    change Matrix.trace (a.val * x.val * (a⁻¹).val) = 0
    rw [Matrix.trace_mul_comm (a.val * x.val) (a⁻¹).val, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    exact x.property⟩
  invFun x := ⟨(a⁻¹).val * x.val * a.val, by
    change Matrix.trace ((a⁻¹).val * x.val * a.val) = 0
    rw [Matrix.trace_mul_comm ((a⁻¹).val * x.val) a.val, ← Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    exact x.property⟩
  map_add' x y := by
    apply Subtype.ext
    change a.val * (x.val + y.val) * (a⁻¹).val =
      a.val * x.val * (a⁻¹).val + a.val * y.val * (a⁻¹).val
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    apply Subtype.ext
    change a.val * (c • x.val) * (a⁻¹).val = c • (a.val * x.val * (a⁻¹).val)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  left_inv x := by
    apply Subtype.ext
    change (a⁻¹).val * (a.val * x.val * (a⁻¹).val) * a.val = x.val
    calc
      (a⁻¹).val * (a.val * x.val * (a⁻¹).val) * a.val
          = ((a⁻¹).val * a.val) * x.val * ((a⁻¹).val * a.val) := by simp only [Matrix.mul_assoc]
      _ = x.val := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  right_inv x := by
    apply Subtype.ext
    change a.val * ((a⁻¹).val * x.val * a.val) * (a⁻¹).val = x.val
    calc
      a.val * ((a⁻¹).val * x.val * a.val) * (a⁻¹).val
          = (a.val * (a⁻¹).val) * x.val * (a.val * (a⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = x.val := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]

private lemma map_colSlSubmodule_conjSlEquivUnit {K : Type*} [Field K] {n : ℕ}
    (a : Matrix.GeneralLinearGroup (Fin n) K) {u : Fin n → K} (hu : u ≠ 0) :
    (colSlSubmodule K u).map (conjSlEquivUnit a).toLinearMap = colSlSubmodule K (a.val *ᵥ u) := by
  have hau : a.val *ᵥ u ≠ 0 := fun h ↦ hu (by
    calc
      u = ((a⁻¹).val * a.val) *ᵥ u := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      _ = (a⁻¹).val *ᵥ (a.val *ᵥ u) := (Matrix.mulVec_mulVec u (a⁻¹).val a.val).symm
      _ = 0 := by rw [h, Matrix.mulVec_zero])
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := mem_colSlSubmodule_iff.mp hx
    refine mem_colSlSubmodule_iff.mpr ⟨w ᵥ* (a⁻¹).val, ?_⟩
    change a.val * x.val * (a⁻¹).val = _
    rw [hw, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  · rw [(conjSlEquivUnit a).finrank_map_eq (colSlSubmodule K u)]
    rw [finrank_colSlSubmodule hu, finrank_colSlSubmodule hau]

private lemma map_rowSlSubmodule_conjSlEquivUnit {K : Type*} [Field K] {n : ℕ}
    (a : Matrix.GeneralLinearGroup (Fin n) K) {v : Fin n → K} (hv : v ≠ 0) :
    (rowSlSubmodule K v).map (conjSlEquivUnit a).toLinearMap =
      rowSlSubmodule K (v ᵥ* (a⁻¹).val) := by
  have hva : v ᵥ* (a⁻¹).val ≠ 0 := fun h ↦ hv (by
    calc
      v = v ᵥ* ((a⁻¹).val * a.val) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
      _ = (v ᵥ* (a⁻¹).val) ᵥ* a.val := (Matrix.vecMul_vecMul v (a⁻¹).val a.val).symm
      _ = 0 := by rw [h, Matrix.zero_vecMul])
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := mem_rowSlSubmodule_iff.mp hx
    refine mem_rowSlSubmodule_iff.mpr ⟨a.val *ᵥ w, ?_⟩
    change a.val * x.val * (a⁻¹).val = _
    rw [hw, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  · rw [(conjSlEquivUnit a).finrank_map_eq (rowSlSubmodule K v)]
    rw [finrank_rowSlSubmodule hv, finrank_rowSlSubmodule hva]

private lemma vecMulVec_t_pair {K : Type*} [Field K] {n : ℕ} (i j : Fin n) (t : K) :
    Matrix.vecMulVec (t • Pi.single i (1 : K) + Pi.single j 1)
      (Pi.single i (1 : K) - t • Pi.single j 1) =
    t • (Matrix.single i i 1 - Matrix.single j j 1) - (t ^ 2) • Matrix.single i j 1 +
      Matrix.single j i 1 := by
  rw [Matrix.add_vecMulVec, Matrix.vecMulVec_sub, Matrix.vecMulVec_sub,
    Matrix.smul_vecMulVec, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    Matrix.vecMulVec_smul, ← Matrix.single_eq_single_vecMulVec_single,
    ← Matrix.single_eq_single_vecMulVec_single, ← Matrix.single_eq_single_vecMulVec_single,
    ← Matrix.single_eq_single_vecMulVec_single, smul_smul, ← sq, smul_sub]
  abel

private lemma sl_eval_t_pair {K : Type*} [Field K] {n : ℕ}
    (Ψ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hΨ_col : ∀ w : Fin n → K, w ≠ 0 → ∃ z : Fin n → K, z ≠ 0 ∧
      (colSlSubmodule K w).map Ψ.toLinearMap = colSlSubmodule K z)
    (hΨ_row : ∀ w : Fin n → K, w ≠ 0 → ∃ z : Fin n → K, z ≠ 0 ∧
      (rowSlSubmodule K w).map Ψ.toLinearMap = rowSlSubmodule K z)
    (α : Fin n → Fin n → K) (hα_ne : ∀ i j, i ≠ j → α i j ≠ 0)
    (hα_eq : ∀ i j (hij : i ≠ j), (Ψ (single i j hij 1)).val = α i j • Matrix.single i j 1)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : K) :
    ∃ μ : K,
      (Ψ (t • singleSubSingle i j (1 : K) - (t ^ 2) • single i j hij 1 +
          single j i hij.symm 1)).val =
        μ • Matrix.vecMulVec ((t * α i k) • Pi.single i 1 + α j k • Pi.single j 1)
          (α k i • Pi.single i 1 - (t * α k j) • Pi.single j 1) := by
  let e (r : Fin n) : Fin n → K := Pi.single r 1
  let u_t : Fin n → K := t • e i + e j
  let v_t : Fin n → K := e i - t • e j
  let u'_t : Fin n → K := (t * α i k) • e i + α j k • e j
  let v'_t : Fin n → K := α k i • e i - (t * α k j) • e j
  have hu_t : u_t ≠ 0 := fun h ↦ by simpa [u_t, e, hij.symm] using congrFun h j
  have hv_t : v_t ≠ 0 := fun h ↦ by simpa [v_t, e, hij] using congrFun h i
  have hu'_t : u'_t ≠ 0 := fun h ↦ hα_ne j k hjk (by
    simpa [u'_t, e, hij.symm] using congrFun h j)
  let x_t : sl (Fin n) K :=
    t • singleSubSingle i j (1 : K) - (t ^ 2) • single i j hij 1 + single j i hij.symm 1
  have hx_t_mat : x_t.val = Matrix.vecMulVec u_t v_t := by
    change t • (singleSubSingle i j (1 : K)).val - (t ^ 2) • (single i j hij (1 : K)).val +
      (single j i hij.symm (1 : K)).val = Matrix.vecMulVec u_t v_t
    rw [val_singleSubSingle, val_single, val_single, vecMulVec_t_pair i j t]
  obtain ⟨z₁, _, hz₁_eq⟩ := hΨ_col u_t hu_t
  obtain ⟨z₂, _, hz₂_eq⟩ := hΨ_row v_t hv_t
  have hy₁_mem : t • single i k hik (1 : K) + single j k hjk 1 ∈ colSlSubmodule K u_t := by
    refine mem_colSlSubmodule_iff.mpr ⟨e k, ?_⟩
    change t • (single i k hik (1 : K)).val + (single j k hjk (1 : K)).val =
      Matrix.vecMulVec u_t (e k)
    rw [val_single, val_single, Matrix.add_vecMulVec, Matrix.smul_vecMulVec,
      ← Matrix.single_eq_single_vecMulVec_single, ← Matrix.single_eq_single_vecMulVec_single]
  have hΨy₁_col : (Ψ (t • single i k hik (1 : K) + single j k hjk 1)).val =
      Matrix.vecMulVec u'_t (e k) := by
    rw [map_add, map_smul]
    change t • (Ψ (single i k hik (1 : K))).val + (Ψ (single j k hjk (1 : K))).val = _
    rw [hα_eq i k hik, hα_eq j k hjk, Matrix.add_vecMulVec, Matrix.smul_vecMulVec,
      Matrix.smul_vecMulVec, ← Matrix.single_eq_single_vecMulVec_single,
      ← Matrix.single_eq_single_vecMulVec_single, smul_smul]
  have hcol_le : colSlSubmodule K z₁ = colSlSubmodule K u'_t := by
    have hin : Ψ (t • single i k hik 1 + single j k hjk 1) ∈ colSlSubmodule K z₁ := by
      rw [← hz₁_eq]; exact Submodule.mem_map_of_mem hy₁_mem
    obtain ⟨w₁, hw₁⟩ := mem_colSlSubmodule_iff.mp hin
    rw [hΨy₁_col] at hw₁
    have hw₁k : w₁ k ≠ 0 := fun hw0 ↦ hα_ne j k hjk (by
      simpa [Matrix.vecMulVec_apply, u'_t, e, hij.symm, hw0] using congrFun (congrFun hw₁ j) k)
    have hu'_eq : u'_t = w₁ k • z₁ := by
      ext r
      simpa [Matrix.vecMulVec_apply, e, mul_comm] using congrFun (congrFun hw₁ r) k
    exact (colSlSubmodule_eq_of_smul hw₁k hu'_eq).symm
  have hy₂_mem :
      single k i hik.symm (1 : K) - t • single k j hjk.symm 1 ∈ rowSlSubmodule K v_t := by
    refine mem_rowSlSubmodule_iff.mpr ⟨e k, ?_⟩
    change (single k i hik.symm (1 : K)).val - t • (single k j hjk.symm (1 : K)).val =
      Matrix.vecMulVec (e k) v_t
    rw [val_single, val_single, Matrix.vecMulVec_sub, Matrix.vecMulVec_smul,
      ← Matrix.single_eq_single_vecMulVec_single, ← Matrix.single_eq_single_vecMulVec_single]
  have hΨy₂_row : (Ψ (single k i hik.symm (1 : K) - t • single k j hjk.symm 1)).val =
      Matrix.vecMulVec (e k) v'_t := by
    rw [map_sub, map_smul]
    change (Ψ (single k i hik.symm (1 : K))).val - t • (Ψ (single k j hjk.symm (1 : K))).val = _
    rw [hα_eq k i hik.symm, hα_eq k j hjk.symm, Matrix.vecMulVec_sub, Matrix.vecMulVec_smul,
      Matrix.vecMulVec_smul, ← Matrix.single_eq_single_vecMulVec_single,
      ← Matrix.single_eq_single_vecMulVec_single, smul_smul]
  have hrow_le : rowSlSubmodule K z₂ = rowSlSubmodule K v'_t := by
    have hin : Ψ (single k i hik.symm 1 - t • single k j hjk.symm 1) ∈ rowSlSubmodule K z₂ := by
      rw [← hz₂_eq]; exact Submodule.mem_map_of_mem hy₂_mem
    obtain ⟨w₂, hw₂⟩ := mem_rowSlSubmodule_iff.mp hin
    rw [hΨy₂_row] at hw₂
    have hw₂k : w₂ k ≠ 0 := fun hw0 ↦ hα_ne k i hik.symm (by
      simpa [Matrix.vecMulVec_apply, v'_t, e, hij, hw0] using congrFun (congrFun hw₂ k) i)
    have hv'_eq : v'_t = w₂ k • z₂ := by
      ext s
      simpa [Matrix.vecMulVec_apply, e] using congrFun (congrFun hw₂ k) s
    have hcol_eq : colSlSubmodule K z₂ = colSlSubmodule K v'_t :=
      (colSlSubmodule_eq_of_smul hw₂k hv'_eq).symm
    rw [← map_colSlSubmodule_transpose K z₂, hcol_eq, map_colSlSubmodule_transpose]
  refine mem_colSlSubmodule_inf_rowSlSubmodule hu'_t ⟨?_, ?_⟩
  · rw [← hcol_le, ← hz₁_eq]
    exact Submodule.mem_map_of_mem (mem_colSlSubmodule_iff.mpr ⟨v_t, hx_t_mat⟩)
  · rw [← hrow_le, ← hz₂_eq]
    exact Submodule.mem_map_of_mem (mem_rowSlSubmodule_iff.mpr ⟨u_t, hx_t_mat⟩)

private lemma sl_diag_triple {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (Ψ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hΨ_col : ∀ w : Fin n → K, w ≠ 0 → ∃ z : Fin n → K, z ≠ 0 ∧
      (colSlSubmodule K w).map Ψ.toLinearMap = colSlSubmodule K z)
    (hΨ_row : ∀ w : Fin n → K, w ≠ 0 → ∃ z : Fin n → K, z ≠ 0 ∧
      (rowSlSubmodule K w).map Ψ.toLinearMap = rowSlSubmodule K z)
    (α : Fin n → Fin n → K) (hα_ne : ∀ i j, i ≠ j → α i j ≠ 0)
    (hα_eq : ∀ i j (hij : i ≠ j), (Ψ (single i j hij 1)).val = α i j • Matrix.single i j 1)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ c_ij μ : K, c_ij ≠ 0 ∧ μ ≠ 0 ∧
      (Ψ (singleSubSingle i j (1 : K))).val = c_ij • (singleSubSingle i j (1 : K)).val ∧
      α i j = μ * α i k * α k j ∧ α j i = μ * α j k * α k i ∧
      c_ij = μ * α i k * α k i ∧ c_ij = μ * α j k * α k j := by
  obtain ⟨μ₁, hμ₁⟩ := sl_eval_t_pair Ψ hΨ_col hΨ_row α hα_ne hα_eq hij hik hjk 1
  obtain ⟨μ₂, hμ₂⟩ := sl_eval_t_pair Ψ hΨ_col hΨ_row α hα_ne hα_eq hij hik hjk (-1)
  let H : Matrix (Fin n) (Fin n) K := (Ψ (singleSubSingle i j (1 : K))).val
  have hL (t : K) :
      (Ψ (t • singleSubSingle i j (1 : K) - (t ^ 2) • single i j hij 1 +
        single j i hij.symm 1)).val =
      t • H - (t ^ 2 * α i j) • Matrix.single i j 1 + α j i • Matrix.single j i 1 := by
    rw [map_add, map_sub, map_smul, map_smul]
    change t • H - t ^ 2 • (Ψ (single i j hij (1 : K))).val +
      (Ψ (single j i hij.symm (1 : K))).val = _
    rw [hα_eq i j hij, hα_eq j i hij.symm, smul_smul]
  rw [hL 1] at hμ₁; rw [hL (-1)] at hμ₂
  have hii₁ : H i i = μ₁ * α i k * α k i := by
    have h : H i i = μ₁ * (α i k * α k i) := by
      simpa [Matrix.vecMulVec_apply, hij, hij.symm] using congrFun (congrFun hμ₁ i) i
    rw [h]; ring
  have hii₂ : H i i = μ₂ * α i k * α k i := by
    have h : -H i i = μ₂ * (-α i k * α k i) := by
      simpa [Matrix.vecMulVec_apply, hij, hij.symm] using congrFun (congrFun hμ₂ i) i
    rw [show H i i = -(-H i i) by ring, h]; ring
  have hμ_eq : μ₁ = μ₂ := by
    have hprod : μ₁ * (α i k * α k i) = μ₂ * (α i k * α k i) := by
      rw [← mul_assoc, ← hii₁, hii₂, mul_assoc]
    exact mul_right_cancel₀ (mul_ne_zero (hα_ne i k hik) (hα_ne k i hik.symm)) hprod
  subst hμ_eq
  have hji₁ : H j i + α j i = μ₁ * α j k * α k i := by
    have h : H j i + α j i = μ₁ * (α j k * α k i) := by
      simpa [Matrix.vecMulVec_apply, hij, hij.symm] using congrFun (congrFun hμ₁ j) i
    rw [h]; ring
  have hji₂ : -H j i + α j i = μ₁ * α j k * α k i := by
    have h : -H j i + α j i = μ₁ * (α j k * α k i) := by
      simpa [Matrix.vecMulVec_apply, hij, hij.symm] using congrFun (congrFun hμ₂ j) i
    rw [h]; ring
  have hHji : H j i = 0 := by
    have h2 : (2 : K) * H j i = 0 := by
      rw [show (2 : K) * H j i = (H j i + α j i) - (-H j i + α j i) by ring, hji₁, hji₂, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hαji : α j i = μ₁ * α j k * α k i := by rw [hHji, zero_add] at hji₁; exact hji₁
  have hij₁ : H i j - α i j = -(μ₁ * α i k * α k j) := by
    have h : H i j - α i j = μ₁ * (α i k * -α k j) := by
      simpa [Matrix.vecMulVec_apply, hij, hij.symm] using congrFun (congrFun hμ₁ i) j
    rw [h]; ring
  have hij₂ : -H i j - α i j = -(μ₁ * α i k * α k j) := by
    have h : -H i j - α i j = μ₁ * (-α i k * α k j) := by
      simpa [Matrix.vecMulVec_apply, hij, hij.symm] using congrFun (congrFun hμ₂ i) j
    rw [h]; ring
  have hHij : H i j = 0 := by
    have h2 : (2 : K) * H i j = 0 := by
      rw [show (2 : K) * H i j = (H i j - α i j) - (-H i j - α i j) by ring, hij₁, hij₂, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hαij : α i j = μ₁ * α i k * α k j := by
    rw [hHij, zero_sub] at hij₁; exact neg_inj.mp hij₁
  have hHjj : H j j = -(μ₁ * α j k * α k j) := by
    have h : H j j = μ₁ * (α j k * -α k j) := by
      simpa [Matrix.vecMulVec_apply, hij, hij.symm] using congrFun (congrFun hμ₁ j) j
    rw [h]; ring
  have hH_off : ∀ r s : Fin n, ¬ (r = i ∧ s = i) → ¬ (r = j ∧ s = j) →
      ¬ (r = i ∧ s = j) → ¬ (r = j ∧ s = i) → H r s = 0 := by
    intro r s hrii hrjj hrij hrji
    have h := congrFun (congrFun hμ₁ r) s
    have h1 : Matrix.single i j (1 : K) r s = 0 := by
      rw [Matrix.single_apply]; split_ifs with ha
      · exact absurd ha fun ⟨a, b⟩ ↦ hrij ⟨a.symm, b.symm⟩
      · rfl
    have h2 : Matrix.single j i (1 : K) r s = 0 := by
      rw [Matrix.single_apply]; split_ifs with ha
      · exact absurd ha fun ⟨a, b⟩ ↦ hrji ⟨a.symm, b.symm⟩
      · rfl
    have hsplit : (r ≠ i ∧ r ≠ j) ∨ (s ≠ i ∧ s ≠ j) := by tauto
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      one_pow, one_mul, h1, h2, mul_zero, sub_zero, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply] at h
    rcases hsplit with ⟨hri, hrj⟩ | ⟨hsi, hsj⟩
    · simpa [hri, hrj] using h
    · simpa [hsi, hsj] using h
  have htr : Matrix.trace H = H i i + H j j := by
    simp only [Matrix.trace, Matrix.diag]
    have h1 := Finset.add_sum_erase Finset.univ (fun r ↦ H r r) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun r ↦ H r r)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have h3 : ∑ r ∈ (Finset.univ.erase i).erase j, H r r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      exact hH_off r r (fun h ↦ hri h.1) (fun h ↦ hrj h.1) (fun h ↦ hri h.1) (fun h ↦ hrj h.1)
    rw [← h1, ← h2, h3, add_zero]
  have htr0 : Matrix.trace H = 0 := (Ψ (singleSubSingle i j (1 : K))).property
  have hHjj_neg : H j j = -H i i := by
    rw [htr] at htr0; exact eq_neg_of_add_eq_zero_right htr0
  have hμ₁_ne : μ₁ ≠ 0 := fun h0 ↦
    hα_ne i j hij (by rw [h0, zero_mul, zero_mul] at hαij; exact hαij)
  have hc_ne : H i i ≠ 0 := by
    rw [hii₁]; exact mul_ne_zero (mul_ne_zero hμ₁_ne (hα_ne i k hik)) (hα_ne k i hik.symm)
  refine ⟨H i i, μ₁, hc_ne, hμ₁_ne, ?_, hαij, hαji, hii₁,
    by rw [← neg_inj, ← hHjj_neg, hHjj]⟩
  ext r s; change H r s = (H i i • (singleSubSingle i j (1 : K)).val) r s
  rw [val_singleSubSingle]; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases hri : r = i ∧ s = i
  · rcases hri with ⟨rfl, rfl⟩; simp [hij.symm]
  · by_cases hrj : r = j ∧ s = j
    · rcases hrj with ⟨rfl, rfl⟩; simp [hij, hHjj_neg]
    · by_cases hrij : r = i ∧ s = j
      · rcases hrij with ⟨rfl, rfl⟩; simp [hij, hij.symm, hHij]
      · by_cases hrji : r = j ∧ s = i
        · rcases hrji with ⟨rfl, rfl⟩; simp [hij, hij.symm, hHji]
        · rw [hH_off r s hri hrj hrij hrji]
          have h1 : ¬ (i = r ∧ i = s) := fun ⟨a, b⟩ ↦ hri ⟨a.symm, b.symm⟩
          have h2 : ¬ (j = r ∧ j = s) := fun ⟨a, b⟩ ↦ hrj ⟨a.symm, b.symm⟩
          simp [h1, h2]

private lemma sl_diag_and_cocycle_of_fixes_single {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 3 ≤ n) (Ψ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hΨ_col : ∀ w : Fin n → K, w ≠ 0 → ∃ z : Fin n → K, z ≠ 0 ∧
      (colSlSubmodule K w).map Ψ.toLinearMap = colSlSubmodule K z)
    (hΨ_row : ∀ w : Fin n → K, w ≠ 0 → ∃ z : Fin n → K, z ≠ 0 ∧
      (rowSlSubmodule K w).map Ψ.toLinearMap = rowSlSubmodule K z)
    (α : Fin n → Fin n → K) (hα_ne : ∀ i j, i ≠ j → α i j ≠ 0)
    (hα_eq : ∀ i j (hij : i ≠ j), (Ψ (single i j hij 1)).val = α i j • Matrix.single i j 1) :
    ∃ c : K, c ≠ 0 ∧
      (∀ i j : Fin n, i ≠ j → (Ψ (singleSubSingle i j (1 : K))).val =
        c • (singleSubSingle i j (1 : K)).val) ∧
      (∀ i j : Fin n, i ≠ j → α i j * α j i = c ^ 2) ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → α i j * α j k = c * α i k) := by
  have exists_third : ∀ a b : Fin n, ∃ k : Fin n, a ≠ k ∧ b ≠ k := fun a b ↦ by
    have hcard : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hne : ({a, b} : Finset (Fin n))ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨k, hk⟩ := hne
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, Ne.symm hk.1, Ne.symm hk.2⟩
  have hpair : ∀ i j : Fin n, i ≠ j →
      ∃ c_ij : K, c_ij ≠ 0 ∧
        (Ψ (singleSubSingle i j (1 : K))).val = c_ij • (singleSubSingle i j (1 : K)).val ∧
        α i j * α j i = c_ij ^ 2 := fun i j hij ↦ by
    obtain ⟨k, hik, hjk⟩ := exists_third i j
    obtain ⟨c_ij, μ, hc_ne, _, hc_eq, hαij, hαji, hμi, hμj⟩ :=
      sl_diag_triple Ψ hΨ_col hΨ_row α hα_ne hα_eq hij hik hjk
    refine ⟨c_ij, hc_ne, hc_eq, ?_⟩
    rw [hαij, hαji]
    calc (μ * α i k * α k j) * (μ * α j k * α k i)
        = (μ * α i k * α k i) * (μ * α j k * α k j) := by ring
    _ = c_ij ^ 2 := by rw [← hμi, ← hμj, sq]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨c, hc_ne, hc₀₁_eq, _⟩ := hpair i₀ i₁ hi₀₁
  have hconst_triple : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      ∀ c_ij c_jk c_ik : K,
        (Ψ (singleSubSingle i j (1 : K))).val = c_ij • (singleSubSingle i j (1 : K)).val →
        (Ψ (singleSubSingle j k (1 : K))).val = c_jk • (singleSubSingle j k (1 : K)).val →
        (Ψ (singleSubSingle i k (1 : K))).val = c_ik • (singleSubSingle i k (1 : K)).val →
        c_ij = c_ik ∧ c_jk = c_ik := by
    intro i j k hij hik hjk c_ij c_jk c_ik h1 h2 h3
    have hsum : Ψ (singleSubSingle i j (1 : K)) + Ψ (singleSubSingle j k 1) =
        Ψ (singleSubSingle i k 1) := by
      rw [← map_add, singleSubSingle_add_singleSubSingle]
    have hmat : c_ij • (singleSubSingle i j (1 : K)).val +
        c_jk • (singleSubSingle j k (1 : K)).val = c_ik • (singleSubSingle i k (1 : K)).val := by
      rw [← h1, ← h2, ← h3]; exact congrArg Subtype.val hsum
    have hi_eval : c_ij = c_ik := by
      simpa [val_singleSubSingle, hij.symm, hik.symm] using congrFun (congrFun hmat i) i
    have hk_eval : -c_jk = -c_ik := by
      simpa [val_singleSubSingle, hik, hjk] using congrFun (congrFun hmat k) k
    exact ⟨hi_eval, neg_inj.mp hk_eval⟩
  have hconst_zero_left : ∀ j : Fin n, j ≠ i₀ →
      (Ψ (singleSubSingle i₀ j (1 : K))).val = c • (singleSubSingle i₀ j (1 : K)).val := by
    intro j hj0
    by_cases hj1 : j = i₁
    · subst hj1; exact hc₀₁_eq
    · obtain ⟨c_0j, _, h0j_eq, _⟩ := hpair i₀ j hj0.symm
      obtain ⟨c_1j, _, h1j_eq, _⟩ := hpair i₁ j (Ne.symm hj1)
      have ⟨hce, _⟩ := hconst_triple i₀ i₁ j hi₀₁ hj0.symm (Ne.symm hj1) c c_1j c_0j
        hc₀₁_eq h1j_eq h0j_eq
      rwa [hce]
  have hconst_all : ∀ i j : Fin n, i ≠ j →
      (Ψ (singleSubSingle i j (1 : K))).val = c • (singleSubSingle i j (1 : K)).val := by
    intro i j hij
    by_cases hi0 : i = i₀
    · subst hi0; exact hconst_zero_left j hij.symm
    · by_cases hj0 : j = i₀
      · subst hj0
        have hneg : singleSubSingle i i₀ (1 : K) = -singleSubSingle i₀ i 1 := by
          apply Subtype.ext
          change (singleSubSingle i i₀ (1 : K)).val = -(singleSubSingle i₀ i (1 : K)).val
          simp [val_singleSubSingle]
        rw [hneg, map_neg]
        change -(Ψ (singleSubSingle i₀ i (1 : K))).val = c • -(singleSubSingle i₀ i (1 : K)).val
        rw [hconst_zero_left i hi0, smul_neg]
      · obtain ⟨c_ij, _, hij_eq, _⟩ := hpair i j hij
        have ⟨_, hce⟩ := hconst_triple i₀ i j (Ne.symm hi0) (Ne.symm hj0) hij c c_ij c
          (hconst_zero_left i hi0) hij_eq (hconst_zero_left j hj0)
        rwa [hce] at hij_eq
  have hsq_all : ∀ i j : Fin n, i ≠ j → α i j * α j i = c ^ 2 := fun i j hij ↦ by
    obtain ⟨c_ij, _, hij_eq, hsq⟩ := hpair i j hij
    have hc_eq : c_ij = c := by
      have hev := congrFun (congrFun (hij_eq.symm.trans (hconst_all i j hij)) i) i
      simpa [val_singleSubSingle, Matrix.single_apply, hij, hij.symm] using hev
    rwa [hc_eq] at hsq
  have hcocycle : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → α i j * α j k = c * α i k := by
    intro i j k hij hik hjk
    obtain ⟨c_ik, μ, _, _, hik_eq, hαik, _, hμi, _⟩ :=
      sl_diag_triple Ψ hΨ_col hΨ_row α hα_ne hα_eq hik hij hjk.symm
    have hc_eq : c_ik = c := by
      have hev := congrFun (congrFun (hik_eq.symm.trans (hconst_all i k hik)) i) i
      simpa [val_singleSubSingle, Matrix.single_apply, hik, hik.symm] using hev
    rw [hc_eq] at hμi
    have hμc : μ * c ^ 2 = c := by
      rw [← hsq_all i j hij, show μ * (α i j * α j i) = μ * α i j * α j i by ring, ← hμi]
    have hμ_inv : μ = c⁻¹ := by
      calc μ = (μ * c ^ 2) * c⁻¹ ^ 2 := by rw [mul_assoc, sq, sq]; field_simp [hc_ne]
      _ = c * c⁻¹ ^ 2 := by rw [hμc]
      _ = c⁻¹ := by rw [sq]; field_simp [hc_ne]
    rw [hμ_inv] at hαik
    calc α i j * α j k = c * (c⁻¹ * α i j * α j k) := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    _ = c * α i k := by rw [← hαik]
  exact ⟨c, hc_ne, hconst_all, hsq_all, hcocycle⟩

private lemma sl_eq_sum_generators {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (x : sl (Fin n) K) :
    let i₀ : Fin n := ⟨0, by omega⟩
    x = (∑ i : Fin n, ∑ j : Fin n, if h : i = j then 0 else x.val i j • single i j h 1) +
      ∑ i : Fin n, x.val i i • singleSubSingle i i₀ 1 := by
  intro i₀; apply Subtype.ext; ext r s
  have htr : Matrix.trace x.val = 0 := x.property
  have hcoe :
      ((∑ i : Fin n, ∑ j : Fin n, if h : i = j then (0 : sl (Fin n) K) else
          x.val i j • single i j h 1) +
        ∑ i : Fin n, x.val i i • singleSubSingle i i₀ 1).val =
      (∑ i : Fin n, ∑ j : Fin n, if h : i = j then (0 : Matrix (Fin n) (Fin n) K) else
          x.val i j • Matrix.single i j 1) +
        ∑ i : Fin n, x.val i i • (Matrix.single i i 1 - Matrix.single i₀ i₀ 1) := by
    simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      val_singleSubSingle]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [val_single]
  rw [hcoe, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  have hterm1 (i j : Fin n) :
      (if h : i = j then (0 : Matrix (Fin n) (Fin n) K) else x.val i j • Matrix.single i j 1) r s =
        if i = r ∧ j = s ∧ i ≠ j then x.val r s else 0 := by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceDIte, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases h : i = r ∧ j = s
      · rcases h with ⟨rfl, rfl⟩; simp [hij]
      · have h' : ¬ (i = r ∧ j = s ∧ i ≠ j) := fun ⟨a, b, _⟩ ↦ h ⟨a, b⟩
        simp [h, h']
  have hsum1 :
      (∑ i : Fin n, (∑ j : Fin n, if h : i = j then (0 : Matrix (Fin n) (Fin n) K) else
          x.val i j • Matrix.single i j 1) r s) = if r = s then 0 else x.val r s := by
    simp_rw [Matrix.sum_apply, hterm1]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · by_cases hrs : r = s <;> simp [hrs]
      · intro j _ hjs; simp [hjs]
      · simp
    · intro i _ hir; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hir]
    · simp
  have hsum2 :
      (∑ i : Fin n, ((x.val i i • (Matrix.single i i (1 : K) - Matrix.single i₀ i₀ 1) :
          Matrix (Fin n) (Fin n) K) r s)) =
        if r = s then x.val r r else 0 := by
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs; simp only [and_self, ↓reduceIte]
      by_cases hr0 : r = i₀
      · rw [hr0]; simp only [↓reduceIte]
        have hterm : ∀ i : Fin n, x.val i i * ((if i = i₀ then (1 : K) else 0) - 1) =
            (if i = i₀ then x.val i i else 0) - x.val i i := fun i ↦ by split_ifs <;> ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte]
        have htr' : ∑ i : Fin n, x.val i i = 0 := htr
        rw [htr', sub_zero]
      · simp only [Ne.symm hr0, ↓reduceIte, sub_zero]
        rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hbr; simp [hbr]
        · simp
    · simp only [hrs, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : ¬ (i = r ∧ i = s) := fun ⟨h1, h2⟩ ↦ hrs (h1.symm.trans h2)
      have h2 : ¬ (i₀ = r ∧ i₀ = s) := fun ⟨h1, h2⟩ ↦ hrs (h1.symm.trans h2)
      simp [h1, h2]
  rw [hsum1, hsum2]; split_ifs with hrs <;> simp_all

private lemma diagonal_mul_single_mul_diagonal {K : Type*} [CommRing K] {n : ℕ}
    (d e : Fin n → K) (i j : Fin n) :
    Matrix.diagonal d * Matrix.single i j (1 : K) * Matrix.diagonal e =
      (d i * e j) • Matrix.single i j 1 := by
  ext r s
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

private theorem semrl_squareZero_preserver_sl_of_preserves_col_row {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 3 ≤ n) (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hCol : ∀ u : Fin n → K, u ≠ 0 → ∃ u' : Fin n → K, u' ≠ 0 ∧
      (colSlSubmodule K u).map Φ.toLinearMap = colSlSubmodule K u')
    (hRow : ∀ v : Fin n → K, v ≠ 0 → ∃ v' : Fin n → K, v' ≠ 0 ∧
      (rowSlSubmodule K v).map Φ.toLinearMap = rowSlSubmodule K v') :
    ∃ (c : K) (a : Matrix.GeneralLinearGroup (Fin n) K), c ≠ 0 ∧
      ∀ x : sl (Fin n) K, (Φ x).val = c • (a.val * x.val * (a⁻¹).val) := by
  let e (i : Fin n) : Fin n → K := Pi.single i 1
  have he_ne : ∀ i : Fin n, e i ≠ 0 := fun i h ↦ by simpa [e] using congrFun h i
  choose u hu_ne hΦ_row using fun i ↦ hRow (e i) (he_ne i)
  choose v hv_ne hΦ_col using fun j ↦ hCol (e j) (he_ne j)
  have huv_ne : ∀ i : Fin n, u i ⬝ᵥ v i ≠ 0 := fun i hdot ↦ by
    have hdim0 : Module.finrank K ↥(colSlSubmodule K (v i) ⊓ rowSlSubmodule K (u i)) = 0 := by
      rw [← hΦ_col i, ← hΦ_row i, ← Submodule.map_inf _ Φ.injective, Φ.finrank_map_eq]
      exact (finrank_colSlSubmodule_inf_rowSlSubmodule (he_ne i) (he_ne i)).2 (by simp [e])
    have hdim1 := (finrank_colSlSubmodule_inf_rowSlSubmodule (hv_ne i) (hu_ne i)).1 hdot
    omega
  have huv_zero : ∀ i j : Fin n, i ≠ j → u i ⬝ᵥ v j = 0 := fun i j hij ↦ by
    have hdim1 : Module.finrank K ↥(colSlSubmodule K (v j) ⊓ rowSlSubmodule K (u i)) = 1 := by
      rw [← hΦ_col j, ← hΦ_row i, ← Submodule.map_inf _ Φ.injective, Φ.finrank_map_eq]
      exact (finrank_colSlSubmodule_inf_rowSlSubmodule (he_ne j) (he_ne i)).1 (by simp [e, hij])
    by_contra hdot
    have hdim0 := (finrank_colSlSubmodule_inf_rowSlSubmodule (hv_ne j) (hu_ne i)).2 hdot
    omega
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun r j ↦ v j r
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i r ↦ (u i ⬝ᵥ v i)⁻¹ * u i r
  have hBA : B * A = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.one_apply, B, A, Matrix.of_apply]
    have hsum : ∑ r : Fin n, (u i ⬝ᵥ v i)⁻¹ * u i r * v j r =
        (u i ⬝ᵥ v i)⁻¹ * (u i ⬝ᵥ v j) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum]; by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (huv_ne i)]
    · simp [hij, huv_zero i j hij]
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  let a : Matrix.GeneralLinearGroup (Fin n) K := ⟨A, B, hAB, hBA⟩
  let Ψ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K := Φ.trans (conjSlEquivUnit a⁻¹)
  have hΨ_col : ∀ w : Fin n → K, w ≠ 0 → ∃ z : Fin n → K, z ≠ 0 ∧
      (colSlSubmodule K w).map Ψ.toLinearMap = colSlSubmodule K z := by
    intro w hw; obtain ⟨z₀, hz₀_ne, hz₀_eq⟩ := hCol w hw
    have hmap : (colSlSubmodule K w).map Ψ.toLinearMap = colSlSubmodule K (B *ᵥ z₀) := by
      change (colSlSubmodule K w).map ((conjSlEquivUnit a⁻¹).toLinearMap.comp Φ.toLinearMap) = _
      rw [Submodule.map_comp, hz₀_eq, map_colSlSubmodule_conjSlEquivUnit a⁻¹ hz₀_ne]; rfl
    have hBz : B *ᵥ z₀ ≠ 0 := fun h ↦ hz₀_ne (by
      calc z₀ = (A * B) *ᵥ z₀ := by rw [hAB, Matrix.one_mulVec]
      _ = A *ᵥ (B *ᵥ z₀) := (Matrix.mulVec_mulVec z₀ A B).symm
      _ = 0 := by rw [h, Matrix.mulVec_zero])
    exact ⟨B *ᵥ z₀, hBz, hmap⟩
  have hΨ_row : ∀ w : Fin n → K, w ≠ 0 → ∃ z : Fin n → K, z ≠ 0 ∧
      (rowSlSubmodule K w).map Ψ.toLinearMap = rowSlSubmodule K z := by
    intro w hw; obtain ⟨z₀, hz₀_ne, hz₀_eq⟩ := hRow w hw
    have hmap : (rowSlSubmodule K w).map Ψ.toLinearMap = rowSlSubmodule K (z₀ ᵥ* A) := by
      change (rowSlSubmodule K w).map ((conjSlEquivUnit a⁻¹).toLinearMap.comp Φ.toLinearMap) = _
      rw [Submodule.map_comp, hz₀_eq, map_rowSlSubmodule_conjSlEquivUnit a⁻¹ hz₀_ne]; simp [a]
    have hzA : z₀ ᵥ* A ≠ 0 := fun h ↦ hz₀_ne (by
      calc z₀ = z₀ ᵥ* (A * B) := by rw [hAB, Matrix.vecMul_one]
      _ = (z₀ ᵥ* A) ᵥ* B := (Matrix.vecMul_vecMul z₀ A B).symm
      _ = 0 := by rw [h, Matrix.zero_vecMul])
    exact ⟨z₀ ᵥ* A, hzA, hmap⟩
  have hBv : ∀ j : Fin n, B *ᵥ v j = e j := fun j ↦ by
    ext i; have h := congrFun (congrFun hBA i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, B, A, e,
      Pi.single_apply, eq_comm] using h.symm
  have huA : ∀ i : Fin n, u i ᵥ* A = (u i ⬝ᵥ v i) • e i := fun i ↦ by
    ext j; simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, Pi.smul_apply, e,
      Pi.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Ne.symm hij, ↓reduceIte, mul_zero]; exact huv_zero i j hij
  have hΨ_single_mem : ∀ i j : Fin n, (hij : i ≠ j) →
      Ψ (single i j hij 1) ∈ colSlSubmodule K (e i) ⊓ rowSlSubmodule K (e j) := by
    intro i j hij; refine ⟨?_, ?_⟩
    · have h1 : (colSlSubmodule K (e i)).map Ψ.toLinearMap = colSlSubmodule K (e i) := by
        change (colSlSubmodule K (e i)).map
          ((conjSlEquivUnit a⁻¹).toLinearMap.comp Φ.toLinearMap) = _
        rw [Submodule.map_comp, hΦ_col i, map_colSlSubmodule_conjSlEquivUnit a⁻¹ (hv_ne i)]
        change colSlSubmodule K (B *ᵥ v i) = colSlSubmodule K (e i); rw [hBv i]
      rw [← h1]
      exact Submodule.mem_map_of_mem (mem_colSlSubmodule_iff.mpr ⟨e j, by
        rw [val_single, Matrix.single_eq_single_vecMulVec_single]⟩)
    · have h2 : (rowSlSubmodule K (e j)).map Ψ.toLinearMap = rowSlSubmodule K (e j) := by
        change (rowSlSubmodule K (e j)).map
          ((conjSlEquivUnit a⁻¹).toLinearMap.comp Φ.toLinearMap) = _
        rw [Submodule.map_comp, hΦ_row j, map_rowSlSubmodule_conjSlEquivUnit a⁻¹ (hu_ne j)]
        change rowSlSubmodule K (u j ᵥ* A) = rowSlSubmodule K (e j)
        rw [huA j, ← map_colSlSubmodule_transpose, colSlSubmodule_eq_of_smul (huv_ne j) rfl,
          map_colSlSubmodule_transpose]
      rw [← h2]
      exact Submodule.mem_map_of_mem (mem_rowSlSubmodule_iff.mpr ⟨e i, by
        rw [val_single, Matrix.single_eq_single_vecMulVec_single]⟩)
  have hα_exists : ∀ i j : Fin n, i ≠ j →
      ∃ c_ij : K, c_ij ≠ 0 ∧
        ∀ hij : i ≠ j, (Ψ (single i j hij 1)).val = c_ij • Matrix.single i j 1 := by
    intro i j hij
    obtain ⟨c_ij, hc_eq⟩ := mem_colSlSubmodule_inf_rowSlSubmodule (he_ne i) (hΨ_single_mem i j hij)
    rw [← Matrix.single_eq_single_vecMulVec_single] at hc_eq
    have hc_ne : c_ij ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul] at hc_eq
      have h0 : single i j hij (1 : K) = 0 := Ψ.injective (Subtype.ext (by simpa using hc_eq))
      simpa [val_single] using congrArg (fun m : sl (Fin n) K ↦ m.val i j) h0
    exact ⟨c_ij, hc_ne, fun _ ↦ hc_eq⟩
  let α : Fin n → Fin n → K := fun i j ↦
    if hij : i = j then 1 else Classical.choose (hα_exists i j hij)
  have hα_ne : ∀ i j : Fin n, i ≠ j → α i j ≠ 0 := fun i j hij ↦ by
    dsimp only [α]; split_ifs with h
    · exact (hij h).elim
    · exact (Classical.choose_spec (hα_exists i j hij)).1
  have hα_eq : ∀ i j (hij : i ≠ j), (Ψ (single i j hij 1)).val = α i j • Matrix.single i j 1 :=
    fun i j hij ↦ by
      dsimp only [α]; split_ifs with h
      · exact (hij h).elim
      · exact (Classical.choose_spec (hα_exists i j hij)).2 hij
  obtain ⟨c, hc_ne, hdiag, hsq, hcocycle⟩ :=
    sl_diag_and_cocycle_of_fixes_single hn Ψ hΨ_col hΨ_row α hα_ne hα_eq
  let i₀ : Fin n := ⟨0, by omega⟩
  let d : Fin n → K := fun i ↦ if i = i₀ then 1 else c⁻¹ * α i i₀
  let dInv : Fin n → K := fun i ↦ (d i)⁻¹
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [d, hi, hc_ne, hα_ne i i₀]
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal d
  let Dinv : Matrix (Fin n) (Fin n) K := Matrix.diagonal dInv
  have hDDinv : D * Dinv = 1 := by
    ext i j; by_cases hij : i = j <;> simp [D, Dinv, dInv, Matrix.one_apply, hij, hd_ne]
  have hDinvD : Dinv * D = 1 := by
    ext i j; by_cases hij : i = j <;> simp [D, Dinv, dInv, Matrix.one_apply, hij, hd_ne]
  let D_gl : Matrix.GeneralLinearGroup (Fin n) K := ⟨D, Dinv, hDDinv, hDinvD⟩
  have hconj_single : ∀ i j (hij : i ≠ j),
      (Ψ (single i j hij 1)).val = c • (D_gl.val * (single i j hij 1).val * (D_gl⁻¹).val) := by
    intro i j hij; rw [hα_eq i j hij]
    change _ = c • (D * (single i j hij (1 : K)).val * Dinv)
    rw [val_single, diagonal_mul_single_mul_diagonal d dInv i j, smul_smul]; congr 1
    by_cases hi0 : i = i₀
    · subst hi0; have hj0 : j ≠ i₀ := hij.symm
      have hprod : c * (d i₀ * dInv j) = c ^ 2 * (α j i₀)⁻¹ := by
        simp only [d, dInv, ↓reduceIte, hj0, one_mul, mul_inv, inv_inv, sq]; ring
      rw [hprod, ← hsq i₀ j hij, mul_assoc, mul_inv_cancel₀ (hα_ne j i₀ hj0), mul_one]
    · by_cases hj0 : j = i₀
      · subst hj0; simp only [d, dInv, hi0, ↓reduceIte, inv_one, mul_one]
        rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
      · have hprod : c * (d i * dInv j) = c * α i i₀ * (α j i₀)⁻¹ := by
          simp only [d, dInv, hi0, hj0, ↓reduceIte, mul_inv, inv_inv]; field_simp [hc_ne]
        rw [hprod, ← hcocycle i j i₀ hij hi0 hj0, mul_assoc, mul_inv_cancel₀ (hα_ne j i₀ hj0),
          mul_one]
  have hconj_diag : ∀ i : Fin n,
      (Ψ (singleSubSingle i i₀ 1)).val =
        c • (D_gl.val * (singleSubSingle i i₀ 1).val * (D_gl⁻¹).val) := by
    intro i; by_cases hi0 : i = i₀
    · subst hi0
      have h0 : singleSubSingle i₀ i₀ (1 : K) = 0 := by
        apply Subtype.ext; change (singleSubSingle i₀ i₀ (1 : K)).val =
          0; simp [val_singleSubSingle]
      simp [h0]
    · rw [hdiag i i₀ hi0]; congr 1
      change (singleSubSingle i i₀ (1 : K)).val = D * (singleSubSingle i i₀ (1 : K)).val * Dinv
      rw [val_singleSubSingle, Matrix.mul_sub, Matrix.sub_mul,
        diagonal_mul_single_mul_diagonal d dInv i i,
        diagonal_mul_single_mul_diagonal d dInv i₀ i₀]
      simp [dInv, mul_inv_cancel₀ (hd_ne i), mul_inv_cancel₀ (hd_ne i₀)]
  have hΨ_eq : ∀ x : sl (Fin n) K, (Ψ x).val = c • (D_gl.val * x.val * (D_gl⁻¹).val) := by
    intro x; have hdecomp := sl_eq_sum_generators (by omega : 1 ≤ n) x
    change _ = c • (D_gl.val * x.val * (D_gl⁻¹).val)
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    rw [map_add, map_sum, map_sum]; simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum]
    rw [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
      Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; simp only [AddSubmonoidClass.coe_finsetSum]
      rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · simp
      · rw [map_smul, SetLike.val_smul, SetLike.val_smul, hconj_single i j hij,
          Matrix.mul_smul, Matrix.smul_mul, smul_comm c (x.val i j)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, SetLike.val_smul, SetLike.val_smul, hconj_diag i,
        Matrix.mul_smul, Matrix.smul_mul, smul_comm c (x.val i i)]
  refine ⟨c, a * D_gl, hc_ne, fun x ↦ ?_⟩
  have hΦ_from_Ψ : (Φ x).val = a.val * (Ψ x).val * (a⁻¹).val := by
    change (Φ x).val = (conjSlEquivUnit a (conjSlEquivUnit a⁻¹ (Φ x))).val
    exact (congrArg Subtype.val ((conjSlEquivUnit a).apply_symm_apply (Φ x))).symm
  rw [hΦ_from_Ψ, hΨ_eq x]; simp only [Units.val_mul, mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; simp only [Matrix.mul_assoc]

/-- **Šemrl's classification of rank-one square-zero preservers on `sl (Fin n) K` (`3 ≤ n`)**:
over a field `K` of characteristic zero and `3 ≤ n`, every `K`-linear automorphism `Φ` of
`sl (Fin n) K` mapping rank-one square-zero matrices to rank-one matrices is a nonzero scalar
multiple of either matrix conjugation `x ↦ a * x * a⁻¹` or transpose conjugation
`x ↦ a * xᵀ * a⁻¹` for some `a : Matrix.GeneralLinearGroup (Fin n) K`. -/
theorem semrl_squareZero_preserver_sl_of_three_le
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 3 ≤ n)
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hrank1 : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Φ x).val.rank = 1) :
    ∃ (c : K) (a : Matrix.GeneralLinearGroup (Fin n) K), c ≠ 0 ∧
      ((∀ x : sl (Fin n) K, (Φ x).val = c • (a.val * x.val * (a⁻¹).val)) ∨
        (∀ x : sl (Fin n) K, (Φ x).val = c • (a.val * x.valᵀ * (a⁻¹).val))) := by
  rcases dichotomy_map_col_row hn Φ hrank1 with ⟨hCol, hRow⟩ | ⟨hCol, hRow⟩
  · obtain ⟨c, a, hc, hform⟩ := semrl_squareZero_preserver_sl_of_preserves_col_row hn Φ hCol hRow
    exact ⟨c, a, hc, Or.inl hform⟩
  · let Φ' : sl (Fin n) K ≃ₗ[K] sl (Fin n) K := (transposeSlEquiv K).trans Φ
    obtain ⟨c, a, hc, hform⟩ :=
      semrl_squareZero_preserver_sl_of_preserves_col_row hn Φ' hCol hRow
    refine ⟨c, a, hc, Or.inr fun x ↦ ?_⟩
    have hx := hform (transposeSlEquiv K x)
    have hΦx : Φ' (transposeSlEquiv K x) = Φ x := rfl
    rw [hΦx] at hx; exact hx

end Classification

end LieAlgebra.SpecialLinear
