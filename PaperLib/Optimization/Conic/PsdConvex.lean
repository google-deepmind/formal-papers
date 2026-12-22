module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Analysis.Matrix.SchurLoewner
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# PSD-Convex Matrix Functions, Schur Complement LMIs, and Semidefinite KKT Optimality

This module develops positive-semidefinite matrix convexity (`Matrix.IsPsdConvexOn`,
`Matrix.IsPsdConcaveOn`) in the Loewner partial order, Schur-complement LMI equivalences, and
semidefinite Karush–Kuhn–Tucker (KKT) optimality conditions under Slater's condition.

## References

* Brayan M. Shali, Henk J. van Waarde, *Kernel-based identification of nonlinear
  port-Hamiltonian systems*, arXiv:2606.12163 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set
open scoped Matrix MatrixOrder Topology

private lemma tendsto_slope_fderiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {A : E → F} {DA : E →L[ℝ] F} {x₀ : E} (hDA : HasFDerivAt A DA x₀) (d : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (A (x₀ + t • d) - A x₀)) (𝓝[≠] 0) (𝓝 (DA d)) := by
  simpa only [inv_inv] using hDA.lim d tendsto_norm_inv_nhdsNE_zero_atTop

namespace Matrix

/-! ### 1. PSD-Convex and PSD-Concave Matrix Functions -/

section PsdConvexDefs

variable {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- A matrix-valued map `A : E → Matrix ι ι ℝ` is *PSD-convex* on `s : Set E` if `A x` is
symmetric for every `x ∈ s` and `A (a • x + b • y) ≤ a • A x + b • A y` in the Loewner partial
order for all `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`. -/
def IsPsdConvexOn (s : Set E) (A : E → Matrix ι ι ℝ) : Prop :=
  (∀ x ∈ s, (A x).IsSymm) ∧
    ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      A (a • x + b • y) ≤ a • A x + b • A y

/-- Characterization of `Matrix.IsPsdConvexOn`. -/
@[simp, grind =] lemma isPsdConvexOn_iff {s : Set E} {A : E → Matrix ι ι ℝ} :
    IsPsdConvexOn s A ↔ (∀ x ∈ s, (A x).IsSymm) ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        A (a • x + b • y) ≤ a • A x + b • A y := Iff.rfl

/-- Definitional equality for `Matrix.IsPsdConvexOn`. -/
lemma isPsdConvexOn_def (s : Set E) (A : E → Matrix ι ι ℝ) :
    IsPsdConvexOn s A = ((∀ x ∈ s, (A x).IsSymm) ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        A (a • x + b • y) ≤ a • A x + b • A y) := propext isPsdConvexOn_iff

/-- A matrix-valued map `A : E → Matrix ι ι ℝ` is *PSD-concave* on `s : Set E` if `-A` is
PSD-convex on `s`. -/
def IsPsdConcaveOn (s : Set E) (A : E → Matrix ι ι ℝ) : Prop := IsPsdConvexOn s (-A)

/-- `IsPsdConcaveOn s A` holds if and only if `IsPsdConvexOn s (-A)`. -/
theorem isPsdConcaveOn_iff_isPsdConvexOn_neg {s : Set E} {A : E → Matrix ι ι ℝ} :
    IsPsdConcaveOn s A ↔ IsPsdConvexOn s (-A) := Iff.rfl

/-- Definitional equality for `Matrix.IsPsdConcaveOn`. -/
lemma isPsdConcaveOn_def (s : Set E) (A : E → Matrix ι ι ℝ) :
    IsPsdConcaveOn s A = IsPsdConvexOn s (-A) := propext isPsdConcaveOn_iff_isPsdConvexOn_neg

private lemma neg_le_neg_iff_matrix {A B : Matrix ι ι ℝ} : -A ≤ -B ↔ B ≤ A := by
  simp only [Matrix.le_iff, sub_neg_eq_add, neg_add_eq_sub]

/-- Characterization of `Matrix.IsPsdConcaveOn` via reversed Loewner convex combinations. -/
@[simp, grind =] lemma isPsdConcaveOn_iff {s : Set E} {A : E → Matrix ι ι ℝ} :
    IsPsdConcaveOn s A ↔ (∀ x ∈ s, (A x).IsSymm) ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • A x + b • A y ≤ A (a • x + b • y) := by
  rw [isPsdConcaveOn_iff_isPsdConvexOn_neg, isPsdConvexOn_iff]
  refine and_congr (forall₂_congr fun _ _ ↦ isSymm_neg_iff) ?_
  refine forall₅_congr fun x _ y _ a ↦ forall₄_congr fun b _ _ _ ↦ ?_
  simp only [Pi.neg_apply, smul_neg, ← neg_add, neg_le_neg_iff_matrix]

/-- Values of a PSD-convex map on `s` are symmetric matrices. -/
theorem IsPsdConvexOn.isSymm {s : Set E} {A : E → Matrix ι ι ℝ}
    (hA : IsPsdConvexOn s A) {x : E} (hx : x ∈ s) : (A x).IsSymm := hA.1 x hx

/-- Loewner convex combination inequality for `Matrix.IsPsdConvexOn`. -/
theorem IsPsdConvexOn.le_combo {s : Set E} {A : E → Matrix ι ι ℝ}
    (hA : IsPsdConvexOn s A) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    A (a • x + b • y) ≤ a • A x + b • A y := hA.2 x hx y hy a b ha hb hab

/-- Restriction of a PSD-convex map to `s ⊆ t` remains PSD-convex. -/
theorem IsPsdConvexOn.subset {s t : Set E} {A : E → Matrix ι ι ℝ}
    (hA : IsPsdConvexOn t A) (hst : s ⊆ t) : IsPsdConvexOn s A :=
  ⟨fun _ hx ↦ hA.isSymm (hst hx),
    fun _ hx _ hy _ _ ha hb hab ↦ hA.le_combo (hst hx) (hst hy) ha hb hab⟩

/-- Congruence on a convex set `s` preserves `Matrix.IsPsdConvexOn`. -/
theorem IsPsdConvexOn.congr {s : Set E} {A B : E → Matrix ι ι ℝ}
    (hA : IsPsdConvexOn s A) (hAB : EqOn A B s) (hs : Convex ℝ s) : IsPsdConvexOn s B :=
  ⟨fun _ hx ↦ (hAB hx) ▸ hA.isSymm hx, fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [← hAB hx, ← hAB hy, ← hAB (hs hx hy ha hb hab)]; exact hA.le_combo hx hy ha hb hab⟩

/-- Negating a PSD-convex map gives a PSD-concave map. -/
theorem IsPsdConvexOn.neg {s : Set E} {A : E → Matrix ι ι ℝ}
    (hA : IsPsdConvexOn s A) : IsPsdConcaveOn s (-A) := by
  simpa only [isPsdConcaveOn_iff_isPsdConvexOn_neg, neg_neg] using hA

/-- Negating a PSD-concave map gives a PSD-convex map. -/
theorem IsPsdConcaveOn.neg {s : Set E} {A : E → Matrix ι ι ℝ}
    (hA : IsPsdConcaveOn s A) : IsPsdConvexOn s (-A) := hA

end PsdConvexDefs

section PsdConvexOps

private lemma smul_le_smul_of_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix ι ι ℝ} (hab : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hab).smul hc

private lemma sum_mapDomain_bilin {α₁ α₂ β : Type*} (f₁ : α₁ → β) (f₂ : α₂ → β)
    (u : α₁ →₀ ℝ) (v : α₂ →₀ ℝ) (K : β → β → ℝ) :
    (u.mapDomain f₁).sum (fun i a ↦ (v.mapDomain f₂).sum fun j b ↦ star a * K i j * b) =
      u.sum fun i a ↦ v.sum fun j b ↦ star a * K (f₁ i) (f₂ j) * b := by
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp only [star_add, add_mul, Finsupp.sum_add])]
  exact Finsupp.sum_congr fun i _ ↦
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

private lemma posSemidef_fromBlocks_diag {ι₁ ι₂ : Type*} {M : Matrix ι₁ ι₁ ℝ}
    {N : Matrix ι₂ ι₂ ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (fromBlocks M 0 0 N).PosSemidef := by
  refine ⟨IsHermitian.fromBlocks hM.1 conjTranspose_zero hN.1, fun x ↦ ?_⟩
  let x₁ : ι₁ →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let x₂ : ι₂ →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have hx_eq : x = x₁.mapDomain Sum.inl + x₂.mapDomain Sum.inr := by
    ext (i | j) <;> simp [x₁, x₂, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  have hadd_r : ∀ u v₁ v₂ : ι₁ ⊕ ι₂ →₀ ℝ,
      u.sum (fun i a ↦ (v₁ + v₂).sum fun j b ↦ star a * (fromBlocks M 0 0 N) i j * b) =
        u.sum (fun i a ↦ v₁.sum fun j b ↦ star a * (fromBlocks M 0 0 N) i j * b) +
        u.sum (fun i a ↦ v₂.sum fun j b ↦ star a * (fromBlocks M 0 0 N) i j * b) :=
    fun u v₁ v₂ ↦ by
      rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ ↦
        Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by ring
  conv_rhs => rw [hx_eq]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ _ _ ↦ by simp only [star_add, add_mul, Finsupp.sum_add]),
    hadd_r, hadd_r,
    sum_mapDomain_bilin Sum.inl Sum.inl x₁ x₁ (fromBlocks M 0 0 N),
    sum_mapDomain_bilin Sum.inl Sum.inr x₁ x₂ (fromBlocks M 0 0 N),
    sum_mapDomain_bilin Sum.inr Sum.inl x₂ x₁ (fromBlocks M 0 0 N),
    sum_mapDomain_bilin Sum.inr Sum.inr x₂ x₂ (fromBlocks M 0 0 N)]
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero,
    add_zero, zero_add]
  exact add_nonneg (hM.2 x₁) (hN.2 x₂)

section DotProductEquiv

variable {E ι : Type*} [AddCommMonoid E] [SMul ℝ E] [Fintype ι]

/-- On a convex domain `s`, `A : E → Matrix ι ι ℝ` is PSD-convex iff every `A x` (`x ∈ s`) is
symmetric and every scalar quadratic form `x ↦ v ⬝ᵥ (A x *ᵥ v)` is convex on `s`. -/
theorem isPsdConvexOn_iff_forall_dotProduct {s : Set E} {A : E → Matrix ι ι ℝ} (hs : Convex ℝ s) :
    IsPsdConvexOn s A ↔
      (∀ x ∈ s, (A x).IsSymm) ∧ ∀ v : ι → ℝ, ConvexOn ℝ s (fun x ↦ v ⬝ᵥ (A x *ᵥ v)) := by
  refine ⟨fun hA ↦ ⟨hA.1, fun v ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩,
    fun ⟨hSymm, hconv⟩ ↦ ⟨hSymm, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · have hq := (Matrix.le_iff.mp (hA.le_combo hx hy ha hb hab)).dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hq ⊢; linarith
  · rw [Matrix.le_iff]
    have hHerm : (a • A x + b • A y - A (a • x + b • y)).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr <|
        ((hSymm x hx).smul a).add ((hSymm y hy).smul b) |>.sub (hSymm _ (hs hx hy ha hb hab))
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    have hq := (hconv v).2 hx hy ha hb hab
    simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hq ⊢; linarith

/-- On a convex domain `s`, `A : E → Matrix ι ι ℝ` is PSD-concave iff every `A x` (`x ∈ s`) is
symmetric and every scalar quadratic form `x ↦ v ⬝ᵥ (A x *ᵥ v)` is concave on `s`. -/
theorem isPsdConcaveOn_iff_forall_dotProduct {s : Set E} {A : E → Matrix ι ι ℝ} (hs : Convex ℝ s) :
    IsPsdConcaveOn s A ↔
      (∀ x ∈ s, (A x).IsSymm) ∧ ∀ v : ι → ℝ, ConcaveOn ℝ s (fun x ↦ v ⬝ᵥ (A x *ᵥ v)) := by
  rw [isPsdConcaveOn_iff_isPsdConvexOn_neg, isPsdConvexOn_iff_forall_dotProduct hs]
  refine and_congr (forall₂_congr fun _ _ ↦ isSymm_neg_iff) (forall_congr' fun v ↦ ?_)
  simp only [Pi.neg_apply, neg_mulVec, dotProduct_neg]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun x hx y hy a b ha hb hab ↦ by
      have := h hx hy ha hb hab; simp only [smul_eq_mul] at this ⊢; linarith⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun x hx y hy a b ha hb hab ↦ by
      have := h hx hy ha hb hab; simp only [smul_eq_mul] at this ⊢; linarith⟩⟩

end DotProductEquiv

section AlgebraicOps

variable {E ι : Type*} [AddCommMonoid E] [SMul ℝ E] {s : Set E}

/-- Sum of two PSD-convex matrix functions is PSD-convex. -/
theorem IsPsdConvexOn.add {A B : E → Matrix ι ι ℝ}
    (hA : IsPsdConvexOn s A) (hB : IsPsdConvexOn s B) : IsPsdConvexOn s (A + B) := by
  refine ⟨fun x hx ↦ (hA.isSymm hx).add (hB.isSymm hx), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, smul_add]; rw [add_add_add_comm]
  exact add_le_add (hA.le_combo hx hy ha hb hab) (hB.le_combo hx hy ha hb hab)

/-- Finite sum of PSD-convex matrix functions is PSD-convex. -/
theorem isPsdConvexOn_sum {κ : Type*} (t : Finset κ) {F : κ → E → Matrix ι ι ℝ}
    (hF : ∀ k ∈ t, IsPsdConvexOn s (F k)) : IsPsdConvexOn s (fun x ↦ ∑ k ∈ t, F k x) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨fun _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  | insert a t hat ih =>
    rw [show (fun x ↦ ∑ k ∈ insert a t, F k x) = F a + fun x ↦ ∑ k ∈ t, F k x by
      ext x i j; simp [Finset.sum_insert hat]]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

/-- Dot-notation finite sum form for `Matrix.IsPsdConvexOn`. -/
theorem IsPsdConvexOn.sum {κ : Type*} {t : Finset κ} {F : κ → E → Matrix ι ι ℝ}
    (hF : ∀ k ∈ t, IsPsdConvexOn s (F k)) : IsPsdConvexOn s (fun x ↦ ∑ k ∈ t, F k x) :=
  isPsdConvexOn_sum t hF

/-- Nonnegative scalar multiple of a PSD-convex matrix function is PSD-convex. -/
theorem IsPsdConvexOn.smul_nonneg {A : E → Matrix ι ι ℝ}
    (hA : IsPsdConvexOn s A) {c : ℝ} (hc : 0 ≤ c) : IsPsdConvexOn s (c • A) := by
  refine ⟨fun x hx ↦ (hA.isSymm hx).smul c, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Pi.smul_apply]; rw [← smul_comm c a (A x), ← smul_comm c b (A y), ← smul_add]
  exact smul_le_smul_of_nonneg hc (hA.le_combo hx hy ha hb hab)

/-- A constant symmetric matrix function is PSD-convex on any set `s`. -/
theorem isPsdConvexOn_const {C : Matrix ι ι ℝ} (hC : C.IsSymm) (s : Set E) :
    IsPsdConvexOn s (fun _ ↦ C) :=
  ⟨fun _ _ ↦ hC, fun _ _ _ _ a b _ _ hab ↦ by rw [← add_smul, hab, one_smul]⟩

/-- Concatenating two PSD-convex maps along block diagonals gives a PSD-convex block map. -/
theorem isPsdConvexOn_fromBlocks_diag {ι₁ ι₂ : Type*}
    {A : E → Matrix ι₁ ι₁ ℝ} {B : E → Matrix ι₂ ι₂ ℝ}
    (hA : IsPsdConvexOn s A) (hB : IsPsdConvexOn s B) :
    IsPsdConvexOn s (fun x ↦ fromBlocks (A x) 0 0 (B x)) := by
  refine ⟨fun _ hx ↦ IsSymm.fromBlocks (hA.isSymm hx) transpose_zero (hB.isSymm hx),
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Matrix.le_iff]; dsimp only
  rw [show a • fromBlocks (A x) 0 0 (B x) + b • fromBlocks (A y) 0 0 (B y) -
      fromBlocks (A (a • x + b • y)) 0 0 (B (a • x + b • y)) =
      fromBlocks (a • A x + b • A y - A (a • x + b • y)) 0 0
        (a • B x + b • B y - B (a • x + b • y)) by ext (i | i) (j | j) <;> simp]
  exact posSemidef_fromBlocks_diag (Matrix.le_iff.mp (hA.le_combo hx hy ha hb hab))
    (Matrix.le_iff.mp (hB.le_combo hx hy ha hb hab))

end AlgebraicOps

section AffineMaps

variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Precomposition of a PSD-convex matrix map with an affine map `g : F →ᵃ[ℝ] E` is PSD-convex
on `g ⁻¹' s`. -/
theorem IsPsdConvexOn.comp_affineMap {s : Set E} {A : E → Matrix ι ι ℝ}
    (hA : IsPsdConvexOn s A) (g : F →ᵃ[ℝ] E) : IsPsdConvexOn (g ⁻¹' s) (A ∘ g) := by
  refine ⟨fun _ hx ↦ hA.isSymm hx, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
  have hg := g.apply_lineMap x y (1 - a)
  simp only [AffineMap.lineMap_apply_module, sub_sub_cancel] at hg
  rw [Function.comp_apply, hg]; exact hA.le_combo hx hy ha hb hab

/-- Any affine map `A : E →ᵃ[ℝ] Matrix ι ι ℝ` symmetric on `s` is PSD-convex on `s`. -/
theorem isPsdConvexOn_affineMap (s : Set E) (A : E →ᵃ[ℝ] Matrix ι ι ℝ)
    (hA : ∀ x ∈ s, (A x).IsSymm) : IsPsdConvexOn s A := by
  refine ⟨hA, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
  have h1 := A.apply_lineMap x y (1 - a)
  simp only [AffineMap.lineMap_apply_module, sub_sub_cancel] at h1; rw [h1]

end AffineMaps

/-- An affine matrix function `x ↦ C + L x` with symmetric constant term `C` and symmetric-valued
linear part `L` on `s` is PSD-convex on `s`. -/
theorem isPsdConvexOn_affine {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Set E) {C : Matrix ι ι ℝ} (hC : C.IsSymm)
    {L : E →ₗ[ℝ] Matrix ι ι ℝ} (hL : ∀ x ∈ s, (L x).IsSymm) :
    IsPsdConvexOn s (fun x ↦ C + L x) := by
  refine ⟨fun x hx ↦ hC.add (hL x hx), fun x _ y _ a b _ _ hab ↦ ?_⟩
  dsimp only; rw [map_add, map_smul, map_smul, smul_add, smul_add, ← add_add_add_comm,
    ← add_smul, hab, one_smul]

end PsdConvexOps

/-! ### 2. Quadratic Matrix Convexity -/

/-- The matrix quadratic map `X ↦ Xᵀ * X` on `Matrix m n ℝ` is PSD-convex on `Set.univ`. -/
theorem isPsdConvexOn_transpose_mul_self {m n : Type*} [Fintype m] [Finite n] :
    IsPsdConvexOn (Set.univ : Set (Matrix m n ℝ)) (fun X ↦ Xᵀ * X) := by
  refine ⟨fun X _ ↦ by dsimp only; rw [IsSymm, transpose_mul, transpose_transpose],
    fun X _ Y _ a b ha hb hab ↦ ?_⟩
  rw [Matrix.le_iff]; dsimp only
  have hident : a • (Xᵀ * X) + b • (Yᵀ * Y) - (a • X + b • Y)ᵀ * (a • X + b • Y) =
      (a * b) • ((X - Y)ᵀ * (X - Y)) := by
    have ha_sq : a - a * a = a * b := by nlinarith
    have hb_sq : b - b * b = a * b := by nlinarith
    rw [transpose_add, transpose_smul, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      smul_smul, smul_smul, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      smul_sub, smul_sub, smul_sub]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hmul_ab : a * b = b * a := mul_comm a b
    linear_combination ((Xᵀ * X) i j) * ha_sq + ((Yᵀ * Y) i j) * hb_sq - ((Yᵀ * X) i j) * hmul_ab
  rw [hident]
  have hsq : ((X - Y)ᵀ * (X - Y)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (X - Y)
  exact hsq.smul (mul_nonneg ha hb)

/-- The bilinear difference quadratic map `(X, Y) ↦ (X - Y)ᵀ * (X - Y)` on
`Matrix m n ℝ × Matrix m n ℝ` is PSD-convex on `Set.univ`. -/
theorem isPsdConvexOn_sub_transpose_mul_sub {m n : Type*} [Fintype m] [Finite n] :
    IsPsdConvexOn (Set.univ : Set (Matrix m n ℝ × Matrix m n ℝ))
      (fun p ↦ (p.1 - p.2)ᵀ * (p.1 - p.2)) := by
  let g : (Matrix m n ℝ × Matrix m n ℝ) →ᵃ[ℝ] Matrix m n ℝ :=
    (LinearMap.fst ℝ (Matrix m n ℝ) (Matrix m n ℝ) -
      LinearMap.snd ℝ (Matrix m n ℝ) (Matrix m n ℝ)).toAffineMap
  simpa only [Function.comp_def, g, LinearMap.coe_toAffineMap, LinearMap.sub_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, preimage_univ] using
    IsPsdConvexOn.comp_affineMap (isPsdConvexOn_transpose_mul_self (m := m) (n := n)) g

/-! ### 3. First-Order Linearization Underestimation -/

section Linearization

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `A : E → Matrix ι ι ℝ` is PSD-convex on `Set.univ` and Fréchet differentiable at `x₀`
with derivative `DA`, then `DA d` is symmetric for every direction `d : E`. -/
theorem IsPsdConvexOn.isSymm_fderiv {A : E → Matrix ι ι ℝ} {DA : E →L[ℝ] Matrix ι ι ℝ} {x₀ : E}
    (hA : IsPsdConvexOn Set.univ A) (hDA : HasFDerivAt A DA x₀) (d : E) : (DA d).IsSymm := by
  have htend := tendsto_slope_fderiv hDA d
  have hcontT : Continuous (Matrix.transpose : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply j i
  have htendT : Tendsto (fun t : ℝ ↦ (t⁻¹ • (A (x₀ + t • d) - A x₀))ᵀ) (𝓝[≠] 0) (𝓝 (DA d)ᵀ) :=
    (hcontT.tendsto (DA d)).comp htend
  rw [show (fun t : ℝ ↦ (t⁻¹ • (A (x₀ + t • d) - A x₀))ᵀ) =
      fun t : ℝ ↦ t⁻¹ • (A (x₀ + t • d) - A x₀) from funext fun t ↦
        (((hA.isSymm (mem_univ _)).sub (hA.isSymm (mem_univ _))).smul t⁻¹).eq] at htendT
  exact tendsto_nhds_unique htendT htend

/-- **First-order PSD-convex underestimation**: if `A : E → Matrix ι ι ℝ` is PSD-convex on
`Set.univ` and `HasFDerivAt A DA x₀`, then `A x₀ + DA (x - x₀) ≤ A x` in the Loewner order for
every `x : E`. -/
theorem IsPsdConvexOn.add_fderiv_sub_le {A : E → Matrix ι ι ℝ} {DA : E →L[ℝ] Matrix ι ι ℝ}
    {x₀ : E} (hA : IsPsdConvexOn Set.univ A) (hDA : HasFDerivAt A DA x₀) (x : E) :
    A x₀ + DA (x - x₀) ≤ A x := by
  have htend := (tendsto_slope_fderiv hDA (x - x₀)).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ (mem_Ioi.mp ht).ne')
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (A (x₀ + t • (x - x₀)) - A x₀) ≤ A x - A x₀ := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hconv := hA.le_combo (mem_univ x₀) (mem_univ x) (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    rw [← show x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x by module] at hconv
    have hsub : A (x₀ + t • (x - x₀)) - A x₀ ≤ t • (A x - A x₀) := by
      rw [← show (1 - t) • A x₀ + t • A x - A x₀ = t • (A x - A x₀) by module]
      exact sub_le_sub_right hconv (A x₀)
    have hdiv := smul_le_smul_of_nonneg (inv_nonneg.mpr ht.1.le) hsub
    rwa [smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul] at hdiv
  have hle : DA (x - x₀) ≤ A x - A x₀ := le_of_tendsto htend hbound
  rw [Matrix.le_iff] at hle ⊢
  rwa [show A x - (A x₀ + DA (x - x₀)) = A x - A x₀ - DA (x - x₀) by abel]

/-- Combined symmetry and first-order underestimation for a differentiable PSD-convex matrix map
on `Set.univ`. -/
theorem IsPsdConvexOn.isSymm_and_le_of_hasFDerivAt {A : E → Matrix ι ι ℝ}
    {DA : E →L[ℝ] Matrix ι ι ℝ} {x₀ : E} (hA : IsPsdConvexOn Set.univ A)
    (hDA : HasFDerivAt A DA x₀) :
    (∀ d : E, (DA d).IsSymm) ∧ ∀ x : E, A x₀ + DA (x - x₀) ≤ A x :=
  ⟨hA.isSymm_fderiv hDA, hA.add_fderiv_sub_le hDA⟩

end Linearization

/-! ### 4. Schur Complement LMI Equivalences -/

private lemma fin_one_scalar_posDef {p : ℝ} (hp : 0 < p) :
    (Matrix.of (fun _ _ : Fin 1 ↦ p)).PosDef := by
  rw [show (Matrix.of (fun _ _ : Fin 1 ↦ p)) = p • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
    ext i j; fin_cases i; fin_cases j; simp]
  exact Matrix.PosDef.one.smul hp

private lemma fin_one_scalar_inv {p : ℝ} (hp : p ≠ 0) :
    (Matrix.of (fun _ _ : Fin 1 ↦ p))⁻¹ = p⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [hp])

private lemma schurComplement_scalar_one {n : Type*} [DecidableEq n] {p : ℝ} (hp : p ≠ 0)
    (r : n → ℝ) :
    schurComplement (p • (1 : Matrix n n ℝ)) (replicateCol (Fin 1) r)
        (Matrix.of fun _ _ : Fin 1 ↦ p) = p • (1 : Matrix n n ℝ) - p⁻¹ • vecMulVec r r := by
  rw [schurComplement_eq_sub_transpose, fin_one_scalar_inv hp, transpose_replicateCol]
  congr 1; ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, replicateCol_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, smul_eq_mul, replicateRow_apply, vecMulVec_apply]; ring

private lemma dotProduct_schurComplement_scalar_one {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (r x : n → ℝ) :
    star x ⬝ᵥ ((p • (1 : Matrix n n ℝ) - p⁻¹ • vecMulVec r r) *ᵥ x) =
      p * (x ⬝ᵥ x) - p⁻¹ * (r ⬝ᵥ x) ^ 2 := by
  have h2 : x ⬝ᵥ (vecMulVec r r *ᵥ x) = (r ⬝ᵥ x) ^ 2 := by
    simp only [dotProduct, mulVec, vecMulVec_apply]
    calc ∑ i : n, x i * ∑ j : n, r i * r j * x j
      _ = ∑ i : n, (r i * x i) * ∑ j : n, r j * x j := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : n, r i * x i) ^ 2 := by rw [← Finset.sum_mul, sq]
  rw [star_trivial, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, one_mulVec, h2, smul_eq_mul, smul_eq_mul]

private lemma sq_dotProduct_le {n : Type*} [Fintype n] (r x : n → ℝ) :
    (r ⬝ᵥ x) ^ 2 ≤ (r ⬝ᵥ r) * (x ⬝ᵥ x) := by
  simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r x

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x :=
  let ⟨i, hi⟩ := Function.ne_iff.mp hx
  Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma isHermitian_schur_scalar_one {n : Type*} [Finite n] [DecidableEq n]
    {p : ℝ} (hp : 0 ≤ p) (r : n → ℝ) :
    (p • (1 : Matrix n n ℝ) - p⁻¹ • vecMulVec r r).IsHermitian :=
  (isHermitian_one.smul (IsSelfAdjoint.of_nonneg hp)).sub
    ((posSemidef_vecMulVec_self_star r).smul (inv_nonneg.mpr hp)).isHermitian

private lemma isSymm_of_sub_transpose_mul_self {m n : Type*} [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (h : (A - Bᵀ * B).IsSymm) : A.IsSymm :=
  sub_add_cancel A (Bᵀ * B) ▸ h.add (by rw [IsSymm, transpose_mul, transpose_transpose])

/-- **Schur complement scalar-one LMI equivalence (semidefinite form)**: the partitioned matrix
`fromBlocks (p • 1) (replicateCol (Fin 1) r) (replicateRow (Fin 1) r) (of fun _ _ : Fin 1 ↦ p)`
is positive semidefinite if and only if `0 ≤ p` and `r ⬝ᵥ r ≤ p ^ 2`. -/
theorem posSemidef_fromBlocks_scalar_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (r : n → ℝ) :
    (fromBlocks (p • (1 : Matrix n n ℝ)) (replicateCol (Fin 1) r) (replicateRow (Fin 1) r)
        (Matrix.of fun _ _ : Fin 1 ↦ p)).PosSemidef ↔ 0 ≤ p ∧ r ⬝ᵥ r ≤ p ^ 2 := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ p
  have hcol_conj : (replicateCol (Fin 1) r)ᴴ = replicateRow (Fin 1) r := by simp
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · refine ⟨fun hB ↦ False.elim ?_, fun ⟨hp0, _⟩ ↦ False.elim (not_le_of_gt hp_neg hp0)⟩
    have hdiag := hB.diag_nonneg (i := Sum.inr 0)
    simp only [fromBlocks_apply₂₂, Matrix.of_apply] at hdiag; linarith
  · refine ⟨fun hB ↦ ⟨le_rfl, ?_⟩, fun ⟨_, hr⟩ ↦ ?_⟩
    · have hr0 : ∀ i : n, r i = 0 := fun i ↦ by
        by_contra hri
        let v : n ⊕ Fin 1 → ℝ := Sum.elim (Pi.single i 1) (fun _ ↦ -(r i)⁻¹)
        have hq := hB.dotProduct_mulVec_nonneg v
        have h0m : (Matrix.of (fun _ _ : Fin 1 ↦ (0 : ℝ))) *ᵥ (fun _ ↦ -(r i)⁻¹) = 0 := by
          ext; simp [mulVec]
        have hval : star v ⬝ᵥ (fromBlocks ((0 : ℝ) • (1 : Matrix n n ℝ))
            (replicateCol (Fin 1) r) (replicateRow (Fin 1) r)
            (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ)) *ᵥ v) = -2 := by
          simp only [v, star_trivial, fromBlocks_mulVec, Function.comp_def, Sum.elim_inl,
            Sum.elim_inr, zero_smul, zero_mulVec, zero_add, sumElim_dotProduct_sumElim, h0m,
            add_zero]
          simp only [dotProduct, mulVec, replicateCol_apply, replicateRow_apply, Fin.sum_univ_one]
          rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne hj]),
            Fintype.sum_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne hj])]
          simp only [Pi.single_eq_same, one_mul, mul_one]; field_simp [hri]; norm_num
        rw [hval] at hq; norm_num at hq
      simp [dotProduct, hr0]
    · have hrr0 : r ⬝ᵥ r = 0 := le_antisymm (by simpa only [sq, mul_zero] using hr)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      have hr0 : r = 0 := funext fun i ↦ mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (r j)).mp
          hrr0 i (Finset.mem_univ i)
      rw [show fromBlocks ((0 : ℝ) • (1 : Matrix n n ℝ)) (replicateCol (Fin 1) r)
          (replicateRow (Fin 1) r) (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ)) = 0 by
        subst hr0; ext (i | i) (j | j) <;> simp]
      exact PosSemidef.zero
  · rw [show fromBlocks (p • (1 : Matrix n n ℝ)) (replicateCol (Fin 1) r)
        (replicateRow (Fin 1) r) (Matrix.of fun _ _ : Fin 1 ↦ p) =
        fromBlocks (p • 1) (replicateCol (Fin 1) r) (replicateCol (Fin 1) r)ᴴ D by rw [hcol_conj],
      fromBlocks_posSemidef_iff_posDef_schurComplement (p • 1) (replicateCol (Fin 1) r)
        (fin_one_scalar_posDef hp_pos), schurComplement_scalar_one hp_pos.ne']
    refine ⟨fun hS ↦ ⟨hp_pos.le, ?_⟩, fun ⟨_, hr⟩ ↦ ?_⟩
    · by_cases hr0 : r ⬝ᵥ r = 0
      · rw [hr0]; positivity
      · have hr_pos : 0 < r ⬝ᵥ r :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (r i)) (Ne.symm hr0)
        have hq := hS.dotProduct_mulVec_nonneg r; rw [dotProduct_schurComplement_scalar_one] at hq
        have hle : p⁻¹ * (r ⬝ᵥ r) * (r ⬝ᵥ r) ≤ p * (r ⬝ᵥ r) := by
          have := sub_nonneg.mp hq; linarith [sq (r ⬝ᵥ r)]
        calc r ⬝ᵥ r = p * (p⁻¹ * (r ⬝ᵥ r)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
          _ ≤ p * p := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hle hr_pos) hp_pos.le
          _ = p ^ 2 := (sq p).symm
    · refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_schur_scalar_one hp_pos.le r)
          fun x ↦ ?_
      rw [dotProduct_schurComplement_scalar_one, sub_nonneg]
      have hx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      calc p⁻¹ * (r ⬝ᵥ x) ^ 2 ≤ p⁻¹ * ((r ⬝ᵥ r) * (x ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left (sq_dotProduct_le r x) (inv_nonneg.mpr hp_pos.le)
        _ ≤ p⁻¹ * (p ^ 2 * (x ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hx0) (inv_nonneg.mpr hp_pos.le)
        _ = p * (x ⬝ᵥ x) := by field_simp [hp_pos.ne']

/-- **Schur complement scalar-one LMI equivalence (positive-definite form)**: the partitioned matrix
`fromBlocks (p • 1) (replicateCol (Fin 1) r) (replicateRow (Fin 1) r) (of fun _ _ : Fin 1 ↦ p)`
is positive definite if and only if `0 < p` and `r ⬝ᵥ r < p ^ 2`. -/
theorem posDef_fromBlocks_scalar_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (r : n → ℝ) :
    (fromBlocks (p • (1 : Matrix n n ℝ)) (replicateCol (Fin 1) r) (replicateRow (Fin 1) r)
        (Matrix.of fun _ _ : Fin 1 ↦ p)).PosDef ↔ 0 < p ∧ r ⬝ᵥ r < p ^ 2 := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ p
  have hcol_conj : (replicateCol (Fin 1) r)ᴴ = replicateRow (Fin 1) r := by simp
  rw [show fromBlocks (p • (1 : Matrix n n ℝ)) (replicateCol (Fin 1) r)
      (replicateRow (Fin 1) r) (Matrix.of fun _ _ : Fin 1 ↦ p) =
      fromBlocks (p • 1) (replicateCol (Fin 1) r) (replicateCol (Fin 1) r)ᴴ D by rw [hcol_conj],
    fromBlocks_posDef_iff_posDef_schurComplement]
  have hD_iff : D.PosDef ↔ 0 < p := ⟨fun hD ↦ by
    simpa [D, dotProduct, mulVec] using hD.dotProduct_mulVec_pos (x := fun _ : Fin 1 ↦ 1)
      (fun h ↦ one_ne_zero (congrFun h 0)), fin_one_scalar_posDef⟩
  refine ⟨fun ⟨hD, hS⟩ ↦ ?_, fun ⟨hp, hr⟩ ↦ ⟨fin_one_scalar_posDef hp, ?_⟩⟩
  · have hp : 0 < p := hD_iff.mp hD; rw [schurComplement_scalar_one hp.ne'] at hS; refine ⟨hp, ?_⟩
    by_cases hr0 : r = 0
    · rw [hr0, dotProduct_zero]; exact sq_pos_of_pos hp
    · have hq := hS.dotProduct_mulVec_pos hr0; rw [dotProduct_schurComplement_scalar_one] at hq
      have hlt : p⁻¹ * (r ⬝ᵥ r) * (r ⬝ᵥ r) < p * (r ⬝ᵥ r) := by
        have := sub_pos.mp hq; linarith [sq (r ⬝ᵥ r)]
      calc r ⬝ᵥ r = p * (p⁻¹ * (r ⬝ᵥ r)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
        _ < p * p := mul_lt_mul_of_pos_left
            (lt_of_mul_lt_mul_right hlt (dotProduct_self_pos hr0).le) hp
        _ = p ^ 2 := (sq p).symm
  · rw [schurComplement_scalar_one hp.ne']
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_schur_scalar_one hp.le r) fun x hx ↦ ?_
    rw [dotProduct_schurComplement_scalar_one, sub_pos]
    calc p⁻¹ * (r ⬝ᵥ x) ^ 2 ≤ p⁻¹ * ((r ⬝ᵥ r) * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (sq_dotProduct_le r x) (inv_nonneg.mpr hp.le)
      _ < p⁻¹ * (p ^ 2 * (x ⬝ᵥ x)) := mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_right hr (dotProduct_self_pos hx)) (inv_pos.mpr hp)
      _ = p * (x ⬝ᵥ x) := by field_simp [hp.ne']

/-- **Schur complement quadratic-majorization LMI (semidefinite form)**: `fromBlocks A Bᵀ B 1`
is positive semidefinite if and only if `A` is symmetric and `Bᵀ * B ≤ A`. -/
theorem posSemidef_fromBlocks_sub_quad_iff {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) :
    (fromBlocks A Bᵀ B (1 : Matrix m m ℝ)).PosSemidef ↔ A.IsSymm ∧ Bᵀ * B ≤ A := by
  rw [show fromBlocks A Bᵀ B (1 : Matrix m m ℝ) = fromBlocks A Bᵀ (Bᵀ)ᴴ 1 by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose],
    fromBlocks_posSemidef_iff_posDef_schurComplement A Bᵀ Matrix.PosDef.one,
    schurComplement_eq_sub_transpose, inv_one, Matrix.mul_one, transpose_transpose, ← Matrix.le_iff]
  exact ⟨fun hle ↦ ⟨isSymm_of_sub_transpose_mul_self
      (Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hle).isHermitian), hle⟩,
    fun ⟨_, hle⟩ ↦ hle⟩

/-- **Schur complement quadratic-majorization LMI (positive-definite form)**: `fromBlocks A Bᵀ B 1`
is positive definite if and only if `A` is symmetric and `A - Bᵀ * B` is positive definite. -/
theorem posDef_fromBlocks_sub_quad_iff {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) :
    (fromBlocks A Bᵀ B (1 : Matrix m m ℝ)).PosDef ↔ A.IsSymm ∧ (A - Bᵀ * B).PosDef := by
  rw [show fromBlocks A Bᵀ B (1 : Matrix m m ℝ) = fromBlocks A Bᵀ (Bᵀ)ᴴ 1 by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose],
    fromBlocks_posDef_iff_posDef_schurComplement, schurComplement_eq_sub_transpose, inv_one,
    Matrix.mul_one, transpose_transpose]
  exact ⟨fun ⟨_, hS⟩ ↦ ⟨isSymm_of_sub_transpose_mul_self
      (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian), hS⟩,
    fun ⟨_, hS⟩ ↦ ⟨Matrix.PosDef.one, hS⟩⟩

end Matrix

/-! ### 5. Semidefinite KKT Optimality Conditions under Slater's Condition -/

namespace Optimization

private lemma convexOn_hasFDerivAt_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : StrongDual ℝ E} {x₀ : E} (hf : ConvexOn ℝ Set.univ f)
    (hf' : HasFDerivAt f f' x₀) (x : E) : f' (x - x₀) ≤ f x - f x₀ := by
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ f (AffineMap.lineMap x₀ x t)) :=
    (hf.comp_affineMap (AffineMap.lineMap x₀ x)).subset (fun _ _ ↦ mem_univ _) (convex_Icc 0 1)
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (AffineMap.lineMap x₀ x t)) (f' (x - x₀)) 0 := by
    have hf0 : HasFDerivAt f f' (AffineMap.lineMap x₀ x (0 : ℝ)) := by
      simpa only [AffineMap.lineMap_apply_zero] using hf'
    simpa only [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  simpa only [slope, vsub_eq_sub, sub_zero, inv_one, one_smul, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using
    hconv.le_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_lt_one hderiv

/-- **KKT sufficiency for PSD-convex optimization**: if `f` is convex on `Set.univ`, `G` is
PSD-convex on `Set.univ`, both are Fréchet differentiable at `xStar`, and `Λ : Matrix ι ι ℝ`
satisfies `Λ.PosSemidef`, complementary slackness `(G xStar * Λ).trace = 0`, and stationarity
`∀ d, f' d + (G' d * Λ).trace = 0`, then `xStar` is a global minimizer of `f` on
`{x | G x ≤ 0}`. -/
theorem isMinOn_of_psdConvex_kkt {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {f : E → ℝ} {f' : StrongDual ℝ E} {G : E → Matrix ι ι ℝ}
    {G' : E →L[ℝ] Matrix ι ι ℝ} {xStar : E} {Λ : Matrix ι ι ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf' : HasFDerivAt f f' xStar)
    (hG : Matrix.IsPsdConvexOn Set.univ G) (hG' : HasFDerivAt G G' xStar)
    (hΛ : Λ.PosSemidef) (hcomp : (G xStar * Λ).trace = 0)
    (hstat : ∀ d : E, f' d + (G' d * Λ).trace = 0) :
    IsMinOn f {x : E | G x ≤ 0} xStar := by
  rw [isMinOn_iff]; intro x hx
  have hlin_f := convexOn_hasFDerivAt_sub_le hf hf' x
  have hpsd : (-(G xStar + G' (x - xStar))).PosSemidef := by
    simpa only [Matrix.le_iff, zero_sub] using (hG.add_fderiv_sub_le hG' x).trans hx
  have htr := hpsd.trace_mul_nonneg hΛ
  rw [Matrix.neg_mul, Matrix.add_mul, Matrix.trace_neg, Matrix.trace_add, hcomp, zero_add,
    neg_nonneg] at htr
  linarith [hstat (x - xStar)]

private lemma nonneg_of_forall_pos_mul_add {a b : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → 0 < a * δ + b) : 0 ≤ a := by
  by_contra! ha
  set δ : ℝ := (|b| + 1) / (-a) + 1
  have hp := h δ (add_pos_of_pos_of_nonneg (div_pos (by positivity) (neg_pos.2 ha)) zero_le_one)
  have hmul : a * δ = -(|b| + 1) + a := by dsimp [δ]; rw [mul_add, mul_one]; field_simp [ha.ne]
  linarith [le_abs_self b]

private lemma nonneg_of_forall_pos_add {a c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → 0 < δ * c + a) : 0 ≤ a := by
  by_contra! ha
  rcases le_or_gt c 0 with hc | hc
  · have hp := h 1 zero_lt_one; nlinarith
  · have hp := h ((-a / 2) / c) (div_pos (by linarith) hc)
    rw [div_mul_cancel₀ _ hc.ne'] at hp; linarith

private def kktM {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G0 : Matrix ι ι ℝ) (G' : E →L[ℝ] Matrix ι ι ℝ) (hG0 : G0.IsSymm)
    (hG' : ∀ d, (G' d).IsSymm) (d : E) : Matrix.SymmFrobenius ι :=
  Matrix.SymmFrobenius.ofIsSymm (G0 + G' d) (hG0.add (hG' d))

private def kktSepSet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (f' : StrongDual ℝ E) (G0 : Matrix ι ι ℝ) (G' : E →L[ℝ] Matrix ι ι ℝ)
    (hG0 : G0.IsSymm) (hG' : ∀ d, (G' d).IsSymm) :
    Set (ℝ × Matrix.SymmFrobenius ι) :=
  {p | ∃ (d : E) (δ : ℝ) (P : Matrix.SymmFrobenius ι),
    0 < δ ∧ P ∈ interior (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) ∧
      p = (f' d + δ, kktM G0 G' hG0 hG' d + P)}

private lemma kktSepSet_isOpen_convex {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (f' : StrongDual ℝ E) (G0 : Matrix ι ι ℝ) (G' : E →L[ℝ] Matrix ι ι ℝ)
    (hG0 : G0.IsSymm) (hG' : ∀ d, (G' d).IsSymm) :
    IsOpen (kktSepSet f' G0 G' hG0 hG') ∧ Convex ℝ (kktSepSet f' G0 G' hG0 hG') := by
  let M := kktM G0 G' hG0 hG'
  refine ⟨?_, ?_⟩
  · have hS_eq : kktSepSet f' G0 G' hG0 hG' = ⋃ d : E, Ioi (f' d) ×ˢ
        ((fun Y : Matrix.SymmFrobenius ι ↦ Y - M d) ⁻¹'
          interior (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))) := by
      ext ⟨r, Y⟩
      simp only [kktSepSet, Set.mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, mem_preimage, M]
      refine ⟨fun ⟨d, δ, P, hδ, hP, hp⟩ ↦ ?_, fun ⟨d, hr, hY⟩ ↦
        ⟨d, r - f' d, Y - kktM G0 G' hG0 hG' d, sub_pos.mpr hr, hY, Prod.ext (by ring) (by module)⟩⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
      exact ⟨d, by linarith, by simpa only [add_sub_cancel_left] using hP⟩
    rw [hS_eq]
    exact isOpen_iUnion fun d ↦ isOpen_Ioi.prod <|
      isOpen_interior.preimage (continuous_id.sub continuous_const)
  · rintro _ ⟨d₁, δ₁, P₁, hδ₁, hP₁, rfl⟩ _ ⟨d₂, δ₂, P₂, hδ₂, hP₂, rfl⟩ a b ha hb hab
    have hδ_pos : 0 < a * δ₁ + b * δ₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hδ₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hδ₁) (mul_nonneg hb hδ₂.le)
    have hM_eq : a • M d₁ + b • M d₂ = M (a • d₁ + b • d₂) := by
      apply Matrix.SymmFrobenius.toMatrix_injective
      simp only [map_add, map_smul, M, kktM, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
        ← map_smul, ← map_smul, ← map_add]
    refine ⟨a • d₁ + b • d₂, a * δ₁ + b * δ₂, a • P₁ + b • P₂, hδ_pos,
      (ProperCone.psdCone ι).convex.interior hP₁ hP₂ ha hb hab, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, map_add, map_smul]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_add]
      rw [add_add_add_comm]
      exact congrArg (· + (a • P₁ + b • P₂)) hM_eq

private lemma zero_notMem_kktSepSet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {f : E → ℝ} {f' : StrongDual ℝ E} {G : E → Matrix ι ι ℝ}
    {G' : E →L[ℝ] Matrix ι ι ℝ} {xStar : E}
    (hf' : HasFDerivAt f f' xStar) (hG : Matrix.IsPsdConvexOn Set.univ G)
    (hG' : HasFDerivAt G G' xStar) (hx_feas : G xStar ≤ 0)
    (hmin : IsMinOn f {x : E | G x ≤ 0} xStar) :
    (0 : ℝ × Matrix.SymmFrobenius ι) ∉
      kktSepSet f' (G xStar) G' (hG.isSymm (mem_univ xStar)) (hG.isSymm_fderiv hG') := by
  have hGx_symm : (G xStar).IsSymm := hG.isSymm (mem_univ xStar)
  have hG'_symm : ∀ d : E, (G' d).IsSymm := hG.isSymm_fderiv hG'
  rintro ⟨d, δ, P, hδ, hP_int, h0eq⟩
  have hf'd : f' d < 0 := by
    have hfst := congrArg Prod.fst h0eq; simp only [Prod.fst_zero] at hfst; linarith
  have hP_eq : P = -kktM (G xStar) G' hGx_symm hG'_symm d :=
    eq_neg_of_add_eq_zero_right (congrArg Prod.snd h0eq).symm
  have hf_lt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f (xStar + t • d) < f xStar := by
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (xStar + t • d) - f xStar))
        (𝓝[>] (0 : ℝ)) (𝓝 (f' d)) := by
      simpa only [smul_eq_mul] using (tendsto_slope_fderiv hf' d).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ (mem_Ioi.mp ht).ne')
    filter_upwards [htend.eventually (gt_mem_nhds hf'd), self_mem_nhdsWithin] with t ht_sl ht0
    have hmul := mul_neg_of_pos_of_neg (mem_Ioi.mp ht0) ht_sl
    rw [← mul_assoc, mul_inv_cancel₀ (mem_Ioi.mp ht0).ne', one_mul] at hmul; linarith
  let R : ℝ → Matrix ι ι ℝ := fun t ↦ t⁻¹ • (G (xStar + t • d) - G xStar) - G' d
  let Rsymm : ℝ → Matrix.SymmFrobenius ι := fun t ↦ Matrix.SymmFrobenius.ofIsSymm (R t)
    ((((hG.isSymm (mem_univ _)).sub hGx_symm).smul t⁻¹).sub (hG'_symm d))
  have hR_tendsto : Tendsto Rsymm (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hR_mat : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [R, sub_self] using ((tendsto_slope_fderiv hG' d).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ (mem_Ioi.mp ht).ne')).sub (tendsto_const_nhds (x := G' d))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Rsymm, Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    have hsum : Tendsto (fun t : ℝ ↦ ∑ i : ι, ∑ j : ι, (R t i j) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ
        fun j _ ↦ ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hR_mat) i) j).pow 2)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum
  have htend_sub : Tendsto (fun t : ℝ ↦ P - Rsymm t) (𝓝[>] (0 : ℝ)) (𝓝 P) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hR_tendsto
  obtain ⟨t, ht_f, ht_P, ht_Ioc⟩ := (hf_lt.and ((htend_sub.eventually
    (isOpen_interior.mem_nhds hP_int)).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ)))).exists
  have hG_feas : G (xStar + t • d) ≤ 0 := by
    have hdecomp : -G (xStar + t • d) = (1 - t) • (-G xStar) + t • (P - Rsymm t).toMatrix := by
      have hP_mat : P.toMatrix = -(G xStar + G' d) := by rw [hP_eq, map_neg]; simp [kktM]
      rw [map_sub, hP_mat, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      simp only [R, smul_sub, smul_smul, mul_inv_cancel₀ ht_Ioc.1.ne', one_smul]; module
    rw [Matrix.le_iff, zero_sub, hdecomp]
    exact ((by simpa only [Matrix.le_iff, zero_sub] using hx_feas : (-G xStar).PosSemidef).smul
      (sub_nonneg.mpr ht_Ioc.2)).add
      ((ProperCone.mem_interior_psdCone_iff.mp ht_P).posSemidef.smul ht_Ioc.1.le)
  linarith [isMinOn_iff.mp hmin _ hG_feas]

/-- **KKT necessity for PSD-convex optimization under Slater's condition**: if `G` is PSD-convex
on `Set.univ`, `f` and `G` are Fréchet differentiable at a global minimizer `xStar` of `f` on
`{x | G x ≤ 0}`, and Slater's strict feasibility condition `∃ xHat, (-(G xHat)).PosDef` holds,
then there exists a positive semidefinite multiplier `Λ : Matrix ι ι ℝ` satisfying complementary
slackness `(G xStar * Λ).trace = 0` and stationarity `∀ d, f' d + (G' d * Λ).trace = 0`. -/
theorem exists_kkt_of_isMinOn_psdConvex {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {f : E → ℝ} {f' : StrongDual ℝ E} {G : E → Matrix ι ι ℝ}
    {G' : E →L[ℝ] Matrix ι ι ℝ} {xStar : E}
    (hf' : HasFDerivAt f f' xStar)
    (hG : Matrix.IsPsdConvexOn Set.univ G) (hG' : HasFDerivAt G G' xStar)
    (hx_feas : G xStar ≤ 0) (hmin : IsMinOn f {x : E | G x ≤ 0} xStar)
    (hSlater : ∃ xHat : E, (-(G xHat)).PosDef) :
    ∃ Λ : Matrix ι ι ℝ, Λ.PosSemidef ∧ (G xStar * Λ).trace = 0 ∧
      ∀ d : E, f' d + (G' d * Λ).trace = 0 := by
  have hGx_symm : (G xStar).IsSymm := hG.isSymm (mem_univ xStar)
  have hG'_symm : ∀ d : E, (G' d).IsSymm := hG.isSymm_fderiv hG'
  let M := kktM (G xStar) G' hGx_symm hG'_symm
  let S := kktSepSet f' (G xStar) G' hGx_symm hG'_symm
  obtain ⟨hS_open, hS_conv⟩ := kktSepSet_isOpen_convex f' (G xStar) G' hGx_symm hG'_symm
  obtain ⟨L₀, u, hL₀_S, hL₀_0⟩ := geometric_hahn_banach_open hS_conv hS_open (convex_singleton 0)
    (disjoint_singleton_right.mpr (zero_notMem_kktSepSet hf' hG hG' hx_feas hmin))
  let L : StrongDual ℝ (ℝ × Matrix.SymmFrobenius ι) := -L₀
  have hL_pos : ∀ p ∈ S, 0 < L p := fun p hp ↦ by
    have := hL₀_S p hp; have := hL₀_0 0 (mem_singleton 0)
    simp only [L, neg_apply, map_zero] at *; linarith
  let μ₀ : ℝ := L (1, 0)
  let Λ₀ : Matrix.SymmFrobenius ι := (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι)).symm
    (L.comp (ContinuousLinearMap.inr ℝ ℝ (Matrix.SymmFrobenius ι)))
  have hL_eq : ∀ (r : ℝ) (Y : Matrix.SymmFrobenius ι), L (r, Y) = μ₀ * r + inner ℝ Λ₀ Y :=
    fun r Y ↦ by rw [show (r, Y) = r • ((1 : ℝ), (0 : Matrix.SymmFrobenius ι)) + (0, Y) by
      ext <;> simp, map_add, map_smul, smul_eq_mul, mul_comm r μ₀,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Matrix.SymmFrobenius ι)]; simp [Λ₀]
  obtain ⟨P₀, hP₀_int⟩ := (ProperCone.isSolid_psdCone ι).interior_nonempty
  have hεP₀ : ∀ {ε : ℝ}, 0 < ε →
      ε • P₀ ∈ interior (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) := fun hε ↦ by
    rw [ProperCone.mem_interior_psdCone_iff, map_smul]
    exact (ProperCone.mem_interior_psdCone_iff.mp hP₀_int).smul hε
  let Q : Matrix.SymmFrobenius ι := Matrix.SymmFrobenius.ofIsSymm (-G xStar) hGx_symm.neg
  have hneg_Gx_mem : Q ∈ ProperCone.psdCone ι := by
    rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    simpa only [Matrix.le_iff, zero_sub] using hx_feas
  have hQ_add : M 0 + Q = 0 := Matrix.SymmFrobenius.toMatrix_injective (by simp [M, kktM, Q])
  have hadd_int : ∀ {A B : Matrix.SymmFrobenius ι}, A ∈ ProperCone.psdCone ι →
      B ∈ interior (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) →
      A + B ∈ interior (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) := fun hA hB ↦ by
    rw [ProperCone.mem_interior_psdCone_iff, map_add]
    exact (ProperCone.mem_interior_psdCone_iff.mp hB).posSemidef_add
      (ProperCone.mem_psdCone_iff.mp hA)
  have hS_cone : ∀ {δ ε : ℝ} {X : Matrix.SymmFrobenius ι},
      0 < δ → 0 < ε → X ∈ ProperCone.psdCone ι → (δ, X + ε • P₀) ∈ S :=
    fun {δ ε X} hδ hε hX ↦ ⟨0, δ, Q + (X + ε • P₀), hδ,
      (by
        rw [← add_assoc]
        exact hadd_int ((ProperCone.psdCone ι).add_mem hneg_Gx_mem hX) (hεP₀ hε)),
      Prod.ext (by simp)
        (by
          change _ = M 0 + (Q + (X + ε • P₀))
          rw [← add_assoc, hQ_add, zero_add])⟩
  have hμ₀_nonneg : 0 ≤ μ₀ := nonneg_of_forall_pos_mul_add (b := inner ℝ Λ₀ P₀) fun δ hδ ↦ by
    simpa only [hL_eq, zero_add, one_smul] using
      hL_pos _ (hS_cone hδ zero_lt_one (ProperCone.psdCone ι).zero_mem)
  have hΛ₀_mem : Λ₀ ∈ ProperCone.psdCone ι := by
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]; intro X hX
    refine nonneg_of_forall_pos_add (c := μ₀ + inner ℝ Λ₀ P₀) fun ε hε ↦ ?_
    have hp := hL_pos _ (hS_cone hε hε hX); rw [hL_eq, inner_add_right, inner_smul_right] at hp
    linarith
  have hcomp₀ : (G xStar * Λ₀.toMatrix).trace = 0 := by
    have hge : 0 ≤ (G xStar * Λ₀.toMatrix).trace := by
      have htr_ge : 0 ≤ inner ℝ Λ₀ (Matrix.SymmFrobenius.ofIsSymm (G xStar) hGx_symm) := by
        refine nonneg_of_forall_pos_add (c := μ₀ + inner ℝ Λ₀ P₀) fun ε hε ↦ ?_
        have hp := hL_pos _ (⟨0, ε, ε • P₀, hε, hεP₀ hε, Prod.ext (by simp) (by simp [kktM])⟩ :
          (ε, Matrix.SymmFrobenius.ofIsSymm (G xStar) hGx_symm + ε • P₀) ∈ S)
        rw [hL_eq, inner_add_right, inner_smul_right] at hp; linarith
      rwa [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        Matrix.trace_mul_comm] at htr_ge
    have hle : (G xStar * Λ₀.toMatrix).trace ≤ 0 := by
      have hneg_Gx : (-G xStar).PosSemidef := by
        simpa only [Matrix.le_iff, zero_sub] using hx_feas
      simpa only [Matrix.neg_mul, Matrix.trace_neg, neg_nonneg] using
        hneg_Gx.trace_mul_nonneg (ProperCone.mem_psdCone_iff.mp hΛ₀_mem)
    exact le_antisymm hle hge
  have hstat₀ : ∀ d : E, μ₀ * f' d + (G' d * Λ₀.toMatrix).trace = 0 := by
    have hge_all : ∀ d : E, 0 ≤ μ₀ * f' d + (G' d * Λ₀.toMatrix).trace := fun d ↦ by
      refine nonneg_of_forall_pos_add (c := μ₀ + inner ℝ Λ₀ P₀) fun ε hε ↦ ?_
      have hMdQ : M d + (Q + ε • P₀) =
          Matrix.SymmFrobenius.ofIsSymm (G' d) (hG'_symm d) + ε • P₀ := by
        apply Matrix.SymmFrobenius.toMatrix_injective
        simp only [map_add, M, kktM, Q, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; abel
      have hp := hL_pos _ (⟨d, ε, Q + ε • P₀, hε, hadd_int hneg_Gx_mem (hεP₀ hε),
        Prod.ext rfl hMdQ.symm⟩ : (f' d + ε, Matrix.SymmFrobenius.ofIsSymm (G' d) (hG'_symm d) +
          ε • P₀) ∈ S)
      rw [hL_eq, inner_add_right, inner_smul_right, Matrix.SymmFrobenius.inner_eq_trace_mul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.trace_mul_comm] at hp; linarith
    intro d; have h2 := hge_all (-d)
    rw [map_neg, map_neg, Matrix.neg_mul, Matrix.trace_neg] at h2; linarith [hge_all d]
  have hμ₀_pos : 0 < μ₀ := by
    refine lt_of_le_of_ne hμ₀_nonneg fun hμ₀_zero ↦ ?_
    have hμ₀_eq : μ₀ = 0 := hμ₀_zero.symm
    have hΛ₀_ne : Λ₀ ≠ 0 := fun hΛ0 ↦ by
      have hp := hL_pos _ (hS_cone zero_lt_one zero_lt_one (ProperCone.psdCone ι).zero_mem)
      rw [hL_eq, hμ₀_eq, hΛ0, inner_zero_left] at hp; linarith
    obtain ⟨xHat, hxHat⟩ := hSlater
    have htr_diff := (Matrix.le_iff.mp (hG.add_fderiv_sub_le hG' xHat)).trace_mul_nonneg
      (ProperCone.mem_psdCone_iff.mp hΛ₀_mem)
    have hstat_Hat := hstat₀ (xHat - xStar); rw [hμ₀_eq, zero_mul, zero_add] at hstat_Hat
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.add_mul, Matrix.trace_add, hcomp₀, hstat_Hat,
      add_zero, sub_zero] at htr_diff
    let Qhat : Matrix.SymmFrobenius ι :=
      Matrix.SymmFrobenius.ofIsSymm (-G xHat) (hG.isSymm (mem_univ xHat)).neg
    have hstrict := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual (x := Qhat)
      (by rw [ProperCone.mem_interior_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
          exact hxHat)
      (by rwa [ProperCone.innerDual_psdCone]) hΛ₀_ne
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul] at hstrict
    simp only [Qhat, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.neg_mul,
      Matrix.trace_neg] at hstrict; linarith
  refine ⟨μ₀⁻¹ • Λ₀.toMatrix, (ProperCone.mem_psdCone_iff.mp hΛ₀_mem).smul
    (inv_nonneg.mpr hμ₀_pos.le), by rw [Matrix.mul_smul, Matrix.trace_smul, hcomp₀, smul_zero],
    fun d ↦ ?_⟩
  have hd := congrArg (μ₀⁻¹ * ·) (hstat₀ d)
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_add, mul_zero] at hd ⊢
  rwa [← mul_assoc, inv_mul_cancel₀ hμ₀_pos.ne', one_mul] at hd

/-- **Necessary and sufficient KKT characterization for PSD-convex optimization under Slater's
condition**: when `f` is convex on `Set.univ`, `G` is PSD-convex on `Set.univ`, both are Fréchet
differentiable at a feasible point `xStar` (`G xStar ≤ 0`), and Slater's condition
`∃ xHat, (-(G xHat)).PosDef` holds, `xStar` minimizes `f` on `{x | G x ≤ 0}` if and only if
there exists a positive semidefinite multiplier `Λ` satisfying complementary slackness and
stationarity. -/
theorem isMinOn_iff_exists_kkt_of_psdConvex_slater {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {f : E → ℝ} {f' : StrongDual ℝ E} {G : E → Matrix ι ι ℝ}
    {G' : E →L[ℝ] Matrix ι ι ℝ} {xStar : E}
    (hf : ConvexOn ℝ Set.univ f) (hf' : HasFDerivAt f f' xStar)
    (hG : Matrix.IsPsdConvexOn Set.univ G) (hG' : HasFDerivAt G G' xStar)
    (hx_feas : G xStar ≤ 0) (hSlater : ∃ xHat : E, (-(G xHat)).PosDef) :
    IsMinOn f {x : E | G x ≤ 0} xStar ↔
      ∃ Λ : Matrix ι ι ℝ, Λ.PosSemidef ∧ (G xStar * Λ).trace = 0 ∧
        ∀ d : E, f' d + (G' d * Λ).trace = 0 :=
  ⟨fun hmin ↦ exists_kkt_of_isMinOn_psdConvex hf' hG hG' hx_feas hmin hSlater,
   fun ⟨_, hΛ, hcomp, hstat⟩ ↦ isMinOn_of_psdConvex_kkt hf hf' hG hG' hΛ hcomp hstat⟩

/-! ### 6. Concrete Slater and Sharpness Witnesses in Dimension Two -/

/-- **Nontrivial nonlinear `Fin 2` Slater-KKT witness**: on `EuclideanSpace ℝ (Fin 2)`, minimizing
`f x = -(3 * x₀ + 4 * x₁)` subject to `G x = ![![x₀^2 - 1, x₁], ![x₁, -1]] ≤ 0` satisfies
Slater's condition at `0`, attains its minimum at `xStar = (3/5, 4/5)`, and admits the non-diagonal
PSD multiplier `Λ = ![![5/2, 2], ![2, 8/5]]`. -/
theorem exists_psdConvex_slater_kkt_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(3 * x.ofLp 0 + 4 * x.ofLp 1)
    let G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      Matrix.of ![![(x.ofLp 0) ^ 2 - 1, x.ofLp 1], ![x.ofLp 1, -1]]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5 / 2, 2], ![2, 8 / 5]]
    ConvexOn ℝ Set.univ f ∧ Matrix.IsPsdConvexOn Set.univ G ∧
      (∃ xHat : EuclideanSpace ℝ (Fin 2), (-(G xHat)).PosDef) ∧
      G xStar ≤ 0 ∧ Λ.PosSemidef ∧ ¬ Λ.IsDiag ∧
      (G xStar * Λ).trace = 0 ∧ IsMinOn f {x | G x ≤ 0} xStar := by
  intro f G xStar Λ
  let Qlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Matrix (Fin 1) (Fin 2) ℝ :=
    { toFun := fun x ↦ Matrix.of ![![x.ofLp 0, 0]]
      map_add' := fun _ _ ↦ by ext i j; fin_cases i; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext i j; fin_cases i; fin_cases j <;> simp }
  let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun x ↦ Matrix.of ![![0, x.ofLp 1], ![x.ofLp 1, 0]]
      map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, -1]]
  have hG_conv : Matrix.IsPsdConvexOn Set.univ G := by
    rw [show G = (fun x ↦ (Qlin.toAffineMap x)ᵀ * (Qlin.toAffineMap x)) + (fun x ↦ C + Llin x) by
      ext x i j; fin_cases i <;> fin_cases j <;> simp [G, Qlin, C, Llin, Matrix.mul_apply]; ring]
    have hq : Matrix.IsPsdConvexOn Set.univ
        (fun x ↦ (Qlin.toAffineMap x)ᵀ * Qlin.toAffineMap x) := by
      simpa only [Function.comp_def, preimage_univ] using Matrix.IsPsdConvexOn.comp_affineMap
        (Matrix.isPsdConvexOn_transpose_mul_self (m := Fin 1) (n := Fin 2)) Qlin.toAffineMap
    exact hq.add <| Matrix.isPsdConvexOn_affine Set.univ
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [C])
      (fun x _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [Llin])
  have hG_feas_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      G x ≤ 0 ↔ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ 1 := fun x ↦ by
    rw [Matrix.le_iff, zero_sub]
    have hquad : ∀ v : Fin 2 → ℝ, star v ⬝ᵥ ((-G x) *ᵥ v) =
        (1 - (x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2) * (v 0) ^ 2 + (v 1 - x.ofLp 1 * v 0) ^ 2 :=
      fun v ↦ by
        simp only [G, star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply,
          Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    refine ⟨fun hpsd ↦ by
        have h0 := hpsd.dotProduct_mulVec_nonneg ![1, x.ofLp 1]; rw [hquad] at h0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0; linarith,
      fun hnorm ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [G]) fun v ↦ by
          rw [hquad]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - x.ofLp 1 * v 0)]⟩
  have hΛ_psd : Λ.PosSemidef := by
    rw [show Λ = (8 / 5 : ℝ) • Matrix.vecMulVec ![5 / 4, 1] (star ![5 / 4, 1]) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Λ] <;> norm_num]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)
  have hmin : IsMinOn f {x | G x ≤ 0} xStar := by
    rw [isMinOn_iff]; intro x hx; have hnorm := (hG_feas_iff x).mp hx
    have hcs : (3 * x.ofLp 0 + 4 * x.ofLp 1) ^ 2 ≤ 25 := by
      nlinarith [sq_nonneg (4 * x.ofLp 0 - 3 * x.ofLp 1)]
    have hxval : 3 * xStar.ofLp 0 + 4 * xStar.ofLp 1 = 5 := by simp [xStar]; norm_num
    change -(3 * xStar.ofLp 0 + 4 * xStar.ofLp 1) ≤ -(3 * x.ofLp 0 + 4 * x.ofLp 1); nlinarith
  exact ⟨⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩,
    hG_conv, ⟨0, by
      rw [show -(G 0) = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [G]]; exact .one⟩,
    by rw [hG_feas_iff]; norm_num [xStar], hΛ_psd,
    fun hd ↦ by have h01 : Λ 0 1 = 0 := hd (by decide : (0 : Fin 2) ≠ 1); norm_num [Λ] at h01,
    by simp [G, xStar, Λ, Matrix.trace, Fin.sum_univ_two]; norm_num, hmin⟩

/-- **Sharpness counterexample on `Fin 2` when Slater's condition fails**: for `f x = x` and the
affine PSD-convex constraint `G x = ![![0, x], ![x, -1]] ≤ 0` on `ℝ`, `xStar = 0` is feasible and
globally minimal on `{x | G x ≤ 0} = {0}`, Slater's condition fails, and no positive semidefinite
multiplier `Λ` satisfies the semidefinite KKT conditions. -/
theorem exists_psdConvex_min_not_slater_no_kkt_fin_two :
    let f : ℝ → ℝ := id
    let f' : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of ![![0, x], ![x, -1]]
    let G' : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Matrix.of ![![0, 1], ![1, 0]])
    ConvexOn ℝ Set.univ f ∧ HasFDerivAt f f' 0 ∧
      Matrix.IsPsdConvexOn Set.univ G ∧ HasFDerivAt G G' 0 ∧
      G 0 ≤ 0 ∧ IsMinOn f {x | G x ≤ 0} 0 ∧ (∀ x, G x ≤ 0 → x = 0) ∧
      ¬ (∃ xHat : ℝ, (-(G xHat)).PosDef) ∧
      ¬ ∃ Λ : Matrix (Fin 2) (Fin 2) ℝ, Λ.PosSemidef ∧ (G 0 * Λ).trace = 0 ∧
          ∀ d : ℝ, f' d + (G' d * Λ).trace = 0 := by
  intro f f' G G'
  have hG_eq : G = fun x ↦ Matrix.of ![![0, 0], ![0, -1]] + G' x := by
    ext x i j; fin_cases i <;> fin_cases j <;> simp [G, G']
  have hG_conv : Matrix.IsPsdConvexOn Set.univ G := hG_eq ▸ Matrix.isPsdConvexOn_affine
    Set.univ (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun x _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [G'])
  have hG_deriv : HasFDerivAt G G' 0 := hG_eq ▸ HasFDerivAtFilter.of_isLittleOTVS
    ((Asymptotics.IsLittleOTVS.zero _ _).congr_left fun p ↦ by simp [map_sub])
  have hfeas0 : G 0 ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, show -G 0 = Matrix.diagonal ![0, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G], Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have huniq : ∀ x : ℝ, G x ≤ 0 → x = 0 := fun x hx ↦ by
    have hq := (Matrix.le_iff.mp hx).dotProduct_mulVec_nonneg ![1, x]
    have hval : star ![1, x] ⬝ᵥ ((0 - G x) *ᵥ ![1, x]) = -x ^ 2 := by
      simp [G, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hval] at hq; exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg x))
  have hnot_slater : ¬ ∃ xHat : ℝ, (-(G xHat)).PosDef := fun ⟨xHat, hpd⟩ ↦ by
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ one_ne_zero (congrFun h 0))
    have hval : star ![1, 0] ⬝ᵥ ((-G xHat) *ᵥ ![1, 0]) = 0 := by
      simp [G, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    linarith
  have hnot_kkt : ¬ ∃ Λ : Matrix (Fin 2) (Fin 2) ℝ, Λ.PosSemidef ∧ (G 0 * Λ).trace = 0 ∧
      ∀ d : ℝ, f' d + (G' d * Λ).trace = 0 := by
    rintro ⟨Λ, hΛ, hcomp, hstat⟩
    have h11 : Λ 1 1 = 0 := by
      have htr : (G 0 * Λ).trace = -Λ 1 1 := by
        simp [G, Matrix.trace, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      linarith
    have hsym : Λ 1 0 = Λ 0 1 := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hΛ.isHermitian.eq 0) 1
    have h01 : Λ 0 1 = 0 := by
      by_contra hne
      let t : ℝ := -(Λ 0 0 + 1) / (2 * Λ 0 1)
      have hq := hΛ.dotProduct_mulVec_nonneg ![1, t]
      have hval : star ![1, t] ⬝ᵥ (Λ *ᵥ ![1, t]) = -1 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, h11, hsym]
        have ht : 2 * Λ 0 1 * t = -(Λ 0 0 + 1) := by dsimp [t]; field_simp [hne]
        linarith
      rw [hval] at hq; norm_num at hq
    have hst := hstat 1
    have htr1 : (G' 1 * Λ).trace = 2 * Λ 0 1 := by
      simp [G', Matrix.trace, Fin.sum_univ_two, Matrix.vecMul, dotProduct]; linarith [hsym]
    simp only [f', ContinuousLinearMap.id_apply, htr1, h01, mul_zero, add_zero] at hst
    exact one_ne_zero hst
  exact ⟨⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [f]⟩,
    (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt, hG_conv, hG_deriv, hfeas0,
    by rw [isMinOn_iff]; intro x hx; simp [f, huniq x hx], huniq, hnot_slater, hnot_kkt⟩

end Optimization
