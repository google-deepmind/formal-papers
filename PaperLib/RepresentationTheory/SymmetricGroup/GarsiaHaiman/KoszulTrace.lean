/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts

The proof of koszul_mul_self uses a ring version of KoszulSyzygies.symmetric_skew_sum
from deformed_coinvariants/source/PaperVerification/KoszulSyzygies.lean,
caiusdfolkerts/research@4b455f80df437627864bbf3b44ccd44e03a92de8.
Here symmetry and skew symmetry occur in different tensor factors.
-/
module

/- Source paper attribution (adapted work):
Caius Folkerts, The Hivert–Thiéry conjecture and differential normal forms,
https://doi.org/10.5281/zenodo.24167807 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
We use the Koszul sign cancellation for commuting matrices acting on a separate tensor factor.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.Exterior
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Charpoly.Permutation
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Weighted traces of Koszul complexes

The signed sum of group operators is null-homotopic if its image has no harmonic vectors. We solve
`(DDᵀ + DᵀD) X = A` on the space of chain maps with alternating image. The Laplacian
is injective on this space by hypothesis, hence surjective. Thus `Dᵀ X` is the required
homotopy. Cyclicity of trace gives vanishing for every weight anticommuting with `D`.

## References

* M. Haiman, *Macdonald polynomials and geometry*, MSRI Publ. **38** (1999),
  (5.2) and Proposition 5.3(3).
* L.-H. Lim, *Hodge Laplacians on graphs*, SIAM Rev. **62** (2020), §2.3, (2.3)–(2.4).
* C. Folkerts, *The Hivert–Thiéry conjecture and differential normal forms*,
  doi:10.5281/zenodo.24167807, Theorem 3.4, §3.4 and (3.4).
-/

public section

open Equiv Finset Matrix
open scoped Kronecker

namespace PaperLib.GarsiaHaiman

variable {b ι : Type*} [Fintype b]

/-- The Laplacian is positive semidefinite. Its null space consists of the harmonic vectors. -/
theorem laplacian_nonneg (D : Matrix b b ℝ) (v : b → ℝ) :
    0 ≤ v ⬝ᵥ (D * Dᵀ + Dᵀ * D) *ᵥ v ∧
      (v ⬝ᵥ (D * Dᵀ + Dᵀ * D) *ᵥ v = 0 ↔ D *ᵥ v = 0 ∧ Dᵀ *ᵥ v = 0) := by
  simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec v, ← mulVec_transpose,
    transpose_transpose]
  refine ⟨add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _), ?_⟩
  rw [add_eq_zero_iff_of_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _),
    dotProduct_self_eq_zero, dotProduct_self_eq_zero, and_comm]

private lemma trace_eq_zero_of_no_harmonic {κ : Type*} (D A T : Matrix b b ℝ)
    (R : κ → Matrix b b ℝ) (χ : κ → ℝ)
    (hD : D * D = 0) (hT : T * D = -(D * T)) (hDA : Commute D A)
    (hR : ∀ i, Commute (R i) D) (hR' : ∀ i, Commute (R i) Dᵀ)
    (hA : ∀ i, R i * A = χ i • A)
    (hker : ∀ v, D *ᵥ v = 0 → Dᵀ *ᵥ v = 0 →
      (∀ i, R i *ᵥ v = χ i • v) → v = 0) :
    (T * A).trace = 0 := by
  -- The Laplacian preserves chain maps with image in the prescribed eigenspace.
  let W : Submodule ℝ (Matrix b b ℝ) := {
    carrier := {X | Commute D X ∧ ∀ i, R i * X = χ i • X}
    zero_mem' := by simp
    add_mem' := fun {X Y} hX hY ↦
      ⟨hX.1.add_right hY.1, fun i ↦ by rw [mul_add, hX.2 i, hY.2 i, smul_add]⟩
    smul_mem' := fun c X hX ↦
      ⟨hX.1.smul_right c, fun i ↦ by rw [Matrix.mul_smul, hX.2 i, smul_comm]⟩ }
  let L := D * Dᵀ + Dᵀ * D
  have hd : Commute D L := by
    unfold L
    rw [Commute, SemiconjBy, mul_add, add_mul, ← mul_assoc, hD, mul_assoc Dᵀ, hD,
      mul_zero, zero_mul, zero_add, add_zero, mul_assoc]
  have hr (i : κ) : Commute (R i) L :=
    ((hR i).mul_right (hR' i)).add_right ((hR' i).mul_right (hR i))
  have hL : ∀ X ∈ W, LinearMap.mulLeft ℝ L X ∈ W := by
    intro X hX
    exact ⟨hd.mul_right hX.1, fun i ↦ by
      rw [LinearMap.mulLeft_apply, ← mul_assoc, (hr i).eq, mul_assoc, hX.2 i, Matrix.mul_smul]⟩
  let f : W →ₗ[ℝ] W := (LinearMap.mulLeft ℝ L).restrict hL
  -- If the Laplacian kills such a map, every column is harmonic.
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have hz : L * X.val = 0 := congrArg Subtype.val hX
    apply Subtype.ext
    ext i j
    have hcol : L *ᵥ (X.valᵀ j) = 0 := funext fun k ↦ congrArg (fun M ↦ M k j) hz
    obtain ⟨h₁, h₂⟩ := (laplacian_nonneg D (X.valᵀ j)).2.mp (by rw [hcol, dotProduct_zero])
    exact congrFun (hker _ h₁ h₂ (fun l ↦ funext fun k ↦
      congrArg (fun M ↦ M k j) (X.property.2 l))) i
  obtain ⟨X, hX⟩ := LinearMap.surjective_of_injective hf ⟨A, hDA, hA⟩
  -- Since `X` commutes with `D`, the equation for `X` is a homotopy identity.
  have h : A = D * (Dᵀ * X.val) + Dᵀ * X.val * D := by
    have ha : (D * Dᵀ + Dᵀ * D) * X.val = A := congrArg Subtype.val hX
    rw [← ha, add_mul, mul_assoc, mul_assoc, X.property.1.eq, mul_assoc]
  rw [h, mul_add, trace_add, ← mul_assoc, hT, neg_mul, trace_neg,
    trace_mul_cycle' T (Dᵀ * X.val) D, mul_assoc D, neg_add_cancel]

variable [LinearOrder ι] [Fintype ι]

/-- Moving a contraction past a creation leaves the diagonal product and a commutator. -/
theorem koszul_anticommutator (A B : Matrix b b ℝ) (i j : ι) :
    (A ⊗ₖ (creation i)ᵀ) * (B ⊗ₖ creation j) +
      (B ⊗ₖ creation j) * (A ⊗ₖ (creation i)ᵀ) =
      (if i = j then (A * B) ⊗ₖ (1 : Matrix (Finset ι) (Finset ι) ℝ) else 0) -
        ⁅A, B⁆ ⊗ₖ (creation j * (creation i)ᵀ) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul,
    eq_sub_of_add_eq (transpose_creation_mul_creation_add i j), Ring.lie_def]
  ext ⟨a, s⟩ ⟨c, t⟩
  split <;> simp only [Matrix.add_apply, kronecker_apply, Matrix.sub_apply,
    Matrix.zero_apply, sub_mul, mul_sub, mul_zero] <;> abel

/-- Contracting a symmetric matrix with an alternating coefficient matrix gives zero. -/
private theorem symmetric_skew_sum {R ι : Type*} [Ring R] [Fintype ι]
    (S A : ι → ι → R) (hS : ∀ i j, S i j = S j i) :
    (∑ i, ∑ j, S i j * (A j i - A i j)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hS i j]

/-- Commuting operators give a square-zero Koszul differential. -/
theorem koszul_mul_self (P : ι → Matrix b b ℝ) (hP : ∀ i j, Commute (P i) (P j)) :
    (∑ i, P i ⊗ₖ (creation i)ᵀ) * (∑ i, P i ⊗ₖ (creation i)ᵀ) = 0 := by
  ext ⟨a, s⟩ ⟨c, t⟩
  apply add_self_eq_zero.mp
  have h := symmetric_skew_sum (fun i j ↦ (P j * P i) a c)
    (fun i j ↦ (creation j * creation i) t s) (fun i j ↦ congrArg (fun M ↦ M a c) (hP j i).eq)
  simpa only [Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, Matrix.sum_apply,
    kronecker_apply, ← transpose_mul, transpose_apply, Matrix.zero_apply, sub_eq_add_neg,
    ← Matrix.neg_apply, ← eq_neg_of_add_eq_zero_left (creation_mul_creation_add _ _),
    mul_add, Finset.sum_add_distrib] using h

/-- Equivariance of the Koszul differential under the diagonal action. -/
theorem commute_koszul [DecidableEq b] (P : ι → Matrix b b ℝ) (ρ : Perm ι →* Matrix b b ℝ)
    (hρ : ∀ σ i, ρ σ * P i = P (σ i) * ρ σ) (σ : Perm ι) :
    Commute (ρ σ ⊗ₖ exteriorPerm σ) (∑ i, P i ⊗ₖ (creation i)ᵀ) := by
  rw [Commute, SemiconjBy, mul_sum, sum_mul]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hρ, exteriorPerm_mul_transpose_creation]

private lemma trace_exteriorPerm (σ : Perm ι) (q : ℝ) :
    (diagonal (fun s : Finset ι ↦ (-q) ^ s.card) * exteriorPerm σ).trace =
      (σ.partition.parts.map fun k ↦ 1 - q ^ k).prod := by
  have h : σ.permMatrix ℝ = permMatrixHom σ⁻¹ := by simp
  rw [trace]
  simp only [diag_apply, diagonal_mul]
  rw [sum_exteriorPerm_diag, h, ← eval_charpolyRev_eq_det_one_sub_smul,
    charpolyRev_permMatrixHom, Perm.fullCycleType_inv, Perm.fullCycleType_def]
  simp [Polynomial.eval_multiset_prod, Multiset.map_map]

private lemma weight_mul_koszul (P : ι → Matrix b b ℝ) (T : Matrix b b ℝ) (q : ℝ)
    (hT : ∀ i, T * P i = q • (P i * T)) :
    let D := ∑ i, P i ⊗ₖ (creation i)ᵀ
    let W := T ⊗ₖ diagonal (fun s : Finset ι ↦ (-q) ^ s.card)
    W * D = -(D * W) := by
  let w := diagonal (fun s : Finset ι ↦ (-q) ^ s.card)
  have hw (i : ι) : q • (w * (creation i)ᵀ) = -((creation i)ᵀ * w) := by
    ext s t
    rw [Matrix.smul_apply, Matrix.neg_apply, diagonal_mul, mul_diagonal, transpose_apply]
    by_cases h : creation i t s = 0
    · simp [h]
    obtain ⟨hi, rfl⟩ := creation_ne_zero h
    rw [card_insert_of_notMem hi, pow_succ, smul_eq_mul]
    ring
  dsimp only
  rw [mul_sum, sum_mul, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hT, smul_kronecker, ← kronecker_smul, hw]
  ext
  simp [w]

open scoped Classical in
/-- If the alternating part has no harmonic vector, its graded Euler characteristic is zero. -/
theorem sum_sign_trace_eq_zero [DecidableEq b] (P : ι → Matrix b b ℝ)
    (ρ : Perm ι →* Matrix b b ℝ) (K : Subgroup (Perm ι)) (T : Matrix b b ℝ) (q : ℝ)
    (hP : ∀ i j, Commute (P i) (P j)) (hρ : ∀ σ i, ρ σ * P i = P (σ i) * ρ σ)
    (ho : ∀ σ, (ρ σ)ᵀ = ρ σ⁻¹) (hT : ∀ i, T * P i = q • (P i * T))
    (hker : let D := ∑ i, P i ⊗ₖ (creation i)ᵀ
            ∀ v, D *ᵥ v = 0 → Dᵀ *ᵥ v = 0 →
              (∀ σ ∈ K, (ρ σ ⊗ₖ exteriorPerm σ) *ᵥ v = ((Perm.sign σ : ℤ) : ℝ) • v) → v = 0) :
    ∑ σ : K, ((Perm.sign σ.val : ℤ) : ℝ) * (T * ρ σ.val).trace *
      (σ.val.partition.parts.map fun k ↦ 1 - q ^ k).prod = 0 := by
  let D := ∑ i, P i ⊗ₖ (creation i)ᵀ
  let R := fun σ : K ↦ ρ σ.val ⊗ₖ exteriorPerm σ.val
  let χ := fun σ : K ↦ ((Perm.sign σ.val : ℤ) : ℝ)
  let A := ∑ σ : K, χ σ • R σ
  have hR (σ : K) : Commute (R σ) D := commute_koszul P ρ hρ σ.val
  have hR' (σ : K) : Commute (R σ) Dᵀ := by
    have h : (R σ⁻¹)ᵀ = R σ := by
      simp [R, ← kroneckerMap_transpose, ho, transpose_exteriorPerm]
    simpa only [Commute, SemiconjBy, transpose_mul, h] using
      congrArg Matrix.transpose (hR σ⁻¹).eq.symm
  have hDA : Commute D A := Commute.sum_right _ _ _ fun i _ ↦ (hR i).symm.smul_right (χ i)
  have hA (σ : K) : R σ * A = χ σ • A := by
    unfold A
    rw [mul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
    have hs : χ σ * χ σ = 1 := Int.cast_units_mul_self (Perm.sign σ.val)
    have hm : χ (σ * τ) = χ σ * χ τ := by simp [χ]
    have hr : R (σ * τ) = R σ * R τ := by simp [R, mul_kronecker_mul]
    rw [Equiv.coe_mulLeft, Matrix.mul_smul, smul_smul, hr, hm, ← mul_assoc, hs, one_mul]
  have h := trace_eq_zero_of_no_harmonic D A _ R χ (koszul_mul_self P hP)
    (weight_mul_koszul P T q hT) hDA hR hR' hA
    (fun v hd hd' ha ↦ hker v hd hd' (fun σ hσ ↦ ha ⟨σ, hσ⟩))
  simpa only [A, R, χ, mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
    ← mul_kronecker_mul, trace_kronecker, trace_exteriorPerm, mul_assoc] using h

end PaperLib.GarsiaHaiman
