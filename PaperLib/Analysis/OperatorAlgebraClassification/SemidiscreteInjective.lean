/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteTracial
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap

import PaperLib.Analysis.OperatorAlgebraClassification.TypeIAFD
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.ColumnPartition
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Central Partition and Zorn Exhaustion for `HasStrongCPAP`

This module proves:
* `VonNeumannAlgebra.hasStrongCPAP_of_central_proj_partition`: central-partition permanence for
  `HasStrongCPAP`.
* `VonNeumannAlgebra.hasStrongCPAP_of_forall_corner_exists_central`: Zorn exhaustion principle for
  `HasStrongCPAP` on separable Hilbert spaces.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section CentralPartitionCPAP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma compressOp_mul_of_comm'' {z a b : H →L[ℂ] H}
    (hz : IsStarProjection z) (hza : z * a = a * z) (hzb : z * b = b * z) :
    compressOp z (a * b) = compressOp z a * compressOp z b := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_mul, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    liftCornerOp_compressOp hz]
  calc z * (a * b) * z
      = (z * a) * (b * z) := by simp only [mul_assoc]
    _ = (z * a) * (z * b) := by rw [← hzb]
    _ = ((z * z) * a) * ((z * z) * b) := by rw [hz.isIdempotentElem.eq]
    _ = (z * (a * z)) * (z * (b * z)) := by
        rw [mul_assoc z z a, hza, mul_assoc z z b, hzb]
    _ = (z * a * z) * (z * b * z) := by simp only [mul_assoc]

lemma compressOp_star'' {z a : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z (star a) = star (compressOp z a) := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_star, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    star_mul, star_mul, hz.isSelfAdjoint.star_eq, mul_assoc]

lemma compressOp_one'' {z : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z 1 = 1 := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_one hz, liftCornerOp_compressOp hz, mul_one, hz.isIdempotentElem.eq]

/-- Unital $*$-homomorphism compressing `M` to the central corner `z M z`. -/
noncomputable def centralProjHom (M : VonNeumannAlgebra H) {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    M →⋆ₐ[ℂ]
      cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection) where
  toFun a := ⟨compressOp z.val a.val,
    compressOp_mem_cornerVonNeumannAlgebra z.property (isStarProjection_coe hz.isStarProjection)
      a.property⟩
  map_one' := Subtype.ext (compressOp_one'' (isStarProjection_coe hz.isStarProjection))
  map_mul' a b := Subtype.ext
    (compressOp_mul_of_comm'' (isStarProjection_coe hz.isStarProjection)
      (congrArg Subtype.val (hz.mul_comm a).symm) (congrArg Subtype.val (hz.mul_comm b).symm))
  map_zero' := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp [compressOp_apply]
  map_add' a b := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [compressOp_apply, map_add]
  commutes' c := Subtype.ext <| by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext x
    simp [compressOp_apply, ← compressOp_one'' (isStarProjection_coe hz.isStarProjection)]
  map_star' a := Subtype.ext (compressOp_star'' (isStarProjection_coe hz.isStarProjection))

/-- Non-unital $*$-homomorphism lifting a corner algebra `p M p` back into `M`. -/
noncomputable def cornerLiftNonUnitalHom (M : VonNeumannAlgebra H) {p : M}
    (hp : IsStarProjection p) :
    cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) →⋆ₙₐ[ℂ] M where
  toFun S := ⟨liftCornerOp p.val S.val, S.property⟩
  map_zero' := Subtype.ext (liftCornerOp_zero p.val)
  map_add' S T := Subtype.ext (liftCornerOp_add p.val S.val T.val)
  map_smul' c S := Subtype.ext (liftCornerOp_smul p.val c S.val)
  map_mul' S T := Subtype.ext (liftCornerOp_mul p.val S.val T.val)
  map_star' S := Subtype.ext (liftCornerOp_star p.val S.val)

/-- Finite sum of completely positive maps. -/
noncomputable def cpSum {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {m : ℕ} (f : Fin m → A →CP B) : A →CP B :=
  CompletelyPositiveMap.ofIsNPositive (∑ i : Fin m, (f i).toLinearMap) fun k ↦ by
    classical
    have hsum : ∀ s : Finset (Fin m), TauCeti.IsNPositive k (∑ i ∈ s, (f i).toLinearMap) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact ((f i).isNPositive k).add ih
    exact hsum Finset.univ

lemma cpSum_apply {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {m : ℕ} (f : Fin m → A →CP B) (a : A) :
    cpSum f a = ∑ i : Fin m, f i a := by
  simp [cpSum, CompletelyPositiveMap.coe_ofIsNPositive]

/-- Non-unital block-diagonal embedding of `M_{k i}(ℂ)` into the direct sum matrix algebra. -/
noncomputable def embedBlockHom {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) :
    CStarMatrix (Fin (k i)) (Fin (k i)) ℂ →⋆ₙₐ[ℂ]
      CStarMatrix (Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
        (Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) ℂ :=
  (CStarMatrix.reindexₐ ℂ ℂ e).toNonUnitalStarAlgHom.comp
    (CStarMatrix.blockDiagonalSingle (n := fun i ↦ Fin (k i)) ℂ ℂ i)

lemma embedBlockHom_apply_some_some {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) (A : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ) (a b : Fin (k i)) :
    (embedBlockHom k e i A) (e ⟨i, a⟩) (e ⟨i, b⟩) = A a b := by
  change CStarMatrix.blockDiagonalSingle (n := fun i ↦ Fin (k i)) ℂ ℂ i A
      (e.symm (e ⟨i, a⟩)) (e.symm (e ⟨i, b⟩)) = A a b
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact CStarMatrix.blockDiagonalSingle_apply_same (n := fun i ↦ Fin (k i)) i A a b

lemma embedBlockHom_apply_ne_left {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    {i j : Fin m} (hij : i ≠ j) (A : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)
    (a : Fin (k j)) (s : Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) :
    (embedBlockHom k e i A) (e ⟨j, a⟩) s = 0 := by
  obtain ⟨⟨j', b⟩, rfl⟩ := e.surjective s
  change CStarMatrix.blockDiagonalSingle (n := fun i ↦ Fin (k i)) ℂ ℂ i A
      (e.symm (e ⟨j, a⟩)) (e.symm (e ⟨j', b⟩)) = 0
  rw [e.symm_apply_apply, e.symm_apply_apply]
  by_cases hjj' : j = j'
  · subst hjj'
    exact CStarMatrix.blockDiagonalSingle_apply_diag_of_ne (n := fun i ↦ Fin (k i)) hij.symm A a b
  · exact CStarMatrix.blockDiagonalSingle_apply_ne (n := fun i ↦ Fin (k i)) i A a b hjj'

lemma sum_embedBlockHom_one {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) :
    ∑ i : Fin m, embedBlockHom k e i 1 = 1 := by
  change ∑ i : Fin m, CStarMatrix.reindexₐ ℂ ℂ e
    (CStarMatrix.blockDiagonalSingle (n := fun i ↦ Fin (k i)) ℂ ℂ i 1) = 1
  rw [← map_sum, CStarMatrix.sum_blockDiagonalSingle_one, map_one]

/-- Linear projection extracting the `i`-th diagonal matrix block. -/
noncomputable def projBlockLM {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) :
    CStarMatrix (Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
      (Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) ℂ →ₗ[ℂ]
      CStarMatrix (Fin (k i)) (Fin (k i)) ℂ where
  toFun B := CStarMatrix.ofMatrix (Matrix.of fun a b ↦ B (e ⟨i, a⟩) (e ⟨i, b⟩))
  map_add' A B := by ext a b; simp [CStarMatrix.add_apply]
  map_smul' c A := by ext a b; simp [CStarMatrix.smul_apply]

/-- Completely positive compression onto the `i`-th diagonal matrix block. -/
noncomputable def projBlockCP {m : ℕ} (k : Fin m → ℕ)
    (e : (Σ i : Fin m, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
    (i : Fin m) :
    CStarMatrix (Fin (Fintype.card (Σ i : Fin m, Fin (k i))))
      (Fin (Fintype.card (Σ i : Fin m, Fin (k i)))) ℂ →CP
      CStarMatrix (Fin (k i)) (Fin (k i)) ℂ where
  toLinearMap := projBlockLM k e i
  map_cstarMatrix_nonneg' q X hX := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro y
    let N := Fintype.card (Σ i : Fin m, Fin (k i))
    let v' : Fin q → CStarMatrix (Fin N) (Fin N) ℂ := fun α ↦ embedBlockHom k e i (v α)
    let y' : Fin N → ℂ := fun r ↦
      if h : (e.symm r).1 = i then y (Fin.cast (congrArg k h) (e.symm r).2) else 0
    have hy'_apply (a : Fin (k i)) : y' (e ⟨i, a⟩) = y a := by
      dsimp only [y']
      have heq : e.symm (e ⟨i, a⟩) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
      split_ifs with h
      · congr 1; apply Fin.ext
        rw [Fin.val_cast]
        exact congrArg (fun p : Σ j, Fin (k j) ↦ p.2.val) heq
      · exact absurd (congrArg Sigma.fst heq) h
    have hy'_ne {j : Fin m} (hij : i ≠ j) (b : Fin (k j)) : y' (e ⟨j, b⟩) = 0 := by
      dsimp only [y']
      split_ifs with h
      · exact absurd (by simpa using h) hij.symm
      · rfl
    have hpos := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX v') y'
    have hL (a b : Fin (k i)) (α β : Fin q) :
        (star (v' α) * X α β * v' β) (e ⟨i, a⟩) (e ⟨i, b⟩) =
          (star (v α) * projBlockLM k e i (X α β) * v β) a b := by
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
      have hinner (x : Fin N) :
          (∑ x' : Fin N, star ((v' α) x' (e ⟨i, a⟩)) * X α β x' x) =
            ∑ x' : Fin (k i), star ((v α) x' a) * (X α β) (e ⟨i, x'⟩) x := by
        rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun x' _ ↦ ?_
          dsimp only [v']; rw [embedBlockHom_apply_some_some]
        · intro j _ hji
          refine Finset.sum_eq_zero fun x' _ ↦ ?_
          dsimp only [v']
          rw [embedBlockHom_apply_ne_left k e hji.symm (v α) x' _, star_zero, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner]
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [v']; rw [embedBlockHom_apply_some_some]; rfl
      · intro j _ hji
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        dsimp only [v']
        rw [embedBlockHom_apply_ne_left k e hji.symm (v β) x (e ⟨i, b⟩), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcomp_eq :
        (∑ r : Fin N, ∑ s : Fin N,
          star (y' r) * ((∑ α : Fin q, ∑ β : Fin q,
            star (v' α) * X α β * v' β) r s) * y' s) =
          ∑ a : Fin (k i), ∑ b : Fin (k i),
            star (y a) * ((∑ α : Fin q, ∑ β : Fin q,
              star (v α) * projBlockLM k e i (X α β) * v β) a b) * y b := by
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hy'_apply a, hy'_apply b]
          congr 2
          simp only [CStarMatrix.sum_apply]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hL a b α β
        · intro j _ hji
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [hy'_ne hji.symm b, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _ hji
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        rw [hy'_ne hji.symm a, star_zero, zero_mul, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [CStarMatrix.map_apply]
    exact hcomp_eq ▸ hpos

private lemma corner_cp_diff_norm_eq {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (hp_cent : StarProjection.IsCentralStarProjection p)
    (x : M) (y : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)) (v : H) :
    ‖(cornerLiftNonUnitalHom M hp y - p * x : M).val v‖ =
      ‖((y - centralProjHom M hp_cent x :
          cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)) :
        cornerSubspace p.val →L[ℂ] cornerSubspace p.val)
        ((cornerSubspace p.val).orthogonalProjectionOnto v)‖ := by
  have hp_eq : (p * x).val = liftCornerOp p.val (centralProjHom M hp_cent x).val := by
    change p.val * x.val = liftCornerOp p.val (compressOp p.val x.val)
    rw [liftCornerOp_compressOp (isStarProjection_coe hp)]
    have hcomm : p.val * x.val = x.val * p.val :=
      (congrArg Subtype.val (hp_cent.mul_comm x)).symm
    have hpp : p.val * p.val = p.val := congrArg Subtype.val hp.isIdempotentElem.eq
    calc p.val * x.val = (p.val * p.val) * x.val := by rw [hpp]
      _ = p.val * (p.val * x.val) := mul_assoc _ _ _
      _ = p.val * (x.val * p.val) := by rw [hcomm]
      _ = p.val * x.val * p.val := (mul_assoc _ _ _).symm
  have hsub : (cornerLiftNonUnitalHom M hp y - p * x : M).val =
      liftCornerOp p.val (y - centralProjHom M hp_cent x).val := by
    calc liftCornerOp p.val y.val - (p * x).val
        = liftCornerOp p.val y.val +
            (-1 : ℂ) • liftCornerOp p.val (centralProjHom M hp_cent x).val := by
          rw [hp_eq, neg_one_smul, sub_eq_add_neg]
      _ = liftCornerOp p.val (y.val + (-1 : ℂ) • (centralProjHom M hp_cent x).val) := by
          rw [← liftCornerOp_smul, ← liftCornerOp_add]
      _ = liftCornerOp p.val (y - centralProjHom M hp_cent x).val := by
          rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  rw [hsub]
  rfl

private noncomputable def vectorMatrixCP (M : VonNeumannAlgebra H) (u : H) :
    M →CP CStarMatrix (Fin 1) (Fin 1) ℂ where
  toLinearMap :=
    { toFun := fun a ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ ⟪u, a.val u⟫_ℂ)
      map_add' := fun a b ↦ by ext i j; simp
      map_smul' := fun c a ↦ by ext i j; simp }
  map_cstarMatrix_nonneg' q X hX := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro y
    let incl : M →CP (H →L[ℂ] H) :=
      CompletelyPositiveMap.ofNonUnitalStarAlgHom M.toStarSubalgebra.subtype.toNonUnitalStarAlgHom
    have hnn := CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp (incl.map_cstarMatrix_nonneg X hX)
      (fun α ↦ (v α 0 0 * y 0) • u)
    have heq :
        (∑ α : Fin q, ∑ β : Fin q,
            ⟪(v α 0 0 * y 0) • u, ((X.map incl) α β) ((v β 0 0 * y 0) • u)⟫_ℂ) =
          ∑ r : Fin 1, ∑ s : Fin 1, star (y r) *
            ((∑ α : Fin q, ∑ β : Fin q, star (v α) *
              CStarMatrix.ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦
                ⟪u, (X α β).val u⟫_ℂ) * v β) r s) * y s := by
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      change ⟪(v α 0 0 * y 0) • u, (X α β).val ((v β 0 0 * y 0) • u)⟫_ℂ = _
      simp only [map_smul, inner_smul_left, inner_smul_right, CStarMatrix.mul_apply,
        CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fin.sum_univ_one,
        starRingEnd_apply, star_mul]
      ring
    simp only [CStarMatrix.map_apply]
    exact heq ▸ hnn

private lemma exists_cp_sum_block_partial {M : VonNeumannAlgebra H} {m : ℕ}
    (b : Fin m → Σ k : ℕ,
      (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
      (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M)
    (hφm_1 : ∀ i, (b i).2.1 1 = 1) (hψm_1 : ∀ i, (b i).2.2.1 1 = (b i).2.2.2) :
    ∃ (N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      Φ 1 = 1 ∧ Ψ 1 = ∑ i : Fin m, (b i).2.2.2 ∧
      ∀ x : M, Ψ (Φ x) = ∑ i : Fin m, (b i).2.2.1 ((b i).2.1 x) := by
  let k : Fin m → ℕ := fun i ↦ (b i).1
  let N := Fintype.card (Σ i : Fin m, Fin (k i))
  let e := Fintype.equivFin (Σ i : Fin m, Fin (k i))
  let Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ :=
    cpSum fun i ↦
      _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
        (CompletelyPositiveMap.ofNonUnitalStarAlgHom (embedBlockHom k e i)) (b i).2.1
  let Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M :=
    cpSum fun i ↦ _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (b i).snd.snd.fst
      (projBlockCP k e i)
  have hΦ1 : Φ 1 = 1 := by
    rw [cpSum_apply]
    have h1 : (∑ i : Fin m, embedBlockHom k e i ((b i).2.1 1)) = 1 := by
      simp_rw [hφm_1]
      exact sum_embedBlockHom_one k e
    exact h1
  have hΨ1 : Ψ 1 = ∑ i : Fin m, (b i).2.2.2 := by
    have hproj1 (i : Fin m) : projBlockCP k e i 1 = 1 := by
      ext a b'
      change (1 : CStarMatrix (Fin N) (Fin N) ℂ) (e ⟨i, a⟩) (e ⟨i, b'⟩) =
        (1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ) a b'
      simp [CStarMatrix.one_apply]
    rw [cpSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (b i).2.2.1 (projBlockCP k e i 1) = (b i).2.2.2
    rw [hproj1, hψm_1]
  have hcomp (x : M) : Ψ (Φ x) = ∑ i : Fin m, (b i).2.2.1 ((b i).2.1 x) := by
    rw [cpSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (b i).2.2.1 (projBlockCP k e i (Φ x)) = _
    congr 1
    ext a b'
    change (cpSum (fun j ↦ _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom (embedBlockHom k e j)) (b j).2.1) x) (e ⟨i, a⟩)
        (e ⟨i, b'⟩) = ((b i).2.1 x) a b'
    rw [cpSum_apply, CStarMatrix.sum_apply, Finset.sum_eq_single i]
    · exact embedBlockHom_apply_some_some k e i _ a b'
    · intro j _ hji
      exact embedBlockHom_apply_ne_left k e hji _ a _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact ⟨N, Φ, Ψ, hΦ1, hΨ1, hcomp⟩

private lemma exists_cp_sum_block {M : VonNeumannAlgebra H} {m : ℕ}
    (b : Fin m → Σ k : ℕ,
      (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
      (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M)
    (hpm_sum : ∑ i : Fin m, (b i).2.2.2 = 1)
    (hφm_1 : ∀ i, (b i).2.1 1 = 1) (hψm_1 : ∀ i, (b i).2.2.1 1 = (b i).2.2.2) :
    ∃ (N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      Φ.IsContractive ∧ Ψ.IsContractive ∧ Φ 1 = 1 ∧ Ψ 1 = 1 ∧
      ∀ x : M, Ψ (Φ x) = ∑ i : Fin m, (b i).2.2.1 ((b i).2.1 x) := by
  obtain ⟨N, Φ, Ψ, hΦ1, hΨ1, hcomp⟩ := exists_cp_sum_block_partial b hφm_1 hψm_1
  have hΨ1' : Ψ 1 = 1 := hΨ1.trans hpm_sum
  have hΦc : Φ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hΦ1]
    exact CStarRing.norm_one_le
  have hΨc : Ψ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hΨ1']
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  exact ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1', hcomp⟩

private lemma exists_cp_sum_block_two {M : VonNeumannAlgebra H}
    {k₁ k₂ : ℕ}
    (φ₁ : M →CP CStarMatrix (Fin k₁) (Fin k₁) ℂ)
    (ψ₁ : CStarMatrix (Fin k₁) (Fin k₁) ℂ →CP M) (p₁ : M)
    (φ₂ : M →CP CStarMatrix (Fin k₂) (Fin k₂) ℂ)
    (ψ₂ : CStarMatrix (Fin k₂) (Fin k₂) ℂ →CP M) (p₂ : M)
    (hsum : p₁ + p₂ = 1) (hφ₁ : φ₁ 1 = 1) (hφ₂ : φ₂ 1 = 1)
    (hψ₁ : ψ₁ 1 = p₁) (hψ₂ : ψ₂ 1 = p₂) :
    ∃ (N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      Φ.IsContractive ∧ Ψ.IsContractive ∧ Φ 1 = 1 ∧ Ψ 1 = 1 ∧
      ∀ x : M, Ψ (Φ x) = ψ₁ (φ₁ x) + ψ₂ (φ₂ x) := by
  let b : Fin 2 → Σ k : ℕ,
      (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
      (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M
    | ⟨0, _⟩ => ⟨k₁, φ₁, ψ₁, p₁⟩
    | ⟨1, _⟩ => ⟨k₂, φ₂, ψ₂, p₂⟩
  have hsum' : ∑ i : Fin 2, (b i).2.2.2 = 1 := by
    rw [Fin.sum_univ_two]; exact hsum
  have hφ' : ∀ i : Fin 2, (b i).2.1 1 = 1 := fun i ↦ by
    fin_cases i
    · exact hφ₁
    · exact hφ₂
  have hψ' : ∀ i : Fin 2, (b i).2.2.1 1 = (b i).2.2.2 := fun i ↦ by
    fin_cases i
    · exact hψ₁
    · exact hψ₂
  obtain ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, hcomp⟩ := exists_cp_sum_block b hsum' hφ' hψ'
  refine ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, fun x ↦ ?_⟩
  rw [hcomp x, Fin.sum_univ_two]

private lemma central_proj_partition_rest_step {M : VonNeumannAlgebra H}
    (F : Finset M) (V : Finset H) {ε δ : ℝ} (_hε : 0 < ε) (R : ℕ)
    (p : Fin R → M) (p_rest : M) (hsum_id : (∑ n : Fin R, p n) + p_rest = 1)
    (hrest_proj : IsStarProjection p_rest)
    (hrest_cent : StarProjection.IsCentralStarProjection p_rest) (hrest0 : p_rest ≠ 0)
    (kc : Fin R → ℕ)
    (φ_n : ∀ n : Fin R, M →CP CStarMatrix (Fin (kc n)) (Fin (kc n)) ℂ)
    (ψ_n : ∀ n : Fin R, CStarMatrix (Fin (kc n)) (Fin (kc n)) ℂ →CP M)
    (hφ_n_1 : ∀ n, φ_n n 1 = 1) (hψ_n_1 : ∀ n, ψ_n n 1 = p n)
    (hRδ : (R : ℝ) * δ < ε / 2)
    (hterm_n : ∀ (n : Fin R) (x : M), x ∈ F → ∀ v ∈ V,
      ‖((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).val) v‖ < δ)
    (hR_tail : ∀ v ∈ V,
      ‖p_rest.val v‖ * (2 * (1 + ∑ y ∈ F, ‖(y : H →L[ℂ] H)‖)) < ε / 2) :
    ∃ (N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      Φ.IsContractive ∧ Ψ.IsContractive ∧ Φ 1 = 1 ∧ Ψ 1 = 1 ∧
      ∀ x ∈ F, ∀ v ∈ V,
        ‖((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v‖ < ε := by
  classical
  set C : ℝ := 1 + ∑ y ∈ F, ‖(y : H →L[ℂ] H)‖
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : H, p_rest.val w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hrest0 (Subtype.ext (ContinuousLinearMap.ext hall))
  let u₀ : H := ((‖p_rest.val w₀‖⁻¹ : ℝ) : ℂ) • p_rest.val w₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  let φ_rest : M →CP CStarMatrix (Fin 1) (Fin 1) ℂ := vectorMatrixCP M u₀
  let ψ_restHom : CStarMatrix (Fin 1) (Fin 1) ℂ →⋆ₙₐ[ℂ] M :=
    { toFun := fun B ↦ (B 0 0) • p_rest
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [add_smul]
      map_smul' := fun c A ↦ by simp [smul_smul]
      map_mul' := fun A B ↦ by
        simp only [CStarMatrix.mul_apply, Fin.sum_univ_one, smul_mul_smul_comm,
          hrest_proj.isIdempotentElem.eq]
      map_star' := fun A ↦ by
        simp only [CStarMatrix.star_apply, star_smul, hrest_proj.isSelfAdjoint.star_eq] }
  let ψ_rest : CStarMatrix (Fin 1) (Fin 1) ℂ →CP M :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom ψ_restHom
  have hφ_rest_apply (x : M) : φ_rest x 0 0 = ⟪u₀, x.val u₀⟫_ℂ := rfl
  have hφ_rest_1 : φ_rest 1 = 1 := by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, hφ_rest_apply]
    simp [inner_self_eq_norm_sq_to_K, hu₀_norm]
  have hψ_rest_1 : ψ_rest 1 = p_rest := by
    change ((1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0 0) • p_rest = p_rest
    simp
  let termCP_cast (n : Fin R) : Σ k : ℕ,
      (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
      (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M :=
    ⟨kc n, φ_n n, ψ_n n, p n⟩
  obtain ⟨N₁, Φ₁, Ψ₁, hΦ₁1, hΨ₁1, hcomp₁⟩ :=
    exists_cp_sum_block_partial termCP_cast hφ_n_1 hψ_n_1
  have hΨ₁1' : Ψ₁ 1 = ∑ n : Fin R, p n := hΨ₁1
  obtain ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, hcomp₂⟩ :=
    exists_cp_sum_block_two Φ₁ Ψ₁ (∑ n : Fin R, p n) φ_rest ψ_rest p_rest
      hsum_id hΦ₁1 hφ_rest_1 hΨ₁1' hψ_rest_1
  have hcomp_split (x : M) :
      Ψ (Φ x) = (∑ n : Fin R, ψ_n n (φ_n n x)) + ψ_rest (φ_rest x) := by
    rw [hcomp₂ x, hcomp₁ x]
  refine ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, fun x hx v hv ↦ ?_⟩
  have hdiff : ((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v =
      (∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).val) v) +
        ((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).val) v := by
    have h1 : Ψ (Φ x) - x =
        (∑ n : Fin R, (ψ_n n (φ_n n x) - p n * x)) +
          (ψ_rest (φ_rest x) - p_rest * x) := by
      calc Ψ (Φ x) - x
          = ((∑ n : Fin R, ψ_n n (φ_n n x)) + ψ_rest (φ_rest x)) -
              ((∑ n : Fin R, p n) + p_rest) * x :=
            congrArg₂ (· - ·) (hcomp_split x) (by rw [hsum_id, one_mul])
        _ = (∑ n : Fin R, (ψ_n n (φ_n n x) - p n * x)) +
              (ψ_rest (φ_rest x) - p_rest * x) := by
            rw [add_mul, Finset.sum_mul, Finset.sum_sub_distrib]
            abel
    have h2 : (Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H) =
        (∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).val)) +
          ((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).val) := by
      have hm := congrArg M.toStarSubalgebra.subtype h1
      rw [map_sub M.toStarSubalgebra.subtype (Ψ (Φ x)) x,
        map_add M.toStarSubalgebra.subtype,
        map_sum M.toStarSubalgebra.subtype] at hm
      exact hm.trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun n _ ↦ map_sub M.toStarSubalgebra.subtype _ _)
        (map_sub M.toStarSubalgebra.subtype _ _))
    have h3 := DFunLike.congr_fun h2 v
    simpa only [add_apply, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_sum, Finset.sum_apply] using h3
  have hrest_lt : ‖((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).val) v‖ < ε / 2 := by
    have hsub_eq : ((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).val) v =
        ⟪u₀, x.val u₀⟫_ℂ • (p_rest.val v) - x.val (p_rest.val v) := by
      have hcomm : (p_rest * x).val = x.val * p_rest.val :=
        (congrArg Subtype.val (hrest_cent.mul_comm x)).symm
      change (((φ_rest x 0 0) • p_rest).val - (p_rest * x).val) v = _
      rw [hφ_rest_apply x, hcomm]
      rfl
    have hnorm_in : ‖⟪u₀, x.val u₀⟫_ℂ‖ ≤ ‖x.val‖ := by
      calc ‖⟪u₀, x.val u₀⟫_ℂ‖
          ≤ ‖u₀‖ * ‖x.val u₀‖ := norm_inner_le_norm u₀ (x.val u₀)
        _ = ‖x.val u₀‖ := by rw [hu₀_norm, one_mul]
        _ ≤ ‖x.val‖ * ‖u₀‖ := (x.val).le_opNorm u₀
        _ = ‖x.val‖ := by rw [hu₀_norm, mul_one]
    have hnorm_x : ‖x.val‖ ≤ C := by
      have hx_le : ‖x.val‖ ≤ ∑ y ∈ F, ‖(y : H →L[ℂ] H)‖ :=
        Finset.single_le_sum (f := fun y : M ↦ ‖(y : H →L[ℂ] H)‖)
          (fun y _ ↦ norm_nonneg _) hx
      dsimp only [C]; linarith
    calc ‖((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).val) v‖
        = ‖⟪u₀, x.val u₀⟫_ℂ • (p_rest.val v) - x.val (p_rest.val v)‖ := by
            rw [hsub_eq]
      _ ≤ ‖⟪u₀, x.val u₀⟫_ℂ • (p_rest.val v)‖ + ‖x.val (p_rest.val v)‖ :=
          norm_sub_le _ _
      _ ≤ ‖⟪u₀, x.val u₀⟫_ℂ‖ * ‖p_rest.val v‖ +
            ‖x.val‖ * ‖p_rest.val v‖ := by
          rw [norm_smul]
          exact add_le_add_right ((x.val).le_opNorm (p_rest.val v)) _
      _ ≤ (2 * C) * ‖p_rest.val v‖ := by
          have hnn := norm_nonneg (p_rest.val v)
          nlinarith
      _ = ‖p_rest.val v‖ * (2 * C) := mul_comm _ _
      _ < ε / 2 := hR_tail v hv
  have hsum_le :
      ‖∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).val) v‖ ≤
        (R : ℝ) * δ := by
    calc ‖∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).val) v‖
        ≤ ∑ n : Fin R, ‖((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).val) v‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n : Fin R, δ := Finset.sum_le_sum fun n _ ↦ (hterm_n n x hx v hv).le
      _ = (R : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ‖((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v‖ < ε
  rw [hdiff]
  have htri := norm_add_le
    (∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n * x).val) v)
    (((ψ_rest (φ_rest x) : H →L[ℂ] H) - (p_rest * x).val) v)
  linarith [htri, hsum_le, hrest_lt, hRδ]

/-- Central-partition permanence for `HasStrongCPAP` on any complex Hilbert space. -/
theorem hasStrongCPAP_of_central_proj_partition {M : VonNeumannAlgebra H}
    (p : ℕ → M) (hp : ∀ n, IsStarProjection (p n))
    (hp_comm : ∀ n, (p n : H →L[ℂ] H) ∈ M.commutant)
    (horth : Pairwise fun i j ↦ p i * p j = 0) (hsup : projSupFamily p = 1)
    (hcpap : ∀ n,
      (cornerVonNeumannAlgebra M (p n).property (isStarProjection_coe (hp n))).HasStrongCPAP) :
    M.HasStrongCPAP := by
  classical
  have hp_cent : ∀ n, StarProjection.IsCentralStarProjection (p n) := fun n ↦
    ⟨hp n, fun a ↦ Subtype.ext (mem_commutant_iff.mp (hp_comm n) a.val a.property)⟩
  intro F V ε hε
  set C : ℝ := 1 + ∑ x ∈ F, ‖(x : H →L[ℂ] H)‖
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ x ∈ F, ‖(x : H →L[ℂ] H)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C]; linarith
  have hev_v : ∀ v ∈ V, ∀ᶠ R : ℕ in atTop,
      ‖v - ∑ n ∈ Finset.range R, (p n).val v‖ * (2 * C) < ε / 2 := fun v _ ↦ by
    have hhas := projSupFamily_hasSum_of_pairwise_mul_eq_zero p hp horth v
    rw [hsup] at hhas
    change HasSum (fun n ↦ (p n).val v) v at hhas
    have hlim :
        Tendsto (fun R : ℕ ↦ ‖v - ∑ n ∈ Finset.range R, (p n).val v‖)
          atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hhas.tendsto_sum_nat)
    have hmul : Tendsto (fun R : ℕ ↦
        ‖v - ∑ n ∈ Finset.range R, (p n).val v‖ * (2 * C)) atTop (𝓝 0) := by
      simpa using hlim.mul_const (2 * C)
    exact hmul.eventually (gt_mem_nhds (half_pos hε))
  have hev_all : ∀ᶠ R : ℕ in atTop, ∀ v ∈ V,
      ‖v - ∑ n ∈ Finset.range R, (p n).val v‖ * (2 * C) < ε / 2 := by
    induction V using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ _ h ↦ (Finset.notMem_empty _ h).elim
    | insert v₀ s _ ih =>
      have hv₀ := hev_v v₀ (Finset.mem_insert_self v₀ s)
      have hs := ih fun v hv ↦ hev_v v (Finset.mem_insert_of_mem hv)
      exact (hv₀.and hs).mono fun R ⟨hR0, hRs⟩ v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hR0
        · exact hRs v hv'
  obtain ⟨R, hR_tail⟩ := hev_all.exists
  let p_rest : M := 1 - ∑ n : Fin R, p n
  have hfin_proj : IsStarProjection (∑ n : Fin R, p n) :=
    isStarProjection_finset_sum Finset.univ (fun n : Fin R ↦ p n)
      (fun n _ ↦ hp n.val) (fun i _ j _ hij ↦ horth (Fin.val_ne_of_ne hij))
  have hrest_proj : IsStarProjection p_rest := hfin_proj.one_sub
  have hrest_cent : StarProjection.IsCentralStarProjection p_rest :=
    ⟨hrest_proj, fun a ↦ by
      dsimp only [p_rest]
      rw [sub_mul, mul_sub, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ (hp_cent n.val).mul_comm a⟩
  have hsum_range_eq : (∑ n ∈ Finset.range R, (p n).val) = (∑ n : Fin R, p n).val := by
    have h1 : (∑ n ∈ Finset.range R, p n) = ∑ n : Fin R, p n :=
      (Fin.sum_univ_eq_sum_range p R).symm
    have h2 := congrArg (fun x : M ↦ x.val) h1
    change M.toStarSubalgebra.subtype (∑ n ∈ Finset.range R, p n) =
      M.toStarSubalgebra.subtype (∑ n : Fin R, p n) at h2
    simpa [map_sum] using h2
  set δ : ℝ := ε / (2 * ((R : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hcorner : ∀ n : Fin R,
      ∃ (k : ℕ)
        (φ : cornerVonNeumannAlgebra M (p n.val).property (isStarProjection_coe (hp n.val)) →CP
          CStarMatrix (Fin k) (Fin k) ℂ)
        (ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP
          cornerVonNeumannAlgebra M (p n.val).property (isStarProjection_coe (hp n.val))),
        φ.IsContractive ∧ ψ.IsContractive ∧ φ 1 = 1 ∧ ψ 1 = 1 ∧
        ∀ x ∈ F.image (centralProjHom M (hp_cent n.val)),
          ∀ w ∈ V.image (fun v ↦ (cornerSubspace (p n.val).val).orthogonalProjectionOnto v),
            ‖((ψ (φ x) : cornerSubspace (p n.val).val →L[ℂ] cornerSubspace (p n.val).val) -
              (x : cornerSubspace (p n.val).val →L[ℂ]
                cornerSubspace (p n.val).val)) w‖ < δ :=
    fun n ↦ hcpap n.val (F.image (centralProjHom M (hp_cent n.val)))
      (V.image fun v ↦ (cornerSubspace (p n.val).val).orthogonalProjectionOnto v) hδ
  choose kc φc ψc hφc_c hψc_c hφc_1 hψc_1 happrox_c using hcorner
  let φ_n (n : Fin R) : M →CP CStarMatrix (Fin (kc n)) (Fin (kc n)) ℂ :=
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (φc n)
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (centralProjHom M (hp_cent n.val)).toNonUnitalStarAlgHom)
  let ψ_n (n : Fin R) : CStarMatrix (Fin (kc n)) (Fin (kc n)) ℂ →CP M :=
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom (cornerLiftNonUnitalHom M (hp n.val))) (ψc n)
  have hφ_n_1 (n : Fin R) : φ_n n 1 = 1 := by
    change φc n (centralProjHom M (hp_cent n.val) 1) = 1
    rw [map_one, hφc_1 n]
  have hψ_n_1 (n : Fin R) : ψ_n n 1 = p n.val := by
    change cornerLiftNonUnitalHom M (hp n.val) (ψc n 1) = p n.val
    rw [hψc_1 n]
    exact Subtype.ext (liftCornerOp_one (isStarProjection_coe (hp n.val)))
  have hterm_n (n : Fin R) (x : M) (hx : x ∈ F) (v : H) (hv : v ∈ V) :
      ‖((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.val * x).val) v‖ < δ := by
    change ‖(cornerLiftNonUnitalHom M (hp n.val)
      (ψc n (φc n (centralProjHom M (hp_cent n.val) x))) - p n.val * x : M).val v‖ < δ
    rw [corner_cp_diff_norm_eq (hp n.val) (hp_cent n.val) x _ v]
    exact happrox_c n _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩) _
      (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  by_cases hrest0 : p_rest = 0
  · have hpm_sum : ∑ n : Fin R, p n.val = 1 := by
      have hsub0 : (1 : M) - ∑ n : Fin R, p n.val = 0 := hrest0
      exact (sub_eq_zero.mp hsub0).symm
    let b₀ (n : Fin R) : Σ k : ℕ,
        (M →CP CStarMatrix (Fin k) (Fin k) ℂ) ×
        (CStarMatrix (Fin k) (Fin k) ℂ →CP M) × M :=
      ⟨kc n, φ_n n, ψ_n n, p n.val⟩
    obtain ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, hcomp⟩ :=
      exists_cp_sum_block b₀ hpm_sum hφ_n_1 hψ_n_1
    refine ⟨N, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, fun x hx v hv ↦ ?_⟩
    have hdiff : ((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v =
        ∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.val * x).val) v := by
      have h1 : Ψ (Φ x) - x = ∑ n : Fin R, (ψ_n n (φ_n n x) - p n.val * x) := by
        rw [hcomp x, Finset.sum_sub_distrib, ← Finset.sum_mul, hpm_sum, one_mul]
      have h2 : (Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H) =
          ∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.val * x).val) :=
        (map_sub M.toStarSubalgebra.subtype (Ψ (Φ x)) x).symm.trans
          ((congrArg M.toStarSubalgebra.subtype h1).trans
            (map_sum M.toStarSubalgebra.subtype _ _))
      have h3 := DFunLike.congr_fun h2 v
      simpa only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply] using h3
    change ‖((Ψ (Φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v‖ < ε
    rw [hdiff]
    calc ‖∑ n : Fin R, ((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.val * x).val) v‖
        ≤ ∑ n : Fin R, ‖((ψ_n n (φ_n n x) : H →L[ℂ] H) - (p n.val * x).val) v‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n : Fin R, δ :=
          Finset.sum_le_sum fun n _ ↦ (hterm_n n x hx v hv).le
      _ = (R : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ε := by
          dsimp only [δ]
          have hden : 0 < (2 * ((R : ℝ) + 1)) := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith [hε]
  · have hRδ : (R : ℝ) * δ < ε / 2 := by
      dsimp only [δ]
      have hden : 0 < (2 * ((R : ℝ) + 1)) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [hε]
    refine central_proj_partition_rest_step F V hε R (fun n ↦ p n.val) p_rest
      (add_sub_cancel (∑ n : Fin R, p n.val) 1) hrest_proj hrest_cent hrest0
      kc φ_n ψ_n hφ_n_1 hψ_n_1 hRδ hterm_n fun v hv ↦ ?_
    have hprest_v : p_rest.val v = v - ∑ n ∈ Finset.range R, (p n).val v := by
      dsimp only [p_rest]
      rw [Subalgebra.coe_sub, OneMemClass.coe_one, ← hsum_range_eq]
      simp [sub_apply, sum_apply]
    simpa [hprest_v, C] using hR_tail v hv

private lemma central_proj_isCentral_of_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*}
    (z : ι → M) (hz : ∀ i, StarProjection.IsCentralStarProjection (z i)) :
    StarProjection.IsCentralStarProjection (projSupFamily z) := by
  refine ⟨isStarProjection_projSupFamily z, fun a ↦ Subtype.ext ?_⟩
  have hP_proj := isStarProjection_projSupFamily z
  have ha_comm : ∀ i, (z i : H →L[ℂ] H) * a.val = a.val * (z i : H →L[ℂ] H) :=
    fun i ↦ (congrArg Subtype.val ((hz i).mul_comm a)).symm
  let U : Submodule ℂ H :=
    (⨆ i, (z i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hU_closed : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
  have hinv : U ≤ U.comap a.val.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (hU_closed.preimage a.val.continuous)
    refine Submodule.topologicalClosure_minimal _ ?_ (hU_closed.preimage a.val.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    change a.val ((z i : H →L[ℂ] H) y) ∈ U
    rw [← mul_apply_eq_comp, ← ha_comm i, mul_apply_eq_comp]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    exact Submodule.le_topologicalClosure _ ⟨a.val y, rfl⟩
  have hinv_star : U ≤ U.comap (star a).val.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (hU_closed.preimage (star a).val.continuous)
    refine Submodule.topologicalClosure_minimal _ ?_
      (hU_closed.preimage (star a).val.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    change (star a).val ((z i : H →L[ℂ] H) y) ∈ U
    have hsa_comm : (z i).val * (star a).val = (star a).val * (z i).val :=
      (congrArg Subtype.val ((hz i).mul_comm (star a))).symm
    rw [← mul_apply_eq_comp, ← hsa_comm, mul_apply_eq_comp]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    exact Submodule.le_topologicalClosure _ ⟨(star a).val y, rfl⟩
  have hP_eq : (projSupFamily z : H →L[ℂ] H) = U.starProjection := rfl
  have hPa : (projSupFamily z : H →L[ℂ] H) * a.val * (projSupFamily z : H →L[ℂ] H) =
      a.val * (projSupFamily z : H →L[ℂ] H) := by
    ext x
    have hx : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hax : a.val (U.starProjection x) ∈ U := hinv hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hax
  have hPsa : (projSupFamily z : H →L[ℂ] H) * (star a).val * (projSupFamily z : H →L[ℂ] H) =
      (star a).val * (projSupFamily z : H →L[ℂ] H) := by
    ext x
    have hx : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hax : (star a).val (U.starProjection x) ∈ U := hinv_star hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hax
  have haP : (projSupFamily z : H →L[ℂ] H) * a.val =
      (projSupFamily z : H →L[ℂ] H) * a.val * (projSupFamily z : H →L[ℂ] H) := by
    have hst := congrArg star hPsa
    have hPsa_eq : star (projSupFamily z : H →L[ℂ] H) = (projSupFamily z : H →L[ℂ] H) :=
      (isStarProjection_coe hP_proj).isSelfAdjoint.star_eq
    simpa [star_mul, hPsa_eq, mul_assoc] using hst.symm
  exact (haP.trans hPa).symm

private lemma hasStrongCPAP_corner_of_eq {M : VonNeumannAlgebra H} {a b : M}
    (ha : IsStarProjection a) (hb : IsStarProjection b) (hab : a = b)
    (hcp : (cornerVonNeumannAlgebra M a.property (isStarProjection_coe ha)).HasStrongCPAP) :
    (cornerVonNeumannAlgebra M b.property (isStarProjection_coe hb)).HasStrongCPAP := by
  subst hab
  exact hcp

/-- **Zorn central exhaustion principle for `HasStrongCPAP`**: if every nonzero central corner of
a separable von Neumann algebra `M` contains a further nonzero central corner satisfying
`HasStrongCPAP`, then `M` itself satisfies `HasStrongCPAP`. -/
theorem hasStrongCPAP_of_forall_corner_exists_central [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hstep : ∀ z : M, z ≠ 0 → StarProjection.IsCentralStarProjection z →
      ∃ (w : M) (hw : StarProjection.IsCentralStarProjection w),
        w ≠ 0 ∧ StarProjection.ProjLe w z ∧
        (cornerVonNeumannAlgebra M w.property
          (isStarProjection_coe hw.isStarProjection)).HasStrongCPAP) :
    M.HasStrongCPAP := by
  classical
  let P : Set (Set M) := {S |
    (∀ z ∈ S, ∃ hz : StarProjection.IsCentralStarProjection z, z ≠ 0 ∧
      (cornerVonNeumannAlgebra M z.property
        (isStarProjection_coe hz.isStarProjection)).HasStrongCPAP) ∧
    S.Pairwise fun a b ↦ a * b = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h ha) hb hne) (fun h ↦ (hc hT₁).2 ha (h hb) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let supS : M := projSupFamily (fun x : S ↦ x.val)
  have hS_cent : ∀ x : S, StarProjection.IsCentralStarProjection x.val :=
    fun x ↦ (hSP.1 x.val x.property).choose
  have hS_proj : ∀ x : S, IsStarProjection x.val := fun x ↦ (hS_cent x).isStarProjection
  have hsup_cent : StarProjection.IsCentralStarProjection supS :=
    central_proj_isCentral_of_projSupFamily (fun x : S ↦ x.val) hS_cent
  have hsup_eq_one : supS = 1 := by
    by_contra hne
    let rem : M := 1 - supS
    have hrem_cent : StarProjection.IsCentralStarProjection rem :=
      ⟨hsup_cent.isStarProjection.one_sub, fun a ↦ by
        rw [sub_mul, mul_sub, one_mul, mul_one, hsup_cent.mul_comm a]⟩
    have hrem_ne : rem ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    obtain ⟨w, hw_cent, hw_ne, hw_le, hw_cp⟩ := hstep rem hrem_ne hrem_cent
    have hw_orth : ∀ s ∈ S, w * s = 0 ∧ s * w = 0 := fun s hs ↦ by
      have hs_le : StarProjection.ProjLe s supS :=
        projLe_projSupFamily (fun x : S ↦ x.val) hS_proj ⟨s, hs⟩
      have hws : w * s = 0 := calc
        w * s = (w * rem) * s := by rw [hw_le.mul_eq]
        _ = w * ((1 - supS) * s) := mul_assoc w rem s
        _ = w * ((1 - supS) * (supS * s)) := by
            rw [hs_le.mul_eq_right (hS_proj ⟨s, hs⟩) hsup_cent.isStarProjection]
        _ = 0 := by
            rw [← mul_assoc (1 - supS), sub_mul, one_mul,
              hsup_cent.isStarProjection.isIdempotentElem.eq, sub_self, zero_mul, mul_zero]
      exact ⟨hws, (hw_cent.mul_comm s).trans hws⟩
    have hw_not_mem : w ∉ S := fun hwS ↦ hw_ne <| by
      have h1 := (hw_orth w hwS).1
      rwa [hw_cent.isStarProjection.isIdempotentElem.eq] at h1
    have hS'_mem : insert w S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro z (rfl | hz)
        · exact ⟨hw_cent, hw_ne, hw_cp⟩
        · exact hSP.1 z hz
      · intro a ha b hb hab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact (hw_orth b hb).1
        · exact (hw_orth a ha).2
        · exact hSP.2 ha hb hab
    have hsub : insert w S ⊆ S := hSmax hS'_mem (Set.subset_insert w S)
    exact hw_not_mem (hsub (Set.mem_insert w S))
  have hS_cnt : S.Countable :=
    countable_orthog_projections_of_separableSpace
      (fun z hz ↦ ⟨(hSP.1 z hz).choose.isStarProjection, (hSP.1 z hz).choose_spec.1⟩) hSP.2
  have _ : Countable S := hS_cnt.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let z : ℕ → M := fun n ↦ if h : ∃ x : S, f x = n then h.choose.val else 0
  have hz_cent : ∀ n, StarProjection.IsCentralStarProjection (z n) := fun n ↦ by
    dsimp only [z]; split_ifs with h
    · exact hS_cent h.choose
    · exact ⟨IsStarProjection.zero M, fun a ↦ by simp⟩
  have hz_proj : ∀ n, IsStarProjection (z n) := fun n ↦ (hz_cent n).isStarProjection
  have hz_orth : Pairwise fun i j ↦ z i * z j = 0 := fun i j hij ↦ by
    dsimp only [z]
    split_ifs with hi hj
    · have hne : hi.choose ≠ hj.choose := fun heq ↦ hij <| by
        rw [← hi.choose_spec, ← hj.choose_spec, heq]
      exact hSP.2 hi.choose.property hj.choose.property (Subtype.coe_ne_coe.mpr hne)
    · simp
    · simp
    · simp
  have hz_cp : ∀ n,
      (cornerVonNeumannAlgebra M (z n).property (isStarProjection_coe (hz_proj n))).HasStrongCPAP :=
    fun n ↦ by
      by_cases h : ∃ x : S, f x = n
      · have hzn : h.choose.val = z n := by dsimp only [z]; simp [h]
        exact hasStrongCPAP_corner_of_eq (hS_proj h.choose) (hz_proj n) hzn
          (hSP.1 h.choose.val h.choose.property).choose_spec.2
      · have hzn : (0 : M) = z n := by dsimp only [z]; simp [h]
        have hsub0 : Subsingleton (cornerSubspace (0 : M).val) :=
          ⟨fun a b ↦ Subtype.ext <| by
            have ha0 : (0 : H →L[ℂ] H) a.val = a.val := mem_cornerSubspace_iff.mp a.property
            have hb0 : (0 : H →L[ℂ] H) b.val = b.val := mem_cornerSubspace_iff.mp b.property
            rw [zero_apply] at ha0 hb0
            exact ha0.symm.trans hb0⟩
        exact hasStrongCPAP_corner_of_eq (.zero M) (hz_proj n) hzn
          (HasStrongCPAP.of_subsingleton _)
  have hz_sup : projSupFamily z = 1 := by
    have h1 : StarProjection.ProjLe supS (projSupFamily z) := by
      refine projSupFamily_projLe hS_proj (isStarProjection_projSupFamily z) fun x ↦ ?_
      have hx_eq : z (f x) = x.val := by
        dsimp only [z]; split_ifs with hex
        · exact congrArg Subtype.val (hf hex.choose_spec)
        · exact absurd ⟨x, rfl⟩ hex
      rw [← hx_eq]
      exact projLe_projSupFamily z hz_proj (f x)
    have h2 : StarProjection.ProjLe (projSupFamily z) 1 := StarProjection.projLe_one_right _
    rw [hsup_eq_one] at h1
    exact (h1.antisymm (.one M) (isStarProjection_projSupFamily z) h2).symm
  exact hasStrongCPAP_of_central_proj_partition z hz_proj
    (fun n ↦ mem_commutant_iff.mpr fun a ha ↦
      congrArg Subtype.val ((hz_cent n).mul_comm ⟨a, ha⟩))
    (fun {i j} hij ↦ hz_orth hij) hz_sup hz_cp

end CentralPartitionCPAP

end VonNeumannAlgebra

