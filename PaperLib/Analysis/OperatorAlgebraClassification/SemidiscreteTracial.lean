/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteHaagerup
public import PaperLib.Analysis.OperatorAlgebraClassification.TracialAFD
public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupBridge

import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
import PaperLib.Analysis.OperatorAlgebraClassification.TracialSlice
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.Amplification

/-!
# Strong CPAP for Subsingleton Spaces and Matrix Amplifications

This module establishes two basic properties of `VonNeumannAlgebra.HasStrongCPAP`:
* `VonNeumannAlgebra.HasStrongCPAP.of_subsingleton`: every von Neumann algebra on a `Subsingleton`
  Hilbert space satisfies `HasStrongCPAP`.
* `VonNeumannAlgebra.HasStrongCPAP.matrixVNA`: finite matrix amplification preserves
  `HasStrongCPAP`.
-/

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix
open TauCeti

namespace VonNeumannAlgebra

section MatrixCPAP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private local instance instStarOrderedRingMatrixVNA {M : VonNeumannAlgebra H} {n : ℕ} :
    StarOrderedRing (M.matrixVNA n) :=
  Subtype.starOrderedRing _

/-- Every von Neumann algebra on a `Subsingleton` Hilbert space satisfies `HasStrongCPAP`. -/
public theorem HasStrongCPAP.of_subsingleton [Subsingleton H] (M : VonNeumannAlgebra H) :
    M.HasStrongCPAP := by
  intro _ _ _ hε
  have _ : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
    ⟨fun a b ↦ CStarMatrix.ext fun i _ ↦ i.elim0⟩
  refine ⟨0, 0, 0, CompletelyPositiveMap.isContractive_zero,
    CompletelyPositiveMap.isContractive_zero, Subsingleton.elim _ _, Subsingleton.elim _ _,
    fun x _ v _ ↦ by
      have hv : v = 0 := Subsingleton.elim v 0
      simpa [hv] using hε⟩

private lemma cstarMatrix_vna_inner_nonneg {M : VonNeumannAlgebra H} {N : ℕ}
    (T : CStarMatrix (Fin N) (Fin N) M) (hT : 0 ≤ T) (η : Fin N → H) :
    0 ≤ ∑ α : Fin N, ∑ β : Fin N, ⟪η α, (T α β).val (η β)⟫_ℂ := by
  let incl : M →CP (H →L[ℂ] H) :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom M.toStarSubalgebra.subtype.toNonUnitalStarAlgHom
  have hT' : 0 ≤ T.map incl := incl.map_cstarMatrix_nonneg T hT
  exact (CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp hT') η

private lemma complex_nonneg_star {z : ℂ} (hz : 0 ≤ z) : 0 ≤ star z := by
  rw [Complex.nonneg_iff] at hz ⊢
  exact ⟨by simpa using hz.1, by simp [← hz.2]⟩

private lemma matrixCPMapPhi_lhs_eq {k n m : ℕ} (hk : 0 < k)
    (A : Fin m → Fin m → Fin n → Fin n → CStarMatrix (Fin k) (Fin k) ℂ)
    (w : Fin m → CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ) (y : Fin (k * n) → ℂ) :
    let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
    let e' : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
    let η (p : Fin m) (a : Fin k) (i : Fin n) : ℂ :=
      ∑ s : Fin (k * n), w p (e.symm (a, i)) s * y s
    let u : Fin (m * n) → CStarMatrix (Fin k) (Fin k) ℂ := fun α ↦
      CStarMatrix.ofMatrix (Matrix.of fun a b ↦
        if b = ⟨0, hk⟩ then η (e' α).1 a (e' α).2 else 0)
    (∑ α : Fin (m * n), ∑ β : Fin (m * n),
      star (u α) * A (e' α).1 (e' β).1 (e' α).2 (e' β).2 * u β) ⟨0, hk⟩ ⟨0, hk⟩ =
      ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin k, ∑ b : Fin k,
        star (η p a i) * A p q i j a b * η q b j := by
  intro e e' η u
  rw [← e'.symm.sum_comp]
  simp_rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
  simp only [CStarMatrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, u,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply, ↓reduceIte, e'.apply_symm_apply]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private lemma matrixCPMapPhi_rhs_eq {k n m : ℕ}
    (A : Fin m → Fin m → Fin n → Fin n → CStarMatrix (Fin k) (Fin k) ℂ)
    (w : Fin m → CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ) (y : Fin (k * n) → ℂ) :
    let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
    let η (p : Fin m) (a : Fin k) (i : Fin n) : ℂ :=
      ∑ s : Fin (k * n), w p (e.symm (a, i)) s * y s
    (∑ r : Fin (k * n), ∑ s : Fin (k * n),
      star (y r) * ((∑ p : Fin m, ∑ q : Fin m,
        star (w p) * CStarMatrix.ofMatrix (Matrix.of fun r' s' ↦
          A p q (e r').2 (e s').2 (e r').1 (e s').1) * w q) r s) * y s) =
      ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin k, ∑ b : Fin k,
        star (η p a i) * A p q i j a b * η q b j := by
  intro e η
  let g (p q : Fin m) (r s : Fin (k * n)) : ℂ :=
    star (y r) * ((star (w p) * CStarMatrix.ofMatrix (Matrix.of fun r' s' ↦
      A p q (e r').2 (e s').2 (e r').1 (e s').1) * w q) r s) * y s
  simp only [CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  trans ∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin (k * n), ∑ s : Fin (k * n), g p q r s
  · trans ∑ r : Fin (k * n), ∑ p : Fin m, ∑ s : Fin (k * n), ∑ q : Fin m, g p q r s
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    trans ∑ r : Fin (k * n), ∑ q : Fin m, ∑ s : Fin (k * n), g p q r s
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    exact Finset.sum_comm
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hcomp : ∀ f : Fin (k * n) → Fin (k * n) → ℂ,
      (∑ r : Fin (k * n), ∑ s : Fin (k * n),
        star (y r) * ((star (w p) * CStarMatrix.ofMatrix (Matrix.of f) * w q) r s) * y s) =
      ∑ u1 : Fin (k * n), ∑ u2 : Fin (k * n),
        star (∑ r : Fin (k * n), w p u1 r * y r) * f u1 u2 *
          (∑ s : Fin (k * n), w q u2 s * y s) := fun f ↦ by
    let h (u1 u2 r s : Fin (k * n)) : ℂ :=
      star (y r) * (star (w p u1 r) * f u1 u2 * w q u2 s) * y s
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    trans ∑ u2 : Fin (k * n), ∑ u1 : Fin (k * n), ∑ r : Fin (k * n), ∑ s : Fin (k * n),
        h u1 u2 r s
    · trans ∑ r : Fin (k * n), ∑ u2 : Fin (k * n), ∑ s : Fin (k * n), ∑ u1 : Fin (k * n),
          h u1 u2 r s
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u2 _ ↦ ?_
      trans ∑ r : Fin (k * n), ∑ u1 : Fin (k * n), ∑ s : Fin (k * n), h u1 u2 r s
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      exact Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u1 _ ↦ Finset.sum_congr rfl fun u2 _ ↦ ?_
    simp only [star_sum, star_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [h]
    ring
  rw [hcomp fun u1 u2 ↦ A p q (e u1).2 (e u2).2 (e u1).1 (e u2).1]
  trans ∑ a : Fin k, ∑ i : Fin n, ∑ b : Fin k, ∑ j : Fin n,
      star (η p a i) * A p q i j a b * η q b j
  · rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [η, e.apply_symm_apply]
  · trans ∑ i : Fin n, ∑ a : Fin k, ∑ b : Fin k, ∑ j : Fin n,
        star (η p a i) * A p q i j a b * η q b j
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ a : Fin k, ∑ j : Fin n, ∑ b : Fin k,
        star (η p a i) * A p q i j a b * η q b j
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    exact Finset.sum_comm

private lemma matrixCPMapPhi_nonneg {M : VonNeumannAlgebra H} {k n : ℕ}
    (φ : M →CP CStarMatrix (Fin k) (Fin k) ℂ) (m : ℕ)
    (Y : CStarMatrix (Fin m) (Fin m) (matrixVNA M n)) (hY : 0 ≤ Y) :
    0 ≤ Y.map (fun T ↦
      let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
      CStarMatrix.ofMatrix (Matrix.of fun r s ↦
        (φ ⟨T.val.piLpEntry (e r).2 (e s).2, mem_matrixVNA_iff.mp T.property _ _⟩)
          (e r).1 (e s).1)) := by
  by_cases hk : k = 0
  · subst hk
    have _ : Subsingleton (CStarMatrix (Fin m) (Fin m)
        (CStarMatrix (Fin (0 * n)) (Fin (0 * n)) ℂ)) :=
      ⟨fun A B ↦ CStarMatrix.ext fun p q ↦ CStarMatrix.ext fun r _ ↦ by
        have : 0 * n = 0 := zero_mul n
        exact Fin.elim0 (this ▸ r)⟩
    rw [Subsingleton.elim (Y.map _) 0]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro w
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro y
  let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
  let e' : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let Z : CStarMatrix (Fin (m * n)) (Fin (m * n)) M :=
    CStarMatrix.ofMatrix (Matrix.of fun α β ↦
      ⟨(Y (e' α).1 (e' β).1).val.piLpEntry (e' α).2 (e' β).2,
        mem_matrixVNA_iff.mp (Y _ _).property _ _⟩)
  have hZ : 0 ≤ Z := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro u
    rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
      ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    have hZ_sa : ∀ α β : Fin (m * n), star (Z α β) = Z β α := fun α β ↦ by
      have hY_sa : star (Y (e' α).1 (e' β).1) = Y (e' β).1 (e' α).1 := by
        have h := congrArg (fun X : CStarMatrix (Fin m) (Fin m) (matrixVNA M n) ↦
          X (e' β).1 (e' α).1) (IsSelfAdjoint.of_nonneg hY).star_eq
        simpa [CStarMatrix.star_apply] using h
      apply Subtype.ext
      change star ((Y (e' α).1 (e' β).1).val.piLpEntry (e' α).2 (e' β).2) =
        (Y (e' β).1 (e' α).1).val.piLpEntry (e' β).2 (e' α).2
      have h1 : (Y (e' β).1 (e' α).1).val = star (Y (e' α).1 (e' β).1).val := by
        rw [← hY_sa, StarMemClass.coe_star]
      rw [h1, ContinuousLinearMap.piLpEntry_star]
    refine ⟨?_, fun ξ ↦ ?_⟩
    · rw [IsSelfAdjoint, ← StarMemClass.coe_star]
      congr 1
      simp_rw [star_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [star_mul, star_star, hZ_sa β α, mul_assoc]
    · let inclY : matrixVNA M n →CP (Hn H n →L[ℂ] Hn H n) :=
        CompletelyPositiveMap.ofNonUnitalStarAlgHom
          (matrixVNA M n).toStarSubalgebra.subtype.toNonUnitalStarAlgHom
      have hY_clm :=
        CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp (inclY.map_cstarMatrix_nonneg Y hY)
      let v : Fin m → Hn H n := fun p ↦
        WithLp.toLp 2 fun i ↦ (u (e'.symm (p, i))).val ξ
      have hv := hY_clm v
      have hcoe_sum : (∑ α : Fin (m * n), ∑ β : Fin (m * n),
            star (u α) * Z α β * u β).val =
          ∑ α : Fin (m * n), ∑ β : Fin (m * n),
            star (u α).val * (Z α β).val * (u β).val := by
        change M.toStarSubalgebra.subtype _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ map_sum M.toStarSubalgebra.subtype _ _
      rw [hcoe_sum, sum_apply]
      simp only [sum_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        sum_inner, ContinuousLinearMap.adjoint_inner_left]
      have heq : (∑ α : Fin (m * n), ∑ β : Fin (m * n),
            ⟪(u α).val ξ, (Z α β).val ((u β).val ξ)⟫_ℂ) =
          ∑ p : Fin m, ∑ q : Fin m, ⟪v p, (Y p q).val (v q)⟫_ℂ := by
        rw [← e'.symm.sum_comp]
        simp_rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [PiLp.inner_apply, (Y p q).val.apply_eq_sum_piLpEntry, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Z, v, ContinuousLinearMap.piLpEntry_apply]
      have hnn : 0 ≤ ∑ α : Fin (m * n), ∑ β : Fin (m * n),
          ⟪(Z α β).val ((u β).val ξ), (u α).val ξ⟫_ℂ := by
        have hpos : 0 ≤ ∑ α : Fin (m * n), ∑ β : Fin (m * n),
            ⟪(u α).val ξ, (Z α β).val ((u β).val ξ)⟫_ℂ := heq ▸ hv
        have hstar : star (∑ α : Fin (m * n), ∑ β : Fin (m * n),
              ⟪(u α).val ξ, (Z α β).val ((u β).val ξ)⟫_ℂ) =
            ∑ α : Fin (m * n), ∑ β : Fin (m * n),
              ⟪(Z α β).val ((u β).val ξ), (u α).val ξ⟫_ℂ := by
          simp [star_sum]
        rw [← hstar]
        exact complex_nonneg_star hpos
      exact hnn
  have hZφ : 0 ≤ Z.map φ := φ.map_cstarMatrix_nonneg Z hZ
  let A (p q : Fin m) (i j : Fin n) : CStarMatrix (Fin k) (Fin k) ℂ :=
    φ ⟨(Y p q).val.piLpEntry i j, mem_matrixVNA_iff.mp (Y p q).property i j⟩
  let η (p : Fin m) (a : Fin k) (i : Fin n) : ℂ :=
    ∑ s : Fin (k * n), w p (e.symm (a, i)) s * y s
  let u : Fin (m * n) → CStarMatrix (Fin k) (Fin k) ℂ := fun α ↦
    CStarMatrix.ofMatrix (Matrix.of fun a b ↦
      if b = ⟨0, hk_pos⟩ then η (e' α).1 a (e' α).2 else 0)
  have hZφ_u := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hZφ u
  have hz := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hZφ_u
    (fun c ↦ if c = ⟨0, hk_pos⟩ then 1 else 0)
  have hz_eq : (∑ c : Fin k, ∑ d : Fin k,
        star (if c = ⟨0, hk_pos⟩ then (1 : ℂ) else 0) *
          ((∑ α : Fin (m * n), ∑ β : Fin (m * n),
            star (u α) * (Z.map φ) α β * u β) c d) *
          (if d = ⟨0, hk_pos⟩ then (1 : ℂ) else 0)) =
      (∑ α : Fin (m * n), ∑ β : Fin (m * n),
        star (u α) * (Z.map φ) α β * u β) ⟨0, hk_pos⟩ ⟨0, hk_pos⟩ := by
    simp
  have hZA : ∀ α β : Fin (m * n),
      (Z.map φ) α β = A (e' α).1 (e' β).1 (e' α).2 (e' β).2 := fun α β ↦ rfl
  have hL := matrixCPMapPhi_lhs_eq hk_pos A w y
  have hR := matrixCPMapPhi_rhs_eq A w y
  have h00 : (∑ α : Fin (m * n), ∑ β : Fin (m * n),
        star (u α) * (Z.map φ) α β * u β) ⟨0, hk_pos⟩ ⟨0, hk_pos⟩ =
      ∑ r : Fin (k * n), ∑ s : Fin (k * n),
        star (y r) * ((∑ p : Fin m, ∑ q : Fin m,
          star (w p) * CStarMatrix.ofMatrix (Matrix.of fun r' s' ↦
            A p q (e r').2 (e s').2 (e r').1 (e s').1) * w q) r s) * y s := by
    simp_rw [hZA]
    exact hL.trans hR.symm
  change 0 ≤ ∑ r : Fin (k * n), ∑ s : Fin (k * n),
    star (y r) * ((∑ p : Fin m, ∑ q : Fin m,
      star (w p) * CStarMatrix.ofMatrix (Matrix.of fun r' s' ↦
        A p q (e r').2 (e s').2 (e r').1 (e s').1) * w q) r s) * y s
  rw [← h00, ← hz_eq]
  exact hz

private noncomputable def matrixCPMapPhi {M : VonNeumannAlgebra H} {k n : ℕ}
    (φ : M →CP CStarMatrix (Fin k) (Fin k) ℂ) :
    matrixVNA M n →CP CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ where
  toLinearMap :=
    { toFun := fun T ↦
        let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
        CStarMatrix.ofMatrix (Matrix.of fun r s ↦
          (φ ⟨T.val.piLpEntry (e r).2 (e s).2, mem_matrixVNA_iff.mp T.property _ _⟩)
            (e r).1 (e s).1)
      map_add' := fun T S ↦ by
        ext r s
        have hadd : ∀ i j : Fin n, (T + S).val.piLpEntry i j =
            T.val.piLpEntry i j + S.val.piLpEntry i j := fun i j ↦ by
          ext y; simp
        have hsub : (⟨(T + S).val.piLpEntry (finProdFinEquiv.symm r).2
              (finProdFinEquiv.symm s).2, mem_matrixVNA_iff.mp (T + S).property _ _⟩ : M) =
            ⟨T.val.piLpEntry (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2,
              mem_matrixVNA_iff.mp T.property _ _⟩ +
            ⟨S.val.piLpEntry (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2,
              mem_matrixVNA_iff.mp S.property _ _⟩ :=
          Subtype.ext (hadd _ _)
        change (φ _) _ _ = (φ _) _ _ + (φ _) _ _
        rw [hsub, map_add, CStarMatrix.add_apply]
      map_smul' := fun c T ↦ by
        ext r s
        have hsm : ∀ i j : Fin n, (c • T).val.piLpEntry i j = c • T.val.piLpEntry i j :=
          fun i j ↦ by ext y; simp
        have hsub : (⟨(c • T).val.piLpEntry (finProdFinEquiv.symm r).2
              (finProdFinEquiv.symm s).2, mem_matrixVNA_iff.mp (c • T).property _ _⟩ : M) =
            c • ⟨T.val.piLpEntry (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2,
              mem_matrixVNA_iff.mp T.property _ _⟩ :=
          Subtype.ext (hsm _ _)
        change (φ _) _ _ = c * (φ _) _ _
        rw [hsub, map_smul, CStarMatrix.smul_apply, smul_eq_mul] }
  map_cstarMatrix_nonneg' := fun m Y hY ↦ matrixCPMapPhi_nonneg φ m Y hY

private lemma matrixCPMapPsi_lhs_eq {k n m : ℕ} (hkn : 0 < k * n)
    (X : CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ))
    (w : Fin (m * n) → CStarMatrix (Fin k) (Fin k) ℂ) (y : Fin k → ℂ) :
    let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
    let e' : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
    let η (p : Fin m) (a : Fin k) (i : Fin n) : ℂ :=
      ∑ b : Fin k, w (e'.symm (p, i)) a b * y b
    let c₀ : Fin (k * n) := ⟨0, hkn⟩
    let u : Fin m → CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ := fun p ↦
      CStarMatrix.ofMatrix (Matrix.of fun r c ↦
        if c = c₀ then η p (e r).1 (e r).2 else 0)
    (∑ p : Fin m, ∑ q : Fin m, star (u p) * X p q * u q) c₀ c₀ =
      ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin n, ∑ j : Fin n, ∑ a' : Fin k, ∑ b' : Fin k,
        star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j := by
  intro e e' η c₀ u
  simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    u, CStarMatrix.ofMatrix_apply, Matrix.of_apply, ↓reduceIte]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul, e.apply_symm_apply]
  calc (∑ b' : Fin k, ∑ j : Fin n, ∑ a' : Fin k, ∑ i : Fin n,
        star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j)
      = ∑ a' : Fin k, ∑ i : Fin n, ∑ b' : Fin k, ∑ j : Fin n,
          star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j := by
        trans ∑ b' : Fin k, ∑ a' : Fin k, ∑ j : Fin n, ∑ i : Fin n,
            star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j
        · exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        trans ∑ b' : Fin k, ∑ i : Fin n, ∑ j : Fin n,
            star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j
        · exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_comm
        exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a' : Fin k, ∑ b' : Fin k,
          star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j := by
        trans ∑ a' : Fin k, ∑ i : Fin n, ∑ j : Fin n, ∑ b' : Fin k,
            star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j
        · exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        trans ∑ i : Fin n, ∑ a' : Fin k, ∑ j : Fin n, ∑ b' : Fin k,
            star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j
        · exact Finset.sum_comm
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private lemma matrixCPMapPsi_rhs_eq {k n m : ℕ}
    (X : CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ))
    (w : Fin (m * n) → CStarMatrix (Fin k) (Fin k) ℂ) (y : Fin k → ℂ) :
    let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
    let e' : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
    let blk (p q : Fin m) (i j : Fin n) : CStarMatrix (Fin k) (Fin k) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun a b ↦
        (X p q) (e.symm (a, i)) (e.symm (b, j)))
    let Y : CStarMatrix (Fin (m * n)) (Fin (m * n)) (CStarMatrix (Fin k) (Fin k) ℂ) :=
      CStarMatrix.ofMatrix (Matrix.of fun α β ↦
        blk (e' α).1 (e' β).1 (e' α).2 (e' β).2)
    let η (p : Fin m) (a : Fin k) (i : Fin n) : ℂ :=
      ∑ b : Fin k, w (e'.symm (p, i)) a b * y b
    (∑ a : Fin k, ∑ b : Fin k,
      star (y a) * ((∑ α : Fin (m * n), ∑ β : Fin (m * n),
        star (w α) * Y α β * w β) a b) * y b) =
      ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin n, ∑ j : Fin n, ∑ a' : Fin k, ∑ b' : Fin k,
        star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j := by
  intro e e' blk Y η
  have hpull_ab :
      (∑ a : Fin k, ∑ b : Fin k, ∑ α : Fin (m * n), ∑ β : Fin (m * n),
        ∑ b' : Fin k, ∑ a' : Fin k,
          star (y a) * (star (w α a' a) * (Y α β) a' b' * w β b' b) * y b) =
      ∑ α : Fin (m * n), ∑ β : Fin (m * n), ∑ a' : Fin k, ∑ b' : Fin k,
        ∑ a : Fin k, ∑ b : Fin k,
          star (y a) * (star (w α a' a) * (Y α β) a' b' * w β b' b) * y b := by
    have hb_in : ∀ a : Fin k,
        (∑ b : Fin k, ∑ α : Fin (m * n), ∑ β : Fin (m * n),
          ∑ b' : Fin k, ∑ a' : Fin k,
            star (y a) * (star (w α a' a) * (Y α β) a' b' * w β b' b) * y b) =
        ∑ α : Fin (m * n), ∑ β : Fin (m * n), ∑ a' : Fin k, ∑ b' : Fin k,
          ∑ b : Fin k,
            star (y a) * (star (w α a' a) * (Y α β) a' b' * w β b' b) * y b :=
      fun a ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        trans ∑ b' : Fin k, ∑ a' : Fin k, ∑ b : Fin k,
            star (y a) * (star (w α a' a) * (Y α β) a' b' * w β b' b) * y b
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_comm
        exact Finset.sum_comm
    simp_rw [hb_in]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_comm
  have hcomp (p q : Fin m) (i j : Fin n) (a' b' : Fin k) :
      (∑ a : Fin k, ∑ b : Fin k,
        star (y a) * (star (w (e'.symm (p, i)) a' a) *
          (X p q) (e.symm (a', i)) (e.symm (b', j)) *
          w (e'.symm (q, j)) b' b) * y b) =
      star (η p a' i) * (X p q) (e.symm (a', i)) (e.symm (b', j)) * η q b' j := by
    symm
    dsimp only [η]
    simp only [star_sum, star_mul]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [hpull_ab, ← e'.symm.sum_comp]
  simp_rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
  trans ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin n, ∑ j : Fin n,
      ∑ a' : Fin k, ∑ b' : Fin k, ∑ a : Fin k, ∑ b : Fin k,
        star (y a) * (star (w (e'.symm (p, i)) a' a) *
          (Y (e'.symm (p, i)) (e'.symm (q, j))) a' b' *
          w (e'.symm (q, j)) b' b) * y b
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    have hY_entry :
        (Y (e'.symm (p, i)) (e'.symm (q, j))) a' b' =
          (X p q) (e.symm (a', i)) (e.symm (b', j)) := by
      simp [Y, blk, e'.apply_symm_apply]
    rw [hY_entry]
    exact hcomp p q i j a' b'

private lemma matrixCPMapPsi_nonneg {M : VonNeumannAlgebra H} {k n : ℕ}
    (ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP M) (m : ℕ)
    (X : CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ)) (hX : 0 ≤ X) :
    0 ≤ X.map (fun A ↦
      let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
      (⟨ContinuousLinearMap.ofPiLpEntries fun i j ↦
          (ψ (CStarMatrix.ofMatrix (Matrix.of fun a b ↦
            A (e.symm (a, i)) (e.symm (b, j))))).val,
        mem_matrixVNA_iff.mpr fun i j ↦ by
          rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
          exact (ψ _).property⟩ : matrixVNA M n)) := by
  by_cases hn : n = 0
  · subst hn
    have _ : Subsingleton (Hn H 0) := ⟨fun u v ↦ by ext i; exact i.elim0⟩
    have _ : Subsingleton (matrixVNA M 0) :=
      ⟨fun A B ↦ Subtype.ext (ContinuousLinearMap.ext fun u ↦ by
        rw [Subsingleton.elim u 0, map_zero, map_zero])⟩
    have _ : Subsingleton (CStarMatrix (Fin m) (Fin m) (matrixVNA M 0)) :=
      ⟨fun A B ↦ CStarMatrix.ext fun p q ↦ Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (X.map _) 0]
  by_cases hk : k = 0
  · subst hk
    have _ : Subsingleton (CStarMatrix (Fin (0 * n)) (Fin (0 * n)) ℂ) :=
      ⟨fun A B ↦ CStarMatrix.ext fun r _ ↦ by
        have : 0 * n = 0 := zero_mul n
        exact Fin.elim0 (this ▸ r)⟩
    have hX0 : X.map (fun A ↦
        let e : Fin (0 * n) ≃ Fin 0 × Fin n := finProdFinEquiv.symm
        (⟨ContinuousLinearMap.ofPiLpEntries fun i j ↦
            (ψ (CStarMatrix.ofMatrix (Matrix.of fun a b ↦
              A (e.symm (a, i)) (e.symm (b, j))))).val,
          mem_matrixVNA_iff.mpr fun i j ↦ by
            rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
            exact (ψ _).property⟩ : matrixVNA M n)) = 0 := by
      refine CStarMatrix.ext fun p q ↦ Subtype.ext <|
        ContinuousLinearMap.ext_piLpEntry fun i j ↦ ?_
      simp only [CStarMatrix.map_apply, CStarMatrix.zero_apply]
      change (ContinuousLinearMap.ofPiLpEntries _).piLpEntry i j =
        (0 : Hn H n →L[ℂ] Hn H n).piLpEntry i j
      rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_zero]
      have hsub0 : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
        ⟨fun A B ↦ CStarMatrix.ext fun a _ ↦ a.elim0⟩
      have hψ0 : ∀ A : CStarMatrix (Fin 0) (Fin 0) ℂ, (ψ A).val = 0 := fun A ↦ by
        rw [Subsingleton.elim A 0, map_zero]; rfl
      exact hψ0 _
    rw [hX0]
  have hkn_pos : 0 < k * n := Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hn)
  let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
  let e' : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let blk (p q : Fin m) (i j : Fin n) : CStarMatrix (Fin k) (Fin k) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun a b ↦
      (X p q) (e.symm (a, i)) (e.symm (b, j)))
  let Y : CStarMatrix (Fin (m * n)) (Fin (m * n)) (CStarMatrix (Fin k) (Fin k) ℂ) :=
    CStarMatrix.ofMatrix (Matrix.of fun α β ↦
      blk (e' α).1 (e' β).1 (e' α).2 (e' β).2)
  have hY : 0 ≤ Y := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro y
    let η (p : Fin m) (a : Fin k) (i : Fin n) : ℂ :=
      ∑ b : Fin k, w (e'.symm (p, i)) a b * y b
    let c₀ : Fin (k * n) := ⟨0, hkn_pos⟩
    let u : Fin m → CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ := fun p ↦
      CStarMatrix.ofMatrix (Matrix.of fun r c ↦
        if c = c₀ then η p (e r).1 (e r).2 else 0)
    have hXu := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX u
    have hz := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hXu
      (fun c ↦ if c = c₀ then 1 else 0)
    have hz_eq : (∑ c : Fin (k * n), ∑ d : Fin (k * n),
          star (if c = c₀ then (1 : ℂ) else 0) *
            ((∑ p : Fin m, ∑ q : Fin m, star (u p) * X p q * u q) c d) *
            (if d = c₀ then (1 : ℂ) else 0)) =
        (∑ p : Fin m, ∑ q : Fin m, star (u p) * X p q * u q) c₀ c₀ := by
      simp
    have h00 : (∑ p : Fin m, ∑ q : Fin m, star (u p) * X p q * u q) c₀ c₀ =
        ∑ a : Fin k, ∑ b : Fin k,
          star (y a) * ((∑ α : Fin (m * n), ∑ β : Fin (m * n),
            star (w α) * Y α β * w β) a b) * y b :=
      (matrixCPMapPsi_lhs_eq hkn_pos X w y).trans (matrixCPMapPsi_rhs_eq X w y).symm
    rw [← h00]
    exact hz_eq ▸ hz
  have hYψ : 0 ≤ Y.map ψ := ψ.map_cstarMatrix_nonneg Y hY
  have hYψ_sa : ∀ α β : Fin (m * n), star (ψ (Y α β)) = ψ (Y β α) := fun α β ↦ by
    have h := congrArg
      (fun Z : CStarMatrix (Fin (m * n)) (Fin (m * n)) M ↦ Z β α)
      (IsSelfAdjoint.of_nonneg hYψ).star_eq
    simpa [CStarMatrix.star_apply, CStarMatrix.map_apply] using h
  have hblk_sa (p q : Fin m) (i j : Fin n) :
      star (ψ (blk p q i j)).val = (ψ (blk q p j i)).val := by
    have h := congrArg Subtype.val (hYψ_sa (e'.symm (p, i)) (e'.symm (q, j)))
    have h1 : Y (e'.symm (p, i)) (e'.symm (q, j)) = blk p q i j := by
      simp [Y, e'.apply_symm_apply]
    have h2 : Y (e'.symm (q, j)) (e'.symm (p, i)) = blk q p j i := by
      simp [Y, e'.apply_symm_apply]
    rw [h1, h2, StarMemClass.coe_star] at h
    exact h
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero,
    ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  let F : Fin m → Fin m → matrixVNA M n := fun p q ↦
    ⟨ContinuousLinearMap.ofPiLpEntries fun i j ↦ (ψ (blk p q i j)).val,
      mem_matrixVNA_iff.mpr fun i j ↦ by
        rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
        exact (ψ _).property⟩
  have hcoe_sum' :
      (∑ p : Fin m, ∑ q : Fin m, star (v p) * F p q * v q).val =
        ∑ p : Fin m, ∑ q : Fin m, star (v p).val * (F p q).val * (v q).val := by
    change (matrixVNA M n).toStarSubalgebra.subtype _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ map_sum (matrixVNA M n).toStarSubalgebra.subtype _ _
  have hPsi_sa : ∀ p q : Fin m, star (F p q) = F q p := fun p q ↦
    Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
      change (star (ContinuousLinearMap.ofPiLpEntries fun i' j' ↦
        (ψ (blk p q i' j')).val)).piLpEntry i j =
        (ContinuousLinearMap.ofPiLpEntries fun i' j' ↦ (ψ (blk q p i' j')).val).piLpEntry i j
      rw [ContinuousLinearMap.piLpEntry_star, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
        ContinuousLinearMap.piLpEntry_ofPiLpEntries]
      exact hblk_sa p q j i
  change IsSelfAdjoint (∑ p : Fin m, ∑ q : Fin m, star (v p) * F p q * v q).val ∧ _
  refine ⟨?_, fun ξ ↦ ?_⟩
  · rw [IsSelfAdjoint, ← StarMemClass.coe_star]
    congr 1
    simp_rw [star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [star_mul, star_star, hPsi_sa p q, mul_assoc]
  · change 0 ≤ ⟪(∑ p : Fin m, ∑ q : Fin m, star (v p) * F p q * v q).val ξ, ξ⟫_ℂ
    rw [hcoe_sum', sum_apply]
    simp only [sum_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      sum_inner, ContinuousLinearMap.adjoint_inner_left]
    let η : Fin (m * n) → H := fun α ↦ ((v (e' α).1).val ξ) (e' α).2
    have heq :
        (∑ p : Fin m, ∑ q : Fin m,
            ⟪(v p).val ξ, (F p q).val ((v q).val ξ)⟫_ℂ) =
          ∑ α : Fin (m * n), ∑ β : Fin (m * n),
            ⟪η α, ((Y.map ψ) α β).val (η β)⟫_ℂ := by
      have hterm (p q : Fin m) :
          ⟪(v p).val ξ, (F p q).val ((v q).val ξ)⟫_ℂ =
            ∑ i : Fin n, ∑ j : Fin n,
              ⟪((v p).val ξ) i, (ψ (blk p q i j)).val (((v q).val ξ) j)⟫_ℂ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ⟪((v p).val ξ) i,
          (ContinuousLinearMap.ofPiLpEntries (fun i' j' ↦ (ψ (blk p q i' j')).val)
            ((v q).val ξ)) i⟫_ℂ = _
        rw [ContinuousLinearMap.ofPiLpEntries_apply, inner_sum]
      simp_rw [hterm]
      rw [← e'.symm.sum_comp]
      simp_rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
      trans ∑ p : Fin m, ∑ i : Fin n, ∑ q : Fin m, ∑ j : Fin n,
          ⟪((v p).val ξ) i, (ψ (blk p q i j)).val (((v q).val ξ) j)⟫_ℂ
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [η, Y, CStarMatrix.map_apply, e'.apply_symm_apply]
    have hpos :
        0 ≤ ∑ p : Fin m, ∑ q : Fin m,
          ⟪(v p).val ξ, (F p q).val ((v q).val ξ)⟫_ℂ := by
      rw [heq]; exact cstarMatrix_vna_inner_nonneg (Y.map ψ) hYψ η
    have hstar :
        star (∑ p : Fin m, ∑ q : Fin m, ⟪(v p).val ξ, (F p q).val ((v q).val ξ)⟫_ℂ) =
          ∑ p : Fin m, ∑ q : Fin m,
            ⟪(F p q).val ((v q).val ξ), (v p).val ξ⟫_ℂ := by
      simp [star_sum]
    rw [← hstar]
    exact complex_nonneg_star hpos

private noncomputable def matrixCPMapPsi {M : VonNeumannAlgebra H} {k n : ℕ}
    (ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP M) :
    CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ →CP matrixVNA M n where
  toLinearMap :=
    { toFun := fun A ↦
        let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
        ⟨ContinuousLinearMap.ofPiLpEntries fun i j ↦
            (ψ (CStarMatrix.ofMatrix (Matrix.of fun a b ↦
              A (e.symm (a, i)) (e.symm (b, j))))).val,
          mem_matrixVNA_iff.mpr fun i j ↦ by
            rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
            exact (ψ _).property⟩
      map_add' := fun A B ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
        let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
        change ContinuousLinearMap.piLpEntry (ContinuousLinearMap.ofPiLpEntries _) i j =
          ContinuousLinearMap.piLpEntry
            (ContinuousLinearMap.ofPiLpEntries _ + ContinuousLinearMap.ofPiLpEntries _) i j
        rw [ContinuousLinearMap.piLpEntry_add, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
          ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_ofPiLpEntries]
        have hblk :
            CStarMatrix.ofMatrix (Matrix.of fun a b ↦
              (A + B) (e.symm (a, i)) (e.symm (b, j))) =
            CStarMatrix.ofMatrix (Matrix.of fun a b ↦
              A (e.symm (a, i)) (e.symm (b, j))) +
            CStarMatrix.ofMatrix (Matrix.of fun a b ↦
              B (e.symm (a, i)) (e.symm (b, j))) := by
          ext a b; simp [CStarMatrix.add_apply]
        change (ψ _).val = (ψ _).val + (ψ _).val
        rw [hblk, map_add, AddMemClass.coe_add]
      map_smul' := fun c A ↦ Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
        let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
        change ContinuousLinearMap.piLpEntry (ContinuousLinearMap.ofPiLpEntries _) i j =
          ContinuousLinearMap.piLpEntry (c • ContinuousLinearMap.ofPiLpEntries _) i j
        rw [ContinuousLinearMap.piLpEntry_smul, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
          ContinuousLinearMap.piLpEntry_ofPiLpEntries]
        have hblk :
            CStarMatrix.ofMatrix (Matrix.of fun a b ↦
              (c • A) (e.symm (a, i)) (e.symm (b, j))) =
            c • CStarMatrix.ofMatrix (Matrix.of fun a b ↦
              A (e.symm (a, i)) (e.symm (b, j))) := by
          ext a b; simp [CStarMatrix.smul_apply]
        change (ψ _).val = c • (ψ _).val
        rw [hblk, map_smul, SetLike.val_smul] }
  map_cstarMatrix_nonneg' := fun m X hX ↦ matrixCPMapPsi_nonneg ψ m X hX

/-- Finite `n × n` matrix amplification preserves `HasStrongCPAP`. -/
public theorem HasStrongCPAP.matrixVNA {M : VonNeumannAlgebra H} (hM : M.HasStrongCPAP) (n : ℕ) :
    (M.matrixVNA n).HasStrongCPAP := by
  classical
  by_cases hn : n = 0
  · subst hn
    have _ : Subsingleton (Hn H 0) := ⟨fun u v ↦ by ext i; exact i.elim0⟩
    exact HasStrongCPAP.of_subsingleton _
  intro F V ε hε
  let FM : Finset M := (F ×ˢ (Finset.univ ×ˢ Finset.univ)).image fun p ↦
    ⟨p.1.val.piLpEntry p.2.1 p.2.2, mem_matrixVNA_iff.mp p.1.property _ _⟩
  let VM : Finset H := V.biUnion fun v ↦ Finset.univ.image fun j : Fin n ↦ v j
  let δ : ℝ := ε / ((n : ℝ) * n + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨k, φ, ψ, _, _, hφ1, hψ1, happrox⟩ := hM FM VM hδ
  let Φ : M.matrixVNA n →CP CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ := matrixCPMapPhi φ
  let Ψ : CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ →CP M.matrixVNA n := matrixCPMapPsi ψ
  let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
  have hΦ1 : Φ 1 = 1 := by
    ext r s
    change (φ ⟨(1 : Hn H n →L[ℂ] Hn H n).piLpEntry (e r).2 (e s).2, _⟩) (e r).1 (e s).1 =
      (1 : CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ) r s
    by_cases hij : (e r).2 = (e s).2
    · have h1 : (⟨(1 : Hn H n →L[ℂ] Hn H n).piLpEntry (e r).2 (e s).2,
          mem_matrixVNA_iff.mp (1 : M.matrixVNA n).property _ _⟩ : M) = 1 := by
        apply Subtype.ext
        have h1e : (1 : Hn H n →L[ℂ] Hn H n).piLpEntry (e r).2 (e s).2 =
            if (e r).2 = (e s).2 then (1 : H →L[ℂ] H) else 0 :=
          ContinuousLinearMap.piLpEntry_one _ _
        change (1 : Hn H n →L[ℂ] Hn H n).piLpEntry (e r).2 (e s).2 = (1 : H →L[ℂ] H)
        rw [h1e]
        simp [hij]
      rw [h1, hφ1, CStarMatrix.one_apply, CStarMatrix.one_apply]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hab : (e r).1 ≠ (e s).1 := fun h ↦ hrs <| e.injective <| Prod.ext h hij
        simp [hrs, hab]
    · have h0 : (⟨(1 : Hn H n →L[ℂ] Hn H n).piLpEntry (e r).2 (e s).2,
          mem_matrixVNA_iff.mp (1 : M.matrixVNA n).property _ _⟩ : M) = 0 := by
        apply Subtype.ext
        have h1e : (1 : Hn H n →L[ℂ] Hn H n).piLpEntry (e r).2 (e s).2 =
            if (e r).2 = (e s).2 then (1 : H →L[ℂ] H) else 0 :=
          ContinuousLinearMap.piLpEntry_one _ _
        change (1 : Hn H n →L[ℂ] Hn H n).piLpEntry (e r).2 (e s).2 = (0 : H →L[ℂ] H)
        rw [h1e, ite_eq_right (fun h ↦ absurd h hij)]
      have hrs : r ≠ s := fun h ↦ hij (by subst h; rfl)
      rw [h0, map_zero, CStarMatrix.zero_apply, CStarMatrix.one_apply,
        ite_eq_right (fun h ↦ absurd h hrs)]
  have hΨ1 : Ψ 1 = 1 := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    change (ContinuousLinearMap.ofPiLpEntries (fun i' j' ↦
      (ψ (CStarMatrix.ofMatrix (Matrix.of fun a b ↦
        (1 : CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ)
          (e.symm (a, i')) (e.symm (b, j'))))).val)).piLpEntry i j =
      (1 : Hn H n →L[ℂ] Hn H n).piLpEntry i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_one]
    by_cases hij : i = j
    · subst hij
      have hblk : CStarMatrix.ofMatrix (Matrix.of fun a b ↦
          (1 : CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ)
            (e.symm (a, i)) (e.symm (b, i))) = 1 := by
        ext a b
        simp [CStarMatrix.one_apply, e.symm.injective.eq_iff]
      rw [hblk, hψ1]
      simp
    · have hblk : CStarMatrix.ofMatrix (Matrix.of fun a b ↦
          (1 : CStarMatrix (Fin (k * n)) (Fin (k * n)) ℂ)
            (e.symm (a, i)) (e.symm (b, j))) = 0 := by
        ext a b
        simp [e.symm.injective.eq_iff, hij]
      rw [hblk, map_zero]
      simp [hij]
  have hΦc : Φ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hΦ1]
    exact CStarRing.norm_one_le
  have hΨc : Ψ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hΨ1]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  refine ⟨k * n, Φ, Ψ, hΦc, hΨc, hΦ1, hΨ1, fun T hT v hv ↦ ?_⟩
  have hblk_eq : ∀ i j : Fin n,
      (CStarMatrix.ofMatrix (Matrix.of fun a b ↦
        (Φ T) (e.symm (a, i)) (e.symm (b, j))) : CStarMatrix (Fin k) (Fin k) ℂ) =
      φ ⟨T.val.piLpEntry i j, mem_matrixVNA_iff.mp T.property i j⟩ := fun i j ↦ by
    ext a b
    change (φ ⟨T.val.piLpEntry (e (e.symm (a, i))).2 (e (e.symm (b, j))).2, _⟩)
      (e (e.symm (a, i))).1 (e (e.symm (b, j))).1 = _
    simp [e.apply_symm_apply]
  let D : Hn H n →L[ℂ] Hn H n := (Ψ (Φ T) - T : M.matrixVNA n).val
  have hD_entry (i j : Fin n) :
      D.piLpEntry i j =
        (ψ (φ ⟨T.val.piLpEntry i j, mem_matrixVNA_iff.mp T.property i j⟩) -
          ⟨T.val.piLpEntry i j, mem_matrixVNA_iff.mp T.property i j⟩).val := by
    have hPsi_ent : (Ψ (Φ T)).val.piLpEntry i j =
        (ψ (φ ⟨T.val.piLpEntry i j, mem_matrixVNA_iff.mp T.property i j⟩)).val := by
      change (ContinuousLinearMap.ofPiLpEntries fun i' j' ↦ _).piLpEntry i j = _
      rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, hblk_eq i j]
    ext ξ
    have hsub : ((Ψ (Φ T)).val - T.val).piLpEntry i j ξ =
        (Ψ (Φ T)).val.piLpEntry i j ξ - T.val.piLpEntry i j ξ := by
      simp [ContinuousLinearMap.piLpEntry_apply]
    change ((Ψ (Φ T)).val - T.val).piLpEntry i j ξ = (ψ _).val ξ - T.val.piLpEntry i j ξ
    rw [hsub, hPsi_ent]
  have hcoord (i : Fin n) : ‖(D v) i‖ ≤ (n : ℝ) * δ := by
    have hsum_i : (D v) i = ∑ j : Fin n, D.piLpEntry i j (v j) :=
      ContinuousLinearMap.apply_eq_sum_piLpEntry D v i
    rw [hsum_i]
    calc ‖∑ j : Fin n, D.piLpEntry i j (v j)‖
        ≤ ∑ j : Fin n, ‖D.piLpEntry i j (v j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, δ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hD_entry i j]
          have hmemF :
              (⟨T.val.piLpEntry i j, mem_matrixVNA_iff.mp T.property i j⟩ : M) ∈ FM :=
            Finset.mem_image.mpr
              ⟨(T, i, j), Finset.mem_product.mpr ⟨hT, Finset.mem_product.mpr
                ⟨Finset.mem_univ i, Finset.mem_univ j⟩⟩, rfl⟩
          have hmemV : v j ∈ VM :=
            Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
          exact (happrox _ hmemF (v j) hmemV).le
      _ = (n : ℝ) * δ := by simp
  have hsum_v : D v = ∑ i : Fin n, PiLp.single 2 i ((D v) i) := by
    ext i
    simp [Finset.sum_apply]
  calc ‖D v‖
      = ‖∑ i : Fin n, PiLp.single 2 i ((D v) i)‖ := by conv_lhs => rw [hsum_v]
    _ ≤ ∑ i : Fin n, ‖(PiLp.single 2 i ((D v) i) : Hn H n)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖(D v) i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.norm_single]
    _ ≤ ∑ _i : Fin n, (n : ℝ) * δ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (n : ℝ) * ((n : ℝ) * δ) := by simp
    _ = ((n : ℝ) * n) / ((n : ℝ) * n + 1) * ε := by dsimp only [δ]; ring
    _ < 1 * ε := by
        refine mul_lt_mul_of_pos_right ?_ hε
        rw [div_lt_one (by positivity)]
        linarith
    _ = ε := one_mul ε

end MatrixCPAP

end VonNeumannAlgebra
